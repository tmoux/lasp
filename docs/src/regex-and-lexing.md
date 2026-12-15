# Regular Expressions, Brzozowski Derivatives, and Canonical Lexers

*Sources: [Lasp/Regex/ByteSet.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Regex/ByteSet.lean), [Lasp/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Regex.lean), [Lasp/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Lexer.lean)*

Before fusing a lexer with a parser, we need a representation of regular expressions that supports two operations cleanly and with machine-checked correctness:

1. **Boolean closure** (intersection $r_1 \cap r_2$ and complement $\neg r$) so priority-ordered lexer rules can be turned into **pairwise-disjoint** regular expressions.
2. **Direct DFA construction** over 256-byte alphabets without blowing up into 256-way branch tables at every state.

`lasp` achieves both using **extended regular expressions** over 256-bit `ByteSet`s and **Brzozowski derivatives**.

---

## 1. Extended Regular Expressions & Semantics

A `Regex` in `lasp` operates over raw bytes (`UInt8`), with 256-bit character classes (`ByteSet`, stored as four `UInt64` words `w0, w1, w2, w3`) and full Boolean connectives:

```lean
inductive Regex where
  | bot
  | eps
  | bytes (s : ByteSet)
  | seq   (r1 r2 : Regex)
  | alt   (r1 r2 : Regex)
  | star  (r : Regex)
  | inter (r1 r2 : Regex)
  | compl (r : Regex)
```

Its denotational language semantics `Regex.Matches : Regex → List UInt8 → Prop` defines the byte language $\mathcal{L}(r) \subseteq \Sigma^{\ast}$ (where $\Sigma = \texttt{UInt8}$ and $\varepsilon$ denotes the empty byte list `[]`):

| Constructor | Language $\mathcal{L}(r)$ |
|---|---|
| `bot` | $\emptyset$ |
| `eps` | $\\{\varepsilon\\}$ |
| `bytes s` | $\\{[b] \mid b \in s\\}$ |
| `seq r1 r2` | $\\{u \cdot v \mid u \in \mathcal{L}(r_1), v \in \mathcal{L}(r_2)\\}$ |
| `alt r1 r2` | $\mathcal{L}(r_1) \cup \mathcal{L}(r_2)$ |
| `star r` | $\mathcal{L}(r)^{\ast} = \\{w_1 \cdots w_k \mid k \ge 0, \forall i, w_i \in \mathcal{L}(r)\\}$ |
| `inter r1 r2` | $\mathcal{L}(r_1) \cap \mathcal{L}(r_2)$ |
| `compl r` | $\Sigma^{\ast} \setminus \mathcal{L}(r)$ |

The decidable **nullability predicate** `r.nullable : Bool` checks whether $\varepsilon \in \mathcal{L}(r)$:
- `bot`, `bytes _` $\mapsto$ `false`
- `eps`, `star _` $\mapsto$ `true`
- `seq r1 r2`, `inter r1 r2` $\mapsto$ `r1.nullable && r2.nullable`
- `alt r1 r2` $\mapsto$ `r1.nullable || r2.nullable`
- `compl r` $\mapsto$ `!r.nullable`

Even UTF-8 character classes (like `Regex.utf8Char` or RFC 3629 multi-byte ranges) compile down to ordinary byte-level `seq`/`alt`/`bytes` expressions, so the entire DFA engine and all formal proofs stay uniformly byte-oriented.

---

## 2. Brzozowski Derivatives from First Principles

How do you turn an extended regular expression (with `inter` and `compl`, where Thompson's NFA construction breaks down) directly into a deterministic finite automaton (DFA)?

In 1964, Janusz Brzozowski gave an algebraic answer: the **left quotient** (or **derivative**) of a language $L$ with respect to a byte $b$ is the language of all suffixes that remain after consuming $b$:

$$D_b(L) = \\{ w \in \Sigma^{\ast} \mid b \cdot w \in L \\}.$$

Remarkably, $D_b$ can be computed **syntactically** by structural recursion on `Regex`—even in the presence of intersection and complement:

```lean
def deriv (b : UInt8) : Regex → Regex
  | .bot         => .bot
  | .eps         => .bot
  | .bytes s     => if s.mem b then .eps else .bot
  | .seq r1 r2   =>
      let d1 := mkSeq (deriv b r1) r2
      if r1.nullable then mkAlt d1 (deriv b r2) else d1
  | .alt r1 r2   => mkAlt (deriv b r1) (deriv b r2)
  | .star r      => mkSeq (deriv b r) (.star r)
  | .inter r1 r2 => mkInter (deriv b r1) (deriv b r2)
  | .compl r     => mkCompl (deriv b r)
```

Every equation mirrors the meaning of consuming a leading byte $b$:
- **`seq r1 r2`**: To match $b \cdot w$ against $r_1 \cdot r_2$, either $r_1$ consumes $b$ (leaving $D_b(r_1) \cdot r_2$), **or**—when $r_1$ is nullable—$r_1$ matches $\varepsilon$ and $r_2$ consumes $b$ (leaving $D_b(r_2)$).
- **`star r`**: To match $b \cdot w$ against $r^{\ast}$, the first copy of $r$ must consume $b$, leaving $D_b(r) \cdot r^{\ast}$.
- **`inter` and `compl`**: Because $b \cdot w \in L_1 \cap L_2 \iff b \cdot w \in L_1 \land b \cdot w \in L_2$ and $b \cdot w \notin L \iff w \notin D_b(L)$, derivatives distribute straight through intersection and complement.

### Worked Example: Deriving a Multi-Rule DFA for `a+` vs. `ab`

Suppose we have two rules:
- Rule 1: $r_1 = a \cdot a^{\ast}$ (`Regex.plus (Regex.char 'a')`)
- Rule 2: $r_2 = a \cdot b$ (`Regex.string "ab"`)

We build a DFA whose **states are tuples of regular expressions** $(q_1, q_2)$ recording what remains to be matched for each rule:

```mermaid
flowchart LR
    q0["<b>q0 (start)</b><br/>(a·a*, a·b)"]:::surface
    q1["<b>q1 · accepts Rule 1</b><br/>(a*, b)"]:::ok
    q2["<b>q2 · accepts Rule 1</b><br/>(a*, ⊥)"]:::ok
    q3["<b>q3 · accepts Rule 2</b><br/>(⊥, ε)"]:::accent

    q0 -->|"'a'"| q1
    q1 -->|"'a'"| q2
    q1 -->|"'b'"| q3
    q2 -->|"'a'"| q2

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
    classDef accent  fill:#f0fdfa,stroke:#14b8a6,color:#134e4a
```

Tracing each state by hand:

1. **Start state** $q_0 = (a \cdot a^{\ast}, a \cdot b)$ (neither component is nullable, so non-accepting):
   - On byte `a`: $D_a(a \cdot a^{\ast}) = \texttt{mkSeq } \varepsilon \enspace a^{\ast} = a^{\ast}$, and $D_a(a \cdot b) = \texttt{mkSeq } \varepsilon \enspace b = b$, giving $q_1 = (a^{\ast}, b)$.
   - On any byte $c \ne a$: both derivatives are $\bot$ (dead state, omitted).
2. **State** $q_1 = (a^{\ast}, b)$ ($a^{\ast}$ is nullable, so $q_1$ accepts Rule 1):
   - On `a`: $D_a(a^{\ast}) = a^{\ast}$ and $D_a(b) = \bot$, transitioning to $q_2 = (a^{\ast}, \bot)$.
   - On `b`: $D_b(a^{\ast}) = \bot$ and $D_b(b) = \varepsilon$, transitioning to $q_3 = (\bot, \varepsilon)$.
3. **State** $q_2 = (a^{\ast}, \bot)$ (accepts Rule 1):
   - On `a`: $D_a(a^{\ast}) = \texttt{mkSeq } \varepsilon \enspace a^{\ast} = a^{\ast}$, looping right back to $q_2$!
4. **State** $q_3 = (\bot, \varepsilon)$ (accepts Rule 2):
   - Every outgoing derivative is $(\bot, \bot)$.

### Why Smart Constructors Are Essential

Without simplification, repeated differentiation of `star` would generate infinitely many syntactically distinct terms (`seq eps (star a)`, `seq eps (seq eps (star a))`, ...). Brzozowski proved that normalizing under **associativity, commutativity, and idempotence (ACI)** of alternation (plus basic $\bot$/$\varepsilon$ identities) guarantees the set of reachable derivatives is always **finite**.

`lasp`'s smart constructors (`mkBytes`, `mkSeq`, `mkAlt`, `mkStar`, `mkInter`, `mkCompl`) right-associate `seq`/`alt`, collapse `bot`/`eps`, merge adjacent `bytes` sets, and deduplicate identical branches—and every one is formally proved to preserve `Regex.Matches` ([Chapter 8](./proofs-regex-lexer-types.md)).

---

## 3. Alphabet Compression: Derivative Equivalence Classes (`charClasses`)

A naive DFA builder over bytes would compute `deriv b r` for all **256** values of `b : UInt8` at every state. Yet in our example $q_0 = (a \cdot a^{\ast}, a \cdot b)$, all 255 bytes other than `a` behave identically.

Following Owens, Reppy, & Turon (JFP 2009), `lasp` computes **derivative equivalence classes** (`charClasses : Regex → List ByteSet`): a partition of all 256 bytes into disjoint `ByteSet`s such that any two bytes in the same class yield the **exact same** derivative `deriv b1 r = deriv b2 r`:

```lean
def charClasses : Regex → List ByteSet
  | .bot         => [ByteSet.full]
  | .eps         => [ByteSet.full]
  | .bytes s     => if s.isEmpty || s.isFull then [ByteSet.full] else [s, s.compl]
  | .seq r1 r2   => if r1.nullable then refinePartitions (charClasses r1) (charClasses r2)
                    else charClasses r1
  | .alt r1 r2   => refinePartitions (charClasses r1) (charClasses r2)
  | .star r      => charClasses r
  | .inter r1 r2 => refinePartitions (charClasses r1) (charClasses r2)
  | .compl r     => charClasses r
```

Here `refinePartitions p1 p2` computes all non-empty pairwise intersections $s_1 \cap s_2$ for $s_1 \in p_1$ and $s_2 \in p_2$. For a multi-rule DFA state $[r_1, \dots, r_k]$, `charClassesMany` refines all $k$ partitions together. Instead of 256 probes, a typical DFA state inspects 2–6 representative bytes (`cls.firstByte`) and emits one compact transition per `ByteSet` class.

---

## 4. `ByteSet` Predicate Synthesis & SIMD Nibble LUTs

Once a DFA transition is labeled by a 256-bit `ByteSet s`, how should the generated parser test $b \in s$ at runtime? Checking four 64-bit words per byte would be slow. Instead, [Lasp/Regex/ByteSet.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Regex/ByteSet.lean) runs a compile-time **predicate synthesizer** (`ByteSet.synthesizePred`) that chooses the lowest-cost branchless test equivalent to `s.mem`:

| Synthesized `ByteSetPred` | Example `ByteSet` | Generated Runtime Test |
|---|---|---|
| `.empty` / `.any` | $\emptyset$ / `[0x00..0xFF]` | `false` / `true` |
| `.eq c` | `'+'` | `b == 43` |
| `.range lo hi` | `[0-9]` | `48 ≤ b && b ≤ 57` |
| `.orRange mask lo hi` | `[A-Za-z]` | `let x := b \|\|\| 32; 97 ≤ x && x ≤ 122` |
| `.bitmask64 base mask` | `[ \t\r\n]` or punctuation | `let d := b.toUInt64 - base; d < 64 && (mask >>> d) &&& 1 != 0` |
| `.lut s` | `[A-Za-z0-9_-]` (wide span) | 256-byte static lookup table `tbl[b] != 0` |

Notice `.orRange` is **not** hardcoded to `[A-Za-z]`: `tryOrRange` detects *any* two equal-width ranges whose endpoints differ by a single power-of-two bit `mask` (such as uppercase/lowercase ASCII differing by bit 5 = `32`) and validates exact equivalence across all 256 bytes via `predMatchesSet`.

For bulk self-loops on ASCII-only sets (like scanning JSON string characters, HTTP header values, or whitespace), `buildAsciiNibbleLut` goes one step further: it compresses any 128-bit ASCII `ByteSet` into a **16-byte lookup table** indexed by the low nibble `b &&& 0x0F`, where bit `b >>> 4` encodes membership. That 16-byte table maps directly onto a single x86 SSSE3/AVX2 `vpshufb` or ARM NEON `vtbl` SIMD instruction scanning 16–32 bytes per cycle—and its exactness (`buildAsciiNibbleLut_sound`) is proved bit-for-bit using Lean 4's `bv_decide`.

---

## 5. Priority-Preserving Canonical Lexers (`Lexer.canonicalize`)

A user writes a lexer as a priority-ordered list of `(regex ==> action)` rules, where earlier rules win ties (for instance, keyword `"if"` before generic identifier `[a-z]+`).

In [Lasp/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Lexer.lean), `Lexer.canonicalize` transforms a priority-ordered list $r_0, r_1, \dots, r_{n-1}$ into a `CanonicalLexer` with two strong static guarantees:

1. **Pairwise disjointness preserving priority**: Each rule $r_i$ is replaced by:

$$r_i' = r_i \cap \neg (r_0 \cup r_1 \cup \dots \cup r_{i-1})$$

   Because `Regex` has native `inter` and `compl`, this is two lines of code:
   ```lean
   let disj  := Regex.mkInter rule.regex (Regex.mkCompl seen)
   let seen' := Regex.mkAlt seen rule.regex
   ```
   A byte string $w$ matches $r_i'$ **if and only if** it matches original rule $r_i$ and no higher-priority rule $r_k$ ($k < i$). No two canonicalized rules can ever both accept the same lexeme.

2. **Intrinsic non-nullability proofs**: If any rule has `rule.regex.nullable = true`, `canonicalize` rejects the lexer at compile time (`LexerError.nullableRule idx`). Otherwise, every surviving `CanonRule` carries a kernel-checked proof field:
   ```lean
   structure CanonRule (arr : Type → Type → Type) (S : Type) (Tok : Type) (Payload : Tok → Type) where
     regex    : Regex
     action   : LexAction arr S Tok Payload
     hNonNull : regex.nullable = false
   ```
   The union of all canonicalized `skip` rules (`skipRegex`) likewise carries `hSkipNonNull : skipRegex.nullable = false`. Because `hNonNull` is carried directly inside the IR types, downstream fusion ([Chapter 5](./fusion.md)) and the well-founded interpreter automatically know that **every lexeme or skipped whitespace match consumes at least one byte**, guaranteeing forward cursor progress and termination.
