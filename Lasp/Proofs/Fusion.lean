import Lasp.DGNF
import Lasp.Fusion
import Lasp.Proofs.Lexer

/-!
# Lasp.Proofs.Fusion

Formal machine-checked semantic preservation proof for Lexer–Parser Fusion
(`Fusion.fuse`, `flap` PLDI 2023 §4):
1. Denotational token-language semantics of closed DGNF grammars (`MatchesDGNF`).
2. Denotational byte-language semantics of fused token-free grammars (`MatchesFused`,
   `MatchesFusedWithTrail`) and canonical lexer tokenization (`LexMatches`).
3. **`fuse_sound`**:
   `MatchesFusedWithTrail (Fusion.fuse lex g) bs ↔ ∃ ts, LexMatches lex bs ts ∧ MatchesDGNF g ts`.
-/

namespace Lasp

section FusionSemantics
variable {arr : Type → Type → Type} {S Tok : Type} {Payload : Tok → Type}

-- ---------------------------------------------------------------------------
-- 1. Denotational Semantics of Closed DGNF (`MatchesDGNF`)
-- ---------------------------------------------------------------------------

mutual
/-- Token string `w` is derived from closed DGNF nonterminal `nid`. -/
inductive MatchesDGNF_NT (g : DGNF arr Tok Payload α) :
    {r : Type} → Idx g.ntSig r → List Tok → Prop where
  | eps {r : Type} {nid : Idx g.ntSig r} {e : arr Unit r} :
      (HList.lookup nid g.nts).eps = some e →
      MatchesDGNF_NT g nid []
  | term {r : Type} {nid : Idx g.ntSig r}
      {tp : TermProd g.ntSig g.loopSig arr Tok Payload r} {w : List Tok} :
      tp ∈ (HList.lookup nid g.nts).terms →
      MatchesDGNF_Seq g tp.seq w →
      MatchesDGNF_NT g nid (tp.tok :: w)

/-- Token string `w` is derived from closed DGNF tail-loop `lid` (0 or more iterations). -/
inductive MatchesDGNF_Loop (g : DGNF arr Tok Payload α) :
    {acc : Type} → Idx g.loopSig acc → List Tok → Prop where
  | nil {acc : Type} {lid : Idx g.loopSig acc} :
      MatchesDGNF_Loop g lid []
  | step {acc : Type} {lid : Idx g.loopSig acc}
      {tp : TermProd g.ntSig g.loopSig arr Tok Payload (HList.lookup lid g.loops).elem}
      {w1 w2 : List Tok} :
      tp ∈ (HList.lookup lid g.loops).terms →
      MatchesDGNF_Seq g tp.seq w1 →
      MatchesDGNF_Loop g lid w2 →
      MatchesDGNF_Loop g lid ((tp.tok :: w1) ++ w2)

/-- Token string `w` is derived from `NTSeq s`. -/
inductive MatchesDGNF_Seq (g : DGNF arr Tok Payload α) :
    {x y : Type} → NTSeq g.ntSig g.loopSig arr x y → List Tok → Prop where
  | nil {x : Type} :
      MatchesDGNF_Seq g (.nil : NTSeq g.ntSig g.loopSig arr x x) []
  | map {x y z : Type} {f : arr x y} {rest : NTSeq g.ntSig g.loopSig arr y z} {w : List Tok} :
      MatchesDGNF_Seq g rest w →
      MatchesDGNF_Seq g (.map f rest) w
  | cons {x y z : Type} {nid : Idx g.ntSig x}
      {rest : NTSeq g.ntSig g.loopSig arr (y × x) z} {w1 w2 : List Tok} :
      MatchesDGNF_NT g nid w1 →
      MatchesDGNF_Seq g rest w2 →
      MatchesDGNF_Seq g (.cons nid rest) (w1 ++ w2)
  | loop {x z : Type} {lid : Idx g.loopSig x}
      {rest : NTSeq g.ntSig g.loopSig arr x z} {w1 w2 : List Tok} :
      MatchesDGNF_Loop g lid w1 →
      MatchesDGNF_Seq g rest w2 →
      MatchesDGNF_Seq g (.loop lid rest) (w1 ++ w2)
end

/-- Top-level denotational token-language semantics of a closed DGNF grammar. -/
def MatchesDGNF (g : DGNF arr Tok Payload α) (w : List Tok) : Prop :=
  MatchesDGNF_NT g g.start w

-- ---------------------------------------------------------------------------
-- 2. Denotational Byte-Language Semantics of Canonical Lexing & Fused Grammars
-- ---------------------------------------------------------------------------

/-- Byte slice `bs` matches zero or more repetitions of `skipR` (`skipR*`). -/
inductive MatchesSkips (skipR : Regex) : List UInt8 → Prop where
  | nil : MatchesSkips skipR []
  | cons {s rest : List UInt8} :
      skipR.Matches s → MatchesSkips skipR rest → MatchesSkips skipR (s ++ rest)

theorem MatchesSkips.append {skipR : Regex} {a b : List UInt8}
    (ha : MatchesSkips skipR a) (hb : MatchesSkips skipR b) :
    MatchesSkips skipR (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons hs _ ih =>
    rw [List.append_assoc]
    exact .cons hs ih

/-- Canonical lexer `lex` matches token `t` on byte slice `b`. -/
def LexMatchesTok (lex : CanonicalLexer arr S Tok Payload) (t : Tok) (b : List UInt8) : Prop :=
  ∃ cr ∈ lex.tokenRules, Fusion.ruleToken cr.action = some t ∧ cr.regex.Matches b

/-- Byte sequence `bs` tokenizes under `lex` (ignoring `lex.skipRegex`) to token list `ts`. -/
inductive LexMatches (lex : CanonicalLexer arr S Tok Payload) : List UInt8 → List Tok → Prop where
  | nil {sk : List UInt8} :
      MatchesSkips lex.skipRegex sk →
      LexMatches lex sk []
  | cons {sk tokBytes rest : List UInt8} {t : Tok} {ts : List Tok} :
      MatchesSkips lex.skipRegex sk →
      LexMatchesTok lex t tokBytes →
      LexMatches lex rest ts →
      LexMatches lex (sk ++ tokBytes ++ rest) (t :: ts)

theorem LexMatches.prependSkips {lex : CanonicalLexer arr S Tok Payload}
    {sk bs : List UInt8} {ts : List Tok}
    (hsk : MatchesSkips lex.skipRegex sk) (h : LexMatches lex bs ts) :
    LexMatches lex (sk ++ bs) ts := by
  cases h with
  | nil hsk2 =>
    exact .nil (hsk.append hsk2)
  | @cons sk2 tokBytes rest t ts' hsk2 htok hrest =>
    have heq : sk ++ (sk2 ++ tokBytes ++ rest) = (sk ++ sk2) ++ tokBytes ++ rest := by
      simp [List.append_assoc]
    rw [heq]
    exact .cons (hsk.append hsk2) htok hrest

theorem LexMatches.append {lex : CanonicalLexer arr S Tok Payload}
    {b1 b2 : List UInt8} {t1 t2 : List Tok}
    (h1 : LexMatches lex b1 t1) (h2 : LexMatches lex b2 t2) :
    LexMatches lex (b1 ++ b2) (t1 ++ t2) := by
  induction h1 with
  | nil hsk =>
    simpa using h2.prependSkips hsk
  | @cons sk tokBytes rest t ts' hsk htok _ ih =>
    have heq : (sk ++ tokBytes ++ rest) ++ b2 = sk ++ tokBytes ++ (rest ++ b2) := by
      simp [List.append_assoc]
    rw [heq]
    exact .cons hsk htok ih

theorem LexMatches.split_append {lex : CanonicalLexer arr S Tok Payload}
    {bs : List UInt8} {t1 t2 : List Tok}
    (h : LexMatches lex bs (t1 ++ t2)) :
    ∃ b1 b2, bs = b1 ++ b2 ∧ LexMatches lex b1 t1 ∧ LexMatches lex b2 t2 := by
  induction t1 generalizing bs with
  | nil =>
    exact ⟨[], bs, rfl, .nil .nil, h⟩
  | cons t ts ih =>
    cases h with
    | @cons sk tokBytes rest _ _ hsk htok hrest =>
      rcases ih hrest with ⟨b1, b2, hEq, hb1, hb2⟩
      refine ⟨sk ++ tokBytes ++ b1, b2, ?_, .cons hsk htok hb1, hb2⟩
      rw [hEq]
      simp [List.append_assoc]

mutual
/-- Byte string `bs` is derived from fused nonterminal `nid` (without trailing skip). -/
inductive MatchesFused_NT (fg : FusedGrammar arr S α) :
    {r : Type} → Idx fg.ntSig r → List UInt8 → Prop where
  | skip {r : Type} {nid : Idx fg.ntSig r} {s rest : List UInt8} :
      (HList.lookup nid fg.nts).skip.Matches s →
      MatchesFused_NT fg nid rest →
      MatchesFused_NT fg nid (s ++ rest)
  | eps {r : Type} {nid : Idx fg.ntSig r} {e : arr Unit r} :
      (HList.lookup nid fg.nts).eps = some e →
      MatchesFused_NT fg nid []
  | prod {r : Type} {nid : Idx fg.ntSig r}
      {fp : FusedProd fg.ntSig fg.loopSig arr S r} {b rest : List UInt8} :
      fp ∈ (HList.lookup nid fg.nts).prods →
      fp.regex.Matches b →
      MatchesFused_Seq fg fp.seq rest →
      MatchesFused_NT fg nid (b ++ rest)

/-- Byte string `bs` is derived from fused tail-loop `lid`. -/
inductive MatchesFused_Loop (fg : FusedGrammar arr S α) :
    {acc : Type} → Idx fg.loopSig acc → List UInt8 → Prop where
  | skip {acc : Type} {lid : Idx fg.loopSig acc} {s rest : List UInt8} :
      (HList.lookup lid fg.loops).skip.Matches s →
      MatchesFused_Loop fg lid rest →
      MatchesFused_Loop fg lid (s ++ rest)
  | nil {acc : Type} {lid : Idx fg.loopSig acc} :
      MatchesFused_Loop fg lid []
  | step {acc : Type} {lid : Idx fg.loopSig acc}
      {fp : FusedProd fg.ntSig fg.loopSig arr S (HList.lookup lid fg.loops).elem}
      {b w1 w2 : List UInt8} :
      fp ∈ (HList.lookup lid fg.loops).prods →
      fp.regex.Matches b →
      MatchesFused_Seq fg fp.seq w1 →
      MatchesFused_Loop fg lid w2 →
      MatchesFused_Loop fg lid ((b ++ w1) ++ w2)

/-- Byte string `bs` is derived from `NTSeq s` inside fused grammar `fg`. -/
inductive MatchesFused_Seq (fg : FusedGrammar arr S α) :
    {x y : Type} → NTSeq fg.ntSig fg.loopSig arr x y → List UInt8 → Prop where
  | nil {x : Type} :
      MatchesFused_Seq fg (.nil : NTSeq fg.ntSig fg.loopSig arr x x) []
  | map {x y z : Type} {f : arr x y} {rest : NTSeq fg.ntSig fg.loopSig arr y z} {w : List UInt8} :
      MatchesFused_Seq fg rest w →
      MatchesFused_Seq fg (.map f rest) w
  | cons {x y z : Type} {nid : Idx fg.ntSig x}
      {rest : NTSeq fg.ntSig fg.loopSig arr (y × x) z} {w1 w2 : List UInt8} :
      MatchesFused_NT fg nid w1 →
      MatchesFused_Seq fg rest w2 →
      MatchesFused_Seq fg (.cons nid rest) (w1 ++ w2)
  | loop {x z : Type} {lid : Idx fg.loopSig x}
      {rest : NTSeq fg.ntSig fg.loopSig arr x z} {w1 w2 : List UInt8} :
      MatchesFused_Loop fg lid w1 →
      MatchesFused_Seq fg rest w2 →
      MatchesFused_Seq fg (.loop lid rest) (w1 ++ w2)
end

theorem MatchesFused_NT.prependSkips {fg : FusedGrammar arr S α}
    {r : Type} {nid : Idx fg.ntSig r} {sk w : List UInt8}
    (hsk : MatchesSkips (HList.lookup nid fg.nts).skip sk)
    (hw : MatchesFused_NT fg nid w) :
    MatchesFused_NT fg nid (sk ++ w) := by
  induction hsk with
  | nil => simpa using hw
  | cons hs _ ih =>
    rw [List.append_assoc]
    exact .skip hs ih

theorem MatchesFused_Loop.prependSkips {fg : FusedGrammar arr S α}
    {acc : Type} {lid : Idx fg.loopSig acc} {sk w : List UInt8}
    (hsk : MatchesSkips (HList.lookup lid fg.loops).skip sk)
    (hw : MatchesFused_Loop fg lid w) :
    MatchesFused_Loop fg lid (sk ++ w) := by
  induction hsk with
  | nil => simpa using hw
  | cons hs _ ih =>
    rw [List.append_assoc]
    exact .skip hs ih

/-- Top-level fused grammar acceptance (matching `interpFused` and `compile_parser`,
    which consume trailing skip tokens before verifying EOF). -/
def MatchesFusedWithTrail (fg : FusedGrammar arr S α) (bs : List UInt8) : Prop :=
  ∃ w sk, bs = w ++ sk ∧ MatchesFused_NT fg fg.start w ∧ MatchesSkips fg.skipRegex sk

-- ---------------------------------------------------------------------------
-- 3. Structural Lookup Lemmas for `Fusion.fuse`
-- ---------------------------------------------------------------------------

private theorem lookup_fuseNTs_eq [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (tokArr : Array (CanonRule arr S Tok Payload))
    (cm : Fusion.ConflictMatrix)
    (skipPRs : List PriorityRegex)
    {ntSig loopSig : List Type}
    (nextErrId : Nat) :
    {sig : List Type} → {r : Type} → (nid : Idx sig r) →
    (nts : HList (ClosedNTDef ntSig loopSig arr Tok Payload) sig) →
    ∃ eid rej rejRs,
      HList.lookup nid (Fusion.fuseNTs lex tokArr cm skipPRs nextErrId nts).1 =
        { errorId := eid
          prods := (Fusion.fuseTerms lex.tokenRules (HList.lookup nid nts).terms).1
          skip := lex.skipRegex
          hSkipNonNull := lex.hSkipNonNull
          reject := rej
          eps := (HList.lookup nid nts).eps
          skipRules := skipPRs
          rejectRules := rejRs }
  | _ :: _, _, .here, .cons _ _ => ⟨nextErrId, _, _, rfl⟩
  | _ :: _, _, .there i, .cons _ ds => lookup_fuseNTs_eq lex tokArr cm skipPRs (nextErrId + 1) i ds

private theorem lookup_fuseLoops_eq [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (tokArr : Array (CanonRule arr S Tok Payload))
    (cm : Fusion.ConflictMatrix)
    (skipPRs : List PriorityRegex)
    {ntSig loopSig : List Type}
    (nextErrId : Nat) :
    {sig : List Type} → {acc : Type} → (lid : Idx sig acc) →
    (loops : HList (ClosedLoopDef ntSig loopSig arr Tok Payload) sig) →
    ∃ eid rej rejRs,
      HList.lookup lid (Fusion.fuseLoops lex tokArr cm skipPRs nextErrId loops).1 =
        { errorId := eid
          elem := (HList.lookup lid loops).elem
          step := (HList.lookup lid loops).step
          prods := (Fusion.fuseTerms lex.tokenRules (HList.lookup lid loops).terms).1
          skip := lex.skipRegex
          hSkipNonNull := lex.hSkipNonNull
          reject := rej
          skipRules := skipPRs
          rejectRules := rejRs }
  | _ :: _, _, .here, .cons _ _ => ⟨nextErrId, _, _, rfl⟩
  | _ :: _, _, .there i, .cons _ ds => lookup_fuseLoops_eq lex tokArr cm skipPRs (nextErrId + 1) i ds

private theorem lookup_fuse_nt [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload) (g : DGNF arr Tok Payload α)
    {r : Type} (nid : Idx (Fusion.fuse lex g).ntSig r) :
    ∃ eid rej skipRs rejRs,
      HList.lookup nid (Fusion.fuse lex g).nts =
        { errorId := eid
          prods := (Fusion.fuseTerms lex.tokenRules (HList.lookup nid g.nts).terms).1
          skip := lex.skipRegex
          hSkipNonNull := lex.hSkipNonNull
          reject := rej
          eps := (HList.lookup nid g.nts).eps
          skipRules := skipRs
          rejectRules := rejRs } := by
  rcases lookup_fuseNTs_eq lex lex.tokenRules.toArray (Fusion.buildConflictMatrix lex)
    (lex.skipRules.map fun sr => ⟨sr.priority, sr.rawRegex⟩) 0 nid g.nts with ⟨eid, rej, rejRs, h⟩
  exact ⟨eid, rej, _, rejRs, h⟩

private theorem lookup_fuse_loop [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload) (g : DGNF arr Tok Payload α)
    {acc : Type} (lid : Idx (Fusion.fuse lex g).loopSig acc) :
    ∃ eid rej skipRs rejRs,
      HList.lookup lid (Fusion.fuse lex g).loops =
        { errorId := eid
          elem := (HList.lookup lid g.loops).elem
          step := (HList.lookup lid g.loops).step
          prods := (Fusion.fuseTerms lex.tokenRules (HList.lookup lid g.loops).terms).1
          skip := lex.skipRegex
          hSkipNonNull := lex.hSkipNonNull
          reject := rej
          skipRules := skipRs
          rejectRules := rejRs } := by
  let tokArr := lex.tokenRules.toArray
  let cm := Fusion.buildConflictMatrix lex
  let skipPRs : List PriorityRegex := lex.skipRules.map fun sr => ⟨sr.priority, sr.rawRegex⟩
  rcases lookup_fuseLoops_eq lex tokArr cm skipPRs
    (Fusion.fuseNTs lex tokArr cm skipPRs 0 g.nts).2.2 lid g.loops with ⟨eid, rej, rejRs, h⟩
  exact ⟨eid, rej, skipPRs, rejRs, h⟩

private theorem eqRec_symm_eqRec {P : Type → Type 1} {a b : Type} (h : a = b) (x : P a) :
    (h.symm ▸ (h ▸ x)) = x := by
  cases h; rfl

private theorem matchCanonRule_some_iff [DecidableEq Tok]
    {ntSig loopSig : List Type} {r : Type}
    (expectedTok : Tok)
    (tailSeq : NTSeq ntSig loopSig arr (Payload expectedTok) r)
    (cr : CanonRule arr S Tok Payload)
    (fp : FusedProd ntSig loopSig arr S r)
    (h : Fusion.matchCanonRule expectedTok tailSeq cr = some fp) :
    Fusion.ruleToken cr.action = some expectedTok ∧
    fp.regex = cr.regex ∧
    fp.rawRegex = cr.rawRegex ∧
    fp.priority = cr.priority ∧
    ∃ (hTy : fp.valType = Payload expectedTok), (hTy ▸ fp.seq) = tailSeq := by
  rcases cr with ⟨reg, act, hNN, prio, rawReg, hRawNN⟩
  cases act with
  | skip => simp [Fusion.matchCanonRule] at h
  | emitUnit t' hEq =>
    simp only [Fusion.matchCanonRule] at h
    split at h
    · rename_i ht
      injection h with hfp
      subst hfp; subst ht
      exact ⟨rfl, rfl, rfl, rfl, hEq.symm, eqRec_symm_eqRec (P := fun T => NTSeq ntSig loopSig arr T r) hEq tailSeq⟩
    · cases h
  | emitConst t' c =>
    simp only [Fusion.matchCanonRule] at h
    split at h
    · rename_i ht
      injection h with hfp
      subst hfp; subst ht
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  | emitSlice t' hEq =>
    simp only [Fusion.matchCanonRule] at h
    split at h
    · rename_i ht
      injection h with hfp
      subst hfp; subst ht
      exact ⟨rfl, rfl, rfl, rfl, hEq.symm, eqRec_symm_eqRec (P := fun T => NTSeq ntSig loopSig arr T r) hEq tailSeq⟩
    · cases h
  | emitWith t' f =>
    simp only [Fusion.matchCanonRule] at h
    split at h
    · rename_i ht
      injection h with hfp
      subst hfp; subst ht
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  | emitWithSpan t' f =>
    simp only [Fusion.matchCanonRule] at h
    split at h
    · rename_i ht
      injection h with hfp
      subst hfp; subst ht
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  | emitInt t' hEq =>
    simp only [Fusion.matchCanonRule] at h
    split at h
    · rename_i ht
      injection h with hfp
      subst hfp; subst ht
      exact ⟨rfl, rfl, rfl, rfl, hEq.symm, eqRec_symm_eqRec (P := fun T => NTSeq ntSig loopSig arr T r) hEq tailSeq⟩
    · cases h

private theorem matchCanonRule_of_ruleToken [DecidableEq Tok]
    {ntSig loopSig : List Type} {r : Type}
    (expectedTok : Tok)
    (tailSeq : NTSeq ntSig loopSig arr (Payload expectedTok) r)
    (cr : CanonRule arr S Tok Payload)
    (hTok : Fusion.ruleToken cr.action = some expectedTok) :
    ∃ fp, Fusion.matchCanonRule expectedTok tailSeq cr = some fp ∧
      fp.regex = cr.regex ∧
      fp.rawRegex = cr.rawRegex ∧
      fp.priority = cr.priority ∧
      ∃ (hTy : fp.valType = Payload expectedTok), (hTy ▸ fp.seq) = tailSeq := by
  rcases cr with ⟨reg, act, hNN, prio, rawReg, hRawNN⟩
  cases act with
  | skip => simp [Fusion.ruleToken] at hTok
  | emitUnit t' hEq =>
    simp only [Fusion.ruleToken, Option.some.injEq] at hTok; subst hTok
    refine ⟨⟨reg, hNN, Unit, .unit, hEq ▸ tailSeq, prio, rawReg, hRawNN⟩, ?_, rfl, rfl, rfl, hEq.symm,
      eqRec_symm_eqRec (P := fun T => NTSeq ntSig loopSig arr T r) hEq tailSeq⟩
    simp [Fusion.matchCanonRule]
  | emitConst t' c =>
    simp only [Fusion.ruleToken, Option.some.injEq] at hTok; subst hTok
    refine ⟨⟨reg, hNN, Payload t', .const c, tailSeq, prio, rawReg, hRawNN⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp [Fusion.matchCanonRule]
  | emitSlice t' hEq =>
    simp only [Fusion.ruleToken, Option.some.injEq] at hTok; subst hTok
    refine ⟨⟨reg, hNN, S, .slice, hEq ▸ tailSeq, prio, rawReg, hRawNN⟩, ?_, rfl, rfl, rfl, hEq.symm,
      eqRec_symm_eqRec (P := fun T => NTSeq ntSig loopSig arr T r) hEq tailSeq⟩
    simp [Fusion.matchCanonRule]
  | emitWith t' f =>
    simp only [Fusion.ruleToken, Option.some.injEq] at hTok; subst hTok
    refine ⟨⟨reg, hNN, Payload t', .withFn f, tailSeq, prio, rawReg, hRawNN⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp [Fusion.matchCanonRule]
  | emitWithSpan t' f =>
    simp only [Fusion.ruleToken, Option.some.injEq] at hTok; subst hTok
    refine ⟨⟨reg, hNN, Payload t', .withSpan f, tailSeq, prio, rawReg, hRawNN⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp [Fusion.matchCanonRule]
  | emitInt t' hEq =>
    simp only [Fusion.ruleToken, Option.some.injEq] at hTok; subst hTok
    refine ⟨⟨reg, hNN, Int, .int, hEq ▸ tailSeq, prio, rawReg, hRawNN⟩, ?_, rfl, rfl, rfl, hEq.symm,
      eqRec_symm_eqRec (P := fun T => NTSeq ntSig loopSig arr T r) hEq tailSeq⟩
    simp [Fusion.matchCanonRule]

private theorem mem_fuseTerms_mp [DecidableEq Tok]
    {ntSig loopSig : List Type} {r : Type}
    {canonRules : List (CanonRule arr S Tok Payload)}
    {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {fp : FusedProd ntSig loopSig arr S r}
    (hMem : fp ∈ (Fusion.fuseTerms canonRules terms).1) :
    ∃ tp ∈ terms, ∃ cr ∈ canonRules,
      Fusion.ruleToken cr.action = some tp.tok ∧
      fp.regex = cr.regex ∧
      fp.rawRegex = cr.rawRegex ∧
      fp.priority = cr.priority ∧
      ∃ (hTy : fp.valType = Payload tp.tok), (hTy ▸ fp.seq) = tp.seq := by
  unfold Fusion.fuseTerms at hMem
  simp only [List.mem_flatMap, List.mem_filterMap] at hMem
  rcases hMem with ⟨tp, hTp, cr, hCr, hMatch⟩
  rcases matchCanonRule_some_iff tp.tok tp.seq cr fp hMatch with ⟨hTok, hReg, hRaw, hPrio, hTy, hSeq⟩
  exact ⟨tp, hTp, cr, hCr, hTok, hReg, hRaw, hPrio, hTy, hSeq⟩

private theorem mem_fuseTerms_mpr [DecidableEq Tok]
    {ntSig loopSig : List Type} {r : Type}
    {canonRules : List (CanonRule arr S Tok Payload)}
    {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {tp : TermProd ntSig loopSig arr Tok Payload r}
    {cr : CanonRule arr S Tok Payload}
    (hTp : tp ∈ terms) (hCr : cr ∈ canonRules)
    (hTok : Fusion.ruleToken cr.action = some tp.tok) :
    ∃ fp ∈ (Fusion.fuseTerms canonRules terms).1,
      fp.regex = cr.regex ∧
      fp.rawRegex = cr.rawRegex ∧
      fp.priority = cr.priority ∧
      ∃ (hTy : fp.valType = Payload tp.tok), (hTy ▸ fp.seq) = tp.seq := by
  rcases matchCanonRule_of_ruleToken tp.tok tp.seq cr hTok with ⟨fp, hMatch, hReg, hRaw, hPrio, hTy, hSeq⟩
  refine ⟨fp, ?_, hReg, hRaw, hPrio, hTy, hSeq⟩
  unfold Fusion.fuseTerms
  simp only [List.mem_flatMap, List.mem_filterMap]
  exact ⟨tp, hTp, cr, hCr, hMatch⟩

-- ---------------------------------------------------------------------------
-- 4. Forward & Backward Semantic Preservation of `Fusion.fuse`
-- ---------------------------------------------------------------------------

mutual
private theorem matchesFused_NT_to_dgnf [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α) :
    {r : Type} → {nid : Idx (Fusion.fuse lex g).ntSig r} → {bs : List UInt8} →
    MatchesFused_NT (Fusion.fuse lex g) nid bs →
    ∃ ts, LexMatches lex bs ts ∧ MatchesDGNF_NT g nid ts
  | _, nid, _, .skip hs hRest => by
    rcases lookup_fuse_nt lex g nid with ⟨_, _, _, _, hNt⟩
    rw [hNt] at hs
    rcases matchesFused_NT_to_dgnf lex g hRest with ⟨ts, hLex, hDGNF⟩
    exact ⟨ts, by simpa using hLex.prependSkips (.cons hs .nil), hDGNF⟩
  | _, nid, _, .eps hEps => by
    rcases lookup_fuse_nt lex g nid with ⟨_, _, _, _, hNt⟩
    rw [hNt] at hEps
    exact ⟨[], .nil .nil, .eps hEps⟩
  | _, nid, _, .prod (fp := fp) (b := b) (rest := rest) hMem hReg hSeq => by
    rcases lookup_fuse_nt lex g nid with ⟨_, _, _, _, hNt⟩
    rw [hNt] at hMem
    rcases mem_fuseTerms_mp hMem with ⟨tp, hTp, cr, hCr, hTok, hRegEq, _, _, hTy, hSeqEq⟩
    rw [hRegEq] at hReg
    rcases matchesFused_Seq_to_dgnf lex g hSeq with ⟨ts, hLex, hDGNFSeq⟩
    have hDGNFSeq' : MatchesDGNF_Seq g tp.seq ts := by
      cases fp with
      | mk rF hNN vt pl sq pr rr hRNN =>
        dsimp only at hTy hSeqEq
        subst hTy
        simpa [hSeqEq] using hDGNFSeq
    refine ⟨tp.tok :: ts, ?_, .term hTp hDGNFSeq'⟩
    have hTokM : LexMatchesTok lex tp.tok b := ⟨cr, hCr, hTok, hReg⟩
    simpa using LexMatches.cons .nil hTokM hLex

private theorem matchesFused_Loop_to_dgnf [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α) :
    {acc : Type} → {lid : Idx (Fusion.fuse lex g).loopSig acc} → {bs : List UInt8} →
    MatchesFused_Loop (Fusion.fuse lex g) lid bs →
    ∃ ts, LexMatches lex bs ts ∧ MatchesDGNF_Loop g lid ts
  | _, lid, _, .skip hs hRest => by
    rcases lookup_fuse_loop lex g lid with ⟨_, _, _, _, hFl⟩
    rw [hFl] at hs
    rcases matchesFused_Loop_to_dgnf lex g hRest with ⟨ts, hLex, hDGNF⟩
    exact ⟨ts, by simpa using hLex.prependSkips (.cons hs .nil), hDGNF⟩
  | _, _, _, .nil => ⟨[], .nil .nil, .nil⟩
  | _, lid, _, .step (fp := fp) (b := b) (w1 := w1) (w2 := w2) hMem hReg hSeq hLoop => by
    rcases lookup_fuse_loop lex g lid with ⟨_, _, _, _, hFl⟩
    rcases matchesFused_Seq_to_dgnf lex g hSeq with ⟨ts1, hLex1, hDGNFSeq⟩
    rcases matchesFused_Loop_to_dgnf lex g hLoop with ⟨ts2, hLex2, hDGNFLoop⟩
    -- Rewrite the loop definition so `fp.elem` becomes `(HList.lookup lid g.loops).elem` definitionally
    have hStep : ∃ tp ∈ (HList.lookup lid g.loops).terms,
        LexMatchesTok lex tp.tok b ∧ MatchesDGNF_Seq g tp.seq ts1 := by
      generalize hL : HList.lookup lid (Fusion.fuse lex g).loops = fl at fp hMem hFl
      subst hFl
      rcases mem_fuseTerms_mp hMem with ⟨tp, hTp, cr, hCr, hTok, hRegEq, _, _, hTy, hSeqEq⟩
      rw [hRegEq] at hReg
      have hDGNFSeq' : MatchesDGNF_Seq g tp.seq ts1 := by
        cases fp with
        | mk rF hNN vt pl sq pr rr hRNN =>
          dsimp only at hTy hSeqEq
          subst hTy
          simpa [hSeqEq] using hDGNFSeq
      exact ⟨tp, hTp, ⟨cr, hCr, hTok, hReg⟩, hDGNFSeq'⟩
    rcases hStep with ⟨tp, hTp, hTokM, hDGNFSeq'⟩
    refine ⟨(tp.tok :: ts1) ++ ts2, ?_, .step hTp hDGNFSeq' hDGNFLoop⟩
    have hCons : LexMatches lex (b ++ w1) (tp.tok :: ts1) := by
      simpa using LexMatches.cons .nil hTokM hLex1
    exact hCons.append hLex2

private theorem matchesFused_Seq_to_dgnf [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α) :
    {x y : Type} → {seq : NTSeq (Fusion.fuse lex g).ntSig (Fusion.fuse lex g).loopSig arr x y} → {bs : List UInt8} →
    MatchesFused_Seq (Fusion.fuse lex g) seq bs →
    ∃ ts, LexMatches lex bs ts ∧ MatchesDGNF_Seq g seq ts
  | _, _, .nil, _, .nil => ⟨[], .nil .nil, .nil⟩
  | _, _, .map _ _, _, .map hRest => by
    rcases matchesFused_Seq_to_dgnf lex g hRest with ⟨ts, hLex, hSeq⟩
    exact ⟨ts, hLex, .map hSeq⟩
  | _, _, .cons _ _, _, .cons hNT hRest => by
    rcases matchesFused_NT_to_dgnf lex g hNT with ⟨ts1, hLex1, hDGNF1⟩
    rcases matchesFused_Seq_to_dgnf lex g hRest with ⟨ts2, hLex2, hDGNF2⟩
    exact ⟨ts1 ++ ts2, hLex1.append hLex2, .cons hDGNF1 hDGNF2⟩
  | _, _, .loop _ _, _, .loop hLoop hRest => by
    rcases matchesFused_Loop_to_dgnf lex g hLoop with ⟨ts1, hLex1, hDGNF1⟩
    rcases matchesFused_Seq_to_dgnf lex g hRest with ⟨ts2, hLex2, hDGNF2⟩
    exact ⟨ts1 ++ ts2, hLex1.append hLex2, .loop hDGNF1 hDGNF2⟩
end

mutual
private theorem matchesDGNF_NT_to_fused [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α) :
    {r : Type} → {nid : Idx (Fusion.fuse lex g).ntSig r} → {ts : List Tok} →
    MatchesDGNF_NT g nid ts →
    ∀ {bs : List UInt8}, LexMatches lex bs ts →
    ∃ w sk, bs = w ++ sk ∧ MatchesFused_NT (Fusion.fuse lex g) nid w ∧ MatchesSkips lex.skipRegex sk
  | _, nid, _, .eps (e := e) hEps, bs, hLex => by
    cases hLex with
    | nil hsk =>
      rcases lookup_fuse_nt lex g nid with ⟨_, _, _, _, hNt⟩
      have hEps' : (HList.lookup nid (Fusion.fuse lex g).nts).eps = some e := by
        rw [hNt]; exact hEps
      exact ⟨[], bs, rfl, .eps hEps', hsk⟩
  | _, nid, _, .term hTp hSeq, bs, hLex => by
    cases hLex with
    | @cons sk0 tokBytes rest _ _ hsk0 hTok hRest =>
      rcases hTok with ⟨cr, hCr, hRuleTok, hReg⟩
      rcases mem_fuseTerms_mpr hTp hCr hRuleTok with ⟨fp, hFpMem, hRegEq, _, _, hTy, hSeqEq⟩
      rcases matchesDGNF_Seq_to_fused lex g hSeq hRest with ⟨wRest, skTrail, hEqRest, hFusedSeq, hSkTrail⟩
      rcases lookup_fuse_nt lex g nid with ⟨_, _, _, _, hNt⟩
      have hFpMem' : fp ∈ (HList.lookup nid (Fusion.fuse lex g).nts).prods := by
        rw [hNt]; exact hFpMem
      have hSkipEq : (HList.lookup nid (Fusion.fuse lex g).nts).skip = lex.skipRegex := by
        rw [hNt]
      have hReg' : fp.regex.Matches tokBytes := by rw [hRegEq]; exact hReg
      have hFusedSeq' : MatchesFused_Seq (Fusion.fuse lex g) fp.seq wRest := by
        cases fp with
        | mk rF hNN vt pl sq pr rr hRNN =>
          dsimp only at hTy hSeqEq
          subst hTy
          simpa [hSeqEq] using hFusedSeq
      have hProd : MatchesFused_NT (Fusion.fuse lex g) nid (tokBytes ++ wRest) :=
        .prod hFpMem' hReg' hFusedSeq'
      have hWithSkips : MatchesFused_NT (Fusion.fuse lex g) nid (sk0 ++ (tokBytes ++ wRest)) :=
        hProd.prependSkips (by rw [hSkipEq]; exact hsk0)
      refine ⟨sk0 ++ (tokBytes ++ wRest), skTrail, ?_, hWithSkips, hSkTrail⟩
      rw [hEqRest]
      simp [List.append_assoc]

private theorem matchesDGNF_Loop_to_fused [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α) :
    {acc : Type} → {lid : Idx (Fusion.fuse lex g).loopSig acc} → {ts : List Tok} →
    MatchesDGNF_Loop g lid ts →
    ∀ {bs : List UInt8}, LexMatches lex bs ts →
    ∃ w sk, bs = w ++ sk ∧ MatchesFused_Loop (Fusion.fuse lex g) lid w ∧ MatchesSkips lex.skipRegex sk
  | _, _, _, .nil, bs, hLex => by
    cases hLex with
    | nil hsk => exact ⟨[], bs, rfl, .nil, hsk⟩
  | _, lid, _, .step hTp hSeq hLoop, bs, hLex => by
    rcases hLex.split_append with ⟨bHead, bTail, hSplit, hLexHead, hLexTail⟩
    cases hLexHead with
    | @cons sk0 tokBytes rest _ _ hsk0 hTok hRest =>
      rcases hTok with ⟨cr, hCr, hRuleTok, hReg⟩
      rcases mem_fuseTerms_mpr hTp hCr hRuleTok with ⟨fp, hFpMem, hRegEq, _, _, hTy, hSeqEq⟩
      rcases matchesDGNF_Seq_to_fused lex g hSeq hRest with ⟨w1, sk1, hEq1, hFusedSeq1, hSk1⟩
      rcases matchesDGNF_Loop_to_fused lex g hLoop (hLexTail.prependSkips hSk1) with
        ⟨w2, sk2, hEq2, hFusedLoop2, hSk2⟩
      rcases lookup_fuse_loop lex g lid with ⟨eid, rej, skipRs, rejRs, hFl⟩
      have hFusedSeq1' : MatchesFused_Seq (Fusion.fuse lex g) fp.seq w1 := by
        cases fp with
        | mk rF hNN vt pl sq pr rr hRNN =>
          dsimp only at hTy hSeqEq
          subst hTy
          simpa [hSeqEq] using hFusedSeq1
      have hReg' : fp.regex.Matches tokBytes := by rw [hRegEq]; exact hReg
      have hStep : MatchesFused_Loop (Fusion.fuse lex g) lid ((tokBytes ++ w1) ++ w2) := by
        have hBuild : ∀ (fl : FusedLoop (Fusion.fuse lex g).ntSig (Fusion.fuse lex g).loopSig arr S _),
            HList.lookup lid (Fusion.fuse lex g).loops = fl →
            (∃ fp' : FusedProd (Fusion.fuse lex g).ntSig (Fusion.fuse lex g).loopSig arr S fl.elem,
              fp' ∈ fl.prods ∧ fp'.regex.Matches tokBytes ∧ MatchesFused_Seq (Fusion.fuse lex g) fp'.seq w1) →
            MatchesFused_Loop (Fusion.fuse lex g) lid ((tokBytes ++ w1) ++ w2) := by
          intro fl hLk hEx
          subst hLk
          rcases hEx with ⟨fp', hM, hR, hS⟩
          exact .step hM hR hS hFusedLoop2
        apply hBuild _ rfl
        rw [hFl]
        exact ⟨fp, hFpMem, hReg', hFusedSeq1'⟩
      have hSkipEq : (HList.lookup lid (Fusion.fuse lex g).loops).skip = lex.skipRegex := by
        rw [hFl]
      have hWithSkips : MatchesFused_Loop (Fusion.fuse lex g) lid (sk0 ++ ((tokBytes ++ w1) ++ w2)) :=
        hStep.prependSkips (by rw [hSkipEq]; exact hsk0)
      refine ⟨sk0 ++ ((tokBytes ++ w1) ++ w2), sk2, ?_, hWithSkips, hSk2⟩
      rw [hSplit, hEq1]
      have hAssoc : (sk0 ++ tokBytes ++ (w1 ++ sk1)) ++ bTail = (sk0 ++ ((tokBytes ++ w1) ++ (sk1 ++ bTail))) := by
        simp [List.append_assoc]
      rw [hAssoc, hEq2]
      simp [List.append_assoc]

private theorem matchesDGNF_Seq_to_fused [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α) :
    {x y : Type} → {seq : NTSeq (Fusion.fuse lex g).ntSig (Fusion.fuse lex g).loopSig arr x y} → {ts : List Tok} →
    MatchesDGNF_Seq g seq ts →
    ∀ {bs : List UInt8}, LexMatches lex bs ts →
    ∃ w sk, bs = w ++ sk ∧ MatchesFused_Seq (Fusion.fuse lex g) seq w ∧ MatchesSkips lex.skipRegex sk
  | _, _, .nil, _, .nil, bs, hLex => by
    cases hLex with
    | nil hsk => exact ⟨[], bs, rfl, .nil, hsk⟩
  | _, _, .map _ _, _, .map hRest, _, hLex => by
    rcases matchesDGNF_Seq_to_fused lex g hRest hLex with ⟨w, sk, hEq, hF, hSk⟩
    exact ⟨w, sk, hEq, .map hF, hSk⟩
  | _, _, .cons _ _, _, .cons hNT hRest, _, hLex => by
    rcases hLex.split_append with ⟨b1, b2, hSplit, hL1, hL2⟩
    rcases matchesDGNF_NT_to_fused lex g hNT hL1 with ⟨w1, sk1, hEq1, hF1, hSk1⟩
    rcases matchesDGNF_Seq_to_fused lex g hRest (hL2.prependSkips hSk1) with ⟨w2, sk2, hEq2, hF2, hSk2⟩
    refine ⟨w1 ++ w2, sk2, ?_, .cons hF1 hF2, hSk2⟩
    rw [hSplit, hEq1, List.append_assoc, hEq2, ← List.append_assoc]
  | _, _, .loop _ _, _, .loop hLoop hRest, _, hLex => by
    rcases hLex.split_append with ⟨b1, b2, hSplit, hL1, hL2⟩
    rcases matchesDGNF_Loop_to_fused lex g hLoop hL1 with ⟨w1, sk1, hEq1, hF1, hSk1⟩
    rcases matchesDGNF_Seq_to_fused lex g hRest (hL2.prependSkips hSk1) with ⟨w2, sk2, hEq2, hF2, hSk2⟩
    refine ⟨w1 ++ w2, sk2, ?_, .loop hF1 hF2, hSk2⟩
    rw [hSplit, hEq1, List.append_assoc, hEq2, ← List.append_assoc]
end

/--
**Lexer–Parser Fusion Semantic Preservation Theorem (`fuse_sound`, `flap` PLDI '23)**:
A byte sequence `bs` is accepted by the token-erased fused grammar `Fusion.fuse lex g`
(allowing trailing skip tokens) **if and only if** `bs` tokenizes under `lex` into some
token sequence `ts` accepted by the closed DGNF grammar `g`.
-/
theorem fuse_sound [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α)
    (bs : List UInt8) :
    MatchesFusedWithTrail (Fusion.fuse lex g) bs ↔
    ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesDGNF g ts := by
  constructor
  · rintro ⟨w, sk, hEq, hFused, hSk⟩
    rcases matchesFused_NT_to_dgnf lex g hFused with ⟨ts, hLex, hDGNF⟩
    refine ⟨ts, ?_, hDGNF⟩
    rw [hEq]
    have hApp := hLex.append (LexMatches.nil hSk)
    simpa using hApp
  · rintro ⟨ts, hLex, hDGNF⟩
    exact matchesDGNF_NT_to_fused lex g hDGNF hLex

-- ---------------------------------------------------------------------------
-- 5. Option B Priority-Matching Soundness on Token & Fused Production Level
-- ---------------------------------------------------------------------------

private theorem canonLoop_tokenRules_sub_allRules
    (idx : Nat) (seen skipAcc : Regex) (hSkipAcc : skipAcc.nullable = false)
    (rawSkipAcc : Regex) (hRawSkipAcc : rawSkipAcc.nullable = false)
    (skipRuleAcc tokAcc allAcc : List (CanonRule arr S Tok Payload))
    (rules : List (LexRule arr S Tok Payload))
    (lex : CanonicalLexer arr S Tok Payload)
    (hInv : ∀ cr, cr ∈ tokAcc ↔ cr ∈ allAcc ∧ (Fusion.ruleToken cr.action).isSome = true)
    (hOk : Lexer.canonLoop idx seen skipAcc hSkipAcc rawSkipAcc hRawSkipAcc skipRuleAcc tokAcc allAcc rules = .ok lex) :
    ∀ cr, cr ∈ lex.tokenRules ↔ cr ∈ lex.allRules ∧ (Fusion.ruleToken cr.action).isSome = true := by
  induction rules generalizing idx seen skipAcc hSkipAcc rawSkipAcc hRawSkipAcc skipRuleAcc tokAcc allAcc with
  | nil =>
    simp only [Lexer.canonLoop] at hOk
    injection hOk with hLex
    rw [← hLex]
    intro cr
    simpa [List.mem_reverse] using hInv cr
  | cons rule rest ih =>
    unfold Lexer.canonLoop at hOk
    split at hOk
    · contradiction
    · dsimp only at hOk
      split at hOk
      · rename_i hAct
        refine ih _ _ _ _ _ _ _ _ _ ?_ hOk
        intro cr
        simp only [List.mem_cons]
        constructor
        · intro hM
          have ⟨hA, hT⟩ := (hInv cr).mp hM
          exact ⟨Or.inr hA, hT⟩
        · rintro ⟨rfl | hA, hT⟩
          · simp [hAct, Fusion.ruleToken] at hT
          · exact (hInv cr).mpr ⟨hA, hT⟩
      · rename_i hNotSkip
        refine ih _ _ _ _ _ _ _ _ _ ?_ hOk
        intro cr
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | hM)
          · refine ⟨Or.inl rfl, ?_⟩
            cases hAct : rule.action with
            | skip => exact absurd hAct (by intro hc; exact hNotSkip hc)
            | emitUnit _ _ => rfl
            | emitConst _ _ => rfl
            | emitSlice _ _ => rfl
            | emitWith _ _ => rfl
            | emitWithSpan _ _ => rfl
            | emitInt _ _ => rfl
          · have ⟨hA, hT⟩ := (hInv cr).mp hM
            exact ⟨Or.inr hA, hT⟩
        · rintro ⟨rfl | hA, hT⟩
          · exact Or.inl rfl
          · exact Or.inr ((hInv cr).mpr ⟨hA, hT⟩)

/--
**Option B Token-Matching Equivalence (`lexMatchesTok_priority_iff`)**:
Whenever `Lexer.canonicalize rules = .ok lex`, a byte slice `w` matches token `t` under
`lex` (`LexMatchesTok lex t w`, defined via disjointified `cr.regex`) **if and only if**
executable Option B `Lexer.priorityMatchList` over the raw rules selects some index `i`
whose rule emits `t`.
-/
theorem lexMatchesTok_priority_iff
    (rules : Lexer arr S Tok Payload)
    (lex : CanonicalLexer arr S Tok Payload)
    (hOk : Lexer.canonicalize rules = .ok lex)
    (t : Tok) (w : List UInt8) :
    LexMatchesTok lex t w ↔
      ∃ (i : Nat) (hi : i < lex.allRules.length),
        Lexer.priorityMatchList (lex.allRules.map (·.rawRegex)) w = some i ∧
        Fusion.ruleToken (lex.allRules[i]'hi).action = some t := by
  have hTokMem : ∀ cr, cr ∈ lex.tokenRules ↔ cr ∈ lex.allRules ∧ (Fusion.ruleToken cr.action).isSome = true := by
    unfold Lexer.canonicalize at hOk
    cases rules with
    | nil => contradiction
    | cons r rs =>
      exact canonLoop_tokenRules_sub_allRules 0 .bot .bot rfl .bot rfl [] [] [] (r :: rs) lex
        (fun _ => by simp) hOk
  constructor
  · rintro ⟨cr, hCr, hTok, hReg⟩
    have hAll : cr ∈ lex.allRules := ((hTokMem cr).mp hCr).1
    rcases List.getElem_of_mem hAll with ⟨i, hi, rfl⟩
    have hPrio := (Lexer.canonicalize_priority_exact rules lex hOk i hi w).mp hReg
    exact ⟨i, hi, hPrio, hTok⟩
  · rintro ⟨i, hi, hPrio, hTok⟩
    have hReg := (Lexer.canonicalize_priority_exact rules lex hOk i hi w).mpr hPrio
    have hMemAll : lex.allRules[i]'hi ∈ lex.allRules := List.getElem_mem hi
    have hCr : lex.allRules[i]'hi ∈ lex.tokenRules :=
      (hTokMem _).mpr ⟨hMemAll, by simp [hTok]⟩
    exact ⟨lex.allRules[i]'hi, hCr, hTok, hReg⟩

/-- Denotational strict prefix-conflict relation: some string matched by `r1` is a proper
    prefix of some string matched by `r2`. -/
def DenotPrefixConflict (r1 r2 : Regex) : Prop :=
  ∃ u v : List UInt8, v ≠ [] ∧ r1.Matches u ∧ r2.Matches (u ++ v)

/-- Denotational weak prefix-or-overlap relation: some string matched by `r1` is a prefix
    (possibly equal) of some string matched by `r2`. -/
def DenotPrefixOrOverlap (r1 r2 : Regex) : Prop :=
  ∃ u v : List UInt8, r1.Matches u ∧ r2.Matches (u ++ v)

/-- **Distributivity of Prefix-Conflict over Union**: justifies precomputing the `K × K`
    pairwise token conflict matrix once per lexer instead of running BFS on unioned `rAcc`. -/
theorem denotPrefixConflict_mkAlt_left (r1 r2 rOther : Regex) :
    DenotPrefixConflict (Regex.mkAlt r1 r2) rOther ↔
      DenotPrefixConflict r1 rOther ∨ DenotPrefixConflict r2 rOther := by
  unfold DenotPrefixConflict
  constructor
  · rintro ⟨u, v, hv, h12, hO⟩
    rw [Regex.matches_mkAlt] at h12
    rcases h12 with h1 | h2
    · exact Or.inl ⟨u, v, hv, h1, hO⟩
    · exact Or.inr ⟨u, v, hv, h2, hO⟩
  · rintro (⟨u, v, hv, h1, hO⟩ | ⟨u, v, hv, h2, hO⟩)
    · exact ⟨u, v, hv, (Regex.matches_mkAlt r1 r2 u).mpr (Or.inl h1), hO⟩
    · exact ⟨u, v, hv, (Regex.matches_mkAlt r1 r2 u).mpr (Or.inr h2), hO⟩

/-- **Distributivity of Weak Prefix/Overlap over Union**. -/
theorem denotPrefixOrOverlap_mkAlt_left (r1 r2 rOther : Regex) :
    DenotPrefixOrOverlap (Regex.mkAlt r1 r2) rOther ↔
      DenotPrefixOrOverlap r1 rOther ∨ DenotPrefixOrOverlap r2 rOther := by
  unfold DenotPrefixOrOverlap
  constructor
  · rintro ⟨u, v, h12, hO⟩
    rw [Regex.matches_mkAlt] at h12
    rcases h12 with h1 | h2
    · exact Or.inl ⟨u, v, h1, hO⟩
    · exact Or.inr ⟨u, v, h2, hO⟩
  · rintro (⟨u, v, h1, hO⟩ | ⟨u, v, h2, hO⟩)
    · exact ⟨u, v, (Regex.matches_mkAlt r1 r2 u).mpr (Or.inl h1), hO⟩
    · exact ⟨u, v, (Regex.matches_mkAlt r1 r2 u).mpr (Or.inr h2), hO⟩

end FusionSemantics
end Lasp
