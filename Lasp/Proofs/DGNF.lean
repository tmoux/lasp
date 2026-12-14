import Lasp.DGNF
import Lasp.Typecheck
import Lasp.Proofs.Grammar
import Lasp.Proofs.Fusion

/-!
# Lasp.Proofs.DGNF

Formal machine-checked semantic preservation proof for DGNF normalization
(`DGNFNorm.normalize`, `flap` PLDI 2023 §3) and end-to-end compilation:
1. `typecheck_annChecked`: every `AnnGrammar` produced by `Typecheck.typecheck`
   carries exact `HasType`-verified types at every subnode.
2. `MatchesOpen_NT`/`Loop`/`Seq`: parameterized denotational semantics of
   `OpenState` with placeholder oracle `Φ`, proved invariant under `freshNT`,
   `freshLoop`, `copyRecDefs` (fixed-point soundness), and `eliminatePlaceholders`.
3. **`normalize_sound`**:
   `Typecheck.typecheck g = .ok cg → DGNFNorm.normalize cg = .ok dgnf → (MatchesDGNF dgnf w ↔ MatchesG .nil g w)`.
4. **`compile_pipeline_sound`**: end-to-end composition of `normalize_sound` and `fuse_sound`.
-/

namespace Lasp

-- ---------------------------------------------------------------------------
-- 1. Connecting `Typecheck.typecheck` to `AnnGrammar` (`AnnChecked`)
-- ---------------------------------------------------------------------------

section AnnCheckedSection
variable {arr : Type → Type → Type} {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

mutual
/-- Formal typing relation pairing a raw `Grammar` with its type-annotated `AnnGrammar`. -/
inductive AnnChecked :
    {ctx : List Type} → CtxTp Tok ctx →
    {α : Type} → Grammar arr Tok Payload ctx α →
    AnnGrammar arr Tok Payload ctx α → Prop where
  | eps {Γ : CtxTp Tok ctx} {v : arr Unit α} :
      AnnChecked Γ (.eps v) (.eps Tp.tEps v)
  | tok {Γ : CtxTp Tok ctx} {t : Tok} :
      AnnChecked Γ (.tok t) (.tok (Tp.tTok t) t)
  | bot {Γ : CtxTp Tok ctx} :
      AnnChecked Γ (.bot : Grammar arr Tok Payload ctx α) (.bot Tp.tBot)
  | map {Γ : CtxTp Tok ctx} {f : arr α β}
      {g : Grammar arr Tok Payload ctx α} {a : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ g a →
      AnnChecked Γ (.map f g) (.map a.tp f a)
  | seq {Γ : CtxTp Tok ctx}
      {g1 : Grammar arr Tok Payload ctx α} {a1 : AnnGrammar arr Tok Payload ctx α}
      {g2 : Grammar arr Tok Payload ctx β} {a2 : AnnGrammar arr Tok Payload ctx β} :
      AnnChecked Γ g1 a1 →
      AnnChecked Γ g2 a2 →
      Tp.separable a1.tp a2.tp = true →
      AnnChecked Γ (.seq g1 g2) (.seq (Tp.tConcat a1.tp a2.tp) a1 a2)
  | alt {Γ : CtxTp Tok ctx}
      {g1 g2 : Grammar arr Tok Payload ctx α}
      {a1 a2 : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ g1 a1 →
      AnnChecked Γ g2 a2 →
      Tp.apart a1.tp a2.tp = true →
      AnnChecked Γ (.alt g1 g2) (.alt (Tp.tDisj a1.tp a2.tp) a1 a2)
  | var {Γ : CtxTp Tok ctx} {i : Idx ctx α} :
      AnnChecked Γ (.var i) (.var (CtxTp.lookup i Γ) i)
  | letIn {Γ : CtxTp Tok ctx}
      {g : Grammar arr Tok Payload ctx α} {ag : AnnGrammar arr Tok Payload ctx α}
      {body : Grammar arr Tok Payload (α :: ctx) β} {ab : AnnGrammar arr Tok Payload (α :: ctx) β} :
      AnnChecked Γ g ag →
      AnnChecked (.cons ag.tp Γ) body ab →
      AnnChecked Γ (.letIn g body) (.letIn ab.tp ag ab)
  | label {Γ : CtxTp Tok ctx} {lbl : String}
      {g : Grammar arr Tok Payload ctx α} {a : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ g a →
      AnnChecked Γ (.label lbl g) (.label a.tp lbl a)
  | foldL {Γ : CtxTp Tok ctx}
      {step : arr (acc × α) acc} {init : arr Unit acc}
      {body : Grammar arr Tok Payload ctx α} {ab : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ body ab →
      Tp.separable ab.tp (Tp.tStar ab.tp) = true →
      AnnChecked Γ (.foldL step init body) (.foldL (Tp.tStar ab.tp) step init ab)
  | foldL1 {Γ : CtxTp Tok ctx}
      {step : arr (acc × α) acc}
      {seed : Grammar arr Tok Payload ctx acc} {as_ : AnnGrammar arr Tok Payload ctx acc}
      {body : Grammar arr Tok Payload ctx α} {ab : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ seed as_ →
      AnnChecked Γ body ab →
      Tp.separable ab.tp (Tp.tStar ab.tp) = true →
      Tp.separable as_.tp (Tp.tStar ab.tp) = true →
      AnnChecked Γ (.foldL1 step seed body) (.foldL1 (Tp.tConcat as_.tp (Tp.tStar ab.tp)) step as_ ab)
  | fixRec {Γ : CtxTp Tok ctx} {recs : List Type}
      {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
      {annBinds : AnnRecBinds arr Tok Payload (recs ++ ctx) recs}
      {idx : Idx recs α} {tps tps' : CtxTp Tok recs} :
      AnnRecChecked (HList.append (unmarkGuarded tps) Γ) binds annBinds tps' →
      ctxTpEq tps tps' = true →
      allGuarded tps' = true →
      AnnChecked Γ (.fixRec binds idx) (.fixRec (CtxTp.lookup idx tps') annBinds idx)

inductive AnnRecChecked :
    {fullCtx : List Type} → CtxTp Tok fullCtx →
    {recs : List Type} → RecBinds arr Tok Payload fullCtx recs →
    AnnRecBinds arr Tok Payload fullCtx recs →
    CtxTp Tok recs → Prop where
  | nil {Γ : CtxTp Tok fullCtx} :
      AnnRecChecked Γ .nil .nil .nil
  | cons {Γ : CtxTp Tok fullCtx}
      {g : Grammar arr Tok Payload fullCtx α}
      {a : AnnGrammar arr Tok Payload fullCtx α}
      {rest : RecBinds arr Tok Payload fullCtx rs}
      {arest : AnnRecBinds arr Tok Payload fullCtx rs}
      {tps : CtxTp Tok rs} :
      AnnChecked Γ g a →
      AnnRecChecked Γ rest arest tps →
      AnnRecChecked Γ (.cons g rest) (.cons a arest) (.cons a.tp tps)
end

mutual
theorem annChecked_hasType :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} →
    {α : Type} → {g : Grammar arr Tok Payload ctx α} →
    {a : AnnGrammar arr Tok Payload ctx α} →
    AnnChecked Γ g a → HasType Γ g a.tp
  | _, _, _, _, _, .eps => .eps
  | _, _, _, _, _, .tok => .tok
  | _, _, _, _, _, .bot => .bot
  | _, _, _, _, _, .map h => .map (annChecked_hasType h)
  | _, _, _, _, _, .seq h1 h2 hSep => .seq (annChecked_hasType h1) (annChecked_hasType h2) hSep
  | _, _, _, _, _, .alt h1 h2 hAp => .alt (annChecked_hasType h1) (annChecked_hasType h2) hAp
  | _, _, _, _, _, .var => .var
  | _, _, _, _, _, .letIn hg hb => .letIn (annChecked_hasType hg) (annChecked_hasType hb)
  | _, _, _, _, .label _ _ a, .label h => HasType.label (annChecked_hasType (a := a) h)
  | _, _, _, _, _, .foldL hb hSep => .foldL (annChecked_hasType hb) hSep
  | _, _, _, _, _, .foldL1 hs hb hSB hSS =>
      .foldL1 (annChecked_hasType hs) (annChecked_hasType hb) hSB hSS
  | _, _, _, _, _, .fixRec hRec hEq hG => .fixRec (annRecChecked_hasType hRec) hEq hG

theorem annRecChecked_hasType :
    {fullCtx : List Type} → {Γ : CtxTp Tok fullCtx} →
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {annBinds : AnnRecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    AnnRecChecked Γ binds annBinds tps → RecHasType Γ binds tps
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hG hRest => .cons (annChecked_hasType hG) (annRecChecked_hasType hRest)
end

private theorem runFixLoop_annChecked [TokenName Tok]
    {ctx recs : List Type} {α : Type}
    {Γ : CtxTp Tok ctx}
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    (idx : Idx recs α)
    (step : (cur : CtxTp Tok recs) →
            Except TypeError (CheckedRec (HList.append (unmarkGuarded cur) Γ) binds))
    (hStep : ∀ (cur : CtxTp Tok recs) (res : CheckedRec (HList.append (unmarkGuarded cur) Γ) binds),
      step cur = .ok res → AnnRecChecked (HList.append (unmarkGuarded cur) Γ) binds res.ann res.tps) :
    ∀ (fuel : Nat) (cur : CtxTp Tok recs) (out : CheckedNode Γ (.fixRec binds idx)),
      Typecheck.runFixLoop idx step fuel cur = .ok out →
      out.ann.tp = out.tp ∧ AnnChecked Γ (.fixRec binds idx) out.ann
  | 0, _, _, h => by cases h
  | n + 1, cur, out, h => by
    unfold Typecheck.runFixLoop at h
    cases hS : step cur with
    | error e => simp [hS, bind, Except.bind] at h
    | ok res =>
      simp only [hS, bind, Except.bind] at h
      split at h
      · split at h
        · injection h with hOut
          subst hOut
          exact ⟨rfl, .fixRec (hStep cur res hS) ‹_› ‹_›⟩
        · cases h
      · exact runFixLoop_annChecked idx step hStep n res.tps out h

mutual
theorem checkNode_annChecked [TokenName Tok] :
    {ctx : List Type} → (Γ : CtxTp Tok ctx) →
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    (res : CheckedNode Γ g) →
    Typecheck.checkNode Γ g = .ok res →
    res.ann.tp = res.tp ∧ AnnChecked Γ g res.ann
  | _, _, _, .eps _, res, h => by
    simp only [Typecheck.checkNode, Except.ok.injEq] at h; subst h
    exact ⟨rfl, .eps⟩
  | _, _, _, .tok _, res, h => by
    simp only [Typecheck.checkNode, Except.ok.injEq] at h; subst h
    exact ⟨rfl, .tok⟩
  | _, _, _, .bot, res, h => by
    simp only [Typecheck.checkNode, Except.ok.injEq] at h; subst h
    exact ⟨rfl, .bot⟩
  | _, Γ, _, .map _ g, res, h => by
    unfold Typecheck.checkNode at h
    cases hg : Typecheck.checkNode Γ g with
    | error _ => simp [hg, bind, Except.bind] at h
    | ok r =>
      simp only [hg, bind, Except.bind, Except.ok.injEq] at h; subst h
      rcases checkNode_annChecked Γ g r hg with ⟨htp, hAnn⟩
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [← htp]
      exact .map hAnn
  | _, Γ, _, .seq g1 g2, res, h => by
    unfold Typecheck.checkNode at h
    cases h1 : Typecheck.checkNode Γ g1 with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok r1 =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : Typecheck.checkNode Γ g2 with
      | error _ => simp [h2] at h
      | ok r2 =>
        simp only [h2] at h
        split at h
        · injection h with hRes; subst hRes
          rcases checkNode_annChecked Γ g1 r1 h1 with ⟨ht1, ha1⟩
          rcases checkNode_annChecked Γ g2 r2 h2 with ⟨ht2, ha2⟩
          refine ⟨rfl, ?_⟩
          dsimp only
          rw [← ht1, ← ht2]
          exact .seq ha1 ha2 (by rw [ht1, ht2]; assumption)
        · cases h
  | _, Γ, _, .alt g1 g2, res, h => by
    unfold Typecheck.checkNode at h
    cases h1 : Typecheck.checkNode Γ g1 with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok r1 =>
      simp only [h1, bind, Except.bind] at h
      cases h2 : Typecheck.checkNode Γ g2 with
      | error _ => simp [h2] at h
      | ok r2 =>
        simp only [h2] at h
        split at h
        · injection h with hRes; subst hRes
          rcases checkNode_annChecked Γ g1 r1 h1 with ⟨ht1, ha1⟩
          rcases checkNode_annChecked Γ g2 r2 h2 with ⟨ht2, ha2⟩
          refine ⟨rfl, ?_⟩
          dsimp only
          rw [← ht1, ← ht2]
          exact .alt ha1 ha2 (by rw [ht1, ht2]; assumption)
        · cases h
  | _, _, _, .var _, res, h => by
    simp only [Typecheck.checkNode, Except.ok.injEq] at h; subst h
    exact ⟨rfl, .var⟩
  | _, Γ, _, .letIn g body, res, h => by
    unfold Typecheck.checkNode at h
    cases hg : Typecheck.checkNode Γ g with
    | error _ => simp [hg, bind, Except.bind] at h
    | ok rg =>
      simp only [hg, bind, Except.bind] at h
      cases hb : Typecheck.checkNode (.cons rg.tp Γ) body with
      | error _ => simp [hb] at h
      | ok rb =>
        simp only [hb, Except.ok.injEq] at h; subst h
        rcases checkNode_annChecked Γ g rg hg with ⟨htg, hag⟩
        rcases checkNode_annChecked (.cons rg.tp Γ) body rb hb with ⟨htb, hab⟩
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [← htb]
        exact .letIn hag (by rw [htg]; exact hab)
  | _, Γ, _, .label _ g, res, h => by
    unfold Typecheck.checkNode at h
    cases hg : Typecheck.checkNode Γ g with
    | error _ => simp [hg, bind, Except.bind] at h
    | ok r =>
      simp only [hg, bind, Except.bind, Except.ok.injEq] at h; subst h
      rcases checkNode_annChecked Γ g r hg with ⟨htp, hAnn⟩
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [← htp]
      exact .label hAnn
  | _, Γ, _, .foldL _ _ body, res, h => by
    unfold Typecheck.checkNode at h
    cases hb : Typecheck.checkNode Γ body with
    | error _ => simp [hb, bind, Except.bind] at h
    | ok rb =>
      simp only [hb, bind, Except.bind] at h
      split at h
      · injection h with hRes; subst hRes
        rcases checkNode_annChecked Γ body rb hb with ⟨htb, hab⟩
        refine ⟨rfl, ?_⟩
        dsimp only
        rw [← htb]
        exact .foldL hab (by rw [htb]; assumption)
      · cases h
  | _, Γ, _, .foldL1 _ seed body, res, h => by
    unfold Typecheck.checkNode at h
    cases hs : Typecheck.checkNode Γ seed with
    | error _ => simp [hs, bind, Except.bind] at h
    | ok rs =>
      simp only [hs, bind, Except.bind] at h
      cases hb : Typecheck.checkNode Γ body with
      | error _ => simp [hb] at h
      | ok rb =>
        simp only [hb] at h
        split at h
        · split at h
          · injection h with hRes; subst hRes
            rcases checkNode_annChecked Γ seed rs hs with ⟨hts, has_⟩
            rcases checkNode_annChecked Γ body rb hb with ⟨htb, hab⟩
            refine ⟨rfl, ?_⟩
            dsimp only
            rw [← hts, ← htb]
            exact .foldL1 has_ hab (by rw [htb]; assumption) (by rw [hts, htb]; assumption)
          · cases h
        · cases h
  | _, Γ, _, .fixRec binds idx, res, h => by
    unfold Typecheck.checkNode at h
    exact runFixLoop_annChecked idx
      (fun cur => Typecheck.checkRec (HList.append (unmarkGuarded cur) Γ) binds)
      (fun cur rr hrr => checkRec_annChecked (HList.append (unmarkGuarded cur) Γ) binds rr hrr)
      Typecheck.defaultFixFuel (initMinCtx _) res h

theorem checkRec_annChecked [TokenName Tok] :
    {fullCtx : List Type} → (Γ : CtxTp Tok fullCtx) →
    {recs : List Type} → (binds : RecBinds arr Tok Payload fullCtx recs) →
    (res : CheckedRec Γ binds) →
    Typecheck.checkRec Γ binds = .ok res →
    AnnRecChecked Γ binds res.ann res.tps
  | _, _, _, .nil, res, h => by
    simp only [Typecheck.checkRec, Except.ok.injEq] at h; subst h
    exact .nil
  | _, Γ, _, .cons g rest, res, h => by
    unfold Typecheck.checkRec at h
    cases hg : Typecheck.checkNode Γ g with
    | error _ => simp [hg, bind, Except.bind] at h
    | ok rg =>
      simp only [hg, bind, Except.bind] at h
      cases hr : Typecheck.checkRec Γ rest with
      | error _ => simp [hr] at h
      | ok rr =>
        simp only [hr, Except.ok.injEq] at h; subst h
        rcases checkNode_annChecked Γ g rg hg with ⟨htg, hag⟩
        have har := checkRec_annChecked Γ rest rr hr
        dsimp only
        rw [← htg]
        exact .cons hag har
end

theorem typecheck_annChecked [TokenName Tok]
    {α : Type} {g : Grammar arr Tok Payload [] α}
    {cg : CheckedGrammar arr Tok Payload α}
    (hTC : Typecheck.typecheck g = .ok cg) :
    cg.raw = g ∧ AnnChecked .nil g cg.ann := by
  unfold Typecheck.typecheck at hTC
  cases hN : Typecheck.checkNode .nil g with
  | error _ => simp [hN, bind, Except.bind] at hTC
  | ok res =>
    simp only [hN, bind, Except.bind, Except.ok.injEq] at hTC
    subst hTC
    exact ⟨rfl, (checkNode_annChecked .nil g res hN).2⟩

end AnnCheckedSection

-- ---------------------------------------------------------------------------
-- 2. OpenState Denotational Semantics with Placeholder Oracle `Φ`
-- ---------------------------------------------------------------------------

section OpenSemantics
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

/-- Optional external language oracle for active `fixRec` placeholder NTs. -/
abbrev Oracle (Tok : Type) (ntSig : List Type) :=
  ∀ {r : Type}, Idx ntSig r → Option (TokLang Tok)

def Oracle.empty (ntSig : List Type) : Oracle Tok ntSig := fun _ => none

/-- Lift an oracle across `Ren.weaken` (new fresh NT at `.here` has no oracle override). -/
def Oracle.weaken {α : Type} {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    Oracle Tok (α :: ntSig)
  | _, .here => none
  | _, .there i => Φ i

mutual
inductive MatchesOpen_NT (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {r : Type} → Idx st.ntSig r → List Tok → Prop where
  | oracle {r : Type} {nid : Idx st.ntSig r} {L : TokLang Tok} {w : List Tok} :
      Φ nid = some L → L w → MatchesOpen_NT st Φ nid w
  | eps {r : Type} {nid : Idx st.ntSig r} {e : arr Unit r} :
      (HList.lookup nid st.nts).eps = some e →
      MatchesOpen_NT st Φ nid []
  | term {r : Type} {nid : Idx st.ntSig r}
      {tp : TermProd st.ntSig st.loopSig arr Tok Payload r} {w : List Tok} :
      tp ∈ (HList.lookup nid st.nts).terms →
      MatchesOpen_Seq st Φ tp.seq w →
      MatchesOpen_NT st Φ nid (tp.tok :: w)
  | var {r : Type} {nid : Idx st.ntSig r}
      {vp : VarProd st.ntSig st.loopSig arr r} {w1 w2 : List Tok} :
      vp ∈ (HList.lookup nid st.nts).vars →
      MatchesOpen_NT st Φ vp.varId w1 →
      MatchesOpen_Seq st Φ vp.seq w2 →
      MatchesOpen_NT st Φ nid (w1 ++ w2)

inductive MatchesOpen_Loop (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {acc : Type} → Idx st.loopSig acc → List Tok → Prop where
  | nil {acc : Type} {lid : Idx st.loopSig acc} :
      MatchesOpen_Loop st Φ lid []
  | stepTerm {acc : Type} {lid : Idx st.loopSig acc}
      {tp : TermProd st.ntSig st.loopSig arr Tok Payload (HList.lookup lid st.loops).elem}
      {w1 w2 : List Tok} :
      tp ∈ (HList.lookup lid st.loops).terms →
      MatchesOpen_Seq st Φ tp.seq w1 →
      MatchesOpen_Loop st Φ lid w2 →
      MatchesOpen_Loop st Φ lid ((tp.tok :: w1) ++ w2)
  | stepVar {acc : Type} {lid : Idx st.loopSig acc}
      {vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem}
      {w1 w2 w3 : List Tok} :
      vp ∈ (HList.lookup lid st.loops).vars →
      MatchesOpen_NT st Φ vp.varId w1 →
      MatchesOpen_Seq st Φ vp.seq w2 →
      MatchesOpen_Loop st Φ lid w3 →
      MatchesOpen_Loop st Φ lid ((w1 ++ w2) ++ w3)

inductive MatchesOpen_Seq (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {x y : Type} → NTSeq st.ntSig st.loopSig arr x y → List Tok → Prop where
  | nil {x : Type} :
      MatchesOpen_Seq st Φ (.nil : NTSeq st.ntSig st.loopSig arr x x) []
  | map {x y z : Type} {f : arr x y} {rest : NTSeq st.ntSig st.loopSig arr y z} {w : List Tok} :
      MatchesOpen_Seq st Φ rest w →
      MatchesOpen_Seq st Φ (.map f rest) w
  | cons {x y z : Type} {nid : Idx st.ntSig x}
      {rest : NTSeq st.ntSig st.loopSig arr (y × x) z} {w1 w2 : List Tok} :
      MatchesOpen_NT st Φ nid w1 →
      MatchesOpen_Seq st Φ rest w2 →
      MatchesOpen_Seq st Φ (.cons nid rest) (w1 ++ w2)
  | loop {x z : Type} {lid : Idx st.loopSig x}
      {rest : NTSeq st.ntSig st.loopSig arr x z} {w1 w2 : List Tok} :
      MatchesOpen_Loop st Φ lid w1 →
      MatchesOpen_Seq st Φ rest w2 →
      MatchesOpen_Seq st Φ (.loop lid rest) (w1 ++ w2)
end

/-- `NTSeq.append` corresponds exactly to language concatenation. -/
theorem matchesOpen_seq_append [Action arr]
    {st : OpenState arr Tok Payload} {Φ : Oracle Tok st.ntSig} :
    {x y z : Type} →
    (s1 : NTSeq st.ntSig st.loopSig arr x y) →
    (s2 : NTSeq st.ntSig st.loopSig arr y z) →
    {w : List Tok} →
    MatchesOpen_Seq st Φ (NTSeq.append s1 s2) w ↔
    ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_Seq st Φ s1 w1 ∧ MatchesOpen_Seq st Φ s2 w2
  | _, _, _, .nil, s2, w => by
    constructor
    · intro h; exact ⟨[], w, rfl, .nil, h⟩
    · rintro ⟨w1, w2, hEq, h1, h2⟩
      cases h1; subst hEq; exact h2
  | _, _, _, .cons nid rest, s2, w => by
    constructor
    · intro h
      cases h with
      | cons hNT hRest =>
        rcases (matchesOpen_seq_append rest s2).mp hRest with ⟨wa, wb, hEq, ha, hb⟩
        refine ⟨_ ++ wa, wb, ?_, .cons hNT ha, hb⟩
        rw [hEq, List.append_assoc]
    · rintro ⟨w1, w2, hEq, h1, h2⟩
      cases h1 with
      | cons hNT hRest =>
        rw [hEq, List.append_assoc]
        exact .cons hNT ((matchesOpen_seq_append rest s2).mpr ⟨_, w2, rfl, hRest, h2⟩)
  | _, _, _, .loop lid rest, s2, w => by
    constructor
    · intro h
      cases h with
      | loop hL hRest =>
        rcases (matchesOpen_seq_append rest s2).mp hRest with ⟨wa, wb, hEq, ha, hb⟩
        refine ⟨_ ++ wa, wb, ?_, .loop hL ha, hb⟩
        rw [hEq, List.append_assoc]
    · rintro ⟨w1, w2, hEq, h1, h2⟩
      cases h1 with
      | loop hL hRest =>
        rw [hEq, List.append_assoc]
        exact .loop hL ((matchesOpen_seq_append rest s2).mpr ⟨_, w2, rfl, hRest, h2⟩)
  | _, _, _, .map f rest, s2, w => by
    cases rest with
    | nil =>
      cases s2 with
      | map g r2 =>
        change MatchesOpen_Seq st Φ (.map (Action.actComp g f) r2) w ↔ _
        constructor
        · intro h
          cases h with
          | map hr => exact ⟨[], w, rfl, .map .nil, .map hr⟩
        · rintro ⟨w1, w2, hEq, h1, h2⟩
          cases h1 with
          | map h1' =>
            cases h1'
            cases h2 with
            | map h2' =>
              subst hEq; exact MatchesOpen_Seq.map h2'
      | nil =>
        change MatchesOpen_Seq st Φ (.map f .nil) w ↔ _
        constructor
        · intro h; cases h with | map h' => cases h'; exact ⟨[], [], rfl, .map .nil, .nil⟩
        · rintro ⟨w1, w2, hEq, h1, h2⟩
          cases h1 with
          | map h1' =>
            cases h1'
            cases h2
            subst hEq; exact MatchesOpen_Seq.map .nil
      | cons nid r2 =>
        change MatchesOpen_Seq st Φ (.map f (.cons nid r2)) w ↔ _
        constructor
        · intro h; cases h with | map h' => exact ⟨[], w, rfl, .map .nil, h'⟩
        · rintro ⟨w1, w2, hEq, h1, h2⟩
          cases h1 with
          | map h1' =>
            cases h1'
            subst hEq; exact MatchesOpen_Seq.map h2
      | loop lid r2 =>
        change MatchesOpen_Seq st Φ (.map f (.loop lid r2)) w ↔ _
        constructor
        · intro h; cases h with | map h' => exact ⟨[], w, rfl, .map .nil, h'⟩
        · rintro ⟨w1, w2, hEq, h1, h2⟩
          cases h1 with
          | map h1' =>
            cases h1'
            subst hEq; exact MatchesOpen_Seq.map h2
    | cons nid r1 =>
      change MatchesOpen_Seq st Φ (.map f (.cons nid (NTSeq.append r1 s2))) w ↔ _
      constructor
      · intro h
        cases h with
        | map h' =>
          rcases (matchesOpen_seq_append (.cons nid r1) s2).mp h' with ⟨w1, w2, hEq, h1, h2⟩
          exact ⟨w1, w2, hEq, .map h1, h2⟩
      · rintro ⟨w1, w2, hEq, h1, h2⟩
        cases h1 with
        | map h1' =>
          exact .map ((matchesOpen_seq_append (.cons nid r1) s2).mpr ⟨w1, w2, hEq, h1', h2⟩)
    | map g r1 =>
      change MatchesOpen_Seq st Φ (.map f (NTSeq.append (.map g r1) s2)) w ↔ _
      constructor
      · intro h
        cases h with
        | map h' =>
          rcases (matchesOpen_seq_append (.map g r1) s2).mp h' with ⟨w1, w2, hEq, h1, h2⟩
          exact ⟨w1, w2, hEq, .map h1, h2⟩
      · rintro ⟨w1, w2, hEq, h1, h2⟩
        cases h1 with
        | map h1' =>
          exact .map ((matchesOpen_seq_append (.map g r1) s2).mpr ⟨w1, w2, hEq, h1', h2⟩)
    | loop lid r1 =>
      change MatchesOpen_Seq st Φ (.map f (.loop lid (NTSeq.append r1 s2))) w ↔ _
      constructor
      · intro h
        cases h with
        | map h' =>
          rcases (matchesOpen_seq_append (.loop lid r1) s2).mp h' with ⟨w1, w2, hEq, h1, h2⟩
          exact ⟨w1, w2, hEq, .map h1, h2⟩
      · rintro ⟨w1, w2, hEq, h1, h2⟩
        cases h1 with
        | map h1' =>
          exact .map ((matchesOpen_seq_append (.loop lid r1) s2).mpr ⟨w1, w2, hEq, h1', h2⟩)

/-- A pure-map `NTSeq` (`extractPureMap = some _`) matches ONLY the empty token string `[]`. -/
theorem matchesOpen_seq_pureMap [Action arr]
    {st : OpenState arr Tok Payload} {Φ : Oracle Tok st.ntSig} :
    {x y : Type} → (s : NTSeq st.ntSig st.loopSig arr x y) →
    s.extractPureMap.isSome = true →
    ∀ {w : List Tok}, MatchesOpen_Seq st Φ s w ↔ w = []
  | _, _, .nil, _, _ => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nil⟩
  | _, _, .map _ rest, hPure, w => by
    have hR : rest.extractPureMap.isSome = true := by
      unfold NTSeq.extractPureMap at hPure
      cases hr : rest.extractPureMap with
      | none => simp [hr] at hPure
      | some _ => rfl
    constructor
    · intro h; cases h with | map h' => exact (matchesOpen_seq_pureMap rest hR).mp h'
    · intro h; exact .map ((matchesOpen_seq_pureMap rest hR).mpr h)
  | _, _, .cons _ _, hPure, _ => by simp [NTSeq.extractPureMap] at hPure
  | _, _, .loop _ _, hPure, _ => by simp [NTSeq.extractPureMap] at hPure

/-- Pure-map property is preserved by `NTSeq.append` with `.map f .nil`. -/
theorem extractPureMap_append_map [Action arr]
    {ntSig loopSig : List Type} :
    {x y z : Type} → (s : NTSeq ntSig loopSig arr x y) → (f : arr y z) →
    s.extractPureMap.isSome = true →
    (NTSeq.append s (.map f .nil)).extractPureMap.isSome = true
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons _ _, _, h => by simp [NTSeq.extractPureMap] at h
  | _, _, _, .loop _ _, _, h => by simp [NTSeq.extractPureMap] at h
  | _, _, _, .map g rest, f, h => by
    have hR : rest.extractPureMap.isSome = true := by
      unfold NTSeq.extractPureMap at h
      cases hr : rest.extractPureMap with
      | none => simp [hr] at h
      | some _ => rfl
    cases rest with
    | nil => rfl
    | cons _ _ => simp [NTSeq.extractPureMap] at hR
    | loop _ _ => simp [NTSeq.extractPureMap] at hR
    | map g2 r2 =>
      have ih := extractPureMap_append_map (.map g2 r2) f hR
      change (Option.map _ (NTSeq.append (.map g2 r2) (.map f .nil)).extractPureMap).isSome = true
      cases hA : (NTSeq.append (.map g2 r2) (.map f .nil)).extractPureMap with
      | none => rw [hA] at ih; cases ih
      | some _ => rfl

theorem extractPureMap_rename [Action arr]
    {ntSig ntSig' loopSig loopSig' : List Type}
    (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig') :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) →
    (s.rename rNT rLoop).extractPureMap.isSome = s.extractPureMap.isSome
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl
  | _, _, .loop _ _ => rfl
  | _, _, .map _ rest => by
    have ih := extractPureMap_rename rNT rLoop rest
    unfold NTSeq.rename NTSeq.extractPureMap
    cases h1 : (rest.rename rNT rLoop).extractPureMap <;>
    cases h2 : rest.extractPureMap <;> simp_all

-- `HList.lookup` commutes with `HList.map`
theorem lookup_hlist_map {f : Type → Type u} {h : Type → Type v}
    (g : ∀ {α}, f α → h α) :
    {ctx : List Type} → {α : Type} → (i : Idx ctx α) → (xs : HList f ctx) →
    HList.lookup i (HList.map g xs) = g (HList.lookup i xs)
  | _ :: _, _, .here, .cons _ _ => rfl
  | _ :: _, _, .there i', .cons _ xs => lookup_hlist_map g i' xs

/- Generalized simulation between two `OpenState`s connected by renamings `(rNT, rLoop)`.
   If every NT and loop definition in `st1` maps (under `rNT, rLoop`) into `st2` and
   oracles agree, then derivations lift from `st1` to `st2`! -/
mutual
theorem matchesOpen_NT_sim
    {st1 st2 : OpenState arr Tok Payload}
    {Φ1 : Oracle Tok st1.ntSig} {Φ2 : Oracle Tok st2.ntSig}
    (rNT : Ren st1.ntSig st2.ntSig) (rLoop : Ren st1.loopSig st2.loopSig)
    (hOracle : ∀ {r} (nid : Idx st1.ntSig r) L w, Φ1 nid = some L → L w → MatchesOpen_NT st2 Φ2 (rNT nid) w)
    (hNT : ∀ {r} (nid : Idx st1.ntSig r),
      HList.lookup (rNT nid) st2.nts = (HList.lookup nid st1.nts).rename rNT rLoop)
    (hLoop : ∀ {acc} (lid : Idx st1.loopSig acc),
      HList.lookup (rLoop lid) st2.loops = (HList.lookup lid st1.loops).rename rNT rLoop) :
    {r : Type} → {nid : Idx st1.ntSig r} → {w : List Tok} →
    MatchesOpen_NT st1 Φ1 nid w → MatchesOpen_NT st2 Φ2 (rNT nid) w
  | _, nid, _, .oracle hO hw => hOracle nid _ _ hO hw
  | _, nid, _, .eps (e := e) hE => by
    have hE' : (HList.lookup (rNT nid) st2.nts).eps = some e := by
      rw [hNT nid]; exact hE
    exact .eps hE'
  | _, nid, _, .term (tp := tp) hMem hSeq => by
    have hMem' : tp.rename rNT rLoop ∈ (HList.lookup (rNT nid) st2.nts).terms := by
      rw [hNT nid]
      exact List.mem_map.mpr ⟨tp, hMem, rfl⟩
    exact .term hMem' (matchesOpen_Seq_sim rNT rLoop hOracle hNT hLoop hSeq)
  | _, nid, _, .var (vp := vp) hMem hVar hSeq => by
    have hMem' : vp.rename rNT rLoop ∈ (HList.lookup (rNT nid) st2.nts).vars := by
      rw [hNT nid]
      exact List.mem_map.mpr ⟨vp, hMem, rfl⟩
    exact .var hMem'
      (matchesOpen_NT_sim rNT rLoop hOracle hNT hLoop hVar)
      (matchesOpen_Seq_sim rNT rLoop hOracle hNT hLoop hSeq)

theorem matchesOpen_Loop_sim
    {st1 st2 : OpenState arr Tok Payload}
    {Φ1 : Oracle Tok st1.ntSig} {Φ2 : Oracle Tok st2.ntSig}
    (rNT : Ren st1.ntSig st2.ntSig) (rLoop : Ren st1.loopSig st2.loopSig)
    (hOracle : ∀ {r} (nid : Idx st1.ntSig r) L w, Φ1 nid = some L → L w → MatchesOpen_NT st2 Φ2 (rNT nid) w)
    (hNT : ∀ {r} (nid : Idx st1.ntSig r),
      HList.lookup (rNT nid) st2.nts = (HList.lookup nid st1.nts).rename rNT rLoop)
    (hLoop : ∀ {acc} (lid : Idx st1.loopSig acc),
      HList.lookup (rLoop lid) st2.loops = (HList.lookup lid st1.loops).rename rNT rLoop) :
    {acc : Type} → {lid : Idx st1.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop st1 Φ1 lid w → MatchesOpen_Loop st2 Φ2 (rLoop lid) w
  | _, _, _, .nil => .nil
  | _, lid, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hMem hSeq hRest => by
    have hSeq' := matchesOpen_Seq_sim rNT rLoop hOracle hNT hLoop hSeq
    have hRest' := matchesOpen_Loop_sim rNT rLoop hOracle hNT hLoop hRest
    have hLk := hLoop lid
    have hBuild : ∀ (d : OpenLoopDef st2.ntSig st2.loopSig arr Tok Payload _),
        HList.lookup (rLoop lid) st2.loops = d →
        (∃ tp' : TermProd st2.ntSig st2.loopSig arr Tok Payload d.elem,
          tp' ∈ d.terms ∧ tp'.tok = tp.tok ∧ MatchesOpen_Seq st2 Φ2 tp'.seq w1) →
        MatchesOpen_Loop st2 Φ2 (rLoop lid) ((tp.tok :: w1) ++ w2) := by
      intro d hd ⟨tp', hM, hT, hS⟩
      subst hd
      rw [← hT]
      exact .stepTerm hM hS hRest'
    apply hBuild _ rfl
    rw [hLk]
    exact ⟨tp.rename rNT rLoop, List.mem_map.mpr ⟨tp, hMem, rfl⟩, rfl, hSeq'⟩
  | _, lid, _, .stepVar (vp := vp) (w1 := w1) (w2 := w2) (w3 := w3) hMem hVar hSeq hRest => by
    have hVar' := matchesOpen_NT_sim rNT rLoop hOracle hNT hLoop hVar
    have hSeq' := matchesOpen_Seq_sim rNT rLoop hOracle hNT hLoop hSeq
    have hRest' := matchesOpen_Loop_sim rNT rLoop hOracle hNT hLoop hRest
    have hLk := hLoop lid
    have hBuild : ∀ (d : OpenLoopDef st2.ntSig st2.loopSig arr Tok Payload _),
        HList.lookup (rLoop lid) st2.loops = d →
        (∃ vp' : VarProd st2.ntSig st2.loopSig arr d.elem,
          vp' ∈ d.vars ∧ MatchesOpen_NT st2 Φ2 vp'.varId w1 ∧ MatchesOpen_Seq st2 Φ2 vp'.seq w2) →
        MatchesOpen_Loop st2 Φ2 (rLoop lid) ((w1 ++ w2) ++ w3) := by
      intro d hd ⟨vp', hM, hV, hS⟩
      subst hd
      exact .stepVar hM hV hS hRest'
    apply hBuild _ rfl
    rw [hLk]
    exact ⟨vp.rename rNT rLoop, List.mem_map.mpr ⟨vp, hMem, rfl⟩, hVar', hSeq'⟩

theorem matchesOpen_Seq_sim
    {st1 st2 : OpenState arr Tok Payload}
    {Φ1 : Oracle Tok st1.ntSig} {Φ2 : Oracle Tok st2.ntSig}
    (rNT : Ren st1.ntSig st2.ntSig) (rLoop : Ren st1.loopSig st2.loopSig)
    (hOracle : ∀ {r} (nid : Idx st1.ntSig r) L w, Φ1 nid = some L → L w → MatchesOpen_NT st2 Φ2 (rNT nid) w)
    (hNT : ∀ {r} (nid : Idx st1.ntSig r),
      HList.lookup (rNT nid) st2.nts = (HList.lookup nid st1.nts).rename rNT rLoop)
    (hLoop : ∀ {acc} (lid : Idx st1.loopSig acc),
      HList.lookup (rLoop lid) st2.loops = (HList.lookup lid st1.loops).rename rNT rLoop) :
    {x y : Type} → {s : NTSeq st1.ntSig st1.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq st1 Φ1 s w → MatchesOpen_Seq st2 Φ2 (s.rename rNT rLoop) w
  | _, _, .nil, _, .nil => .nil
  | _, _, .map _ _, _, .map h => .map (matchesOpen_Seq_sim rNT rLoop hOracle hNT hLoop h)
  | _, _, .cons _ _, _, .cons hN hR =>
      .cons (matchesOpen_NT_sim rNT rLoop hOracle hNT hLoop hN)
        (matchesOpen_Seq_sim rNT rLoop hOracle hNT hLoop hR)
  | _, _, .loop _ _, _, .loop hL hR =>
      .loop (matchesOpen_Loop_sim rNT rLoop hOracle hNT hLoop hL)
        (matchesOpen_Seq_sim rNT rLoop hOracle hNT hLoop hR)
end

/- Reverse simulation for `freshNT`: every derivation in `st' = (freshNT st defNT).st`
   at an OLD index `.there nid` pulls back to `st` (since old NTs never reference `.here`)! -/
mutual
private theorem freshNT_NT_back_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) :
    {r : Type} → {nid' : Idx (DGNFNorm.freshNT st defNT).st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) nid' w →
    ∀ (nid : Idx st.ntSig r), nid' = .there nid → MatchesOpen_NT st Φ nid w
  | _, _, _, .oracle hO hw => fun nid hEq => by
    subst hEq; exact .oracle hO hw
  | _, _, _, .eps hE => fun nid hEq => by
    subst hEq
    change (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).eps = some _ at hE
    rw [lookup_hlist_map] at hE
    exact .eps hE
  | _, _, _, .term (tp := tp) hMem hSeq =>
    have ihSeq := freshNT_Seq_back_aux st Φ defNT hSeq
    fun nid hEq => by
      subst hEq
      change tp ∈ (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).terms at hMem
      rw [lookup_hlist_map] at hMem
      rcases List.mem_map.mp hMem with ⟨tp0, hMem0, hTpEq⟩
      subst hTpEq
      exact .term hMem0 (ihSeq tp0.seq rfl)
  | _, _, _, .var (vp := vp) hMem hVar hSeq =>
    have ihVar := freshNT_NT_back_aux st Φ defNT hVar
    have ihSeq := freshNT_Seq_back_aux st Φ defNT hSeq
    fun nid hEq => by
      subst hEq
      change vp ∈ (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).vars at hMem
      rw [lookup_hlist_map] at hMem
      rcases List.mem_map.mp hMem with ⟨vp0, hMem0, hVpEq⟩
      subst hVpEq
      exact .var hMem0 (ihVar vp0.varId rfl) (ihSeq vp0.seq rfl)

private theorem freshNT_Loop_back_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) :
    {acc : Type} → {lid : Idx (DGNFNorm.freshNT st defNT).st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) lid w →
    MatchesOpen_Loop st Φ lid w
  | _, _, _, .nil => .nil
  | _, lid, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hMem hSeq hRest =>
    have ihSeq := freshNT_Seq_back_aux st Φ defNT hSeq
    have hRest' := freshNT_Loop_back_aux st Φ defNT hRest
    by
      have hLk : HList.lookup lid (DGNFNorm.freshNT st defNT).st.loops =
          (HList.lookup lid st.loops).rename Ren.weaken Ren.id :=
        lookup_hlist_map (OpenLoopDef.rename Ren.weaken Ren.id) lid st.loops
      have hEx : ∃ tp0 : TermProd st.ntSig st.loopSig arr Tok Payload (HList.lookup lid st.loops).elem,
          tp0 ∈ (HList.lookup lid st.loops).terms ∧
          tp0.tok = tp.tok ∧ MatchesOpen_Seq st Φ tp0.seq w1 := by
        generalize hD : HList.lookup lid (DGNFNorm.freshNT st defNT).st.loops = d at tp hMem hLk
        subst hLk
        rcases List.mem_map.mp hMem with ⟨tp0, hM0, hEq⟩
        subst hEq
        exact ⟨tp0, hM0, rfl, ihSeq tp0.seq rfl⟩
      rcases hEx with ⟨tp0, hM0, hT0, hS0⟩
      rw [← hT0]
      exact .stepTerm hM0 hS0 hRest'
  | _, lid, _, .stepVar (vp := vp) (w1 := w1) (w2 := w2) (w3 := w3) hMem hVar hSeq hRest =>
    have ihVar := freshNT_NT_back_aux st Φ defNT hVar
    have ihSeq := freshNT_Seq_back_aux st Φ defNT hSeq
    have hRest' := freshNT_Loop_back_aux st Φ defNT hRest
    by
      have hLk : HList.lookup lid (DGNFNorm.freshNT st defNT).st.loops =
          (HList.lookup lid st.loops).rename Ren.weaken Ren.id :=
        lookup_hlist_map (OpenLoopDef.rename Ren.weaken Ren.id) lid st.loops
      have hEx : ∃ vp0 : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem,
          vp0 ∈ (HList.lookup lid st.loops).vars ∧
          MatchesOpen_NT st Φ vp0.varId w1 ∧ MatchesOpen_Seq st Φ vp0.seq w2 := by
        generalize hD : HList.lookup lid (DGNFNorm.freshNT st defNT).st.loops = d at vp hMem hLk
        subst hLk
        rcases List.mem_map.mp hMem with ⟨vp0, hM0, hEq⟩
        subst hEq
        exact ⟨vp0, hM0, ihVar vp0.varId rfl, ihSeq vp0.seq rfl⟩
      rcases hEx with ⟨vp0, hM0, hV0, hS0⟩
      exact .stepVar hM0 hV0 hS0 hRest'

private theorem freshNT_Seq_back_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) :
    {x y : Type} → {s' : NTSeq (DGNFNorm.freshNT st defNT).st.ntSig (DGNFNorm.freshNT st defNT).st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) s' w →
    ∀ (s : NTSeq st.ntSig st.loopSig arr x y), s' = s.rename Ren.weaken Ren.id →
    MatchesOpen_Seq st Φ s w
  | _, _, _, _, .nil => fun s hEq => by
    cases s with
    | nil => exact .nil
    | cons _ _ => simp [NTSeq.rename] at hEq
    | map _ _ => simp [NTSeq.rename] at hEq
    | loop _ _ => simp [NTSeq.rename] at hEq
  | _, _, _, _, .map h =>
    have ih := freshNT_Seq_back_aux st Φ defNT h
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | cons _ _ => simp [NTSeq.rename] at hEq
      | loop _ _ => simp [NTSeq.rename] at hEq
      | map f rest =>
        cases hEq
        exact .map (ih rest rfl)
  | _, _, _, _, .cons hN hR =>
    have ihN := freshNT_NT_back_aux st Φ defNT hN
    have ihR := freshNT_Seq_back_aux st Φ defNT hR
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | map _ _ => simp [NTSeq.rename] at hEq
      | loop _ _ => simp [NTSeq.rename] at hEq
      | cons nid rest =>
        cases hEq
        exact .cons (ihN nid rfl) (ihR rest rfl)
  | _, _, _, _, .loop hL hR =>
    have ihL := freshNT_Loop_back_aux st Φ defNT hL
    have ihR := freshNT_Seq_back_aux st Φ defNT hR
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | map _ _ => simp [NTSeq.rename] at hEq
      | cons _ _ => simp [NTSeq.rename] at hEq
      | loop lid rest =>
        cases hEq
        exact .loop ihL (ihR rest rfl)
end

theorem freshNT_NT_back
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    {r : Type} {nid : Idx st.ntSig r} {w : List Tok}
    (h : MatchesOpen_NT (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) (.there nid) w) :
    MatchesOpen_NT st Φ nid w :=
  freshNT_NT_back_aux st Φ defNT h nid rfl

theorem freshNT_Seq_back
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    {x y : Type} {s : NTSeq st.ntSig st.loopSig arr x y} {w : List Tok}
    (h : MatchesOpen_Seq (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) (s.rename Ren.weaken Ren.id) w) :
    MatchesOpen_Seq st Φ s w :=
  freshNT_Seq_back_aux st Φ defNT h s rfl

/-- `freshNT` preserves the exact language of every existing NT, loop, and sequence. -/
theorem freshNT_NT_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) (.there nid) w ↔
    MatchesOpen_NT st Φ nid w :=
  ⟨freshNT_NT_back st Φ defNT,
   matchesOpen_NT_sim (st1 := st) (st2 := (DGNFNorm.freshNT st defNT).st)
     (Φ1 := Φ) (Φ2 := Oracle.weaken Φ) Ren.weaken Ren.id
     (fun _ _ _ hO hw => .oracle hO hw)
     (fun i => lookup_hlist_map _ i st.nts)
     (fun l => lookup_hlist_map _ l st.loops)⟩

theorem freshNT_Seq_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    {x y : Type} (s : NTSeq st.ntSig st.loopSig arr x y) (w : List Tok) :
    MatchesOpen_Seq (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) (s.rename Ren.weaken Ren.id) w ↔
    MatchesOpen_Seq st Φ s w :=
  ⟨freshNT_Seq_back st Φ defNT,
   matchesOpen_Seq_sim (st1 := st) (st2 := (DGNFNorm.freshNT st defNT).st)
     (Φ1 := Φ) (Φ2 := Oracle.weaken Φ) Ren.weaken Ren.id
     (fun _ _ _ hO hw => .oracle hO hw)
     (fun i => lookup_hlist_map _ i st.nts)
     (fun l => lookup_hlist_map _ l st.loops)⟩

private theorem freshNT_here_mp
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) :
    {w : List Tok} →
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) .here w →
    ((defNT.eps.isSome = true ∧ w = []) ∨
     (∃ tp ∈ defNT.terms, ∃ w', w = tp.tok :: w' ∧ MatchesOpen_Seq st Φ tp.seq w') ∨
     (∃ vp ∈ defNT.vars, ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2))
  | _, .oracle hO _ => by simp [Oracle.weaken] at hO
  | _, .eps hE => by
    change defNT.eps = some _ at hE
    exact Or.inl ⟨by simp [hE], rfl⟩
  | _, .term (tp := tp) hMem hSeq => by
    change tp ∈ defNT.terms.map (TermProd.rename Ren.weaken Ren.id) at hMem
    rcases List.mem_map.mp hMem with ⟨tp0, hM0, hEq⟩
    subst hEq
    exact Or.inr (Or.inl ⟨tp0, hM0, _, rfl, freshNT_Seq_back st Φ defNT hSeq⟩)
  | _, .var (vp := vp) hMem hVar hSeq => by
    change vp ∈ defNT.vars.map (VarProd.rename Ren.weaken Ren.id) at hMem
    rcases List.mem_map.mp hMem with ⟨vp0, hM0, hEq⟩
    subst hEq
    exact Or.inr (Or.inr ⟨vp0, hM0, _, _, rfl, freshNT_NT_back st Φ defNT hVar, freshNT_Seq_back st Φ defNT hSeq⟩)

/-- Exact characterization of the newly allocated NT `.here` created by `freshNT`. -/
theorem freshNT_here_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) (w : List Tok) :
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st (Oracle.weaken Φ) .here w ↔
    ((defNT.eps.isSome = true ∧ w = []) ∨
     (∃ tp ∈ defNT.terms, ∃ w', w = tp.tok :: w' ∧ MatchesOpen_Seq st Φ tp.seq w') ∨
     (∃ vp ∈ defNT.vars, ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2)) := by
  constructor
  · exact freshNT_here_mp st Φ defNT
  · rintro (⟨hE, hw⟩ | ⟨tp, hM, w', hw, hS⟩ | ⟨vp, hM, w1, w2, hw, hV, hS⟩)
    · subst hw
      cases he : defNT.eps with
      | none => rw [he] at hE; cases hE
      | some e => exact .eps (show defNT.eps = some e from he)
    · subst hw
      exact MatchesOpen_NT.term (st := (DGNFNorm.freshNT st defNT).st) (nid := .here)
        (tp := tp.rename Ren.weaken Ren.id) (List.mem_map.mpr ⟨tp, hM, rfl⟩)
        ((freshNT_Seq_iff st Φ defNT tp.seq w').mpr hS)
    · subst hw
      exact MatchesOpen_NT.var (st := (DGNFNorm.freshNT st defNT).st) (nid := .here)
        (vp := vp.rename Ren.weaken Ren.id) (List.mem_map.mpr ⟨vp, hM, rfl⟩)
        ((freshNT_NT_iff st Φ defNT vp.varId w1).mpr hV)
        ((freshNT_Seq_iff st Φ defNT vp.seq w2).mpr hS)

private theorem openLoopDef_eq_terms
    {ntSig ntSig' loopSig loopSig' : List Type} {acc : Type}
    {rNT : Ren ntSig ntSig'} {rLoop : Ren loopSig loopSig'}
    {d0 : OpenLoopDef ntSig loopSig arr Tok Payload acc}
    {d1 : OpenLoopDef ntSig' loopSig' arr Tok Payload acc}
    (hEq : d1 = d0.rename rNT rLoop)
    {tp : TermProd ntSig' loopSig' arr Tok Payload d1.elem}
    (hMem : tp ∈ d1.terms)
    {w1 : List Tok}
    {P : ∀ {x y : Type}, NTSeq ntSig' loopSig' arr x y → List Tok → Prop}
    (hP : P tp.seq w1) :
    ∃ tp0 : TermProd ntSig loopSig arr Tok Payload d0.elem,
      tp0 ∈ d0.terms ∧ tp0.tok = tp.tok ∧ P (tp0.seq.rename rNT rLoop) w1 := by
  subst hEq
  rcases List.mem_map.mp hMem with ⟨tp0, hM0, hTp⟩
  subst hTp
  exact ⟨tp0, hM0, rfl, hP⟩

private theorem openLoopDef_eq_vars
    {ntSig ntSig' loopSig loopSig' : List Type} {acc : Type}
    {rNT : Ren ntSig ntSig'} {rLoop : Ren loopSig loopSig'}
    {d0 : OpenLoopDef ntSig loopSig arr Tok Payload acc}
    {d1 : OpenLoopDef ntSig' loopSig' arr Tok Payload acc}
    (hEq : d1 = d0.rename rNT rLoop)
    {vp : VarProd ntSig' loopSig' arr d1.elem}
    (hMem : vp ∈ d1.vars)
    {w1 w2 : List Tok}
    {PN : ∀ {r : Type}, Idx ntSig' r → List Tok → Prop}
    {PS : ∀ {x y : Type}, NTSeq ntSig' loopSig' arr x y → List Tok → Prop}
    (hN : PN vp.varId w1) (hS : PS vp.seq w2) :
    ∃ vp0 : VarProd ntSig loopSig arr d0.elem,
      vp0 ∈ d0.vars ∧ PN (rNT vp0.varId) w1 ∧ PS (vp0.seq.rename rNT rLoop) w2 := by
  subst hEq
  rcases List.mem_map.mp hMem with ⟨vp0, hM0, hVp⟩
  subst hVp
  exact ⟨vp0, hM0, hN, hS⟩

/-- Helper constructor for the `OpenState` obtained from `freshLoop`. -/
def freshLoopState (st : OpenState arr Tok Payload)
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) :
    OpenState arr Tok Payload :=
  let p := DGNFNorm.freshLoop st defL
  ⟨st.ntSig, acc :: st.loopSig, p.1, p.2⟩

/- Reverse simulation for `freshLoop`: existing NTs and loops never reference the new loop `.here`. -/
mutual
private theorem freshLoop_NT_back_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) :
    {r : Type} → {nid : Idx (freshLoopState st defL).ntSig r} → {w : List Tok} →
    MatchesOpen_NT (freshLoopState st defL) Φ nid w → MatchesOpen_NT st Φ nid w
  | _, _, _, .oracle hO hw => .oracle hO hw
  | _, nid, _, .eps hE => by
    have hLk : HList.lookup nid (freshLoopState st defL).nts =
        (HList.lookup nid st.nts).rename Ren.id (Ren.weaken (α := acc)) :=
      lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) nid st.nts
    rw [hLk] at hE
    exact .eps hE
  | _, nid, _, .term (tp := tp) hMem hSeq =>
    have ihSeq := freshLoop_Seq_back_aux st Φ defL hSeq
    by
      have hLk : HList.lookup nid (freshLoopState st defL).nts =
          (HList.lookup nid st.nts).rename Ren.id (Ren.weaken (α := acc)) :=
        lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) nid st.nts
      rw [hLk] at hMem
      rcases List.mem_map.mp hMem with ⟨tp0, hM0, hEq⟩
      subst hEq
      exact .term hM0 (ihSeq tp0.seq rfl)
  | _, nid, _, .var (vp := vp) hMem hVar hSeq =>
    have ihVar := freshLoop_NT_back_aux st Φ defL hVar
    have ihSeq := freshLoop_Seq_back_aux st Φ defL hSeq
    by
      have hLk : HList.lookup nid (freshLoopState st defL).nts =
          (HList.lookup nid st.nts).rename Ren.id (Ren.weaken (α := acc)) :=
        lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) nid st.nts
      rw [hLk] at hMem
      rcases List.mem_map.mp hMem with ⟨vp0, hM0, hEq⟩
      subst hEq
      exact .var hM0 ihVar (ihSeq vp0.seq rfl)

private theorem freshLoop_Loop_back_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) :
    {acc' : Type} → {lid' : Idx (freshLoopState st defL).loopSig acc'} → {w : List Tok} →
    MatchesOpen_Loop (freshLoopState st defL) Φ lid' w →
    ∀ (lid : Idx st.loopSig acc'), lid' = .there lid → MatchesOpen_Loop st Φ lid w
  | _, _, _, .nil => fun _ _ => .nil
  | _, _, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hMem hSeq hRest =>
    have ihSeq := freshLoop_Seq_back_aux st Φ defL hSeq
    have ihRest := freshLoop_Loop_back_aux st Φ defL hRest
    fun lid hEq => by
      subst hEq
      have hRest' := ihRest lid rfl
      have hLk : HList.lookup (.there lid) (freshLoopState st defL).loops =
          (HList.lookup lid st.loops).rename Ren.id (Ren.weaken (α := acc)) :=
        lookup_hlist_map (fun {x} => OpenLoopDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) lid st.loops
      rcases openLoopDef_eq_terms hLk hMem
          (P := fun {x y} s' w => ∀ (s : NTSeq st.ntSig st.loopSig arr x y),
            s' = s.rename Ren.id Ren.weaken → MatchesOpen_Seq st Φ s w) ihSeq with
        ⟨tp0, hM0, hT0, hS0⟩
      rw [← hT0]
      exact .stepTerm hM0 (hS0 tp0.seq rfl) hRest'
  | _, _, _, .stepVar (vp := vp) (w1 := w1) (w2 := w2) (w3 := w3) hMem hVar hSeq hRest =>
    have ihVar := freshLoop_NT_back_aux st Φ defL hVar
    have ihSeq := freshLoop_Seq_back_aux st Φ defL hSeq
    have ihRest := freshLoop_Loop_back_aux st Φ defL hRest
    fun lid hEq => by
      subst hEq
      have hRest' := ihRest lid rfl
      have hLk : HList.lookup (.there lid) (freshLoopState st defL).loops =
          (HList.lookup lid st.loops).rename Ren.id (Ren.weaken (α := acc)) :=
        lookup_hlist_map (fun {x} => OpenLoopDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) lid st.loops
      rcases openLoopDef_eq_vars hLk hMem
          (PN := fun {r} nid w => MatchesOpen_NT st Φ nid w)
          (PS := fun {x y} s' w => ∀ (s : NTSeq st.ntSig st.loopSig arr x y),
            s' = s.rename Ren.id Ren.weaken → MatchesOpen_Seq st Φ s w) ihVar ihSeq with
        ⟨vp0, hM0, hV0, hS0⟩
      exact .stepVar hM0 hV0 (hS0 vp0.seq rfl) hRest'

private theorem freshLoop_Seq_back_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) :
    {x y : Type} → {s' : NTSeq (freshLoopState st defL).ntSig (freshLoopState st defL).loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq (freshLoopState st defL) Φ s' w →
    ∀ (s : NTSeq st.ntSig st.loopSig arr x y), s' = s.rename Ren.id Ren.weaken →
    MatchesOpen_Seq st Φ s w
  | _, _, _, _, .nil => fun s hEq => by
    cases s with
    | nil => exact .nil
    | cons _ _ => simp [NTSeq.rename] at hEq
    | map _ _ => simp [NTSeq.rename] at hEq
    | loop _ _ => simp [NTSeq.rename] at hEq
  | _, _, _, _, .map h =>
    have ih := freshLoop_Seq_back_aux st Φ defL h
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | cons _ _ => simp [NTSeq.rename] at hEq
      | loop _ _ => simp [NTSeq.rename] at hEq
      | map f rest =>
        cases hEq
        exact .map (ih rest rfl)
  | _, _, _, _, .cons hN hR =>
    have ihN := freshLoop_NT_back_aux st Φ defL hN
    have ihR := freshLoop_Seq_back_aux st Φ defL hR
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | map _ _ => simp [NTSeq.rename] at hEq
      | loop _ _ => simp [NTSeq.rename] at hEq
      | cons nid rest =>
        cases hEq
        exact .cons ihN (ihR rest rfl)
  | _, _, _, _, .loop hL hR =>
    have ihL := freshLoop_Loop_back_aux st Φ defL hL
    have ihR := freshLoop_Seq_back_aux st Φ defL hR
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | map _ _ => simp [NTSeq.rename] at hEq
      | cons _ _ => simp [NTSeq.rename] at hEq
      | loop lid rest =>
        cases hEq
        exact .loop (ihL lid rfl) (ihR rest rfl)
end

theorem freshLoop_NT_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (freshLoopState st defL) Φ nid w ↔ MatchesOpen_NT st Φ nid w :=
  ⟨freshLoop_NT_back_aux st Φ defL,
   matchesOpen_NT_sim (st1 := st) (st2 := freshLoopState st defL)
     (Φ1 := Φ) (Φ2 := Φ) Ren.id Ren.weaken
     (fun _ _ _ hO hw => .oracle hO hw)
     (fun i => lookup_hlist_map _ i st.nts)
     (fun l => lookup_hlist_map _ l st.loops)⟩

theorem freshLoop_Seq_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    {x y : Type} (s : NTSeq st.ntSig st.loopSig arr x y) (w : List Tok) :
    MatchesOpen_Seq (freshLoopState st defL) Φ (s.rename Ren.id Ren.weaken) w ↔
    MatchesOpen_Seq st Φ s w :=
  ⟨fun h => freshLoop_Seq_back_aux st Φ defL h s rfl,
   matchesOpen_Seq_sim (st1 := st) (st2 := freshLoopState st defL)
     (Φ1 := Φ) (Φ2 := Φ) Ren.id Ren.weaken
     (fun _ _ _ hO hw => .oracle hO hw)
     (fun i => lookup_hlist_map _ i st.nts)
     (fun l => lookup_hlist_map _ l st.loops)⟩

private def isHereLoop {acc : Type} {ls : List Type} : {acc' : Type} → Idx (acc :: ls) acc' → Prop
  | _, .here => True
  | _, .there _ => False

private theorem freshLoop_here_to_star
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc elem : Type} (lbl : Option String) (step : arr (acc × elem) acc)
    (terms : List (TermProd st.ntSig st.loopSig arr Tok Payload elem))
    (vars : List (VarProd st.ntSig st.loopSig arr elem))
    (L : TokLang Tok)
    (hBody : ∀ w, L w ↔
      (∃ tp ∈ terms, ∃ w', w = tp.tok :: w' ∧ MatchesOpen_Seq st Φ tp.seq w') ∨
      (∃ vp ∈ vars, ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2)) :
    {acc' : Type} → {lid : Idx (freshLoopState st ⟨lbl, elem, step, terms, vars⟩).loopSig acc'} → {w : List Tok} →
    MatchesOpen_Loop (freshLoopState st ⟨lbl, elem, step, terms, vars⟩) Φ lid w →
    isHereLoop lid → StarLang L w
  | _, _, _, .nil, _ => ⟨[], rfl, fun _ h => by cases h⟩
  | _, .here, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hMem hSeq hRest, _ => by
    rcases freshLoop_here_to_star st Φ lbl step terms vars L hBody hRest trivial with ⟨ws, hEq, hAll⟩
    change tp ∈ terms.map (TermProd.rename Ren.id Ren.weaken) at hMem
    rcases List.mem_map.mp hMem with ⟨tp0, hM0, hTpEq⟩
    subst hTpEq
    have hItem : L (tp0.tok :: w1) := (hBody _).mpr (Or.inl ⟨tp0, hM0, w1, rfl,
      freshLoop_Seq_back_aux st Φ ⟨lbl, elem, step, terms, vars⟩ hSeq tp0.seq rfl⟩)
    refine ⟨(tp0.tok :: w1) :: ws, by simp [hEq, TermProd.rename], fun x hx => ?_⟩
    cases hx with
    | head => exact hItem
    | tail _ hIn => exact hAll x hIn
  | _, .there _, _, .stepTerm _ _ _, hHere => False.elim hHere
  | _, .here, _, .stepVar (vp := vp) (w1 := w1) (w2 := w2) (w3 := w3) hMem hVar hSeq hRest, _ => by
    rcases freshLoop_here_to_star st Φ lbl step terms vars L hBody hRest trivial with ⟨ws, hEq, hAll⟩
    change vp ∈ vars.map (VarProd.rename Ren.id Ren.weaken) at hMem
    rcases List.mem_map.mp hMem with ⟨vp0, hM0, hVpEq⟩
    subst hVpEq
    have hItem : L (w1 ++ w2) := (hBody _).mpr (Or.inr ⟨vp0, hM0, w1, w2, rfl,
      freshLoop_NT_back_aux st Φ ⟨lbl, elem, step, terms, vars⟩ hVar,
      freshLoop_Seq_back_aux st Φ ⟨lbl, elem, step, terms, vars⟩ hSeq vp0.seq rfl⟩)
    refine ⟨(w1 ++ w2) :: ws, by simp [hEq], fun x hx => ?_⟩
    cases hx with
    | head => exact hItem
    | tail _ hIn => exact hAll x hIn
  | _, .there _, _, .stepVar _ _ _ _, hHere => False.elim hHere

/-- The newly created loop `.here` in `freshLoop` matches `StarLang` of its body productions! -/
theorem freshLoop_here_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc elem : Type} (lbl : Option String) (step : arr (acc × elem) acc)
    (terms : List (TermProd st.ntSig st.loopSig arr Tok Payload elem))
    (vars : List (VarProd st.ntSig st.loopSig arr elem))
    (L : TokLang Tok)
    (hBody : ∀ w, L w ↔
      (∃ tp ∈ terms, ∃ w', w = tp.tok :: w' ∧ MatchesOpen_Seq st Φ tp.seq w') ∨
      (∃ vp ∈ vars, ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2))
    (w : List Tok) :
    MatchesOpen_Loop (freshLoopState st ⟨lbl, elem, step, terms, vars⟩) Φ .here w ↔ StarLang L w := by
  let defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc := ⟨lbl, elem, step, terms, vars⟩
  constructor
  · intro h
    exact freshLoop_here_to_star st Φ lbl step terms vars L hBody h trivial
  · rintro ⟨ws, hEq, hAll⟩
    subst hEq
    induction ws with
    | nil => exact .nil
    | cons x xs ih =>
      have hx := (hBody x).mp (hAll x (List.Mem.head _))
      have hxs := ih (fun y hy => hAll y (List.Mem.tail _ hy))
      rcases hx with ⟨tp, hM, w', hEqx, hS⟩ | ⟨vp, hM, w1, w2, hEqx, hV, hS⟩
      · subst hEqx
        exact MatchesOpen_Loop.stepTerm (st := freshLoopState st defL) (lid := .here)
          (List.mem_map.mpr ⟨tp, hM, rfl⟩)
          ((freshLoop_Seq_iff st Φ defL tp.seq w').mpr hS)
          hxs
      · subst hEqx
        exact MatchesOpen_Loop.stepVar (st := freshLoopState st defL) (lid := .here)
          (List.mem_map.mpr ⟨vp, hM, rfl⟩)
          ((freshLoop_NT_iff st Φ defL vp.varId w1).mpr hV)
          ((freshLoop_Seq_iff st Φ defL vp.seq w2).mpr hS)
          hxs

end OpenSemantics

-- ---------------------------------------------------------------------------
-- 3. Placeholder Elimination Soundness (`eliminatePlaceholders`)
-- ---------------------------------------------------------------------------

section ElimSection
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} {Payload : Tok → Type}

theorem extractPureMap_append {ntSig loopSig : List Type} :
    {x y z : Type} →
    (s1 : NTSeq ntSig loopSig arr x y) → (s2 : NTSeq ntSig loopSig arr y z) →
    s1.extractPureMap.isSome = true → s2.extractPureMap.isSome = true →
    (NTSeq.append s1 s2).extractPureMap.isSome = true
  | _, _, _, .nil, _, _, h2 => h2
  | _, _, _, .cons _ _, _, h1, _ => by simp [NTSeq.extractPureMap] at h1
  | _, _, _, .loop _ _, _, h1, _ => by simp [NTSeq.extractPureMap] at h1
  | _, _, _, .map g rest, s2, h1, h2 => by
    have hR : rest.extractPureMap.isSome = true := by
      unfold NTSeq.extractPureMap at h1
      cases hr : rest.extractPureMap with
      | none => simp [hr] at h1
      | some _ => rfl
    cases rest with
    | nil =>
      cases s2 with
      | nil => rfl
      | cons _ _ => simp [NTSeq.extractPureMap] at h2
      | loop _ _ => simp [NTSeq.extractPureMap] at h2
      | map f r2 =>
        have hR2 : r2.extractPureMap.isSome = true := by
          unfold NTSeq.extractPureMap at h2
          cases hr2 : r2.extractPureMap with
          | none => simp [hr2] at h2
          | some _ => rfl
        change (Option.map _ r2.extractPureMap).isSome = true
        cases hr2 : r2.extractPureMap with
        | none => rw [hr2] at hR2; cases hR2
        | some _ => rfl
    | cons _ _ => simp [NTSeq.extractPureMap] at hR
    | loop _ _ => simp [NTSeq.extractPureMap] at hR
    | map g2 r2 =>
      have ih := extractPureMap_append (.map g2 r2) s2 hR h2
      change (Option.map _ (NTSeq.append (.map g2 r2) s2).extractPureMap).isSome = true
      cases hA : (NTSeq.append (.map g2 r2) s2).extractPureMap with
      | none => rw [hA] at ih; cases ih
      | some _ => rfl

theorem option_orElse_isSome {α : Type u} (a b : Option α) :
    (a.orElse (fun _ => b)).isSome = true ↔ a.isSome = true ∨ b.isSome = true := by
  cases a <;> cases b <;> simp [Option.orElse]

theorem expandVars_terms_iff {ntSig loopSig : List Type} {r : Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat)
    (vars : List (VarProd ntSig loopSig arr r))
    (tp : TermProd ntSig loopSig arr Tok Payload r) :
    tp ∈ (DGNFNorm.expandVars nts boundIds vars).1 ↔
    ∃ vp ∈ vars, boundIds.contains vp.varId.toNat = true ∧
      ∃ tp0 ∈ (HList.lookup vp.varId nts).terms,
        tp = ⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩ := by
  induction vars with
  | nil => simp [DGNFNorm.expandVars]
  | cons vp rest ih =>
    unfold DGNFNorm.expandVars
    dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨vp', hMem, hC, tp0, hT0, hEq⟩
        exact ⟨vp', List.Mem.tail _ hMem, hC, tp0, hT0, hEq⟩
      · rintro ⟨vp', hMem, hC, tp0, hT0, hEq⟩
        cases hMem with
        | head => rw [hB] at hC; cases hC
        | tail _ hIn => exact ⟨vp', hIn, hC, tp0, hT0, hEq⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      rw [ih]
      constructor
      · rintro (⟨tp0, hT0, hEq⟩ | ⟨vp', hMem, hC, tp0, hT0, hEq⟩)
        · exact ⟨vp, List.Mem.head _, hB, tp0, hT0, hEq.symm⟩
        · exact ⟨vp', List.Mem.tail _ hMem, hC, tp0, hT0, hEq⟩
      · rintro ⟨vp', hMem, hC, tp0, hT0, hEq⟩
        cases hMem with
        | head => exact Or.inl ⟨tp0, hT0, hEq.symm⟩
        | tail _ hIn => exact Or.inr ⟨vp', hIn, hC, tp0, hT0, hEq⟩

theorem expandVars_vars_iff {ntSig loopSig : List Type} {r : Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat)
    (vars : List (VarProd ntSig loopSig arr r))
    (vp' : VarProd ntSig loopSig arr r) :
    vp' ∈ (DGNFNorm.expandVars nts boundIds vars).2.1 ↔
    (vp' ∈ vars ∧ boundIds.contains vp'.varId.toNat = false) ∨
    (∃ vp ∈ vars, boundIds.contains vp.varId.toNat = true ∧
      ∃ av ∈ (HList.lookup vp.varId nts).vars,
        vp' = ⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩) := by
  induction vars with
  | nil => simp [DGNFNorm.expandVars]
  | cons vp rest ih =>
    unfold DGNFNorm.expandVars
    dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · exact Or.inl ⟨List.Mem.head _, hB⟩
        · exact Or.inl ⟨List.Mem.tail _ hMem, hF⟩
        · exact Or.inr ⟨vp0, List.Mem.tail _ hMem, hC, av, hA, hEq⟩
      · rintro (⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · cases hMem with
          | head => exact Or.inl rfl
          | tail _ hIn => exact Or.inr (Or.inl ⟨hIn, hF⟩)
        · cases hMem with
          | head => rw [hB] at hC; cases hC
          | tail _ hIn => exact Or.inr (Or.inr ⟨vp0, hIn, hC, av, hA, hEq⟩)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      rw [ih]
      constructor
      · rintro (⟨av, hA, hEq⟩ | ⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · exact Or.inr ⟨vp, List.Mem.head _, hB, av, hA, hEq.symm⟩
        · exact Or.inl ⟨List.Mem.tail _ hMem, hF⟩
        · exact Or.inr ⟨vp0, List.Mem.tail _ hMem, hC, av, hA, hEq⟩
      · rintro (⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · cases hMem with
          | head => rw [hB] at hF; cases hF
          | tail _ hIn => exact Or.inr (Or.inl ⟨hIn, hF⟩)
        · cases hMem with
          | head => exact Or.inl ⟨av, hA, hEq.symm⟩
          | tail _ hIn => exact Or.inr (Or.inr ⟨vp0, hIn, hC, av, hA, hEq⟩)

theorem expandVars_eps_isSome_iff {ntSig loopSig : List Type} {r : Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat)
    (vars : List (VarProd ntSig loopSig arr r)) :
    (DGNFNorm.expandVars nts boundIds vars).2.2.isSome = true ↔
    ∃ vp ∈ vars, boundIds.contains vp.varId.toNat = true ∧
      (HList.lookup vp.varId nts).eps.isSome = true ∧
      vp.seq.extractPureMap.isSome = true := by
  induction vars with
  | nil => simp [DGNFNorm.expandVars]
  | cons vp rest ih =>
    unfold DGNFNorm.expandVars
    dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨vp0, hMem, hC, hE, hP⟩
        exact ⟨vp0, List.Mem.tail _ hMem, hC, hE, hP⟩
      · rintro ⟨vp0, hMem, hC, hE, hP⟩
        cases hMem with
        | head => rw [hB] at hC; cases hC
        | tail _ hIn => exact ⟨vp0, hIn, hC, hE, hP⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [option_orElse_isSome, ih]
      cases he : (HList.lookup vp.varId nts).eps with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨vp0, hMem, hC, hE, hP⟩
          exact ⟨vp0, List.Mem.tail _ hMem, hC, hE, hP⟩
        · rintro ⟨vp0, hMem, hC, hE, hP⟩
          cases hMem with
          | head => rw [he] at hE; cases hE
          | tail _ hIn => exact ⟨vp0, hIn, hC, hE, hP⟩
      | some _ =>
        cases hp : vp.seq.extractPureMap with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_or]
          constructor
          · rintro ⟨vp0, hMem, hC, hE, hP⟩
            exact ⟨vp0, List.Mem.tail _ hMem, hC, hE, hP⟩
          · rintro ⟨vp0, hMem, hC, hE, hP⟩
            cases hMem with
            | head => rw [hp] at hP; cases hP
            | tail _ hIn => exact ⟨vp0, hIn, hC, hE, hP⟩
        | some _ =>
          simp only [Option.isSome_some, true_or, true_iff]
          exact ⟨vp, List.Mem.head _, hB, by simp [he], by simp [hp]⟩

/-- The `OpenState` obtained after running `DGNFNorm.eliminatePlaceholders`. -/
def elimState (st : OpenState arr Tok Payload) (boundIds : List Nat) :
    OpenState arr Tok Payload :=
  let p := DGNFNorm.eliminatePlaceholders st.nts st.loops boundIds
  ⟨st.ntSig, st.loopSig, p.1, p.2⟩

private theorem elimState_lookup_nt (st : OpenState arr Tok Payload) (boundIds : List Nat)
    {r : Type} (nid : Idx st.ntSig r) :
    HList.lookup nid (elimState st boundIds).nts =
    DGNFNorm.substNTDef st.nts boundIds (HList.lookup nid st.nts) :=
  lookup_hlist_map (fun {x} => DGNFNorm.substNTDef st.nts boundIds (r := x)) nid st.nts

private theorem elimState_lookup_loop (st : OpenState arr Tok Payload) (boundIds : List Nat)
    {acc : Type} (lid : Idx st.loopSig acc) :
    HList.lookup lid (elimState st boundIds).loops =
    DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops) :=
  lookup_hlist_map (fun {x} => DGNFNorm.substLoopDef st.nts boundIds (acc := x)) lid st.loops

private theorem substLoopDef_eq_terms
    {ntSig loopSig : List Type} {acc : Type}
    {nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig} {boundIds : List Nat}
    {d0 d1 : OpenLoopDef ntSig loopSig arr Tok Payload acc}
    (hEq : d1 = DGNFNorm.substLoopDef nts boundIds d0)
    {tp : TermProd ntSig loopSig arr Tok Payload d1.elem}
    (hMem : tp ∈ d1.terms)
    {w1 : List Tok}
    {P : ∀ {x y : Type}, NTSeq ntSig loopSig arr x y → List Tok → Prop}
    (hP : P tp.seq w1) :
    ∃ tp' : TermProd ntSig loopSig arr Tok Payload d0.elem,
      tp' ∈ d0.terms ++ (DGNFNorm.expandVars nts boundIds d0.vars).1 ∧
      tp'.tok = tp.tok ∧ P tp'.seq w1 := by
  subst hEq
  exact ⟨tp, hMem, rfl, hP⟩

private theorem substLoopDef_eq_vars
    {ntSig loopSig : List Type} {acc : Type}
    {nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig} {boundIds : List Nat}
    {d0 d1 : OpenLoopDef ntSig loopSig arr Tok Payload acc}
    (hEq : d1 = DGNFNorm.substLoopDef nts boundIds d0)
    {vp : VarProd ntSig loopSig arr d1.elem}
    (hMem : vp ∈ d1.vars)
    {w1 w2 : List Tok}
    {PN : ∀ {r : Type}, Idx ntSig r → List Tok → Prop}
    {PS : ∀ {x y : Type}, NTSeq ntSig loopSig arr x y → List Tok → Prop}
    (hN : PN vp.varId w1) (hS : PS vp.seq w2) :
    ∃ vp' : VarProd ntSig loopSig arr d0.elem,
      vp' ∈ (DGNFNorm.expandVars nts boundIds d0.vars).2.1 ∧
      PN vp'.varId w1 ∧ PS vp'.seq w2 := by
  subst hEq
  exact ⟨vp, hMem, hN, hS⟩

private theorem substLoopDef_mk_stepTerm
    {st : OpenState arr Tok Payload} {Φ : Oracle Tok st.ntSig}
    {boundIds : List Nat} {acc : Type} {lid : Idx st.loopSig acc}
    {d1 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc}
    (hEq : HList.lookup lid (elimState st boundIds).loops = d1)
    (hSub : d1 = DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops))
    {tp : TermProd st.ntSig st.loopSig arr Tok Payload (HList.lookup lid st.loops).elem}
    (hMem : tp ∈ (HList.lookup lid st.loops).terms ++
      (DGNFNorm.expandVars st.nts boundIds (HList.lookup lid st.loops).vars).1)
    {w1 w2 : List Tok}
    (hSeq : MatchesOpen_Seq (elimState st boundIds) Φ tp.seq w1)
    (hRest : MatchesOpen_Loop (elimState st boundIds) Φ lid w2) :
    MatchesOpen_Loop (elimState st boundIds) Φ lid ((tp.tok :: w1) ++ w2) := by
  have hL : HList.lookup lid (elimState st boundIds).loops =
      DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops) := hEq.trans hSub
  have hBuild : ∀ (d : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
      HList.lookup lid (elimState st boundIds).loops = d →
      (∃ tp' : TermProd st.ntSig st.loopSig arr Tok Payload d.elem,
        tp' ∈ d.terms ∧ tp'.tok = tp.tok ∧ MatchesOpen_Seq (elimState st boundIds) Φ tp'.seq w1) →
      MatchesOpen_Loop (elimState st boundIds) Φ lid ((tp.tok :: w1) ++ w2) := by
    intro d hd ⟨tp', hM, hT, hS⟩
    subst hd; rw [← hT]; exact .stepTerm hM hS hRest
  apply hBuild _ rfl
  rw [hL]
  exact ⟨tp, hMem, rfl, hSeq⟩

private theorem substLoopDef_mk_stepVar
    {st : OpenState arr Tok Payload} {Φ : Oracle Tok st.ntSig}
    {boundIds : List Nat} {acc : Type} {lid : Idx st.loopSig acc}
    {d1 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc}
    (hEq : HList.lookup lid (elimState st boundIds).loops = d1)
    (hSub : d1 = DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops))
    {vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem}
    (hMem : vp ∈ (DGNFNorm.expandVars st.nts boundIds (HList.lookup lid st.loops).vars).2.1)
    {w1 w2 w3 : List Tok}
    (hVar : MatchesOpen_NT (elimState st boundIds) Φ vp.varId w1)
    (hSeq : MatchesOpen_Seq (elimState st boundIds) Φ vp.seq w2)
    (hRest : MatchesOpen_Loop (elimState st boundIds) Φ lid w3) :
    MatchesOpen_Loop (elimState st boundIds) Φ lid ((w1 ++ w2) ++ w3) := by
  have hL : HList.lookup lid (elimState st boundIds).loops =
      DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops) := hEq.trans hSub
  have hBuild : ∀ (d : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
      HList.lookup lid (elimState st boundIds).loops = d →
      (∃ vp' : VarProd st.ntSig st.loopSig arr d.elem,
        vp' ∈ d.vars ∧ MatchesOpen_NT (elimState st boundIds) Φ vp'.varId w1 ∧
        MatchesOpen_Seq (elimState st boundIds) Φ vp'.seq w2) →
      MatchesOpen_Loop (elimState st boundIds) Φ lid ((w1 ++ w2) ++ w3) := by
    intro d hd ⟨vp', hM, hV, hS⟩
    subst hd; exact .stepVar hM hV hS hRest
  apply hBuild _ rfl
  rw [hL]
  exact ⟨vp, hMem, hVar, hSeq⟩

/- Forward soundness of `eliminatePlaceholders`: every derivation after placeholder elimination
   lifts back to a valid derivation in the pre-elimination state (needs ZERO side conditions). -/
mutual
theorem elim_NT_to_orig
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) (boundIds : List Nat) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT (elimState st boundIds) Φ nid w →
    MatchesOpen_NT st Φ nid w
  | _, _, _, .oracle hO hw => .oracle hO hw
  | _, nid, _, .eps (e := e) hE => by
    have hLk := elimState_lookup_nt st boundIds nid
    change (HList.lookup nid (elimState st boundIds).nts).eps = some e at hE
    rw [hLk] at hE
    unfold DGNFNorm.substNTDef at hE
    dsimp only at hE
    have hSome : ((HList.lookup nid st.nts).eps.orElse
        (fun _ => (DGNFNorm.expandVars st.nts boundIds (HList.lookup nid st.nts).vars).2.2)).isSome = true := by
      rw [hE]; rfl
    rcases (option_orElse_isSome _ _).mp hSome with hOrig | hEx
    · cases he0 : (HList.lookup nid st.nts).eps with
      | none => rw [he0] at hOrig; cases hOrig
      | some e0 => exact .eps he0
    · rcases (expandVars_eps_isSome_iff st.nts boundIds _).mp hEx with ⟨vp, hMem, _, hAlpE, hPure⟩
      cases hae : (HList.lookup vp.varId st.nts).eps with
      | none => rw [hae] at hAlpE; cases hAlpE
      | some ea =>
        have hSeq : MatchesOpen_Seq st Φ vp.seq [] := (matchesOpen_seq_pureMap vp.seq hPure).mpr rfl
        exact .var hMem (.eps hae) hSeq
  | _, nid, _, .term (tp := tp) (w := w) hMem hSeq =>
    have ihSeq := elim_Seq_to_orig st Φ boundIds hSeq
    by
      have hLk := elimState_lookup_nt st boundIds nid
      change tp ∈ (HList.lookup nid (elimState st boundIds).nts).terms at hMem
      rw [hLk] at hMem
      unfold DGNFNorm.substNTDef at hMem
      dsimp only at hMem
      rcases List.mem_append.mp hMem with hOrig | hEx
      · exact .term hOrig ihSeq
      · rcases (expandVars_terms_iff st.nts boundIds _ tp).mp hEx with ⟨vp, hVp, _, tp0, hTp0, hEq⟩
        subst hEq
        rcases (matchesOpen_seq_append tp0.seq vp.seq).mp ihSeq with ⟨w1, w2, hw, hS1, hS2⟩
        rw [hw]
        exact .var hVp (.term hTp0 hS1) hS2
  | _, nid, _, .var (vp := vp') (w1 := w1) (w2 := w2) hMem hVar hSeq =>
    have ihVar := elim_NT_to_orig st Φ boundIds hVar
    have ihSeq := elim_Seq_to_orig st Φ boundIds hSeq
    by
      have hLk := elimState_lookup_nt st boundIds nid
      change vp' ∈ (HList.lookup nid (elimState st boundIds).nts).vars at hMem
      rw [hLk] at hMem
      unfold DGNFNorm.substNTDef at hMem
      dsimp only at hMem
      rcases (expandVars_vars_iff st.nts boundIds _ vp').mp hMem with
        ⟨hOrig, _⟩ | ⟨vp, hVp, _, av, hAv, hEq⟩
      · exact .var hOrig ihVar ihSeq
      · subst hEq
        rcases (matchesOpen_seq_append av.seq vp.seq).mp ihSeq with ⟨w2a, w2b, hw, hS1, hS2⟩
        rw [hw, ← List.append_assoc]
        exact .var hVp (.var hAv ihVar hS1) hS2

theorem elim_Loop_to_orig
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) (boundIds : List Nat) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop (elimState st boundIds) Φ lid w →
    MatchesOpen_Loop st Φ lid w
  | _, _, _, .nil => .nil
  | _, lid, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hMem hSeq hRest =>
    have ihSeq := elim_Seq_to_orig st Φ boundIds hSeq
    have ihRest := elim_Loop_to_orig st Φ boundIds hRest
    by
      rcases substLoopDef_eq_terms (elimState_lookup_loop st boundIds lid) hMem
          (P := fun s w => MatchesOpen_Seq st Φ s w) ihSeq with ⟨tp', hM', hTok, hS'⟩
      rw [← hTok]
      rcases List.mem_append.mp hM' with hOrig | hEx
      · exact .stepTerm hOrig hS' ihRest
      · rcases (expandVars_terms_iff st.nts boundIds _ tp').mp hEx with ⟨vp, hVp, _, tp0, hTp0, hEq⟩
        subst hEq
        rcases (matchesOpen_seq_append tp0.seq vp.seq).mp hS' with ⟨wa, wb, hw, hSa, hSb⟩
        rw [hw]
        exact .stepVar hVp (.term hTp0 hSa) hSb ihRest
  | _, lid, _, .stepVar (vp := vp') (w1 := w1) (w2 := w2) (w3 := w3) hMem hVar hSeq hRest =>
    have ihVar := elim_NT_to_orig st Φ boundIds hVar
    have ihSeq := elim_Seq_to_orig st Φ boundIds hSeq
    have ihRest := elim_Loop_to_orig st Φ boundIds hRest
    by
      rcases substLoopDef_eq_vars (elimState_lookup_loop st boundIds lid) hMem
          (PN := fun nid w => MatchesOpen_NT st Φ nid w)
          (PS := fun s w => MatchesOpen_Seq st Φ s w) ihVar ihSeq with ⟨vp0, hM', hV', hS'⟩
      rcases (expandVars_vars_iff st.nts boundIds _ vp0).mp hM' with
        ⟨hOrig, _⟩ | ⟨vp, hVp, _, av, hAv, hEq⟩
      · exact .stepVar hOrig hV' hS' ihRest
      · subst hEq
        rcases (matchesOpen_seq_append av.seq vp.seq).mp hS' with ⟨wa, wb, hw, hSa, hSb⟩
        rw [hw, ← List.append_assoc]
        exact .stepVar hVp (.var hAv hV' hSa) hSb ihRest

theorem elim_Seq_to_orig
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) (boundIds : List Nat) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq (elimState st boundIds) Φ s w →
    MatchesOpen_Seq st Φ s w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h => .map (elim_Seq_to_orig st Φ boundIds h)
  | _, _, _, _, .cons hN hR =>
      .cons (elim_NT_to_orig st Φ boundIds hN) (elim_Seq_to_orig st Φ boundIds hR)
  | _, _, _, _, .loop hL hR =>
      .loop (elim_Loop_to_orig st Φ boundIds hL) (elim_Seq_to_orig st Φ boundIds hR)
end

/- Backward completeness of `eliminatePlaceholders`: under the separability invariant
   (`hNTEpsPure`, `hLoopNoEps`) and `hOracleNone` on eliminated placeholders, every derivation
   in `st` translates to `elimState st boundIds`. -/
mutual
theorem orig_NT_to_elim
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) (boundIds : List Nat)
    (hOracleNone : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → Φ i = none)
    (hNTEpsPure : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup nid st.nts).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true)
    (hLoopNoEps : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps = none) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT st Φ nid w →
    MatchesOpen_NT (elimState st boundIds) Φ nid w
  | _, _, _, .oracle hO hw => .oracle hO hw
  | _, nid, _, .eps (e := e) hE => by
    have hE' : (HList.lookup nid (elimState st boundIds).nts).eps = some e := by
      rw [elimState_lookup_nt]; unfold DGNFNorm.substNTDef; dsimp only; simp [hE, Option.orElse]
    exact .eps hE'
  | _, nid, _, .term (tp := tp) hMem hSeq =>
    have ihSeq := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hSeq
    by
      have hMem' : tp ∈ (HList.lookup nid (elimState st boundIds).nts).terms := by
        rw [elimState_lookup_nt]; unfold DGNFNorm.substNTDef; dsimp only
        exact List.mem_append_left _ hMem
      exact .term hMem' ihSeq
  | _, nid, _, .var (vp := vp) (w1 := w1) (w2 := w2) hMem hVar hSeq =>
    have ihSeq := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hSeq
    if hB : boundIds.contains vp.varId.toNat = true then
      match hVar with
      | .oracle hO _ => by rw [hOracleNone vp.varId hB] at hO; cases hO
      | .eps (e := e0) hE0 => by
        have hPure := hNTEpsPure nid vp hMem hB (by simp [hE0])
        have hw2 : w2 = [] := (matchesOpen_seq_pureMap vp.seq hPure).mp hSeq
        subst hw2
        have hExE : (DGNFNorm.expandVars st.nts boundIds (HList.lookup nid st.nts).vars).2.2.isSome = true :=
          (expandVars_eps_isSome_iff st.nts boundIds _).mpr ⟨vp, hMem, hB, by simp [hE0], hPure⟩
        have hEpsSome : (HList.lookup nid (elimState st boundIds).nts).eps.isSome = true := by
          rw [elimState_lookup_nt]; unfold DGNFNorm.substNTDef; dsimp only
          exact (option_orElse_isSome _ _).mpr (Or.inr hExE)
        cases hFinal : (HList.lookup nid (elimState st boundIds).nts).eps with
        | none => rw [hFinal] at hEpsSome; cases hEpsSome
        | some eF => exact .eps hFinal
      | .term (tp := tp0) hM0 hS0 =>
        have ihS0 := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hS0
        by
          have hApp := (matchesOpen_seq_append (st := elimState st boundIds) (Φ := Φ) tp0.seq vp.seq).mpr ⟨_, w2, rfl, ihS0, ihSeq⟩
          have hMem' : (⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩ :
              TermProd st.ntSig st.loopSig arr Tok Payload _) ∈
              (HList.lookup nid (elimState st boundIds).nts).terms := by
            rw [elimState_lookup_nt]; unfold DGNFNorm.substNTDef; dsimp only
            exact List.mem_append_right _ ((expandVars_terms_iff st.nts boundIds _ _).mpr
              ⟨vp, hMem, hB, tp0, hM0, rfl⟩)
          exact MatchesOpen_NT.term (st := elimState st boundIds) (nid := nid)
            (tp := ⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩) hMem' hApp
      | .var (vp := av) hM0 hV0 hS0 =>
        have ihV0 := orig_NT_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hV0
        have ihS0 := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hS0
        by
          have hApp := (matchesOpen_seq_append (st := elimState st boundIds) (Φ := Φ) av.seq vp.seq).mpr ⟨_, w2, rfl, ihS0, ihSeq⟩
          have hMem' : (⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩ :
              VarProd st.ntSig st.loopSig arr _) ∈
              (HList.lookup nid (elimState st boundIds).nts).vars := by
            rw [elimState_lookup_nt]; unfold DGNFNorm.substNTDef; dsimp only
            exact (expandVars_vars_iff st.nts boundIds _ _).mpr
              (Or.inr ⟨vp, hMem, hB, av, hM0, rfl⟩)
          rw [List.append_assoc]
          exact .var hMem' ihV0 hApp
    else
      have ihVar := orig_NT_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hVar
      by
        have hF : boundIds.contains vp.varId.toNat = false := by
          cases h : boundIds.contains vp.varId.toNat <;> simp_all
        have hMem' : vp ∈ (HList.lookup nid (elimState st boundIds).nts).vars := by
          rw [elimState_lookup_nt]; unfold DGNFNorm.substNTDef; dsimp only
          exact (expandVars_vars_iff st.nts boundIds _ _).mpr (Or.inl ⟨hMem, hF⟩)
        exact .var hMem' ihVar ihSeq

theorem orig_Loop_to_elim
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) (boundIds : List Nat)
    (hOracleNone : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → Φ i = none)
    (hNTEpsPure : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup nid st.nts).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true)
    (hLoopNoEps : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps = none) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop st Φ lid w →
    MatchesOpen_Loop (elimState st boundIds) Φ lid w
  | _, _, _, .nil => .nil
  | _, lid, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hMem hSeq hRest =>
    have ihSeq := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hSeq
    have ihRest := orig_Loop_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hRest
    substLoopDef_mk_stepTerm (elimState_lookup_loop st boundIds lid) rfl
      (List.mem_append_left _ hMem) ihSeq ihRest
  | _, lid, _, .stepVar (vp := vp) (w1 := w1) (w2 := w2) (w3 := w3) hMem hVar hSeq hRest =>
    have ihSeq := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hSeq
    have ihRest := orig_Loop_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hRest
    if hB : boundIds.contains vp.varId.toNat = true then
      match hVar with
      | .oracle hO _ => by rw [hOracleNone vp.varId hB] at hO; cases hO
      | .eps hE0 => by rw [hLoopNoEps lid vp hMem hB] at hE0; cases hE0
      | .term (tp := tp0) hM0 hS0 =>
        have ihS0 := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hS0
        by
          have hApp := (matchesOpen_seq_append (st := elimState st boundIds) (Φ := Φ) tp0.seq vp.seq).mpr ⟨_, w2, rfl, ihS0, ihSeq⟩
          exact substLoopDef_mk_stepTerm (elimState_lookup_loop st boundIds lid) rfl
            (List.mem_append_right _ ((expandVars_terms_iff st.nts boundIds _ _).mpr
              ⟨vp, hMem, hB, tp0, hM0, rfl⟩)) hApp ihRest
      | .var (vp := av) hM0 hV0 hS0 =>
        have ihV0 := orig_NT_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hV0
        have ihS0 := orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hS0
        by
          have hApp := (matchesOpen_seq_append (st := elimState st boundIds) (Φ := Φ) av.seq vp.seq).mpr ⟨_, w2, rfl, ihS0, ihSeq⟩
          have hGoal := substLoopDef_mk_stepVar (elimState_lookup_loop st boundIds lid) rfl
            ((expandVars_vars_iff st.nts boundIds _ _).mpr (Or.inr ⟨vp, hMem, hB, av, hM0, rfl⟩))
            ihV0 hApp ihRest
          simpa [List.append_assoc] using hGoal
    else
      have ihVar := orig_NT_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hVar
      by
        have hF : boundIds.contains vp.varId.toNat = false := by
          cases h : boundIds.contains vp.varId.toNat <;> simp_all
        exact substLoopDef_mk_stepVar (elimState_lookup_loop st boundIds lid) rfl
          ((expandVars_vars_iff st.nts boundIds _ _).mpr (Or.inl ⟨hMem, hF⟩))
          ihVar ihSeq ihRest

theorem orig_Seq_to_elim
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) (boundIds : List Nat)
    (hOracleNone : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → Φ i = none)
    (hNTEpsPure : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup nid st.nts).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true)
    (hLoopNoEps : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps = none) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq st Φ s w →
    MatchesOpen_Seq (elimState st boundIds) Φ s w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h =>
      .map (orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps h)
  | _, _, _, _, .cons hN hR =>
      .cons (orig_NT_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hN)
        (orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hR)
  | _, _, _, _, .loop hL hR =>
      .loop (orig_Loop_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hL)
        (orig_Seq_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps hR)
end

/-- Full bidirectional soundness of `DGNFNorm.eliminatePlaceholders`. -/
theorem eliminatePlaceholders_NT_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) (boundIds : List Nat)
    (hOracleNone : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → Φ i = none)
    (hNTEpsPure : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup nid st.nts).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true)
    (hLoopNoEps : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps = none)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (elimState st boundIds) Φ nid w ↔ MatchesOpen_NT st Φ nid w :=
  ⟨elim_NT_to_orig st Φ boundIds,
   orig_NT_to_elim st Φ boundIds hOracleNone hNTEpsPure hLoopNoEps⟩

end ElimSection

-- ---------------------------------------------------------------------------
-- 4. Index Shifting, `allocPlaceholders`, and `copyRecDefs` Fixed-Point Soundness
-- ---------------------------------------------------------------------------

section RecFixSection
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

theorem idx_toNat_eq :
    {sig : List Type} → {α β : Type} → (i : Idx sig α) → (j : Idx sig β) →
    i.toNat = j.toNat → ∃ eq : α = β, eq ▸ i = j
  | _ :: _, _, _, .here, .here, _ => ⟨rfl, rfl⟩
  | _ :: _, _, _, .here, .there _, h => by cases h
  | _ :: _, _, _, .there _, .here, h => by cases h
  | _ :: _, _, _, .there i', .there j', h => by
    rcases idx_toNat_eq i' j' (Nat.succ.inj h) with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem idx_toNat_inj {sig : List Type} {α : Type} {i j : Idx sig α}
    (h : i.toNat = j.toNat) : i = j := by
  rcases idx_toNat_eq i j h with ⟨eq, hEq⟩
  cases eq
  exact hEq

theorem lookup_hupdate_same {f : Type → Type u} :
    {sig : List Type} → {α : Type} → (i : Idx sig α) → (v : f α) → (xs : HList f sig) →
    HList.lookup i (DGNFNorm.hupdate i v xs) = v
  | _ :: _, _, .here, _, .cons _ _ => rfl
  | _ :: _, _, .there i', v, .cons _ rest => lookup_hupdate_same i' v rest

theorem lookup_hupdate_ne {f : Type → Type u} :
    {sig : List Type} → {α β : Type} → (i : Idx sig α) → (j : Idx sig β) →
    i.toNat ≠ j.toNat → (v : f α) → (xs : HList f sig) →
    HList.lookup j (DGNFNorm.hupdate i v xs) = HList.lookup j xs
  | _ :: _, _, _, .here, .here, hNe, _, .cons _ _ => absurd rfl hNe
  | _ :: _, _, _, .here, .there _, _, _, .cons _ _ => rfl
  | _ :: _, _, _, .there _, .here, _, _, .cons _ _ => rfl
  | _ :: _, _, _, .there i', .there j', hNe, v, .cons _ rest =>
    lookup_hupdate_ne i' j' (fun h => hNe (congrArg Nat.succ h)) v rest

/-- A renaming `r : Ren sig1 sig2` shifts every index's `toNat` by a fixed offset `k`. -/
def ShiftRen (k : Nat) (r : Ren sig1 sig2) : Prop :=
  ∀ {α : Type} (i : Idx sig1 α), (r i).toNat = i.toNat + k

theorem shiftRen_id : ShiftRen 0 (Ren.id (ctx := sig)) := by
  intro _ i; simp [Ren.id]

theorem shiftRen_weaken : ShiftRen 1 (Ren.weaken (α := α) (ctx := sig)) := by
  intro _ i; rfl

theorem shiftRen_comp {k1 k2 : Nat} {r1 : Ren s1 s2} {r2 : Ren s2 s3}
    (h1 : ShiftRen k1 r1) (h2 : ShiftRen k2 r2) : ShiftRen (k1 + k2) (Ren.comp r2 r1) := by
  intro _ i
  change (r2 (r1 i)).toNat = i.toNat + (k1 + k2)
  rw [h2 (r1 i), h1 i, Nat.add_assoc]

theorem shiftRen_inj {k : Nat} {r : Ren s1 s2} (hr : ShiftRen k r)
    {α β : Type} {i : Idx s1 α} {j : Idx s1 β} (h : (r i).toNat = (r j).toNat) :
    i.toNat = j.toNat := by
  rw [hr i, hr j] at h
  exact Nat.add_right_cancel h

theorem mem_collectIds_iff {sig : List Type} :
    {recs : List Type} → (alphas : HList (Idx sig) recs) → (n : Nat) →
    (DGNFNorm.collectIds alphas).contains n = true ↔
    ∃ (α : Type) (i : Idx recs α), (HList.lookup i alphas).toNat = n
  | [], .nil, _ => by
    simp only [DGNFNorm.collectIds, List.contains_nil, Bool.false_eq_true, false_iff, not_exists]
    intro _ i; cases i
  | α :: rest, .cons a as_, n => by
    simp only [DGNFNorm.collectIds, List.contains_cons, Bool.or_eq_true, beq_iff_eq]
    rw [mem_collectIds_iff as_ n]
    constructor
    · rintro (rfl | ⟨β, i, h⟩)
      · exact ⟨α, .here, rfl⟩
      · exact ⟨β, .there i, h⟩
    · rintro ⟨β, i, h⟩
      cases i with
      | here => exact Or.inl h.symm
      | there i' => exact Or.inr ⟨β, i', h⟩

theorem lookup_toFixEnv {sig : List Type} :
    {recs : List Type} → (alphas : HList (Idx sig) recs) →
    {α : Type} → (i : Idx recs α) →
    HList.lookup i (DGNFNorm.toFixEnv alphas) = .envFix (HList.lookup i alphas)
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ rest, _, .there i' => lookup_toFixEnv rest i'

/-- Split any index `idx : Idx (xs ++ ys) α` into `Sum (Idx xs α) (Idx ys α)`. -/
def idxSplit : {xs ys : List Type} → {α : Type} → Idx (xs ++ ys) α → Idx xs α ⊕ Idx ys α
  | [], _, _, idx => .inr idx
  | _ :: _, _, _, .here => .inl .here
  | _ :: _, _, _, .there idx' =>
    match idxSplit idx' with
    | .inl i => .inl (.there i)
    | .inr j => .inr j

theorem lookup_append_inl {g : Type → Type u} :
    {xs ys : List Type} → {α : Type} → (idx : Idx (xs ++ ys) α) → {i : Idx xs α} →
    idxSplit idx = .inl i → (a : HList g xs) → (b : HList g ys) →
    HList.lookup idx (HList.append a b) = HList.lookup i a
  | [], _, _, _, _, h, _, _ => by cases h
  | _ :: _, _, _, .here, _, h, .cons _ _, _ => by cases h; rfl
  | _ :: xs, ys, _, .there idx', _, h, .cons _ as_, b => by
    simp only [idxSplit] at h
    cases hS : idxSplit idx' with
    | inl i' =>
      rw [hS] at h; cases h
      exact lookup_append_inl idx' hS as_ b
    | inr _ => rw [hS] at h; cases h

theorem lookup_append_inr {g : Type → Type u} :
    {xs ys : List Type} → {α : Type} → (idx : Idx (xs ++ ys) α) → {j : Idx ys α} →
    idxSplit idx = .inr j → (a : HList g xs) → (b : HList g ys) →
    HList.lookup idx (HList.append a b) = HList.lookup j b
  | [], _, _, _, _, h, .nil, _ => by cases h; rfl
  | _ :: _, _, _, .here, _, h, .cons _ _, _ => by cases h
  | _ :: xs, ys, _, .there idx', _, h, .cons _ as_, b => by
    simp only [idxSplit] at h
    cases hS : idxSplit idx' with
    | inl _ => rw [hS] at h; cases h
    | inr j' =>
      rw [hS] at h; cases h
      exact lookup_append_inr idx' hS as_ b

/- Generalized `freshNT` preservation for ANY oracle `Φ'` extending `Φ` on `.there`
   (even when `Φ' .here = some L`!). -/
mutual
private theorem freshNT_NT_back_any_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (α :: st.ntSig))
    (hΦ : ∀ {r} (i : Idx st.ntSig r), Φ' (.there i) = Φ i) :
    {r : Type} → {nid' : Idx (DGNFNorm.freshNT st defNT).st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st Φ' nid' w →
    ∀ (nid : Idx st.ntSig r), nid' = .there nid → MatchesOpen_NT st Φ nid w
  | _, _, _, .oracle hO hw => fun nid hEq => by
    subst hEq; rw [hΦ nid] at hO; exact .oracle hO hw
  | _, _, _, .eps hE => fun nid hEq => by
    subst hEq
    change (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).eps = some _ at hE
    rw [lookup_hlist_map] at hE
    exact .eps hE
  | _, _, _, .term (tp := tp) hMem hSeq =>
    have ihSeq := freshNT_Seq_back_any_aux st Φ defNT Φ' hΦ hSeq
    fun nid hEq => by
      subst hEq
      change tp ∈ (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).terms at hMem
      rw [lookup_hlist_map] at hMem
      rcases List.mem_map.mp hMem with ⟨tp0, hM0, hTpEq⟩
      subst hTpEq
      exact .term hM0 (ihSeq tp0.seq rfl)
  | _, _, _, .var (vp := vp) hMem hVar hSeq =>
    have ihVar := freshNT_NT_back_any_aux st Φ defNT Φ' hΦ hVar
    have ihSeq := freshNT_Seq_back_any_aux st Φ defNT Φ' hΦ hSeq
    fun nid hEq => by
      subst hEq
      change vp ∈ (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).vars at hMem
      rw [lookup_hlist_map] at hMem
      rcases List.mem_map.mp hMem with ⟨vp0, hM0, hVpEq⟩
      subst hVpEq
      exact .var hM0 (ihVar vp0.varId rfl) (ihSeq vp0.seq rfl)

private theorem freshNT_Loop_back_any_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (α :: st.ntSig))
    (hΦ : ∀ {r} (i : Idx st.ntSig r), Φ' (.there i) = Φ i) :
    {acc : Type} → {lid : Idx (DGNFNorm.freshNT st defNT).st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop (DGNFNorm.freshNT st defNT).st Φ' lid w →
    MatchesOpen_Loop st Φ lid w
  | _, _, _, .nil => .nil
  | _, lid, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hMem hSeq hRest =>
    have ihSeq := freshNT_Seq_back_any_aux st Φ defNT Φ' hΦ hSeq
    have ihRest := freshNT_Loop_back_any_aux st Φ defNT Φ' hΦ hRest
    by
      have hLk : HList.lookup lid (DGNFNorm.freshNT st defNT).st.loops =
          (HList.lookup lid st.loops).rename Ren.weaken Ren.id :=
        lookup_hlist_map (OpenLoopDef.rename Ren.weaken Ren.id) lid st.loops
      rcases openLoopDef_eq_terms hLk hMem
          (P := fun {x y} s' w => ∀ (s : NTSeq st.ntSig st.loopSig arr x y),
            s' = s.rename Ren.weaken Ren.id → MatchesOpen_Seq st Φ s w) ihSeq with
        ⟨tp0, hM0, hT0, hS0⟩
      rw [← hT0]
      exact .stepTerm hM0 (hS0 tp0.seq rfl) ihRest
  | _, lid, _, .stepVar (vp := vp) (w1 := w1) (w2 := w2) (w3 := w3) hMem hVar hSeq hRest =>
    have ihVar := freshNT_NT_back_any_aux st Φ defNT Φ' hΦ hVar
    have ihSeq := freshNT_Seq_back_any_aux st Φ defNT Φ' hΦ hSeq
    have ihRest := freshNT_Loop_back_any_aux st Φ defNT Φ' hΦ hRest
    by
      have hLk : HList.lookup lid (DGNFNorm.freshNT st defNT).st.loops =
          (HList.lookup lid st.loops).rename Ren.weaken Ren.id :=
        lookup_hlist_map (OpenLoopDef.rename Ren.weaken Ren.id) lid st.loops
      rcases openLoopDef_eq_vars hLk hMem
          (PN := fun {r} nid' w => ∀ (nid : Idx st.ntSig r), nid' = .there nid → MatchesOpen_NT st Φ nid w)
          (PS := fun {x y} s' w => ∀ (s : NTSeq st.ntSig st.loopSig arr x y),
            s' = s.rename Ren.weaken Ren.id → MatchesOpen_Seq st Φ s w) ihVar ihSeq with
        ⟨vp0, hM0, hV0, hS0⟩
      exact .stepVar hM0 (hV0 vp0.varId rfl) (hS0 vp0.seq rfl) ihRest

private theorem freshNT_Seq_back_any_aux
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (α :: st.ntSig))
    (hΦ : ∀ {r} (i : Idx st.ntSig r), Φ' (.there i) = Φ i) :
    {x y : Type} → {s' : NTSeq (DGNFNorm.freshNT st defNT).st.ntSig (DGNFNorm.freshNT st defNT).st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq (DGNFNorm.freshNT st defNT).st Φ' s' w →
    ∀ (s : NTSeq st.ntSig st.loopSig arr x y), s' = s.rename Ren.weaken Ren.id →
    MatchesOpen_Seq st Φ s w
  | _, _, _, _, .nil => fun s hEq => by
    cases s with
    | nil => exact .nil
    | cons _ _ => simp [NTSeq.rename] at hEq
    | map _ _ => simp [NTSeq.rename] at hEq
    | loop _ _ => simp [NTSeq.rename] at hEq
  | _, _, _, _, .map h =>
    have ih := freshNT_Seq_back_any_aux st Φ defNT Φ' hΦ h
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | cons _ _ => simp [NTSeq.rename] at hEq
      | loop _ _ => simp [NTSeq.rename] at hEq
      | map _ rest => cases hEq; exact .map (ih rest rfl)
  | _, _, _, _, .cons hN hR =>
    have ihN := freshNT_NT_back_any_aux st Φ defNT Φ' hΦ hN
    have ihR := freshNT_Seq_back_any_aux st Φ defNT Φ' hΦ hR
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | map _ _ => simp [NTSeq.rename] at hEq
      | loop _ _ => simp [NTSeq.rename] at hEq
      | cons nid rest => cases hEq; exact .cons (ihN nid rfl) (ihR rest rfl)
  | _, _, _, _, .loop hL hR =>
    have ihL := freshNT_Loop_back_any_aux st Φ defNT Φ' hΦ hL
    have ihR := freshNT_Seq_back_any_aux st Φ defNT Φ' hΦ hR
    fun s hEq => by
      cases s with
      | nil => simp [NTSeq.rename] at hEq
      | map _ _ => simp [NTSeq.rename] at hEq
      | cons _ _ => simp [NTSeq.rename] at hEq
      | loop _ rest => cases hEq; exact .loop ihL (ihR rest rfl)
end

theorem freshNT_NT_iff_any
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (α :: st.ntSig))
    (hΦ : ∀ {r} (i : Idx st.ntSig r), Φ' (.there i) = Φ i)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st Φ' (.there nid) w ↔
    MatchesOpen_NT st Φ nid w :=
  ⟨fun h => freshNT_NT_back_any_aux st Φ defNT Φ' hΦ h nid rfl,
   matchesOpen_NT_sim (st1 := st) (st2 := (DGNFNorm.freshNT st defNT).st)
     (Φ1 := Φ) (Φ2 := Φ') Ren.weaken Ren.id
     (fun i L w hO hw => .oracle (by change Φ' (.there i) = some L; rw [hΦ i]; exact hO) hw)
     (fun i => lookup_hlist_map _ i st.nts)
     (fun l => lookup_hlist_map _ l st.loops)⟩

theorem openNTDef_rename_empty {ntSig ntSig' loopSig loopSig' : List Type}
    (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig') {r : Type} :
    (OpenNTDef.empty (arr := arr) (Tok := Tok) (Payload := Payload) (r := r)).rename rNT rLoop =
    OpenNTDef.empty := rfl

-- Properties of `allocPlaceholders`
theorem allocPlaceholders_shift (st : OpenState arr Tok Payload) :
    (recs : List Type) → ShiftRen recs.length (DGNFNorm.allocPlaceholders st recs).ren
  | [] => shiftRen_id
  | α :: rest => by
    intro i
    simp only [DGNFNorm.allocPlaceholders, Ren.comp]
    have ih : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [ih ((DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).ren i)]
    change (i.toNat + 1) + rest.length = i.toNat + (rest.length + 1)
    omega

theorem allocPlaceholders_val_lt (st : OpenState arr Tok Payload) :
    (recs : List Type) → {α : Type} → (i : Idx recs α) →
    (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val).toNat < recs.length
  | α :: rest, _, .here => by
    simp only [DGNFNorm.allocPlaceholders, HList.lookup]
    have hSh : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [hSh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val]
    change 0 + rest.length < rest.length + 1
    omega
  | α :: rest, _, .there i' => by
    simp only [DGNFNorm.allocPlaceholders, HList.lookup]
    have ih := allocPlaceholders_val_lt (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest i'
    exact Nat.lt_succ_of_lt ih

theorem allocPlaceholders_val_inj (st : OpenState arr Tok Payload) :
    (recs : List Type) → {α β : Type} → (i : Idx recs α) → (j : Idx recs β) →
    (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val).toNat =
    (HList.lookup j (DGNFNorm.allocPlaceholders st recs).val).toNat →
    i.toNat = j.toNat
  | _ :: _, _, _, .here, .here, _ => rfl
  | α :: rest, _, _, .here, .there j', h => by
    simp only [DGNFNorm.allocPlaceholders, HList.lookup] at h
    have hSh : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [hSh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val] at h
    have hVal0 : (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val.toNat = 0 := rfl
    rw [hVal0, Nat.zero_add] at h
    have hLt := allocPlaceholders_val_lt (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest j'
    omega
  | α :: rest, _, _, .there i', .here, h => by
    simp only [DGNFNorm.allocPlaceholders, HList.lookup] at h
    have hSh : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [hSh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val] at h
    have hVal0 : (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val.toNat = 0 := rfl
    rw [hVal0, Nat.zero_add] at h
    have hLt := allocPlaceholders_val_lt (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest i'
    omega
  | α :: rest, _, _, .there i', .there j', h => by
    simp only [DGNFNorm.allocPlaceholders, HList.lookup] at h
    exact congrArg Nat.succ (allocPlaceholders_val_inj (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest i' j' h)

theorem allocPlaceholders_old_empty (st : OpenState arr Tok Payload) :
    (recs : List Type) → {r : Type} → (nid : Idx st.ntSig r) →
    HList.lookup nid st.nts = OpenNTDef.empty →
    HList.lookup ((DGNFNorm.allocPlaceholders st recs).ren nid)
      (DGNFNorm.allocPlaceholders st recs).st.nts = OpenNTDef.empty
  | [], _, _, hE => hE
  | α :: rest, _, nid, hE => by
    simp only [DGNFNorm.allocPlaceholders, Ren.comp]
    apply allocPlaceholders_old_empty (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest (.there nid)
    change HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts) = OpenNTDef.empty
    rw [lookup_hlist_map, hE]
    rfl

theorem allocPlaceholders_val_empty (st : OpenState arr Tok Payload) :
    (recs : List Type) → {α : Type} → (i : Idx recs α) →
    HList.lookup (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val)
      (DGNFNorm.allocPlaceholders st recs).st.nts = OpenNTDef.empty
  | α :: rest, _, .here => by
    simp only [DGNFNorm.allocPlaceholders, HList.lookup]
    exact allocPlaceholders_old_empty (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest .here rfl
  | α :: rest, _, .there i' => by
    simp only [DGNFNorm.allocPlaceholders, HList.lookup]
    exact allocPlaceholders_val_empty (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest i'

theorem allocPlaceholders_old_nt_iff (st : OpenState arr Tok Payload) :
    (recs : List Type) →
    (Φ : Oracle Tok st.ntSig) →
    (Φ' : Oracle Tok (DGNFNorm.allocPlaceholders st recs).st.ntSig) →
    (∀ {r} (nid : Idx st.ntSig r), Φ' ((DGNFNorm.allocPlaceholders st recs).ren nid) = Φ nid) →
    {r : Type} → (nid : Idx st.ntSig r) → (w : List Tok) →
    MatchesOpen_NT (DGNFNorm.allocPlaceholders st recs).st Φ'
      ((DGNFNorm.allocPlaceholders st recs).ren nid) w ↔
    MatchesOpen_NT st Φ nid w
  | [], Φ, Φ', hΦ, _, nid, w => by
    have hEq : (fun {r} (i : Idx st.ntSig r) => Φ' i) = (fun {r} (i : Idx st.ntSig r) => Φ i) := by
      funext r i; exact hΦ i
    change MatchesOpen_NT st Φ' nid w ↔ MatchesOpen_NT st Φ nid w
    rw [hEq]
  | α :: rest, Φ, Φ', hΦ, _, nid, w => by
    simp only [DGNFNorm.allocPlaceholders, Ren.comp] at Φ' hΦ ⊢
    let s1 := DGNFNorm.freshNT st (OpenNTDef.empty (r := α))
    let Φ1 : Oracle Tok s1.st.ntSig :=
      fun {r'} i => Φ' ((DGNFNorm.allocPlaceholders s1.st rest).ren i)
    have h1 := allocPlaceholders_old_nt_iff s1.st rest Φ1 Φ' (fun _ => rfl) (.there nid) w
    have h2 := freshNT_NT_iff_any st Φ (OpenNTDef.empty (r := α)) Φ1 (fun i => hΦ i) nid w
    exact h1.trans h2

-- Lookup theorems for `copyRecDefs`
theorem copyRecDefs_lookup_other {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig) :
    {recs : List Type} →
    (alphas bodyIds : HList (Idx ntSig) recs) →
    {r : Type} → (nid : Idx ntSig r) →
    (DGNFNorm.collectIds alphas).contains nid.toNat = false →
    HList.lookup nid (DGNFNorm.copyRecDefs nts alphas bodyIds) = HList.lookup nid nts
  | [], .nil, .nil, _, _, _ => rfl
  | _ :: _, .cons alpha alphas, .cons bodyId bodyIds, _, nid, hNot => by
    simp only [DGNFNorm.collectIds, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNot
    simp only [DGNFNorm.copyRecDefs]
    rw [copyRecDefs_lookup_other _ alphas bodyIds nid hNot.2]
    exact lookup_hupdate_ne alpha nid (fun h => hNot.1 h.symm) _ nts

theorem copyRecDefs_lookup_alpha {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig) :
    {recs : List Type} →
    (alphas bodyIds : HList (Idx ntSig) recs) →
    (∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat) →
    (∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat) →
    {α : Type} → (i : Idx recs α) →
    HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs nts alphas bodyIds) =
    HList.lookup (HList.lookup i bodyIds) nts
  | _ :: _, .cons alpha alphas, .cons bodyId bodyIds, hDist, hDisj, _, .here => by
    simp only [DGNFNorm.copyRecDefs, HList.lookup]
    have hNotIn : (DGNFNorm.collectIds alphas).contains alpha.toNat = false := by
      cases h : (DGNFNorm.collectIds alphas).contains alpha.toNat with
      | false => rfl
      | true =>
        rcases (mem_collectIds_iff alphas alpha.toNat).mp h with ⟨β, j, hj⟩
        have hEq := hDist (.there j) .here hj
        cases hEq
    rw [copyRecDefs_lookup_other _ alphas bodyIds alpha hNotIn]
    exact lookup_hupdate_same alpha _ nts
  | _ :: _, .cons alpha alphas, .cons bodyId bodyIds, hDist, hDisj, _, .there i' => by
    simp only [DGNFNorm.copyRecDefs, HList.lookup]
    have hDist' : ∀ {α β} (i : Idx _ α) (j : Idx _ β),
        (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat :=
      fun i j h => Nat.succ.inj (hDist (.there i) (.there j) h)
    have hDisj' : ∀ {α β} (i : Idx _ α) (j : Idx _ β),
        (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat :=
      fun i j => hDisj (.there i) (.there j)
    rw [copyRecDefs_lookup_alpha _ alphas bodyIds hDist' hDisj' i']
    exact lookup_hupdate_ne alpha (HList.lookup i' bodyIds) (hDisj .here (.there i')) _ nts

/-- The `OpenState` obtained after running `DGNFNorm.copyRecDefs`. -/
def copiedState (st : OpenState arr Tok Payload) {recs : List Type}
    (alphas bodyIds : HList (Idx st.ntSig) recs) : OpenState arr Tok Payload :=
  ⟨st.ntSig, st.loopSig, DGNFNorm.copyRecDefs st.nts alphas bodyIds, st.loops⟩

/-- Override oracle `Φ` on every placeholder `alphas_i` with `some (Ls i)`. -/
def oracleOverride {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    {recs : List Type} → HList (Idx ntSig) recs →
    (∀ {α}, Idx recs α → TokLang Tok) →
    {r : Type} → Idx ntSig r → Option (TokLang Tok)
  | [], .nil, _, _, nid => Φ nid
  | _ :: _, .cons a rest, Ls, _, nid =>
    if nid.toNat = a.toNat then some (Ls .here)
    else oracleOverride Φ rest (fun j => Ls (.there j)) nid

theorem oracleOverride_other {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    {recs : List Type} → (alphas : HList (Idx ntSig) recs) →
    (Ls : ∀ {α}, Idx recs α → TokLang Tok) →
    {r : Type} → (nid : Idx ntSig r) →
    (DGNFNorm.collectIds alphas).contains nid.toNat = false →
    oracleOverride Φ alphas Ls nid = Φ nid
  | [], .nil, _, _, _, _ => rfl
  | _ :: _, .cons a rest, Ls, _, nid, hNot => by
    simp only [DGNFNorm.collectIds, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNot
    simp only [oracleOverride, hNot.1, ↓reduceIte]
    exact oracleOverride_other Φ rest (fun j => Ls (.there j)) nid hNot.2

theorem oracleOverride_alpha {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    {recs : List Type} → (alphas : HList (Idx ntSig) recs) →
    (Ls : ∀ {α}, Idx recs α → TokLang Tok) →
    (∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat) →
    {α : Type} → (i : Idx recs α) →
    oracleOverride Φ alphas Ls (HList.lookup i alphas) = some (Ls i)
  | _ :: _, .cons a _, _, _, _, .here => by
    simp only [oracleOverride, HList.lookup, ↓reduceIte]
  | _ :: _, .cons a rest, Ls, hDist, _, .there i' => by
    have hNe : (HList.lookup i' rest).toNat ≠ a.toNat := by
      intro hEq
      have h0 := hDist (.there i') .here hEq
      cases h0
    simp only [oracleOverride, HList.lookup, hNe, ↓reduceIte]
    exact oracleOverride_alpha Φ rest (fun j => Ls (.there j))
      (fun i j h => Nat.succ.inj (hDist (.there i) (.there j) h)) i'

/- Oracle monotonicity: pointwise larger oracle yields larger open semantics. -/
mutual
theorem matchesOpen_NT_oracle_mono
    (st : OpenState arr Tok Payload) {Φ1 Φ2 : Oracle Tok st.ntSig}
    (hLe : ∀ {r} (nid : Idx st.ntSig r) L w, Φ1 nid = some L → L w →
      ∃ L2, Φ2 nid = some L2 ∧ L2 w) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT st Φ1 nid w → MatchesOpen_NT st Φ2 nid w
  | _, nid, _, .oracle hO hw => by
    rcases hLe nid _ _ hO hw with ⟨L2, hO2, hw2⟩
    exact .oracle hO2 hw2
  | _, _, _, .eps hE => .eps hE
  | _, _, _, .term hM hS => .term hM (matchesOpen_Seq_oracle_mono st hLe hS)
  | _, _, _, .var hM hV hS =>
      .var hM (matchesOpen_NT_oracle_mono st hLe hV) (matchesOpen_Seq_oracle_mono st hLe hS)

theorem matchesOpen_Loop_oracle_mono
    (st : OpenState arr Tok Payload) {Φ1 Φ2 : Oracle Tok st.ntSig}
    (hLe : ∀ {r} (nid : Idx st.ntSig r) L w, Φ1 nid = some L → L w →
      ∃ L2, Φ2 nid = some L2 ∧ L2 w) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop st Φ1 lid w → MatchesOpen_Loop st Φ2 lid w
  | _, _, _, .nil => .nil
  | _, _, _, .stepTerm hM hS hR =>
      .stepTerm hM (matchesOpen_Seq_oracle_mono st hLe hS) (matchesOpen_Loop_oracle_mono st hLe hR)
  | _, _, _, .stepVar hM hV hS hR =>
      .stepVar hM (matchesOpen_NT_oracle_mono st hLe hV)
        (matchesOpen_Seq_oracle_mono st hLe hS) (matchesOpen_Loop_oracle_mono st hLe hR)

theorem matchesOpen_Seq_oracle_mono
    (st : OpenState arr Tok Payload) {Φ1 Φ2 : Oracle Tok st.ntSig}
    (hLe : ∀ {r} (nid : Idx st.ntSig r) L w, Φ1 nid = some L → L w →
      ∃ L2, Φ2 nid = some L2 ∧ L2 w) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq st Φ1 s w → MatchesOpen_Seq st Φ2 s w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h => .map (matchesOpen_Seq_oracle_mono st hLe h)
  | _, _, _, _, .cons hN hR =>
      .cons (matchesOpen_NT_oracle_mono st hLe hN) (matchesOpen_Seq_oracle_mono st hLe hR)
  | _, _, _, _, .loop hL hR =>
      .loop (matchesOpen_Loop_oracle_mono st hLe hL) (matchesOpen_Seq_oracle_mono st hLe hR)
end

/- Soundness of `copyRecDefs` (copiedState → pre-copy state with post-fixed-point oracle `Ls`). -/
mutual
theorem copied_NT_to_orig
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (Ls : ∀ {α}, Idx recs α → TokLang Tok)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hDisj : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat)
    (hPhiNone : ∀ {α} (i : Idx recs α), Φ (HList.lookup i alphas) = none)
    (hPostFix : ∀ {α} (i : Idx recs α) (w : List Tok),
      MatchesOpen_NT st (oracleOverride Φ alphas Ls) (HList.lookup i bodyIds) w → Ls i w) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT (copiedState st alphas bodyIds) Φ nid w →
    MatchesOpen_NT st (oracleOverride Φ alphas Ls) nid w
  | r, nid, w, .oracle hO hw => by
    cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      exact .oracle (by rw [oracleOverride_other Φ alphas Ls nid hC]; exact hO) hw
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
      rw [hPhiNone i] at hO; cases hO
  | r, nid, _, .eps (e := e) hE => by
    cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      change (HList.lookup nid (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).eps = some e at hE
      rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hC] at hE
      exact .eps hE
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
      change (HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).eps = some e at hE
      rw [copyRecDefs_lookup_alpha st.nts alphas bodyIds hDist hDisj i] at hE
      have hL : Ls i [] := hPostFix i [] (.eps hE)
      exact .oracle (oracleOverride_alpha Φ alphas Ls hDist i) hL
  | r, nid, _, .term (tp := tp) (w := w) hMem hSeq =>
    have ihSeq := copied_Seq_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hSeq
    by
      cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
      | false =>
        change tp ∈ (HList.lookup nid (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).terms at hMem
        rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hC] at hMem
        exact .term hMem ihSeq
      | true =>
        rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
        rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
        change tp ∈ (HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).terms at hMem
        rw [copyRecDefs_lookup_alpha st.nts alphas bodyIds hDist hDisj i] at hMem
        have hL : Ls i (tp.tok :: w) := hPostFix i (tp.tok :: w) (.term hMem ihSeq)
        exact .oracle (oracleOverride_alpha Φ alphas Ls hDist i) hL
  | r, nid, _, .var (vp := vp) (w1 := w1) (w2 := w2) hMem hVar hSeq =>
    have ihVar := copied_NT_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hVar
    have ihSeq := copied_Seq_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hSeq
    by
      cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
      | false =>
        change vp ∈ (HList.lookup nid (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).vars at hMem
        rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hC] at hMem
        exact .var hMem ihVar ihSeq
      | true =>
        rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
        rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
        change vp ∈ (HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).vars at hMem
        rw [copyRecDefs_lookup_alpha st.nts alphas bodyIds hDist hDisj i] at hMem
        have hL : Ls i (w1 ++ w2) := hPostFix i (w1 ++ w2) (.var hMem ihVar ihSeq)
        exact .oracle (oracleOverride_alpha Φ alphas Ls hDist i) hL

theorem copied_Loop_to_orig
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (Ls : ∀ {α}, Idx recs α → TokLang Tok)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hDisj : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat)
    (hPhiNone : ∀ {α} (i : Idx recs α), Φ (HList.lookup i alphas) = none)
    (hPostFix : ∀ {α} (i : Idx recs α) (w : List Tok),
      MatchesOpen_NT st (oracleOverride Φ alphas Ls) (HList.lookup i bodyIds) w → Ls i w) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop (copiedState st alphas bodyIds) Φ lid w →
    MatchesOpen_Loop st (oracleOverride Φ alphas Ls) lid w
  | _, _, _, .nil => .nil
  | _, _, _, .stepTerm hM hS hR =>
      .stepTerm hM
        (copied_Seq_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hS)
        (copied_Loop_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hR)
  | _, _, _, .stepVar hM hV hS hR =>
      .stepVar hM
        (copied_NT_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hV)
        (copied_Seq_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hS)
        (copied_Loop_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hR)

theorem copied_Seq_to_orig
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (Ls : ∀ {α}, Idx recs α → TokLang Tok)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hDisj : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat)
    (hPhiNone : ∀ {α} (i : Idx recs α), Φ (HList.lookup i alphas) = none)
    (hPostFix : ∀ {α} (i : Idx recs α) (w : List Tok),
      MatchesOpen_NT st (oracleOverride Φ alphas Ls) (HList.lookup i bodyIds) w → Ls i w) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq (copiedState st alphas bodyIds) Φ s w →
    MatchesOpen_Seq st (oracleOverride Φ alphas Ls) s w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h =>
      .map (copied_Seq_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix h)
  | _, _, _, _, .cons hN hR =>
      .cons (copied_NT_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hN)
        (copied_Seq_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hR)
  | _, _, _, _, .loop hL hR =>
      .loop (copied_Loop_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hL)
        (copied_Seq_to_orig st Φ alphas bodyIds Ls hDist hDisj hPhiNone hPostFix hR)
end

/- Completeness of `copyRecDefs`: instantiating `alphas` with their own `copiedState` semantics
   lifts every derivation of `st` directly into `copiedState`. -/
mutual
theorem orig_NT_to_copied
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hAlphaEmpty : ∀ {α} (i : Idx recs α),
      HList.lookup (HList.lookup i alphas) st.nts = OpenNTDef.empty) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT st
      (oracleOverride Φ alphas (fun i => MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i alphas)))
      nid w →
    MatchesOpen_NT (copiedState st alphas bodyIds) Φ nid w
  | r, nid, w, .oracle hO hw => by
    cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      rw [oracleOverride_other Φ alphas _ nid hC] at hO
      exact .oracle hO hw
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
      rw [oracleOverride_alpha Φ alphas _ hDist i] at hO
      injection hO with hL; subst hL
      exact hw
  | r, nid, _, .eps (e := e) hE => by
    cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      have hE' : (HList.lookup nid (copiedState st alphas bodyIds).nts).eps = some e := by
        change (HList.lookup nid (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).eps = some e
        rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hC]; exact hE
      exact .eps hE'
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
      rw [hAlphaEmpty i] at hE; cases hE
  | r, nid, _, .term (tp := tp) hMem hSeq =>
    have ihSeq := orig_Seq_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hSeq
    by
      cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
      | false =>
        have hM' : tp ∈ (HList.lookup nid (copiedState st alphas bodyIds).nts).terms := by
          change tp ∈ (HList.lookup nid (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).terms
          rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hC]; exact hMem
        exact .term hM' ihSeq
      | true =>
        rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
        rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
        rw [hAlphaEmpty i] at hMem; cases hMem
  | r, nid, _, .var (vp := vp) hMem hVar hSeq =>
    have ihVar := orig_NT_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hVar
    have ihSeq := orig_Seq_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hSeq
    by
      cases hC : (DGNFNorm.collectIds alphas).contains nid.toNat with
      | false =>
        have hM' : vp ∈ (HList.lookup nid (copiedState st alphas bodyIds).nts).vars := by
          change vp ∈ (HList.lookup nid (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).vars
          rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hC]; exact hMem
        exact .var hM' ihVar ihSeq
      | true =>
        rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
        rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
        rw [hAlphaEmpty i] at hMem; cases hMem

theorem orig_Loop_to_copied
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hAlphaEmpty : ∀ {α} (i : Idx recs α),
      HList.lookup (HList.lookup i alphas) st.nts = OpenNTDef.empty) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop st
      (oracleOverride Φ alphas (fun i => MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i alphas)))
      lid w →
    MatchesOpen_Loop (copiedState st alphas bodyIds) Φ lid w
  | _, _, _, .nil => .nil
  | _, _, _, .stepTerm hM hS hR =>
      .stepTerm hM
        (orig_Seq_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hS)
        (orig_Loop_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hR)
  | _, _, _, .stepVar hM hV hS hR =>
      .stepVar hM
        (orig_NT_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hV)
        (orig_Seq_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hS)
        (orig_Loop_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hR)

theorem orig_Seq_to_copied
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hAlphaEmpty : ∀ {α} (i : Idx recs α),
      HList.lookup (HList.lookup i alphas) st.nts = OpenNTDef.empty) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq st
      (oracleOverride Φ alphas (fun i => MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i alphas)))
      s w →
    MatchesOpen_Seq (copiedState st alphas bodyIds) Φ s w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h =>
      .map (orig_Seq_to_copied st Φ alphas bodyIds hDist hAlphaEmpty h)
  | _, _, _, _, .cons hN hR =>
      .cons (orig_NT_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hN)
        (orig_Seq_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hR)
  | _, _, _, _, .loop hL hR =>
      .loop (orig_Loop_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hL)
        (orig_Seq_to_copied st Φ alphas bodyIds hDist hAlphaEmpty hR)
end

/-- Transfer a single derivation at `bodyIds_i` to `alphas_i` in `copiedState`. -/
theorem copiedState_body_to_alpha
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hDisj : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat)
    {α : Type} (i : Idx recs α)
    (hBodyPhiNone : Φ (HList.lookup i bodyIds) = none) :
    {w : List Tok} →
    MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i bodyIds) w →
    MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i alphas) w := by
  have hBodyNotIn : (DGNFNorm.collectIds alphas).contains (HList.lookup i bodyIds).toNat = false := by
    cases h : (DGNFNorm.collectIds alphas).contains (HList.lookup i bodyIds).toNat with
    | false => rfl
    | true =>
      rcases (mem_collectIds_iff alphas _).mp h with ⟨β, j, hj⟩
      exact absurd hj (hDisj j i)
  have hDefEq : HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs st.nts alphas bodyIds) =
      HList.lookup (HList.lookup i bodyIds) (DGNFNorm.copyRecDefs st.nts alphas bodyIds) := by
    rw [copyRecDefs_lookup_alpha st.nts alphas bodyIds hDist hDisj i,
        copyRecDefs_lookup_other st.nts alphas bodyIds _ hBodyNotIn]
  intro w h
  generalize hN : (HList.lookup i bodyIds : Idx (copiedState st alphas bodyIds).ntSig α) = nid at h
  cases h with
  | oracle hO _ =>
    subst hN; exact absurd hO (by change Φ (HList.lookup i bodyIds) ≠ _; rw [hBodyPhiNone]; simp)
  | eps hE =>
    subst hN; exact .eps (by change (HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).eps = _; rw [hDefEq]; exact hE)
  | term hM hS =>
    subst hN; exact .term (by change _ ∈ (HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).terms; rw [hDefEq]; exact hM) hS
  | var hM hV hS =>
    subst hN; exact .var (by change _ ∈ (HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs st.nts alphas bodyIds)).vars; rw [hDefEq]; exact hM) hV hS

end RecFixSection

-- ---------------------------------------------------------------------------
-- 5. Normalization Invariants & Compositional Soundness (`norm_sound`)
-- ---------------------------------------------------------------------------

section NormInvHelpers
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} {Payload : Tok → Type}

/-- Boolean metadata predicate over `st.ntSig` (used for active placeholders and nullability). -/
abbrev NTPred (ntSig : List Type) := ∀ {r : Type}, Idx ntSig r → Bool

def NTPred.weaken {α : Type} {ntSig : List Type} (p : NTPred ntSig) (v : Bool := false) :
    NTPred (α :: ntSig)
  | _, .here => v
  | _, .there i => p i

def NTPred.empty (ntSig : List Type) : NTPred ntSig := fun _ => false

/-- Nullability and pure-map bound for a single NT `nid`. -/
def NTNullBound (st : OpenState arr Tok Payload) (isNull : NTPred st.ntSig)
    {r : Type} (nid : Idx st.ntSig r) (b : Bool) : Prop :=
  ((HList.lookup nid st.nts).eps.isSome = true → b = true) ∧
  (∀ vp ∈ (HList.lookup nid st.nts).vars, isNull vp.varId = true →
    b = true ∧ vp.seq.extractPureMap.isSome = true)

theorem ntNullBound_mono_pred {st : OpenState arr Tok Payload} {nl1 nl2 : NTPred st.ntSig}
    (hImp : ∀ {r} (i : Idx st.ntSig r), nl1 i = true → nl2 i = true)
    {r : Type} {nid : Idx st.ntSig r} {b : Bool}
    (h : NTNullBound st nl2 nid b) : NTNullBound st nl1 nid b :=
  ⟨h.1, fun vp hM hN => h.2 vp hM (hImp vp.varId hN)⟩

theorem ntNullBound_mono_bool {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    {r : Type} {nid : Idx st.ntSig r} {b1 b2 : Bool}
    (hImp : b1 = true → b2 = true) (h : NTNullBound st nl nid b1) :
    NTNullBound st nl nid b2 :=
  ⟨fun he => hImp (h.1 he), fun vp hM hN => ⟨hImp (h.2 vp hM hN).1, (h.2 vp hM hN).2⟩⟩

/-- Global syntactic invariants maintained by `DGNFNorm.norm` across every `OpenState`. -/
structure StateInv (st : OpenState arr Tok Payload)
    (activePh isNull : NTPred st.ntSig) : Prop where
  phEmpty : ∀ {r} (nid : Idx st.ntSig r), activePh nid = true → HList.lookup nid st.nts = OpenNTDef.empty
  nullImpliesPh : ∀ {r} (nid : Idx st.ntSig r), isNull nid = true → activePh nid = true
  ntPureNull : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
    vp ∈ (HList.lookup nid st.nts).vars → isNull vp.varId = true → vp.seq.extractPureMap.isSome = true
  loopNoNull : ∀ {acc} (lid : Idx st.loopSig acc)
    (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
    vp ∈ (HList.lookup lid st.loops).vars → isNull vp.varId = false

/-- Valid oracle: only active placeholders carry oracle interpretations. -/
def OracleValid {ntSig : List Type} (activePh : NTPred ntSig) (Φ : Oracle Tok ntSig) : Prop :=
  ∀ {r} (nid : Idx ntSig r), activePh nid = false → Φ nid = none

/-- Syntactic environment invariant pairing `NormEnv` with `CtxTp`. -/
def EnvSynInv (st : OpenState arr Tok Payload)
    (activePh isNull : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx) : Prop :=
  ∀ {α} (idx : Idx ctx α),
    match HList.lookup idx env with
    | .envFix alpha => activePh alpha = true ∧ isNull alpha = (CtxTp.lookup idx Γ).nullable
    | .envLet nid => activePh nid = false ∧ NTNullBound st isNull nid (CtxTp.lookup idx Γ).nullable

/-- Semantic environment invariant pairing `NormEnv` with `Oracle Φ` and `LangEnv ρ`. -/
def EnvSemInv (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {ctx : List Type} (ρ : LangEnv Tok ctx) (env : NormEnv st.ntSig ctx) : Prop :=
  ∀ {α} (idx : Idx ctx α),
    match HList.lookup idx env with
    | .envFix alpha => Φ alpha = some (HList.lookup (f := fun _ => TokLang Tok) idx ρ)
    | .envLet nid => ∀ w, MatchesOpen_NT st Φ nid w ↔ HList.lookup (f := fun _ => TokLang Tok) idx ρ w

theorem freshNT_ntNullBound_pres
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (nl' : NTPred (α :: st.ntSig)) (hNl : ∀ {r} (i : Idx st.ntSig r), nl' (.there i) = nl i)
    {r : Type} (nid : Idx st.ntSig r) (b : Bool)
    (hB : NTNullBound st nl nid b) :
    NTNullBound (DGNFNorm.freshNT st defNT).st nl' (.there nid) b := by
  refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
  · change (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).eps.isSome = true at hE
    rw [lookup_hlist_map] at hE; exact hB.1 hE
  · change vp ∈ (HList.lookup nid (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).vars at hM
    rw [lookup_hlist_map] at hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, hEq⟩
    subst hEq
    change nl' (.there vp0.varId) = true at hN
    rw [hNl vp0.varId] at hN
    have h0 := hB.2 vp0 hM0 hN
    exact ⟨h0.1, by change (vp0.seq.rename Ren.weaken Ren.id).extractPureMap.isSome = true; rw [extractPureMap_rename]; exact h0.2⟩

theorem freshNT_stateInv
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    (hSt : StateInv st ph nl)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (hDefPure : ∀ vp ∈ defNT.vars, nl vp.varId = true → vp.seq.extractPureMap.isSome = true) :
    StateInv (DGNFNorm.freshNT st defNT).st (NTPred.weaken ph false) (NTPred.weaken nl false) where
  phEmpty := by
    intro r nid hPh
    cases nid with
    | here => cases hPh
    | there i =>
      change HList.lookup i (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts) = OpenNTDef.empty
      rw [lookup_hlist_map, hSt.phEmpty i hPh]; rfl
  nullImpliesPh := by
    intro r nid hN
    cases nid with
    | here => cases hN
    | there i => exact hSt.nullImpliesPh i hN
  ntPureNull := by
    intro r nid vp hM hN
    cases nid with
    | here =>
      change vp ∈ defNT.vars.map (VarProd.rename Ren.weaken Ren.id) at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, hEq⟩
      subst hEq
      change (vp0.seq.rename Ren.weaken Ren.id).extractPureMap.isSome = true
      rw [extractPureMap_rename]
      exact hDefPure vp0 hM0 hN
    | there i =>
      change vp ∈ (HList.lookup i (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).vars at hM
      rw [lookup_hlist_map] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, hEq⟩
      subst hEq
      change (vp0.seq.rename Ren.weaken Ren.id).extractPureMap.isSome = true
      rw [extractPureMap_rename]
      exact hSt.ntPureNull i vp0 hM0 hN
  loopNoNull := by
    intro acc lid vp hM
    have hLk : HList.lookup lid (DGNFNorm.freshNT st defNT).st.loops =
        (HList.lookup lid st.loops).rename Ren.weaken Ren.id :=
      lookup_hlist_map (OpenLoopDef.rename Ren.weaken Ren.id) lid st.loops
    have hGo : ∀ (d1 : OpenLoopDef (DGNFNorm.freshNT st defNT).st.ntSig (DGNFNorm.freshNT st defNT).st.loopSig arr Tok Payload acc),
        d1 = (HList.lookup lid st.loops).rename Ren.weaken Ren.id →
        ∀ (vp' : VarProd (DGNFNorm.freshNT st defNT).st.ntSig (DGNFNorm.freshNT st defNT).st.loopSig arr d1.elem),
          vp' ∈ d1.vars → NTPred.weaken nl false vp'.varId = false := by
      intro d1 hd1 vp' hM'
      subst hd1
      rcases List.mem_map.mp hM' with ⟨vp1, hM1, hEq1⟩
      subst hEq1
      exact hSt.loopNoNull lid vp1 hM1
    exact hGo _ hLk vp hM

theorem freshLoop_ntNullBound_pres
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    {r : Type} (nid : Idx st.ntSig r) (b : Bool)
    (hB : NTNullBound st nl nid b) :
    NTNullBound (freshLoopState st defL) nl nid b := by
  have hLk : HList.lookup nid (freshLoopState st defL).nts =
      (HList.lookup nid st.nts).rename Ren.id (Ren.weaken (α := acc)) :=
    lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) nid st.nts
  refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
  · change (HList.lookup nid (freshLoopState st defL).nts).eps.isSome = true at hE
    rw [hLk] at hE; exact hB.1 hE
  · change vp ∈ (HList.lookup nid (freshLoopState st defL).nts).vars at hM
    rw [hLk] at hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, hEq⟩
    subst hEq
    have h0 := hB.2 vp0 hM0 hN
    exact ⟨h0.1, by change (vp0.seq.rename Ren.id Ren.weaken).extractPureMap.isSome = true; rw [extractPureMap_rename]; exact h0.2⟩

theorem freshLoop_stateInv
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    (hSt : StateInv st ph nl)
    {acc : Type} (defL : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    (hDefNoNull : ∀ vp ∈ defL.vars, nl vp.varId = false) :
    StateInv (freshLoopState st defL) ph nl where
  phEmpty := by
    intro r nid hPh
    have hLk : HList.lookup nid (freshLoopState st defL).nts =
        (HList.lookup nid st.nts).rename Ren.id (Ren.weaken (α := acc)) :=
      lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) nid st.nts
    have hE := hSt.phEmpty nid hPh
    change HList.lookup nid (freshLoopState st defL).nts = OpenNTDef.empty
    rw [hLk]
    exact (congrArg (OpenNTDef.rename Ren.id Ren.weaken) hE).trans rfl
  nullImpliesPh := hSt.nullImpliesPh
  ntPureNull := by
    intro r nid vp hM hN
    have hLk : HList.lookup nid (freshLoopState st defL).nts =
        (HList.lookup nid st.nts).rename Ren.id (Ren.weaken (α := acc)) :=
      lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) nid st.nts
    change vp ∈ (HList.lookup nid (freshLoopState st defL).nts).vars at hM
    rw [hLk] at hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, hEq⟩
    subst hEq
    change (vp0.seq.rename Ren.id Ren.weaken).extractPureMap.isSome = true
    rw [extractPureMap_rename]
    exact hSt.ntPureNull nid vp0 hM0 hN
  loopNoNull := by
    intro acc' lid vp hM
    cases lid with
    | here =>
      change vp ∈ defL.vars.map (VarProd.rename Ren.id Ren.weaken) at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, hEq⟩
      subst hEq
      exact hDefNoNull vp0 hM0
    | there lid0 =>
      have hLk : HList.lookup (.there lid0) (freshLoopState st defL).loops =
          (HList.lookup lid0 st.loops).rename Ren.id (Ren.weaken (α := acc)) :=
        lookup_hlist_map (fun {x} => OpenLoopDef.rename (ntSig' := st.ntSig) (loopSig' := acc :: st.loopSig) Ren.id Ren.weaken) lid0 st.loops
      have hGo : ∀ (d1 : OpenLoopDef (freshLoopState st defL).ntSig (freshLoopState st defL).loopSig arr Tok Payload acc'),
          d1 = (HList.lookup lid0 st.loops).rename Ren.id (Ren.weaken (α := acc)) →
          ∀ (vp' : VarProd (freshLoopState st defL).ntSig (freshLoopState st defL).loopSig arr d1.elem),
            vp' ∈ d1.vars → nl vp'.varId = false := by
        intro d1 hd1 vp' hM'
        subst hd1
        rcases List.mem_map.mp hM' with ⟨vp1, hM1, hEq1⟩
        subst hEq1
        exact hSt.loopNoNull lid0 vp1 hM1
      exact hGo _ hLk vp hM

-- `allocPh` / `allocNull` predicates for `allocPlaceholders`
def allocPh (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → NTPred (DGNFNorm.allocPlaceholders st recs).st.ntSig
  | [] => ph
  | α :: rest =>
    allocPh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st (NTPred.weaken ph true) rest

def allocNull (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig) :
    {recs : List Type} → CtxTp Tok recs → NTPred (DGNFNorm.allocPlaceholders st recs).st.ntSig
  | [], .nil => nl
  | α :: _, .cons tp tps =>
    allocNull (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st (NTPred.weaken nl tp.nullable) tps

omit [Action arr] in
theorem allocPh_ren (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → {r : Type} → (nid : Idx st.ntSig r) →
    allocPh st ph recs ((DGNFNorm.allocPlaceholders st recs).ren nid) = ph nid
  | [], _, _ => rfl
  | α :: rest, _, nid => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, Ren.comp]
    exact allocPh_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (NTPred.weaken ph true) rest (.there nid)

omit [Action arr] in
theorem allocNull_ren (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {r : Type} → (nid : Idx st.ntSig r) →
    allocNull st nl tps ((DGNFNorm.allocPlaceholders st recs).ren nid) = nl nid
  | [], .nil, _, _ => rfl
  | α :: _, .cons tp tps, _, nid => by
    simp only [allocNull, DGNFNorm.allocPlaceholders, Ren.comp]
    exact allocNull_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (NTPred.weaken nl tp.nullable) tps (.there nid)

omit [Action arr] in
theorem allocPh_val (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → {α : Type} → (i : Idx recs α) →
    allocPh st ph recs (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val) = true
  | α :: rest, _, .here => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, HList.lookup]
    exact allocPh_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (NTPred.weaken ph true) rest .here
  | α :: rest, _, .there i' => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, HList.lookup]
    exact allocPh_val (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (NTPred.weaken ph true) rest i'

omit [Action arr] in
theorem allocNull_val (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {α : Type} → (i : Idx recs α) →
    allocNull st nl tps (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val) =
    (CtxTp.lookup i tps).nullable
  | α :: _, .cons tp tps, _, .here => by
    simp only [allocNull, DGNFNorm.allocPlaceholders, HList.lookup, CtxTp.lookup]
    exact allocNull_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (NTPred.weaken nl tp.nullable) tps .here
  | α :: _, .cons tp tps, _, .there i' => by
    simp only [allocNull, DGNFNorm.allocPlaceholders, HList.lookup, CtxTp.lookup]
    exact allocNull_val (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (NTPred.weaken nl tp.nullable) tps i'

omit [Action arr] in
theorem allocPh_fresh (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → {r : Type} → (nid : Idx (DGNFNorm.allocPlaceholders st recs).st.ntSig r) →
    allocPh st ph recs nid = true →
    (DGNFNorm.collectIds (DGNFNorm.allocPlaceholders st recs).val).contains nid.toNat = true ∨
    ∃ old : Idx st.ntSig r, nid = (DGNFNorm.allocPlaceholders st recs).ren old
  | [], _, nid, _ => Or.inr ⟨nid, rfl⟩
  | α :: rest, _, nid, hPh => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, DGNFNorm.collectIds, List.contains_cons,
      Bool.or_eq_true, beq_iff_eq] at hPh ⊢
    rcases allocPh_fresh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
        (NTPred.weaken ph true) rest nid hPh with hIn | ⟨old1, hEq⟩
    · exact Or.inl (Or.inr hIn)
    · cases old1 with
      | here => exact Or.inl (Or.inl (by subst hEq; rfl))
      | there old0 => exact Or.inr ⟨old0, hEq⟩

theorem allocPlaceholders_stateInv
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    (hSt : StateInv st ph nl) :
    {recs : List Type} → (tps : CtxTp Tok recs) →
    StateInv (DGNFNorm.allocPlaceholders st recs).st (allocPh st ph recs) (allocNull st nl tps)
  | [], .nil => hSt
  | α :: rest, .cons tp tps => by
    simp only [DGNFNorm.allocPlaceholders, allocPh, allocNull]
    have hStep : StateInv (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
        (NTPred.weaken ph true) (NTPred.weaken nl tp.nullable) :=
      { phEmpty := by
          intro r nid hP
          cases nid with
          | here => rfl
          | there i =>
            change HList.lookup i (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts) = OpenNTDef.empty
            rw [lookup_hlist_map, hSt.phEmpty i hP]; rfl
        nullImpliesPh := by
          intro r nid hN
          cases nid with
          | here => rfl
          | there i => exact hSt.nullImpliesPh i hN
        ntPureNull := by
          intro r nid vp hM hN
          cases nid with
          | here => cases hM
          | there i =>
            change vp ∈ (HList.lookup i (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)).vars at hM
            rw [lookup_hlist_map] at hM
            rcases List.mem_map.mp hM with ⟨vp0, hM0, hEq⟩
            subst hEq
            change (vp0.seq.rename Ren.weaken Ren.id).extractPureMap.isSome = true
            rw [extractPureMap_rename]
            exact hSt.ntPureNull i vp0 hM0 hN
        loopNoNull := by
          intro acc lid vp hM
          have hLk : HList.lookup lid (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st.loops =
              (HList.lookup lid st.loops).rename Ren.weaken Ren.id :=
            lookup_hlist_map (OpenLoopDef.rename Ren.weaken Ren.id) lid st.loops
          have hGo : ∀ (d1 : OpenLoopDef (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st.ntSig
                (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st.loopSig arr Tok Payload acc),
              d1 = (HList.lookup lid st.loops).rename Ren.weaken Ren.id →
              ∀ (vp' : VarProd (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st.ntSig
                (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st.loopSig arr d1.elem),
                vp' ∈ d1.vars → NTPred.weaken nl tp.nullable vp'.varId = false := by
            intro d1 hd1 vp' hM'
            subst hd1
            rcases List.mem_map.mp hM' with ⟨vp1, hM1, hEq1⟩
            subst hEq1
            exact hSt.loopNoNull lid vp1 hM1
          exact hGo _ hLk vp hM }
    exact allocPlaceholders_stateInv hStep tps

theorem allocPlaceholders_ntNullPres
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig} :
    {recs : List Type} → (tps : CtxTp Tok recs) →
    {r : Type} → (nid : Idx st.ntSig r) → (b : Bool) →
    NTNullBound st nl nid b →
    NTNullBound (DGNFNorm.allocPlaceholders st recs).st
      (allocNull st nl tps) ((DGNFNorm.allocPlaceholders st recs).ren nid) b
  | [], .nil, _, _, _, hB => hB
  | α :: rest, .cons tp tps, _, nid, b, hB => by
    simp only [DGNFNorm.allocPlaceholders, allocNull, Ren.comp]
    have h1 := freshNT_ntNullBound_pres (OpenNTDef.empty (r := α))
      (NTPred.weaken nl tp.nullable) (fun _ => rfl) nid b hB
    exact allocPlaceholders_ntNullPres (st := (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st)
      (nl := NTPred.weaken nl tp.nullable) tps (.there nid) b h1

theorem elimState_ntNullBound_pres
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    (boundIds : List Nat)
    (hBoundNull : ∀ {r} (nid : Idx st.ntSig r), boundIds.contains nid.toNat = true →
      NTNullBound st nl nid (nl nid))
    {r : Type} (nid : Idx st.ntSig r) (b : Bool)
    (hB : NTNullBound st nl nid b) :
    NTNullBound (elimState st boundIds) nl nid b := by
  have hLk := elimState_lookup_nt st boundIds nid
  refine ⟨fun hE => ?_, fun vp' hM hN => ?_⟩
  · change (HList.lookup nid (elimState st boundIds).nts).eps.isSome = true at hE
    rw [hLk] at hE
    unfold DGNFNorm.substNTDef at hE
    dsimp only at hE
    rcases (option_orElse_isSome _ _).mp hE with hOrig | hEx
    · exact hB.1 hOrig
    · rcases (expandVars_eps_isSome_iff st.nts boundIds _).mp hEx with ⟨vp, hVp, hC, hAlpE, _⟩
      have hNlVp : nl vp.varId = true := (hBoundNull vp.varId hC).1 hAlpE
      exact (hB.2 vp hVp hNlVp).1
  · change vp' ∈ (HList.lookup nid (elimState st boundIds).nts).vars at hM
    rw [hLk] at hM
    unfold DGNFNorm.substNTDef at hM
    dsimp only at hM
    rcases (expandVars_vars_iff st.nts boundIds _ vp').mp hM with
      ⟨hOrig, _⟩ | ⟨vp, hVp, hC, av, hAv, hEq⟩
    · exact hB.2 vp' hOrig hN
    · subst hEq
      have hAvB := (hBoundNull vp.varId hC).2 av hAv hN
      have hVpB := hB.2 vp hVp hAvB.1
      exact ⟨hVpB.1, extractPureMap_append av.seq vp.seq hAvB.2 hVpB.2⟩

theorem elimState_loopNoNull_pres
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    (boundIds : List Nat)
    (hLoopNoNull : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → nl vp.varId = false)
    (hBoundNull : ∀ {r} (nid : Idx st.ntSig r), boundIds.contains nid.toNat = true →
      NTNullBound st nl nid (nl nid)) :
    ∀ {acc} (lid : Idx (elimState st boundIds).loopSig acc)
      (vp : VarProd (elimState st boundIds).ntSig (elimState st boundIds).loopSig arr
        (HList.lookup lid (elimState st boundIds).loops).elem),
      vp ∈ (HList.lookup lid (elimState st boundIds).loops).vars → nl vp.varId = false := by
  intro acc lid vp hM
  have hLk := elimState_lookup_loop st boundIds lid
  have hGo : ∀ (d1 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
      d1 = DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops) →
      ∀ (vp' : VarProd st.ntSig st.loopSig arr d1.elem), vp' ∈ d1.vars → nl vp'.varId = false := by
    intro d1 hd1 vp' hM'
    subst hd1
    rcases (expandVars_vars_iff st.nts boundIds _ vp').mp hM' with
      ⟨hOrig, _⟩ | ⟨vp0, hVp0, hC, av, hAv, hEq⟩
    · exact hLoopNoNull lid vp' hOrig
    · subst hEq
      cases hAvN : nl av.varId with
      | false => rfl
      | true =>
        have hVpN : nl vp0.varId = true := ((hBoundNull vp0.varId hC).2 av hAv hAvN).1
        rw [hLoopNoNull lid vp0 hVp0] at hVpN
        cases hVpN
  exact hGo _ hLk vp hM

theorem oracle_eq_weaken {α : Type} {ntSig : List Type} (Φ' : Oracle Tok (α :: ntSig))
    (hHere : Φ' .here = none) :
    (fun {r} (i : Idx (α :: ntSig) r) => Φ' i) =
    (fun {r} (i : Idx (α :: ntSig) r) => Oracle.weaken (fun {r'} (j : Idx ntSig r') => Φ' (.there j)) i) := by
  funext r i
  cases i with
  | here => exact hHere
  | there _ => rfl

omit [Action arr] in
private theorem matchesOpen_NT_unfold_mp
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT st Φ nid w → Φ nid = none →
    (((HList.lookup nid st.nts).eps.isSome = true ∧ w = []) ∨
     (∃ tp ∈ (HList.lookup nid st.nts).terms, ∃ w', w = tp.tok :: w' ∧ MatchesOpen_Seq st Φ tp.seq w') ∨
     (∃ vp ∈ (HList.lookup nid st.nts).vars, ∃ w1 w2, w = w1 ++ w2 ∧
       MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2))
  | _, _, _, .oracle hO _, hNone => by rw [hNone] at hO; cases hO
  | _, _, _, .eps hE, _ => Or.inl ⟨by simp [hE], rfl⟩
  | _, _, _, .term hM hS, _ => Or.inr (Or.inl ⟨_, hM, _, rfl, hS⟩)
  | _, _, _, .var hM hV hS, _ => Or.inr (Or.inr ⟨_, hM, _, _, rfl, hV, hS⟩)

omit [Action arr] in
theorem matchesOpen_NT_unfold
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {r : Type} (nid : Idx st.ntSig r) (hPhi : Φ nid = none) (w : List Tok) :
    MatchesOpen_NT st Φ nid w ↔
    (((HList.lookup nid st.nts).eps.isSome = true ∧ w = []) ∨
     (∃ tp ∈ (HList.lookup nid st.nts).terms, ∃ w', w = tp.tok :: w' ∧ MatchesOpen_Seq st Φ tp.seq w') ∨
     (∃ vp ∈ (HList.lookup nid st.nts).vars, ∃ w1 w2, w = w1 ++ w2 ∧
       MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2)) := by
  constructor
  · intro h; exact matchesOpen_NT_unfold_mp st Φ h hPhi
  · rintro (⟨hE, hw⟩ | ⟨tp, hM, w', hw, hS⟩ | ⟨vp, hM, w1, w2, hw, hV, hS⟩)
    · subst hw
      cases he : (HList.lookup nid st.nts).eps with
      | none => rw [he] at hE; cases hE
      | some e => exact .eps he
    · subst hw; exact .term hM hS
    · subst hw; exact .var hM hV hS

omit [Action arr] in
private theorem matchesOpen_NT_empty_mp
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT st Φ nid w →
    HList.lookup nid st.nts = OpenNTDef.empty →
    ∀ {L : TokLang Tok}, Φ nid = some L → L w
  | _, _, _, .oracle hO hw, _, _, hPhi => by
    rw [hPhi] at hO; injection hO with hEq; subst hEq; exact hw
  | _, _, _, .eps hE, hEmpty, _, _ => by rw [hEmpty] at hE; cases hE
  | _, _, _, .term hM _, hEmpty, _, _ => by rw [hEmpty] at hM; cases hM
  | _, _, _, .var hM _ _, hEmpty, _, _ => by rw [hEmpty] at hM; cases hM

omit [Action arr] in
theorem matchesOpen_NT_empty_iff
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {r : Type} (nid : Idx st.ntSig r)
    (hEmpty : HList.lookup nid st.nts = OpenNTDef.empty)
    {L : TokLang Tok} (hPhi : Φ nid = some L) (w : List Tok) :
    MatchesOpen_NT st Φ nid w ↔ L w :=
  ⟨fun h => matchesOpen_NT_empty_mp st Φ h hEmpty hPhi, fun hw => .oracle hPhi hw⟩

omit [Action arr] in
theorem matchesOpen_seq_map_nil
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x y : Type} (f : arr x y) (w : List Tok) :
    MatchesOpen_Seq st Φ (.map f .nil) w ↔ w = [] := by
  constructor
  · intro h; cases h with | map h' => cases h'; rfl
  · rintro rfl; exact .map .nil

omit [Action arr] in
theorem freshNT_NT_iff_valid
    (st : OpenState arr Tok Payload) {α : Type}
    (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (DGNFNorm.freshNT st defNT).st.ntSig)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st Φ' (.there nid) w ↔
    MatchesOpen_NT st (fun i => Φ' (.there i)) nid w :=
  freshNT_NT_iff_any st (fun i => Φ' (.there i)) defNT Φ' (fun _ => rfl) nid w

omit [Action arr] in
theorem freshNT_here_iff_valid
    (st : OpenState arr Tok Payload) {α : Type}
    (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (DGNFNorm.freshNT st defNT).st.ntSig)
    (hHere : Φ' .here = none) (w : List Tok) :
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st Φ' (DGNFNorm.freshNT st defNT).val w ↔
    ((defNT.eps.isSome = true ∧ w = []) ∨
     (∃ tp ∈ defNT.terms, ∃ w', w = tp.tok :: w' ∧ MatchesOpen_Seq st (fun i => Φ' (.there i)) tp.seq w') ∨
     (∃ vp ∈ defNT.vars, ∃ w1 w2, w = w1 ++ w2 ∧
       MatchesOpen_NT st (fun i => Φ' (.there i)) vp.varId w1 ∧
       MatchesOpen_Seq st (fun i => Φ' (.there i)) vp.seq w2)) := by
  have hW : (fun {r} (i : Idx (DGNFNorm.freshNT st defNT).st.ntSig r) => Φ' i) =
      (fun {r} (i : Idx (DGNFNorm.freshNT st defNT).st.ntSig r) =>
        Oracle.weaken (fun {r'} (j : Idx st.ntSig r') => Φ' (.there j)) i) := by
    funext r i; cases i with | here => exact hHere | there _ => rfl
  have hMain := freshNT_here_iff st (fun i => Φ' (.there i)) defNT w
  change MatchesOpen_NT (DGNFNorm.freshNT st defNT).st Φ' .here w ↔ _
  simpa [← hW] using hMain

private def SeqMatches (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {a b : Type} → NTSeq st.ntSig st.loopSig arr a b → List Tok → Prop
  | _, _, .nil, w => w = []
  | _, _, .cons nid rest, w =>
    ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_NT st Φ nid w1 ∧ SeqMatches st Φ rest w2
  | _, _, .loop lid rest, w =>
    ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_Loop st Φ lid w1 ∧ SeqMatches st Φ rest w2
  | _, _, .map _ rest, w => SeqMatches st Φ rest w

omit [Action arr] in
private theorem matchesOpen_seq_to_seqMatches
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {a b : Type} → {s : NTSeq st.ntSig st.loopSig arr a b} → {w : List Tok} →
    MatchesOpen_Seq st Φ s w → SeqMatches st Φ s w
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons hN hR => ⟨_, _, rfl, hN, matchesOpen_seq_to_seqMatches st Φ hR⟩
  | _, _, _, _, .loop hL hR => ⟨_, _, rfl, hL, matchesOpen_seq_to_seqMatches st Φ hR⟩
  | _, _, .map _ rest, _, .map hR => matchesOpen_seq_to_seqMatches st Φ (s := rest) hR

omit [Action arr] in
theorem matchesOpen_seq_cons_nil
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x y : Type} (nid : Idx st.ntSig x) (w : List Tok) :
    MatchesOpen_Seq st Φ (.cons nid (.nil : NTSeq st.ntSig st.loopSig arr (y × x) (y × x))) w ↔
    MatchesOpen_NT st Φ nid w := by
  constructor
  · intro h
    rcases matchesOpen_seq_to_seqMatches st Φ h with ⟨w1, w2, rfl, hN, hNil⟩
    subst hNil; simpa using hN
  · intro h
    have h0 : MatchesOpen_Seq st Φ (NTSeq.cons nid (.nil : NTSeq st.ntSig st.loopSig arr (y × x) (y × x))) (w ++ []) :=
      .cons h .nil
    simpa using h0

omit [Action arr] in
theorem matchesOpen_seq_loop_nil
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x : Type} (lid : Idx st.loopSig x) (w : List Tok) :
    MatchesOpen_Seq st Φ (.loop lid .nil) w ↔ MatchesOpen_Loop st Φ lid w := by
  constructor
  · intro h; cases h with | loop hL hR => cases hR; simpa using hL
  · intro h; simpa using MatchesOpen_Seq.loop h .nil

omit [Action arr] in
theorem matchesOpen_seq_map_loop_nil
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x y : Type} (f : arr x y) (lid : Idx st.loopSig y) (w : List Tok) :
    MatchesOpen_Seq st Φ (.map f (.loop lid .nil)) w ↔ MatchesOpen_Loop st Φ lid w := by
  constructor
  · intro h; cases h with | map h' => exact (matchesOpen_seq_loop_nil st Φ lid w).mp h'
  · intro h; exact .map ((matchesOpen_seq_loop_nil st Φ lid w).mpr h)

theorem starLang_iff_nil_or_cons {L : TokLang Tok} {w : List Tok} :
    StarLang L w ↔ w = [] ∨ ∃ w1 w2, w = w1 ++ w2 ∧ L w1 ∧ StarLang L w2 := by
  constructor
  · rintro ⟨ws, hEq, hAll⟩
    cases ws with
    | nil => exact Or.inl hEq
    | cons x xs =>
      exact Or.inr ⟨x, xs.flatten, hEq, hAll x (List.Mem.head _),
        ⟨xs, rfl, fun y hy => hAll y (List.Mem.tail _ hy)⟩⟩
  · rintro (rfl | ⟨w1, w2, hEq, h1, ⟨ws, hEq2, hAll⟩⟩)
    · exact ⟨[], rfl, fun _ h => by cases h⟩
    · refine ⟨w1 :: ws, by rw [hEq, hEq2]; rfl, fun y hy => ?_⟩
      cases hy with
      | head => exact h1
      | tail _ hIn => exact hAll y hIn

end NormInvHelpers

section NormSoundSection
variable {arr : Type → Type → Type} {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

theorem ctxTpEq_lookup_null :
    {recs : List Type} → {tps tps' : CtxTp Tok recs} →
    ctxTpEq tps tps' = true →
    {α : Type} → (i : Idx recs α) →
    (CtxTp.lookup i (unmarkGuarded tps)).nullable = (CtxTp.lookup i tps').nullable
  | _ :: _, .cons t1 ts1, .cons t2 ts2, hEq, _, .here => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    change t1.nullable = t2.nullable
    exact Tp.tpEq_null hEq.1
  | _ :: _, .cons _ ts1, .cons _ ts2, hEq, _, .there i' => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    exact ctxTpEq_lookup_null hEq.2 i'

theorem langSatisfies_of_sub {L1 L2 : TokLang Tok} {tp : Tp Tok}
    (hSub : ∀ w, L1 w → L2 w) (hSat : LangSatisfies L2 tp) : LangSatisfies L1 tp :=
  ⟨fun h => hSat.1 (hSub [] h), fun t rest h => hSat.2 t rest (hSub (t :: rest) h)⟩

theorem isEmptyType_no_match {ctx : List Type} {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    (hEnv : EnvSatisfies ρ Γ) (hTy : HasType Γ g tp)
    (hEmpty : Tp.isEmptyType tp = true) (w : List Tok) : ¬ MatchesG ρ g w := by
  intro hw
  have hSat := hasType_sound hEnv hTy
  have hEmp := Tp.isEmptyType_sound hEmpty
  cases w with
  | nil => rw [hSat.1 hw] at hEmp; cases hEmp.1
  | cons t rest => have hF := hEmp.2 t; rw [hSat.2 t rest hw] at hF; cases hF

/-- Postcondition data for `DGNFNorm.norm` (all fields in `Prop` for convenient projection). -/
structure NormPostData [Action arr]
    (st : OpenState arr Tok Payload) (activePh isNull : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α) (ann : AnnGrammar arr Tok Payload ctx α)
    (s : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    (k : Nat) (activePh' isNull' : NTPred s.st.ntSig) : Prop where
  hShift : ShiftRen k s.ren
  hSt' : StateInv s.st activePh' isNull'
  phPres : ∀ {r} (nid : Idx st.ntSig r), activePh' (s.ren nid) = activePh nid
  nullPres : ∀ {r} (nid : Idx st.ntSig r), isNull' (s.ren nid) = isNull nid
  phFresh : ∀ {r} (nid : Idx s.st.ntSig r), activePh' nid = true → ∃ old : Idx st.ntSig r, nid = s.ren old
  ntNullPres : ∀ {r} (nid : Idx st.ntSig r) (b : Bool),
    NTNullBound st isNull nid b → NTNullBound s.st isNull' (s.ren nid) b
  valNotPh : activePh' s.val = false
  valNullBound : NTNullBound s.st isNull' s.val ann.tp.nullable
  sem : ∀ (Φ' : Oracle Tok s.st.ntSig),
    OracleValid activePh' Φ' →
    (∀ {r} (nid : Idx st.ntSig r) (w : List Tok),
      MatchesOpen_NT s.st Φ' (s.ren nid) w ↔ MatchesOpen_NT st (fun i => Φ' (s.ren i)) nid w) ∧
    (∀ (ρ : LangEnv Tok ctx),
      EnvSatisfies ρ Γ →
      EnvSemInv st (fun i => Φ' (s.ren i)) ρ env →
      ∀ (w : List Tok), MatchesOpen_NT s.st Φ' s.val w ↔ MatchesG ρ g w)

def NormPost [Action arr]
    (st : OpenState arr Tok Payload) (activePh isNull : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α) (ann : AnnGrammar arr Tok Payload ctx α)
    (s : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)) : Prop :=
  ∃ (k : Nat) (activePh' isNull' : NTPred s.st.ntSig),
    NormPostData st activePh isNull Γ env g ann s k activePh' isNull'

/-- Postcondition data for `DGNFNorm.normRecBinds`. -/
structure NormRecPostData [Action arr]
    (st : OpenState arr Tok Payload) (activePh isNull : NTPred st.ntSig)
    {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) (env : NormEnv st.ntSig fullCtx)
    {recs : List Type} (binds : RecBinds arr Tok Payload fullCtx recs)
    (tps : CtxTp Tok recs)
    (s : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs))
    (k : Nat) (activePh' isNull' : NTPred s.st.ntSig) : Prop where
  hShift : ShiftRen k s.ren
  hSt' : StateInv s.st activePh' isNull'
  phPres : ∀ {r} (nid : Idx st.ntSig r), activePh' (s.ren nid) = activePh nid
  nullPres : ∀ {r} (nid : Idx st.ntSig r), isNull' (s.ren nid) = isNull nid
  phFresh : ∀ {r} (nid : Idx s.st.ntSig r), activePh' nid = true → ∃ old : Idx st.ntSig r, nid = s.ren old
  ntNullPres : ∀ {r} (nid : Idx st.ntSig r) (b : Bool),
    NTNullBound st isNull nid b → NTNullBound s.st isNull' (s.ren nid) b
  valNotPh : ∀ {α} (i : Idx recs α), activePh' (HList.lookup i s.val) = false
  valNullBound : ∀ {α} (i : Idx recs α),
    NTNullBound s.st isNull' (HList.lookup i s.val) (CtxTp.lookup i tps).nullable
  sem : ∀ (Φ' : Oracle Tok s.st.ntSig),
    OracleValid activePh' Φ' →
    (∀ {r} (nid : Idx st.ntSig r) (w : List Tok),
      MatchesOpen_NT s.st Φ' (s.ren nid) w ↔ MatchesOpen_NT st (fun i => Φ' (s.ren i)) nid w) ∧
    (∀ (ρ : LangEnv Tok fullCtx),
      EnvSatisfies ρ Γ →
      EnvSemInv st (fun i => Φ' (s.ren i)) ρ env →
      ∀ {α} (i : Idx recs α) (w : List Tok),
        MatchesOpen_NT s.st Φ' (HList.lookup i s.val) w ↔ MatchesG ρ (lookupRecBind i binds) w)

def NormRecPost [Action arr]
    (st : OpenState arr Tok Payload) (activePh isNull : NTPred st.ntSig)
    {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) (env : NormEnv st.ntSig fullCtx)
    {recs : List Type} (binds : RecBinds arr Tok Payload fullCtx recs)
    (tps : CtxTp Tok recs)
    (s : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs)) : Prop :=
  ∃ (k : Nat) (activePh' isNull' : NTPred s.st.ntSig),
    NormRecPostData st activePh isNull Γ env binds tps s k activePh' isNull'

private theorem envSynInv_lift [Action arr]
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {ann : AnnGrammar arr Tok Payload ctx α}
    {s : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' nl' : NTPred s.st.ntSig}
    (hEnv : EnvSynInv st ph nl Γ env)
    (hPost : NormPostData st ph nl Γ env g ann s k ph' nl') :
    EnvSynInv s.st ph' nl' Γ (HList.map (EnvBind.rename s.ren) env) := by
  intro β idx
  rw [lookup_hlist_map]
  have hI := hEnv idx
  cases hLk : HList.lookup idx env with
  | envFix alpha =>
    rw [hLk] at hI
    simp only [EnvBind.rename]
    exact ⟨by rw [hPost.phPres alpha]; exact hI.1, by rw [hPost.nullPres alpha]; exact hI.2⟩
  | envLet nid =>
    rw [hLk] at hI
    simp only [EnvBind.rename]
    exact ⟨by rw [hPost.phPres nid]; exact hI.1, hPost.ntNullPres nid _ hI.2⟩

omit [DecidableEq Tok] in
private theorem envSemInv_lift [Action arr]
    {st1 st2 : OpenState arr Tok Payload} {r : Ren st1.ntSig st2.ntSig}
    {Φ2 : Oracle Tok st2.ntSig} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {env : NormEnv st1.ntSig ctx}
    (hOld : ∀ {x} (nid : Idx st1.ntSig x) (w : List Tok),
      MatchesOpen_NT st2 Φ2 (r nid) w ↔ MatchesOpen_NT st1 (fun i => Φ2 (r i)) nid w)
    (hSem : EnvSemInv st1 (fun i => Φ2 (r i)) ρ env) :
    EnvSemInv st2 Φ2 ρ (HList.map (EnvBind.rename r) env) := by
  intro β idx
  rw [lookup_hlist_map]
  have hI := hSem idx
  cases hLk : HList.lookup idx env with
  | envFix alpha => rw [hLk] at hI; exact hI
  | envLet nid =>
    rw [hLk] at hI
    intro w
    exact (hOld nid w).trans (hI w)

omit [DecidableEq Tok] in
private theorem oracleValid_pullback [Action arr]
    {st1 st2 : OpenState arr Tok Payload} {r : Ren st1.ntSig st2.ntSig}
    {ph1 : NTPred st1.ntSig} {ph2 : NTPred st2.ntSig} {Φ2 : Oracle Tok st2.ntSig}
    (hPres : ∀ {x} (nid : Idx st1.ntSig x), ph2 (r nid) = ph1 nid)
    (hV2 : OracleValid ph2 Φ2) :
    OracleValid ph1 (fun i => Φ2 (r i)) :=
  fun nid hF => hV2 (r nid) ((hPres nid).trans hF)

/- Main compositional soundness theorem for DGNF normalization (`DGNFNorm.norm` / `normRecBinds`),
   covering ALL 12 grammar combinators including mutually recursive `fixRec`. -/
mutual
theorem norm_sound [Action arr] :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} →
    {α : Type} → {g : Grammar arr Tok Payload ctx α} →
    {ann : AnnGrammar arr Tok Payload ctx α} →
    AnnChecked Γ g ann →
    ∀ (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
      (env : NormEnv st.ntSig ctx),
      StateInv st ph nl →
      EnvSynInv st ph nl Γ env →
      NormPost st ph nl Γ env g ann (DGNFNorm.norm st env ann)
  -- 1. eps
  | _, _, _, _, _, .eps (v := v), st, ph, nl, env, hSt, _ => by
    simp only [DGNFNorm.norm]
    refine ⟨1, NTPred.weaken ph false, NTPred.weaken nl false,
      { hShift := shiftRen_weaken
        hSt' := freshNT_stateInv hSt ⟨none, [], [], some v⟩ (fun _ h => by cases h)
        phPres := fun _ => rfl
        nullPres := fun _ => rfl
        phFresh := fun nid hP => by cases nid with | here => cases hP | there i => exact ⟨i, rfl⟩
        ntNullPres := fun nid b hB => freshNT_ntNullBound_pres _ _ (fun _ => rfl) nid b hB
        valNotPh := rfl
        valNullBound := ⟨fun _ => rfl, fun _ h => by cases h⟩
        sem := fun Φ' hV' => by
          refine ⟨fun nid w => freshNT_NT_iff_valid st _ Φ' nid w, fun ρ _ _ w => ?_⟩
          rw [freshNT_here_iff_valid st _ Φ' (hV' .here rfl) w, matchesG_eps]
          simp }⟩
  -- 2. tok
  | _, _, _, _, _, .tok (t := t), st, ph, nl, env, hSt, _ => by
    simp only [DGNFNorm.norm]
    refine ⟨1, NTPred.weaken ph false, NTPred.weaken nl false,
      { hShift := shiftRen_weaken
        hSt' := freshNT_stateInv hSt ⟨none, [⟨t, .nil⟩], [], none⟩ (fun _ h => by cases h)
        phPres := fun _ => rfl
        nullPres := fun _ => rfl
        phFresh := fun nid hP => by cases nid with | here => cases hP | there i => exact ⟨i, rfl⟩
        ntNullPres := fun nid b hB => freshNT_ntNullBound_pres _ _ (fun _ => rfl) nid b hB
        valNotPh := rfl
        valNullBound := ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
        sem := fun Φ' hV' => by
          refine ⟨fun nid w => freshNT_NT_iff_valid st _ Φ' nid w, fun ρ _ _ w => ?_⟩
          rw [freshNT_here_iff_valid st _ Φ' (hV' .here rfl) w, matchesG_tok]
          simp only [Option.isSome_none, Bool.false_eq_true, false_and, List.mem_singleton,
            List.not_mem_nil, exists_false, or_false, false_or]
          constructor
          · rintro ⟨tp, rfl, w', rfl, hS⟩; cases hS; rfl
          · rintro rfl; exact ⟨(⟨t, .nil⟩ : TermProd st.ntSig st.loopSig arr Tok Payload (Payload t)), rfl, [], rfl, .nil⟩ }⟩
  -- 3. bot
  | _, _, _, _, _, .bot, st, ph, nl, env, hSt, _ => by
    simp only [DGNFNorm.norm]
    refine ⟨1, NTPred.weaken ph false, NTPred.weaken nl false,
      { hShift := shiftRen_weaken
        hSt' := freshNT_stateInv hSt OpenNTDef.empty (fun _ h => by cases h)
        phPres := fun _ => rfl
        nullPres := fun _ => rfl
        phFresh := fun nid hP => by cases nid with | here => cases hP | there i => exact ⟨i, rfl⟩
        ntNullPres := fun nid b hB => freshNT_ntNullBound_pres _ _ (fun _ => rfl) nid b hB
        valNotPh := rfl
        valNullBound := ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
        sem := fun Φ' hV' => by
          refine ⟨fun nid w => freshNT_NT_iff_valid st _ Φ' nid w, fun ρ _ _ w => ?_⟩
          rw [freshNT_here_iff_valid st _ Φ' (hV' .here rfl) w, matchesG_bot]
          simp [OpenNTDef.empty] }⟩
  -- 4. map
  | _, Γ, _, _, _, .map (f := f) (g := g) (a := a) hG, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env a
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
    let d1 := HList.lookup s1.val s1.st.nts
    let mappedTerms : List (TermProd s1.st.ntSig s1.st.loopSig arr Tok Payload _) :=
      d1.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map f .nil)⟩
    let mappedVars : List (VarProd s1.st.ntSig s1.st.loopSig arr _) :=
      d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map f .nil)⟩
    let def2 : OpenNTDef s1.st.ntSig s1.st.loopSig arr Tok Payload _ :=
      ⟨d1.label, mappedTerms, mappedVars, d1.eps.map (Action.actComp f)⟩
    have hDefPure : ∀ vp ∈ def2.vars, nl1 vp.varId = true → vp.seq.extractPureMap.isSome = true := by
      intro vp hM hN
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact extractPureMap_append_map vp0.seq f (h1.hSt'.ntPureNull s1.val vp0 hM0 hN)
    refine ⟨k1 + 1, NTPred.weaken ph1 false, NTPred.weaken nl1 false,
      { hShift := shiftRen_comp h1.hShift shiftRen_weaken
        hSt' := freshNT_stateInv h1.hSt' def2 hDefPure
        phPres := fun nid => h1.phPres nid
        nullPres := fun nid => h1.nullPres nid
        phFresh := fun nid hP => by
          cases nid with
          | here => cases hP
          | there i =>
            rcases h1.phFresh i hP with ⟨old, rfl⟩
            exact ⟨old, rfl⟩
        ntNullPres := fun nid b hB =>
          freshNT_ntNullBound_pres def2 _ (fun _ => rfl) (s1.ren nid) b (h1.ntNullPres nid b hB)
        valNotPh := rfl
        valNullBound := by
          refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
          · change (d1.eps.map (Action.actComp f)).isSome = true at hE
            rw [Option.isSome_map] at hE
            exact h1.valNullBound.1 hE
          · change vp ∈ (def2.vars.map (VarProd.rename Ren.weaken Ren.id)) at hM
            rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
            rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
            have h0 := h1.valNullBound.2 vp0 hM0 hN
            exact ⟨h0.1, by
              change ((NTSeq.append vp0.seq (.map f .nil)).rename Ren.weaken Ren.id).extractPureMap.isSome = true
              rw [extractPureMap_rename]
              exact extractPureMap_append_map vp0.seq f h0.2⟩
        sem := fun Φ2 hV2 => by
          let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (.there i)
          have hV1 : OracleValid ph1 Φ1 := fun i hi => hV2 (.there i) hi
          have hSem1 := h1.sem Φ1 hV1
          refine ⟨fun nid w => (freshNT_NT_iff_valid s1.st def2 Φ2 (s1.ren nid) w).trans (hSem1.1 nid w),
                  fun ρ hSat hEnvSem w => ?_⟩
          rw [freshNT_here_iff_valid s1.st def2 Φ2 (hV2 .here rfl) w, matchesG_map,
              ← hSem1.2 ρ hSat hEnvSem w,
              matchesOpen_NT_unfold s1.st Φ1 s1.val (hV1 s1.val h1.valNotPh) w]
          dsimp only [def2, mappedTerms, mappedVars, d1]
          constructor
          · rintro (⟨hE, rfl⟩ | ⟨tp, hM, w', rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩)
            · rw [Option.isSome_map] at hE; exact Or.inl ⟨hE, rfl⟩
            · rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
              rcases (matchesOpen_seq_append tp0.seq (.map f .nil)).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
              have hNil := (matchesOpen_seq_map_nil s1.st Φ1 f wb).mp hSb
              subst hNil
              exact Or.inr (Or.inl ⟨tp0, hM0, wa, by simp, hSa⟩)
            · rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
              rcases (matchesOpen_seq_append vp0.seq (.map f .nil)).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
              have hNil := (matchesOpen_seq_map_nil s1.st Φ1 f wb).mp hSb
              subst hNil
              exact Or.inr (Or.inr ⟨vp0, hM0, w1, wa, by simp, hV, hSa⟩)
          · rintro (⟨hE, rfl⟩ | ⟨tp0, hM0, w', rfl, hS⟩ | ⟨vp0, hM0, w1, w2, rfl, hV, hS⟩)
            · exact Or.inl ⟨by rw [Option.isSome_map]; exact hE, rfl⟩
            · refine Or.inr (Or.inl ⟨⟨tp0.tok, NTSeq.append tp0.seq (.map f .nil)⟩,
                List.mem_map.mpr ⟨tp0, hM0, rfl⟩, w', rfl, ?_⟩)
              exact (matchesOpen_seq_append tp0.seq (.map f .nil)).mpr
                ⟨w', [], by simp, hS, .map .nil⟩
            · refine Or.inr (Or.inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq (.map f .nil)⟩,
                List.mem_map.mpr ⟨vp0, hM0, rfl⟩, w1, w2, rfl, hV, ?_⟩)
              exact (matchesOpen_seq_append vp0.seq (.map f .nil)).mpr
                ⟨w2, [], by simp, hS, .map .nil⟩ }⟩
  -- 5. seq
  | _, Γ, _, _, _, .seq (g1 := g1) (a1 := a1) (g2 := g2) (a2 := a2) hG1 hG2 hSep, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    split
    · rename_i hEmp
      refine ⟨1, NTPred.weaken ph false, NTPred.weaken nl false,
        { hShift := shiftRen_weaken
          hSt' := freshNT_stateInv hSt OpenNTDef.empty (fun _ h => by cases h)
          phPres := fun _ => rfl
          nullPres := fun _ => rfl
          phFresh := fun nid hP => by cases nid with | here => cases hP | there i => exact ⟨i, rfl⟩
          ntNullPres := fun nid b hB => freshNT_ntNullBound_pres _ _ (fun _ => rfl) nid b hB
          valNotPh := rfl
          valNullBound := ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
          sem := fun Φ' hV' => by
            refine ⟨fun nid w => freshNT_NT_iff_valid st _ Φ' nid w, fun ρ hSat _ w => ?_⟩
            rw [freshNT_here_iff_valid st _ Φ' (hV' .here rfl) w, matchesG_seq]
            simp only [OpenNTDef.empty, Option.isSome_none, Bool.false_eq_true, false_and,
              List.not_mem_nil, exists_false, or_self, false_iff]
            rintro ⟨w1, w2, _, hm1, hm2⟩
            rcases Bool.or_eq_true _ _ |>.mp hEmp with hE1 | hE2
            · exact isEmptyType_no_match hSat (annChecked_hasType hG1) hE1 w1 hm1
            · exact isEmptyType_no_match hSat (annChecked_hasType hG2) hE2 w2 hm2 }⟩
    · let s1 := DGNFNorm.norm st env a1
      rcases norm_sound hG1 st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
      let env1 : NormEnv s1.st.ntSig _ := HList.map (EnvBind.rename s1.ren) env
      have hEnvSyn1 : EnvSynInv s1.st ph1 nl1 Γ env1 := envSynInv_lift hEnvSyn h1
      let s2 := DGNFNorm.norm s1.st env1 a2
      rcases norm_sound hG2 s1.st ph1 nl1 env1 h1.hSt' hEnvSyn1 with ⟨k2, ph2, nl2, h2⟩
      let n1 := s2.ren s1.val
      let n2 := s2.val
      let d1 := HList.lookup n1 s2.st.nts
      have hLeftNotNull : a1.tp.nullable = false := Tp.separable_not_left_nullable hSep
      have hN1Null : NTNullBound s2.st nl2 n1 false := by
        have hB1 := h2.ntNullPres s1.val a1.tp.nullable h1.valNullBound
        rw [hLeftNotNull] at hB1; exact hB1
      have hD1Eps : d1.eps = none := by
        cases he : d1.eps with
        | none => rfl
        | some _ => exfalso; have := hN1Null.1 (by simp [d1, he]); cases this
      have hD1VarsNoNull : ∀ vp ∈ d1.vars, nl2 vp.varId = false := by
        intro vp hM
        cases hn : nl2 vp.varId with
        | false => rfl
        | true => exfalso; have := (hN1Null.2 vp hM hn).1; cases this
      let seqTerms : List (TermProd s2.st.ntSig s2.st.loopSig arr Tok Payload _) :=
        d1.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.cons n2 .nil)⟩
      let seqVars : List (VarProd s2.st.ntSig s2.st.loopSig arr _) :=
        d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.cons n2 .nil)⟩
      let def3 : OpenNTDef s2.st.ntSig s2.st.loopSig arr Tok Payload _ :=
        ⟨d1.label, seqTerms, seqVars, none⟩
      have hDefPure : ∀ vp ∈ def3.vars, nl2 vp.varId = true → vp.seq.extractPureMap.isSome = true := by
        intro vp hM hN
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        rw [hD1VarsNoNull vp0 hM0] at hN; cases hN
      refine ⟨(k1 + k2) + 1, NTPred.weaken ph2 false, NTPred.weaken nl2 false,
        { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
          hSt' := freshNT_stateInv h2.hSt' def3 hDefPure
          phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
          nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
          phFresh := fun nid hP => by
            cases nid with
            | here => cases hP
            | there i =>
              rcases h2.phFresh i hP with ⟨old1, rfl⟩
              have hP1 : ph1 old1 = true := (h2.phPres old1).symm.trans hP
              rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
              exact ⟨old0, rfl⟩
          ntNullPres := fun nid b hB =>
            freshNT_ntNullBound_pres def3 _ (fun _ => rfl) (s2.ren (s1.ren nid)) b
              (h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB))
          valNotPh := rfl
          valNullBound := by
            refine ⟨(fun hE => by cases hE), (fun vp hM hN => ?_)⟩
            change vp ∈ (def3.vars.map (VarProd.rename Ren.weaken Ren.id)) at hM
            rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
            rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
            change nl2 vp0.varId = true at hN
            rw [hD1VarsNoNull vp0 hM0] at hN; cases hN
          sem := fun Φ3 hV3 => by
            dsimp only
            let Φ2 : Oracle Tok s2.st.ntSig := fun i => Φ3 (.there i)
            have hV2 : OracleValid ph2 Φ2 := fun i hi => hV3 (.there i) hi
            have hSem2 := h2.sem Φ2 hV2
            let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (s2.ren i)
            have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
            have hSem1 := h1.sem Φ1 hV1
            refine ⟨fun nid w =>
              (freshNT_NT_iff_valid s2.st def3 Φ3 (s2.ren (s1.ren nid)) w).trans
                ((hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w)),
              fun ρ hSat hEnvSem w => ?_⟩
            have hEnvSem1 : EnvSemInv s1.st Φ1 ρ env1 := envSemInv_lift hSem1.1 hEnvSem
            have hN1Phi : Φ2 n1 = none := hV2 n1 ((h2.phPres s1.val).trans h1.valNotPh)
            have hN1Iff : ∀ w1, MatchesOpen_NT s2.st Φ2 n1 w1 ↔ MatchesG ρ g1 w1 :=
              fun w1 => (hSem2.1 s1.val w1).trans (hSem1.2 ρ hSat hEnvSem w1)
            have hN2Iff : ∀ w2, MatchesOpen_NT s2.st Φ2 n2 w2 ↔ MatchesG ρ g2 w2 :=
              fun w2 => hSem2.2 ρ hSat hEnvSem1 w2
            change MatchesOpen_NT (DGNFNorm.freshNT s2.st def3).st Φ3 (DGNFNorm.freshNT s2.st def3).val w ↔ _
            rw [freshNT_here_iff_valid s2.st def3 Φ3 (hV3 .here rfl) w, matchesG_seq]
            dsimp only [def3, seqTerms, seqVars, d1]
            constructor
            · rintro (⟨hE, _⟩ | ⟨tp, hM, w', rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩)
              · cases hE
              · rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
                rcases (matchesOpen_seq_append tp0.seq (.cons n2 .nil)).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
                have hWb := (matchesOpen_seq_cons_nil s2.st Φ2 n2 wb).mp hSb
                refine ⟨tp0.tok :: wa, wb, rfl, (hN1Iff _).mp (.term hM0 hSa), (hN2Iff _).mp hWb⟩
              · rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
                rcases (matchesOpen_seq_append vp0.seq (.cons n2 .nil)).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
                have hWb := (matchesOpen_seq_cons_nil s2.st Φ2 n2 wb).mp hSb
                refine ⟨w1 ++ wa, wb, by simp [List.append_assoc],
                  (hN1Iff _).mp (.var hM0 hV hSa), (hN2Iff _).mp hWb⟩
            · rintro ⟨w1, w2, rfl, hm1, hm2⟩
              have hO1 := (matchesOpen_NT_unfold s2.st Φ2 n1 hN1Phi w1).mp ((hN1Iff w1).mpr hm1)
              have hO2 := (hN2Iff w2).mpr hm2
              rcases hO1 with ⟨hE, _⟩ | ⟨tp0, hM0, w', rfl, hS0⟩ | ⟨vp0, hM0, wa, wb, rfl, hV0, hS0⟩
              · rw [hD1Eps] at hE; cases hE
              · refine Or.inr (Or.inl ⟨⟨tp0.tok, NTSeq.append tp0.seq (.cons n2 .nil)⟩,
                  List.mem_map.mpr ⟨tp0, hM0, rfl⟩, w' ++ w2, rfl, ?_⟩)
                exact (matchesOpen_seq_append tp0.seq (.cons n2 .nil)).mpr
                  ⟨w', w2, rfl, hS0, (matchesOpen_seq_cons_nil s2.st Φ2 n2 w2).mpr hO2⟩
              · refine Or.inr (Or.inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq (.cons n2 .nil)⟩,
                  List.mem_map.mpr ⟨vp0, hM0, rfl⟩, wa, wb ++ w2, by simp [List.append_assoc], hV0, ?_⟩)
                exact (matchesOpen_seq_append vp0.seq (.cons n2 .nil)).mpr
                  ⟨wb, w2, rfl, hS0, (matchesOpen_seq_cons_nil s2.st Φ2 n2 w2).mpr hO2⟩ }⟩
  -- 6. alt
  | _, Γ, _, _, _, .alt (g1 := g1) (a1 := a1) (g2 := g2) (a2 := a2) hG1 hG2 _, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env a1
    rcases norm_sound hG1 st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
    let env1 : NormEnv s1.st.ntSig _ := HList.map (EnvBind.rename s1.ren) env
    have hEnvSyn1 : EnvSynInv s1.st ph1 nl1 Γ env1 := envSynInv_lift hEnvSyn h1
    let s2 := DGNFNorm.norm s1.st env1 a2
    rcases norm_sound hG2 s1.st ph1 nl1 env1 h1.hSt' hEnvSyn1 with ⟨k2, ph2, nl2, h2⟩
    let n1 := s2.ren s1.val
    let n2 := s2.val
    let d1 := HList.lookup n1 s2.st.nts
    let d2 := HList.lookup n2 s2.st.nts
    let def3 : OpenNTDef s2.st.ntSig s2.st.loopSig arr Tok Payload _ :=
      ⟨none, d1.terms ++ d2.terms, d1.vars ++ d2.vars, d1.eps.orElse (fun _ => d2.eps)⟩
    have hB1 := h2.ntNullPres s1.val a1.tp.nullable h1.valNullBound
    have hB2 := h2.valNullBound
    have hDefPure : ∀ vp ∈ def3.vars, nl2 vp.varId = true → vp.seq.extractPureMap.isSome = true := by
      intro vp hM hN
      rcases List.mem_append.mp hM with h1m | h2m
      · exact h2.hSt'.ntPureNull n1 vp h1m hN
      · exact h2.hSt'.ntPureNull n2 vp h2m hN
    refine ⟨(k1 + k2) + 1, NTPred.weaken ph2 false, NTPred.weaken nl2 false,
      { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
        hSt' := freshNT_stateInv h2.hSt' def3 hDefPure
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
        phFresh := fun nid hP => by
          cases nid with
          | here => cases hP
          | there i =>
            rcases h2.phFresh i hP with ⟨old1, rfl⟩
            have hP1 : ph1 old1 = true := (h2.phPres old1).symm.trans hP
            rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
            exact ⟨old0, rfl⟩
        ntNullPres := fun nid b hB =>
          freshNT_ntNullBound_pres def3 _ (fun _ => rfl) (s2.ren (s1.ren nid)) b
            (h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB))
        valNotPh := rfl
        valNullBound := by
          refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
          · change (d1.eps.orElse (fun _ => d2.eps)).isSome = true at hE
            change (a1.tp.nullable || a2.tp.nullable) = true
            rcases (option_orElse_isSome _ _).mp hE with hE1 | hE2
            · simp [hB1.1 hE1]
            · simp [hB2.1 hE2]
          · change vp ∈ (def3.vars.map (VarProd.rename Ren.weaken Ren.id)) at hM
            rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
            change nl2 vp0.varId = true at hN
            change (a1.tp.nullable || a2.tp.nullable) = true ∧
              (vp0.seq.rename Ren.weaken Ren.id).extractPureMap.isSome = true
            rw [extractPureMap_rename]
            rcases List.mem_append.mp hM0 with h1m | h2m
            · have h0 := hB1.2 vp0 h1m hN; exact ⟨by simp [h0.1], h0.2⟩
            · have h0 := hB2.2 vp0 h2m hN; exact ⟨by simp [h0.1], h0.2⟩
        sem := fun Φ3 hV3 => by
          dsimp only
          let Φ2 : Oracle Tok s2.st.ntSig := fun i => Φ3 (.there i)
          have hV2 : OracleValid ph2 Φ2 := fun i hi => hV3 (.there i) hi
          have hSem2 := h2.sem Φ2 hV2
          let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (s2.ren i)
          have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
          have hSem1 := h1.sem Φ1 hV1
          refine ⟨fun nid w =>
            (freshNT_NT_iff_valid s2.st def3 Φ3 (s2.ren (s1.ren nid)) w).trans
              ((hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w)),
            fun ρ hSat hEnvSem w => ?_⟩
          have hEnvSem1 : EnvSemInv s1.st Φ1 ρ env1 := envSemInv_lift hSem1.1 hEnvSem
          have hN1Phi : Φ2 n1 = none := hV2 n1 ((h2.phPres s1.val).trans h1.valNotPh)
          have hN2Phi : Φ2 n2 = none := hV2 n2 h2.valNotPh
          have hN1Iff : MatchesOpen_NT s2.st Φ2 n1 w ↔ MatchesG ρ g1 w :=
            (hSem2.1 s1.val w).trans (hSem1.2 ρ hSat hEnvSem w)
          have hN2Iff : MatchesOpen_NT s2.st Φ2 n2 w ↔ MatchesG ρ g2 w :=
            hSem2.2 ρ hSat hEnvSem1 w
          change MatchesOpen_NT (DGNFNorm.freshNT s2.st def3).st Φ3 (DGNFNorm.freshNT s2.st def3).val w ↔ _
          rw [freshNT_here_iff_valid s2.st def3 Φ3 (hV3 .here rfl) w, matchesG_alt, ← hN1Iff, ← hN2Iff,
              matchesOpen_NT_unfold s2.st Φ2 n1 hN1Phi w,
              matchesOpen_NT_unfold s2.st Φ2 n2 hN2Phi w]
          dsimp only [def3, d1, d2]
          constructor
          · rintro (⟨hE, rfl⟩ | ⟨tp, hM, w', rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩)
            · rcases (option_orElse_isSome _ _).mp hE with hE1 | hE2
              · exact Or.inl (Or.inl ⟨hE1, rfl⟩)
              · exact Or.inr (Or.inl ⟨hE2, rfl⟩)
            · rcases List.mem_append.mp hM with h1m | h2m
              · exact Or.inl (Or.inr (Or.inl ⟨tp, h1m, w', rfl, hS⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨tp, h2m, w', rfl, hS⟩))
            · rcases List.mem_append.mp hM with h1m | h2m
              · exact Or.inl (Or.inr (Or.inr ⟨vp, h1m, w1, w2, rfl, hV, hS⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨vp, h2m, w1, w2, rfl, hV, hS⟩))
          · rintro ((⟨hE, rfl⟩ | ⟨tp, hM, w', rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩) |
                    (⟨hE, rfl⟩ | ⟨tp, hM, w', rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩))
            · exact Or.inl ⟨(option_orElse_isSome _ _).mpr (Or.inl hE), rfl⟩
            · exact Or.inr (Or.inl ⟨tp, List.mem_append_left _ hM, w', rfl, hS⟩)
            · exact Or.inr (Or.inr ⟨vp, List.mem_append_left _ hM, w1, w2, rfl, hV, hS⟩)
            · exact Or.inl ⟨(option_orElse_isSome _ _).mpr (Or.inr hE), rfl⟩
            · exact Or.inr (Or.inl ⟨tp, List.mem_append_right _ hM, w', rfl, hS⟩)
            · exact Or.inr (Or.inr ⟨vp, List.mem_append_right _ hM, w1, w2, rfl, hV, hS⟩) }⟩
  -- 7. var
  | _, Γ, _, _, _, .var (i := idx), st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    have hSyn := hEnvSyn idx
    cases hLk : HList.lookup idx env with
    | envLet nid =>
      rw [hLk] at hSyn
      refine ⟨0, ph, nl,
        { hShift := shiftRen_id
          hSt' := hSt
          phPres := fun _ => rfl
          nullPres := fun _ => rfl
          phFresh := fun i _ => ⟨i, rfl⟩
          ntNullPres := fun _ _ h => h
          valNotPh := hSyn.1
          valNullBound := hSyn.2
          sem := fun Φ' _ => by
            refine ⟨fun _ _ => Iff.rfl, fun ρ _ hEnvSem w => ?_⟩
            have hS := hEnvSem idx
            rw [hLk] at hS
            rw [matchesG_var]
            exact hS w }⟩
    | envFix alpha =>
      rw [hLk] at hSyn
      let defV : OpenNTDef st.ntSig st.loopSig arr Tok Payload _ :=
        ⟨none, [], [⟨_, alpha, .nil⟩], none⟩
      have hDefPure : ∀ vp ∈ defV.vars, nl vp.varId = true → vp.seq.extractPureMap.isSome = true := by
        intro vp hM _
        rcases List.mem_singleton.mp hM with rfl
        rfl
      refine ⟨1, NTPred.weaken ph false, NTPred.weaken nl false,
        { hShift := shiftRen_weaken
          hSt' := freshNT_stateInv hSt defV hDefPure
          phPres := fun _ => rfl
          nullPres := fun _ => rfl
          phFresh := fun nid hP => by cases nid with | here => cases hP | there i => exact ⟨i, rfl⟩
          ntNullPres := fun nid b hB => freshNT_ntNullBound_pres defV _ (fun _ => rfl) nid b hB
          valNotPh := rfl
          valNullBound := by
            refine ⟨(fun hE => by cases hE), (fun vp hM hN => ?_)⟩
            change vp ∈ defV.vars.map (VarProd.rename Ren.weaken Ren.id) at hM
            rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
            rcases List.mem_singleton.mp hM0 with rfl
            change nl alpha = true at hN
            exact ⟨by change (CtxTp.lookup idx Γ).nullable = true; rw [← hSyn.2]; exact hN, rfl⟩
          sem := fun Φ' hV' => by
            let Φ : Oracle Tok st.ntSig := fun i => Φ' (.there i)
            refine ⟨fun nid w => freshNT_NT_iff_valid st defV Φ' nid w, fun ρ _ hEnvSem w => ?_⟩
            have hS := hEnvSem idx
            rw [hLk] at hS
            rw [freshNT_here_iff_valid st defV Φ' (hV' .here rfl) w, matchesG_var]
            simp only [defV, Option.isSome_none, Bool.false_eq_true, false_and,
              List.not_mem_nil, exists_false, List.mem_singleton, false_or]
            have hAlp := matchesOpen_NT_empty_iff st Φ alpha (hSt.phEmpty alpha hSyn.1) hS
            constructor
            · rintro ⟨vp, rfl, w1, w2, rfl, hV, hSeq⟩
              cases hSeq
              simpa using (hAlp w1).mp hV
            · intro hw
              exact ⟨(⟨_, alpha, .nil⟩ : VarProd st.ntSig st.loopSig arr _), rfl, w, [], by simp, (hAlp w).mpr hw, .nil⟩ }⟩
  -- 8. letIn
  | ctx, Γ, _, _, _, .letIn (α := α) (g := g) (ag := ag) (body := body) (ab := ab) hG hB, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env ag
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
    let env1 : NormEnv s1.st.ntSig (_ :: _) := .cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)
    have hEnvSyn1 : EnvSynInv s1.st ph1 nl1 (.cons ag.tp Γ) env1 := by
      intro β idx
      cases idx with
      | here => exact ⟨h1.valNotPh, h1.valNullBound⟩
      | there idx' => exact envSynInv_lift hEnvSyn h1 idx'
    let s2 := DGNFNorm.norm s1.st env1 ab
    rcases norm_sound hB s1.st ph1 nl1 env1 h1.hSt' hEnvSyn1 with ⟨k2, ph2, nl2, h2⟩
    refine ⟨k1 + k2, ph2, nl2,
      { hShift := shiftRen_comp h1.hShift h2.hShift
        hSt' := h2.hSt'
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
        phFresh := fun nid hP => by
          rcases h2.phFresh nid hP with ⟨old1, rfl⟩
          have hP1 : ph1 old1 = true := (h2.phPres old1).symm.trans hP
          rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
          exact ⟨old0, rfl⟩
        ntNullPres := fun nid b hB => h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB)
        valNotPh := h2.valNotPh
        valNullBound := h2.valNullBound
        sem := fun Φ2 hV2 => by
          dsimp only
          have hSem2 := h2.sem Φ2 hV2
          let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (s2.ren i)
          have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
          have hSem1 := h1.sem Φ1 hV1
          refine ⟨fun nid w => (hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w),
                  fun ρ hSat hEnvSem w => ?_⟩
          let ρ1 : LangEnv Tok (α :: ctx) := HList.cons (MatchesG ρ g) ρ
          have hSat1 : EnvSatisfies ρ1 (HList.cons (α := α) ag.tp Γ) := by
            unfold EnvSatisfies
            exact ⟨hasType_sound hSat (annChecked_hasType hG), hSat⟩
          have hEnvSem1 : EnvSemInv s1.st Φ1 ρ1 env1 := by
            intro β idx
            cases idx with
            | here => exact fun w' => hSem1.2 ρ hSat hEnvSem w'
            | there idx' => exact envSemInv_lift hSem1.1 hEnvSem idx'
          rw [matchesG_letIn]
          exact hSem2.2 ρ1 hSat1 hEnvSem1 w }⟩
  -- 9. label
  | _, Γ, _, _, _, .label (lbl := lbl) (g := g) (a := a) hG, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env a
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
    let d1 := HList.lookup s1.val s1.st.nts
    let def2 : OpenNTDef s1.st.ntSig s1.st.loopSig arr Tok Payload _ := { d1 with label := some lbl }
    have hDefPure : ∀ vp ∈ def2.vars, nl1 vp.varId = true → vp.seq.extractPureMap.isSome = true :=
      fun vp hM hN => h1.hSt'.ntPureNull s1.val vp hM hN
    refine ⟨k1 + 1, NTPred.weaken ph1 false, NTPred.weaken nl1 false,
      { hShift := shiftRen_comp h1.hShift shiftRen_weaken
        hSt' := freshNT_stateInv h1.hSt' def2 hDefPure
        phPres := fun nid => h1.phPres nid
        nullPres := fun nid => h1.nullPres nid
        phFresh := fun nid hP => by
          cases nid with
          | here => cases hP
          | there i => rcases h1.phFresh i hP with ⟨old, rfl⟩; exact ⟨old, rfl⟩
        ntNullPres := fun nid b hB =>
          freshNT_ntNullBound_pres def2 _ (fun _ => rfl) (s1.ren nid) b (h1.ntNullPres nid b hB)
        valNotPh := rfl
        valNullBound := by
          refine ⟨fun hE => h1.valNullBound.1 hE, fun vp hM hN => ?_⟩
          change vp ∈ (d1.vars.map (VarProd.rename Ren.weaken Ren.id)) at hM
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          have h0 := h1.valNullBound.2 vp0 hM0 hN
          exact ⟨h0.1, by change (vp0.seq.rename Ren.weaken Ren.id).extractPureMap.isSome = true; rw [extractPureMap_rename]; exact h0.2⟩
        sem := fun Φ2 hV2 => by
          let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (.there i)
          have hV1 : OracleValid ph1 Φ1 := fun i hi => hV2 (.there i) hi
          have hSem1 := h1.sem Φ1 hV1
          refine ⟨fun nid w => (freshNT_NT_iff_valid s1.st def2 Φ2 (s1.ren nid) w).trans (hSem1.1 nid w),
                  fun ρ hSat hEnvSem w => ?_⟩
          rw [freshNT_here_iff_valid s1.st def2 Φ2 (hV2 .here rfl) w, matchesG_label,
              ← hSem1.2 ρ hSat hEnvSem w,
              matchesOpen_NT_unfold s1.st Φ1 s1.val (hV1 s1.val h1.valNotPh) w] }⟩
  -- 10. foldL
  | _, Γ, _, _, _, .foldL (step := step) (init := initVal) (body := body) (ab := ab) hBody hSep, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    split
    · rename_i hEmp
      refine ⟨1, NTPred.weaken ph false, NTPred.weaken nl false,
        { hShift := shiftRen_weaken
          hSt' := freshNT_stateInv hSt ⟨none, [], [], some initVal⟩ (fun _ h => by cases h)
          phPres := fun _ => rfl
          nullPres := fun _ => rfl
          phFresh := fun nid hP => by cases nid with | here => cases hP | there i => exact ⟨i, rfl⟩
          ntNullPres := fun nid b hB => freshNT_ntNullBound_pres _ _ (fun _ => rfl) nid b hB
          valNotPh := rfl
          valNullBound := ⟨fun _ => rfl, fun _ h => by cases h⟩
          sem := fun Φ' hV' => by
            refine ⟨fun nid w => freshNT_NT_iff_valid st _ Φ' nid w, fun ρ hSat _ w => ?_⟩
            rw [freshNT_here_iff_valid st _ Φ' (hV' .here rfl) w, matchesG_foldL]
            simp only [Option.isSome_some, true_and, List.not_mem_nil, false_and, exists_false, or_false]
            constructor
            · rintro rfl; exact ⟨[], rfl, fun _ h => by cases h⟩
            · rintro ⟨ws, rfl, hAll⟩
              cases ws with
              | nil => rfl
              | cons x _ => exact False.elim (isEmptyType_no_match hSat (annChecked_hasType hBody) hEmp x (hAll x (List.Mem.head _))) }⟩
    · let s1 := DGNFNorm.norm st env ab
      rcases norm_sound hBody st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
      let bd := HList.lookup s1.val s1.st.nts
      have hBodyNotNull : ab.tp.nullable = false := Tp.separable_not_left_nullable hSep
      have hBodyNull : NTNullBound s1.st nl1 s1.val false := by
        have hB1 := h1.valNullBound; rw [hBodyNotNull] at hB1; exact hB1
      have hBdEps : bd.eps = none := by
        cases he : bd.eps with
        | none => rfl
        | some _ => exfalso; have := hBodyNull.1 (by simp [bd, he]); cases this
      have hBdVarsNoNull : ∀ vp ∈ bd.vars, nl1 vp.varId = false := by
        intro vp hM
        cases hn : nl1 vp.varId with
        | false => rfl
        | true => exfalso; have := (hBodyNull.2 vp hM hn).1; cases this
      let defL : OpenLoopDef s1.st.ntSig s1.st.loopSig arr Tok Payload _ :=
        ⟨bd.label, _, step, bd.terms, bd.vars⟩
      let stL := freshLoopState s1.st defL
      have hStL : StateInv stL ph1 nl1 := freshLoop_stateInv h1.hSt' defL hBdVarsNoNull
      let bd' := HList.lookup s1.val stL.nts
      let firstStep := Action.actComp step (Action.actPair (Action.actConst initVal) Action.actId)
      let wrapT : List (TermProd stL.ntSig stL.loopSig arr Tok Payload _) :=
        bd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map firstStep (.loop .here .nil))⟩
      let wrapV : List (VarProd stL.ntSig stL.loopSig arr _) :=
        bd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map firstStep (.loop .here .nil))⟩
      let def2 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload _ :=
        ⟨bd'.label, wrapT, wrapV, some initVal⟩
      have hBd'VarsNoNull : ∀ vp ∈ bd'.vars, nl1 vp.varId = false := by
        intro vp hM
        have hLk : HList.lookup s1.val stL.nts = bd.rename Ren.id Ren.weaken :=
          lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := s1.st.ntSig) (loopSig' := _ :: s1.st.loopSig) Ren.id Ren.weaken) s1.val s1.st.nts
        change vp ∈ (HList.lookup s1.val stL.nts).vars at hM
        rw [hLk] at hM
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        exact hBdVarsNoNull vp0 hM0
      have hDefPure : ∀ vp ∈ def2.vars, nl1 vp.varId = true → vp.seq.extractPureMap.isSome = true := by
        intro vp hM hN
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        rw [hBd'VarsNoNull vp0 hM0] at hN; cases hN
      refine ⟨k1 + 1, NTPred.weaken ph1 false, NTPred.weaken nl1 false,
        { hShift := shiftRen_comp h1.hShift shiftRen_weaken
          hSt' := freshNT_stateInv hStL def2 hDefPure
          phPres := fun nid => h1.phPres nid
          nullPres := fun nid => h1.nullPres nid
          phFresh := fun nid hP => by
            cases nid with
            | here => cases hP
            | there i => rcases h1.phFresh i hP with ⟨old, rfl⟩; exact ⟨old, rfl⟩
          ntNullPres := fun nid b hB =>
            freshNT_ntNullBound_pres def2 _ (fun _ => rfl) (s1.ren nid) b
              (freshLoop_ntNullBound_pres defL (s1.ren nid) b (h1.ntNullPres nid b hB))
          valNotPh := rfl
          valNullBound := by
            refine ⟨fun _ => rfl, fun vp hM hN => ?_⟩
            change vp ∈ def2.vars.map (VarProd.rename Ren.weaken Ren.id) at hM
            rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
            rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
            change nl1 vp0.varId = true at hN
            rw [hBd'VarsNoNull vp0 hM0] at hN; cases hN
          sem := fun Φ2 hV2 => by
            let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (.there i)
            have hV1 : OracleValid ph1 Φ1 := fun i hi => hV2 (.there i) hi
            have hSem1 := h1.sem Φ1 hV1
            refine ⟨fun nid w =>
              (freshNT_NT_iff_valid stL def2 Φ2 (s1.ren nid) w).trans
                ((freshLoop_NT_iff s1.st Φ1 defL (s1.ren nid) w).trans (hSem1.1 nid w)),
              fun ρ hSat hEnvSem w => ?_⟩
            have hBodyChar : ∀ x, MatchesG ρ body x ↔
                (∃ tp ∈ bd.terms, ∃ w', x = tp.tok :: w' ∧ MatchesOpen_Seq s1.st Φ1 tp.seq w') ∨
                (∃ vp ∈ bd.vars, ∃ w1 w2, x = w1 ++ w2 ∧
                  MatchesOpen_NT s1.st Φ1 vp.varId w1 ∧ MatchesOpen_Seq s1.st Φ1 vp.seq w2) := by
              intro x
              rw [← hSem1.2 ρ hSat hEnvSem x,
                  matchesOpen_NT_unfold s1.st Φ1 s1.val (hV1 s1.val h1.valNotPh) x]
              simp [bd, hBdEps]
            have hLoopIff : ∀ w2, MatchesOpen_Loop stL Φ1 .here w2 ↔ StarLang (MatchesG ρ body) w2 :=
              fun w2 => freshLoop_here_iff s1.st Φ1 bd.label step bd.terms bd.vars (MatchesG ρ body) hBodyChar w2
            have hBd'Eq : bd' = bd.rename Ren.id Ren.weaken :=
              lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := s1.st.ntSig) (loopSig' := _ :: s1.st.loopSig) Ren.id Ren.weaken) s1.val s1.st.nts
            change MatchesOpen_NT (DGNFNorm.freshNT stL def2).st Φ2 (DGNFNorm.freshNT stL def2).val w ↔ _
            rw [freshNT_here_iff_valid stL def2 Φ2 (hV2 .here rfl) w, matchesG_foldL, starLang_iff_nil_or_cons]
            dsimp only [def2, wrapT, wrapV]
            constructor
            · rintro (⟨_, rfl⟩ | ⟨tp, hM, w', rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩)
              · exact Or.inl rfl
              · rcases List.mem_map.mp hM with ⟨tp1, hM1, rfl⟩
                rw [hBd'Eq] at hM1
                rcases List.mem_map.mp hM1 with ⟨tp0, hM0, rfl⟩
                rcases (matchesOpen_seq_append _ _).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
                have hSa0 := (freshLoop_Seq_iff s1.st Φ1 defL tp0.seq wa).mp hSa
                have hWb := (hLoopIff wb).mp ((matchesOpen_seq_map_loop_nil stL Φ1 firstStep .here wb).mp hSb)
                exact Or.inr ⟨tp0.tok :: wa, wb, rfl, (hBodyChar _).mpr (Or.inl ⟨tp0, hM0, wa, rfl, hSa0⟩), hWb⟩
              · rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
                rw [hBd'Eq] at hM1
                rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
                rcases (matchesOpen_seq_append _ _).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
                have hV0 := (freshLoop_NT_iff s1.st Φ1 defL vp0.varId w1).mp hV
                have hSa0 := (freshLoop_Seq_iff s1.st Φ1 defL vp0.seq wa).mp hSa
                have hWb := (hLoopIff wb).mp ((matchesOpen_seq_map_loop_nil stL Φ1 firstStep .here wb).mp hSb)
                exact Or.inr ⟨w1 ++ wa, wb, by simp [List.append_assoc],
                  (hBodyChar _).mpr (Or.inr ⟨vp0, hM0, w1, wa, rfl, hV0, hSa0⟩), hWb⟩
            · rintro (rfl | ⟨w1, w2, rfl, hB1, hStar⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · have hL2 := (hLoopIff w2).mpr hStar
                rcases (hBodyChar w1).mp hB1 with ⟨tp0, hM0, wa, rfl, hSa0⟩ | ⟨vp0, hM0, wa, wb, rfl, hV0, hSa0⟩
                · have hM1 : tp0.rename Ren.id Ren.weaken ∈ bd'.terms := by
                    rw [hBd'Eq]; exact List.mem_map.mpr ⟨tp0, hM0, rfl⟩
                  refine Or.inr (Or.inl ⟨⟨tp0.tok, NTSeq.append (tp0.seq.rename Ren.id Ren.weaken) (.map firstStep (.loop .here .nil))⟩,
                    List.mem_map.mpr ⟨tp0.rename Ren.id Ren.weaken, hM1, rfl⟩, wa ++ w2, rfl, ?_⟩)
                  exact (matchesOpen_seq_append _ _).mpr
                    ⟨wa, w2, rfl, (freshLoop_Seq_iff s1.st Φ1 defL tp0.seq wa).mpr hSa0,
                     (matchesOpen_seq_map_loop_nil stL Φ1 firstStep .here w2).mpr hL2⟩
                · have hM1 : vp0.rename Ren.id Ren.weaken ∈ bd'.vars := by
                    rw [hBd'Eq]; exact List.mem_map.mpr ⟨vp0, hM0, rfl⟩
                  refine Or.inr (Or.inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append (vp0.seq.rename Ren.id Ren.weaken) (.map firstStep (.loop .here .nil))⟩,
                    List.mem_map.mpr ⟨vp0.rename Ren.id Ren.weaken, hM1, rfl⟩, wa, wb ++ w2, by simp [List.append_assoc],
                    (freshLoop_NT_iff s1.st Φ1 defL vp0.varId wa).mpr hV0, ?_⟩)
                  exact (matchesOpen_seq_append _ _).mpr
                    ⟨wb, w2, rfl, (freshLoop_Seq_iff s1.st Φ1 defL vp0.seq wb).mpr hSa0,
                     (matchesOpen_seq_map_loop_nil stL Φ1 firstStep .here w2).mpr hL2⟩ }⟩
  -- 11. foldL1
  | _, Γ, _, _, _, .foldL1 (step := step) (seed := seed) (as_ := as_) (body := body) (ab := ab) hSeed hBody hSepB hSepS, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    split
    · rename_i hEmpS
      refine ⟨1, NTPred.weaken ph false, NTPred.weaken nl false,
        { hShift := shiftRen_weaken
          hSt' := freshNT_stateInv hSt OpenNTDef.empty (fun _ h => by cases h)
          phPres := fun _ => rfl
          nullPres := fun _ => rfl
          phFresh := fun nid hP => by cases nid with | here => cases hP | there i => exact ⟨i, rfl⟩
          ntNullPres := fun nid b hB => freshNT_ntNullBound_pres _ _ (fun _ => rfl) nid b hB
          valNotPh := rfl
          valNullBound := ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
          sem := fun Φ' hV' => by
            refine ⟨fun nid w => freshNT_NT_iff_valid st _ Φ' nid w, fun ρ hSat _ w => ?_⟩
            rw [freshNT_here_iff_valid st _ Φ' (hV' .here rfl) w, matchesG_foldL1]
            simp only [OpenNTDef.empty, Option.isSome_none, Bool.false_eq_true, false_and,
              List.not_mem_nil, exists_false, or_self, false_iff]
            rintro ⟨w1, _, _, hm1, _⟩
            exact isEmptyType_no_match hSat (annChecked_hasType hSeed) hEmpS w1 hm1 }⟩
    · rename_i hNotEmpS
      split
      · rename_i hEmpB
        rcases norm_sound hSeed st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
        have hNotEmpS' : Tp.isEmptyType as_.tp = false := by
          cases h : Tp.isEmptyType as_.tp <;> simp_all
        have hStarNE : Tp.isEmptyType (Tp.tStar ab.tp) = false := by
          simp [Tp.isEmptyType, Tp.tStar]
        have hNullEq : (Tp.tConcat as_.tp (Tp.tStar ab.tp)).nullable = as_.tp.nullable := by
          unfold Tp.tConcat
          rw [hNotEmpS', hStarNE]
          simp [Tp.tStar]
        refine ⟨k1, ph1, nl1,
          { hShift := h1.hShift
            hSt' := h1.hSt'
            phPres := h1.phPres
            nullPres := h1.nullPres
            phFresh := h1.phFresh
            ntNullPres := h1.ntNullPres
            valNotPh := h1.valNotPh
            valNullBound := by
              change NTNullBound _ nl1 _ (Tp.tConcat as_.tp (Tp.tStar ab.tp)).nullable
              rw [hNullEq]; exact h1.valNullBound
            sem := fun Φ' hV' => by
              have hSem1 := h1.sem Φ' hV'
              refine ⟨hSem1.1, fun ρ hSat hEnvSem w => ?_⟩
              rw [hSem1.2 ρ hSat hEnvSem w, matchesG_foldL1]
              constructor
              · intro hw; exact ⟨w, [], by simp, hw, ⟨[], rfl, fun _ h => by cases h⟩⟩
              · rintro ⟨w1, w2, rfl, hw1, ⟨ws, rfl, hAll⟩⟩
                cases ws with
                | nil => simpa using hw1
                | cons x _ => exact False.elim (isEmptyType_no_match hSat (annChecked_hasType hBody) hEmpB x (hAll x (List.Mem.head _))) }⟩
      · let s1 := DGNFNorm.norm st env as_
        rcases norm_sound hSeed st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
        let env1 : NormEnv s1.st.ntSig _ := HList.map (EnvBind.rename s1.ren) env
        have hEnvSyn1 : EnvSynInv s1.st ph1 nl1 Γ env1 := envSynInv_lift hEnvSyn h1
        let s2 := DGNFNorm.norm s1.st env1 ab
        rcases norm_sound hBody s1.st ph1 nl1 env1 h1.hSt' hEnvSyn1 with ⟨k2, ph2, nl2, h2⟩
        let seedId := s2.ren s1.val
        let bodyId := s2.val
        let bd := HList.lookup bodyId s2.st.nts
        have hBodyNotNull : ab.tp.nullable = false := Tp.separable_not_left_nullable hSepB
        have hSeedNotNull : as_.tp.nullable = false := Tp.separable_not_left_nullable hSepS
        have hBodyNull : NTNullBound s2.st nl2 bodyId false := by
          have hB := h2.valNullBound; rw [hBodyNotNull] at hB; exact hB
        have hSeedNull : NTNullBound s2.st nl2 seedId false := by
          have hS := h2.ntNullPres s1.val as_.tp.nullable h1.valNullBound
          rw [hSeedNotNull] at hS; exact hS
        have hBdEps : bd.eps = none := by
          cases he : bd.eps with
          | none => rfl
          | some _ => exfalso; have := hBodyNull.1 (by simp [bd, he]); cases this
        have hBdVarsNoNull : ∀ vp ∈ bd.vars, nl2 vp.varId = false := by
          intro vp hM
          cases hn : nl2 vp.varId with
          | false => rfl
          | true => exfalso; have := (hBodyNull.2 vp hM hn).1; cases this
        have hSdEps : (HList.lookup seedId s2.st.nts).eps = none := by
          cases he : (HList.lookup seedId s2.st.nts).eps with
          | none => rfl
          | some _ => exfalso; have := hSeedNull.1 (by simp [he]); cases this
        have hSdVarsNoNull : ∀ vp ∈ (HList.lookup seedId s2.st.nts).vars, nl2 vp.varId = false := by
          intro vp hM
          cases hn : nl2 vp.varId with
          | false => rfl
          | true => exfalso; have := (hSeedNull.2 vp hM hn).1; cases this
        let defL : OpenLoopDef s2.st.ntSig s2.st.loopSig arr Tok Payload _ :=
          ⟨bd.label, _, step, bd.terms, bd.vars⟩
        let stL := freshLoopState s2.st defL
        have hStL : StateInv stL ph2 nl2 := freshLoop_stateInv h2.hSt' defL hBdVarsNoNull
        let sd' := HList.lookup seedId stL.nts
        have hSd'Eq : sd' = (HList.lookup seedId s2.st.nts).rename Ren.id Ren.weaken :=
          lookup_hlist_map (fun {x} => OpenNTDef.rename (ntSig' := s2.st.ntSig) (loopSig' := _ :: s2.st.loopSig) Ren.id Ren.weaken) seedId s2.st.nts
        have hSd'VarsNoNull : ∀ vp ∈ sd'.vars, nl2 vp.varId = false := by
          intro vp hM
          rw [hSd'Eq] at hM
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          exact hSdVarsNoNull vp0 hM0
        let wrapT : List (TermProd stL.ntSig stL.loopSig arr Tok Payload _) :=
          sd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.loop .here .nil)⟩
        let wrapV : List (VarProd stL.ntSig stL.loopSig arr _) :=
          sd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.loop .here .nil)⟩
        let def3 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload _ :=
          ⟨sd'.label, wrapT, wrapV, none⟩
        have hDefPure : ∀ vp ∈ def3.vars, nl2 vp.varId = true → vp.seq.extractPureMap.isSome = true := by
          intro vp hM hN
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          rw [hSd'VarsNoNull vp0 hM0] at hN; cases hN
        refine ⟨(k1 + k2) + 1, NTPred.weaken ph2 false, NTPred.weaken nl2 false,
          { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
            hSt' := freshNT_stateInv hStL def3 hDefPure
            phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
            nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
            phFresh := fun nid hP => by
              cases nid with
              | here => cases hP
              | there i =>
                rcases h2.phFresh i hP with ⟨old1, rfl⟩
                have hP1 : ph1 old1 = true := (h2.phPres old1).symm.trans hP
                rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
                exact ⟨old0, rfl⟩
            ntNullPres := fun nid b hB =>
              freshNT_ntNullBound_pres def3 _ (fun _ => rfl) (s2.ren (s1.ren nid)) b
                (freshLoop_ntNullBound_pres defL (s2.ren (s1.ren nid)) b
                  (h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB)))
            valNotPh := rfl
            valNullBound := by
              refine ⟨(fun hE => by cases hE), (fun vp hM hN => ?_)⟩
              change vp ∈ def3.vars.map (VarProd.rename Ren.weaken Ren.id) at hM
              rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
              rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
              change nl2 vp0.varId = true at hN
              rw [hSd'VarsNoNull vp0 hM0] at hN; cases hN
            sem := fun Φ3 hV3 => by
              dsimp only
              let Φ2 : Oracle Tok s2.st.ntSig := fun i => Φ3 (.there i)
              have hV2 : OracleValid ph2 Φ2 := fun i hi => hV3 (.there i) hi
              have hSem2 := h2.sem Φ2 hV2
              let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (s2.ren i)
              have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
              have hSem1 := h1.sem Φ1 hV1
              refine ⟨fun nid w =>
                (freshNT_NT_iff_valid stL def3 Φ3 (s2.ren (s1.ren nid)) w).trans
                  ((freshLoop_NT_iff s2.st Φ2 defL (s2.ren (s1.ren nid)) w).trans
                    ((hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w))),
                fun ρ hSat hEnvSem w => ?_⟩
              have hEnvSem1 : EnvSemInv s1.st Φ1 ρ env1 := envSemInv_lift hSem1.1 hEnvSem
              have hBodyChar : ∀ x, MatchesG ρ body x ↔
                  (∃ tp ∈ bd.terms, ∃ w', x = tp.tok :: w' ∧ MatchesOpen_Seq s2.st Φ2 tp.seq w') ∨
                  (∃ vp ∈ bd.vars, ∃ w1 w2, x = w1 ++ w2 ∧
                    MatchesOpen_NT s2.st Φ2 vp.varId w1 ∧ MatchesOpen_Seq s2.st Φ2 vp.seq w2) := by
                intro x
                rw [← hSem2.2 ρ hSat hEnvSem1 x,
                    matchesOpen_NT_unfold s2.st Φ2 bodyId (hV2 bodyId h2.valNotPh) x]
                simp [bd, hBdEps]
              have hLoopIff : ∀ w2, MatchesOpen_Loop stL Φ2 .here w2 ↔ StarLang (MatchesG ρ body) w2 :=
                fun w2 => freshLoop_here_iff s2.st Φ2 bd.label step bd.terms bd.vars (MatchesG ρ body) hBodyChar w2
              have hSeedChar : ∀ x, MatchesG ρ seed x ↔
                  (∃ tp ∈ (HList.lookup seedId s2.st.nts).terms, ∃ w', x = tp.tok :: w' ∧ MatchesOpen_Seq s2.st Φ2 tp.seq w') ∨
                  (∃ vp ∈ (HList.lookup seedId s2.st.nts).vars, ∃ w1 w2, x = w1 ++ w2 ∧
                    MatchesOpen_NT s2.st Φ2 vp.varId w1 ∧ MatchesOpen_Seq s2.st Φ2 vp.seq w2) := by
                intro x
                have hSeedPhi : Φ2 seedId = none := hV2 seedId ((h2.phPres s1.val).trans h1.valNotPh)
                rw [← (hSem2.1 s1.val x).trans (hSem1.2 ρ hSat hEnvSem x),
                    matchesOpen_NT_unfold s2.st Φ2 seedId hSeedPhi x]
                simp [hSdEps]
              change MatchesOpen_NT (DGNFNorm.freshNT stL def3).st Φ3 (DGNFNorm.freshNT stL def3).val w ↔ _
              rw [freshNT_here_iff_valid stL def3 Φ3 (hV3 .here rfl) w, matchesG_foldL1]
              dsimp only [def3, wrapT, wrapV]
              constructor
              · rintro (⟨hE, _⟩ | ⟨tp, hM, w', rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩)
                · cases hE
                · rcases List.mem_map.mp hM with ⟨tp1, hM1, rfl⟩
                  rw [hSd'Eq] at hM1
                  rcases List.mem_map.mp hM1 with ⟨tp0, hM0, rfl⟩
                  rcases (matchesOpen_seq_append _ _).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
                  have hSa0 := (freshLoop_Seq_iff s2.st Φ2 defL tp0.seq wa).mp hSa
                  have hWb := (hLoopIff wb).mp ((matchesOpen_seq_loop_nil stL Φ2 .here wb).mp hSb)
                  exact ⟨tp0.tok :: wa, wb, rfl, (hSeedChar _).mpr (Or.inl ⟨tp0, hM0, wa, rfl, hSa0⟩), hWb⟩
                · rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
                  rw [hSd'Eq] at hM1
                  rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
                  rcases (matchesOpen_seq_append _ _).mp hS with ⟨wa, wb, rfl, hSa, hSb⟩
                  have hV0 := (freshLoop_NT_iff s2.st Φ2 defL vp0.varId w1).mp hV
                  have hSa0 := (freshLoop_Seq_iff s2.st Φ2 defL vp0.seq wa).mp hSa
                  have hWb := (hLoopIff wb).mp ((matchesOpen_seq_loop_nil stL Φ2 .here wb).mp hSb)
                  exact ⟨w1 ++ wa, wb, by simp [List.append_assoc],
                    (hSeedChar _).mpr (Or.inr ⟨vp0, hM0, w1, wa, rfl, hV0, hSa0⟩), hWb⟩
              · rintro ⟨w1, w2, rfl, hS1, hStar⟩
                have hL2 := (hLoopIff w2).mpr hStar
                rcases (hSeedChar w1).mp hS1 with ⟨tp0, hM0, wa, rfl, hSa0⟩ | ⟨vp0, hM0, wa, wb, rfl, hV0, hSa0⟩
                · have hM1 : tp0.rename Ren.id Ren.weaken ∈ sd'.terms := by
                    rw [hSd'Eq]; exact List.mem_map.mpr ⟨tp0, hM0, rfl⟩
                  refine Or.inr (Or.inl ⟨⟨tp0.tok, NTSeq.append (tp0.seq.rename Ren.id Ren.weaken) (.loop .here .nil)⟩,
                    List.mem_map.mpr ⟨tp0.rename Ren.id Ren.weaken, hM1, rfl⟩, wa ++ w2, rfl, ?_⟩)
                  exact (matchesOpen_seq_append _ _).mpr
                    ⟨wa, w2, rfl, (freshLoop_Seq_iff s2.st Φ2 defL tp0.seq wa).mpr hSa0,
                     (matchesOpen_seq_loop_nil stL Φ2 .here w2).mpr hL2⟩
                · have hM1 : vp0.rename Ren.id Ren.weaken ∈ sd'.vars := by
                    rw [hSd'Eq]; exact List.mem_map.mpr ⟨vp0, hM0, rfl⟩
                  refine Or.inr (Or.inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append (vp0.seq.rename Ren.id Ren.weaken) (.loop .here .nil)⟩,
                    List.mem_map.mpr ⟨vp0.rename Ren.id Ren.weaken, hM1, rfl⟩, wa, wb ++ w2, by simp [List.append_assoc],
                    (freshLoop_NT_iff s2.st Φ2 defL vp0.varId wa).mpr hV0, ?_⟩)
                  exact (matchesOpen_seq_append _ _).mpr
                    ⟨wb, w2, rfl, (freshLoop_Seq_iff s2.st Φ2 defL vp0.seq wb).mpr hSa0,
                     (matchesOpen_seq_loop_nil stL Φ2 .here w2).mpr hL2⟩ }⟩
  -- 12. fixRec (full mutual recursion with least fixed-point soundness!)
  | _, Γ, _, _, _, .fixRec (recs := recs) (binds := binds) (annBinds := annBinds) (idx := idx) (tps := tps) (tps' := tps') hRec hEq hGuard,
      st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let sP := DGNFNorm.allocPlaceholders st recs
    let phP : NTPred sP.st.ntSig := allocPh st ph recs
    let nlP : NTPred sP.st.ntSig := allocNull st nl tps'
    have hStP : StateInv sP.st phP nlP := allocPlaceholders_stateInv hSt tps'
    let recEnv : NormEnv sP.st.ntSig (recs ++ _) :=
      HList.append (DGNFNorm.toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
    have hRecEnvSyn : EnvSynInv sP.st phP nlP (HList.append (unmarkGuarded tps) Γ) recEnv := by
      intro β x
      cases hSp : idxSplit x with
      | inl i =>
        rw [lookup_append_inl x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_toFixEnv]
        have hTp : CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ) = CtxTp.lookup i (unmarkGuarded tps) :=
          lookup_append_inl x hSp (unmarkGuarded tps) Γ
        rw [hTp]
        exact ⟨allocPh_val st ph recs i,
          (allocNull_val st nl tps' i).trans (ctxTpEq_lookup_null hEq i).symm⟩
      | inr j =>
        rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_hlist_map]
        have hTp : CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ) = CtxTp.lookup j Γ :=
          lookup_append_inr x hSp (unmarkGuarded tps) Γ
        rw [hTp]
        have hJ := hEnvSyn j
        cases hLk : HList.lookup j env with
        | envFix alpha =>
          rw [hLk] at hJ
          exact ⟨(allocPh_ren st ph recs alpha).trans hJ.1, (allocNull_ren st nl tps' alpha).trans hJ.2⟩
        | envLet nid =>
          rw [hLk] at hJ
          exact ⟨(allocPh_ren st ph recs nid).trans hJ.1, allocPlaceholders_ntNullPres tps' nid _ hJ.2⟩
    let sB := DGNFNorm.normRecBinds sP.st recEnv annBinds
    rcases normRecBinds_sound hRec sP.st phP nlP recEnv hStP hRecEnvSyn with ⟨kB, phB, nlB, hB⟩
    let alphas : HList (Idx sB.st.ntSig) recs := HList.map sB.ren sP.val
    let alphaIds := DGNFNorm.collectIds alphas
    have hLookupAlpha : ∀ {β} (i : Idx recs β), HList.lookup i alphas = sB.ren (HList.lookup i sP.val) :=
      fun i => lookup_hlist_map sB.ren i sP.val
    have hAlphaPhB : ∀ {β} (i : Idx recs β), phB (HList.lookup i alphas) = true := by
      intro β i; rw [hLookupAlpha i]; exact (hB.phPres _).trans (allocPh_val st ph recs i)
    have hAlphaNlB : ∀ {β} (i : Idx recs β), nlB (HList.lookup i alphas) = (CtxTp.lookup i tps').nullable := by
      intro β i; rw [hLookupAlpha i]; exact (hB.nullPres _).trans (allocNull_val st nl tps' i)
    have hAlphaEmpty : ∀ {β} (i : Idx recs β), HList.lookup (HList.lookup i alphas) sB.st.nts = OpenNTDef.empty :=
      fun i => hB.hSt'.phEmpty (HList.lookup i alphas) (hAlphaPhB i)
    have hDist : ∀ {β γ} (i : Idx recs β) (j : Idx recs γ),
        (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat := by
      intro β γ i j hE
      rw [hLookupAlpha i, hLookupAlpha j] at hE
      exact allocPlaceholders_val_inj st recs i j (shiftRen_inj hB.hShift hE)
    have hDisj : ∀ {β γ} (i : Idx recs β) (j : Idx recs γ),
        (HList.lookup i alphas).toNat ≠ (HList.lookup j sB.val).toNat := by
      intro β γ i j hE
      rcases idx_toNat_eq (HList.lookup i alphas) (HList.lookup j sB.val) hE with ⟨hTy, hIdx⟩
      cases hTy
      dsimp only at hIdx
      have h1 : phB (HList.lookup i alphas) = true := hAlphaPhB i
      have h2 : phB (HList.lookup j sB.val) = false := hB.valNotPh j
      rw [hIdx] at h1; rw [h2] at h1; cases h1
    have hOldNotAlpha : ∀ {r} (nid : Idx st.ntSig r),
        alphaIds.contains (sB.ren (sP.ren nid)).toNat = false := by
      intro r nid
      cases hC : alphaIds.contains (sB.ren (sP.ren nid)).toNat with
      | false => rfl
      | true =>
        rcases (mem_collectIds_iff alphas _).mp hC with ⟨β, i, hi⟩
        rw [hLookupAlpha i] at hi
        have hEqP : (HList.lookup i sP.val).toNat = (sP.ren nid).toNat := shiftRen_inj hB.hShift hi
        have hLt : (HList.lookup i sP.val).toNat < recs.length := allocPlaceholders_val_lt st recs i
        have hSh : (sP.ren nid).toNat = nid.toNat + recs.length := allocPlaceholders_shift st recs nid
        omega
    let stCopied := copiedState sB.st alphas sB.val
    let stElim := elimState stCopied alphaIds
    let phOut : NTPred sB.st.ntSig := fun {r} nid =>
      if alphaIds.contains nid.toNat then false else phB nid
    let nlOut : NTPred sB.st.ntSig := fun {r} nid =>
      if alphaIds.contains nid.toNat then false else nlB nid
    have hNlOutImp : ∀ {r} (nid : Idx sB.st.ntSig r), nlOut nid = true → nlB nid = true := by
      intro r nid hN
      dsimp only [nlOut] at hN
      split at hN
      · cases hN
      · exact hN
    have hCopiedBound : ∀ {r} (nid : Idx stCopied.ntSig r),
        alphaIds.contains nid.toNat = true → NTNullBound stCopied nlB nid (nlB nid) := by
      intro r nid hC
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨rfl, rfl⟩
      have hLk : HList.lookup (HList.lookup i alphas) stCopied.nts =
          HList.lookup (HList.lookup i sB.val) sB.st.nts :=
        copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i
      have hVB := hB.valNullBound i
      rw [hAlphaNlB i]
      refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
      · change (HList.lookup (HList.lookup i alphas) stCopied.nts).eps.isSome = true at hE
        rw [hLk] at hE; exact hVB.1 hE
      · change vp ∈ (HList.lookup (HList.lookup i alphas) stCopied.nts).vars at hM
        rw [hLk] at hM; exact hVB.2 vp hM hN
    have hCopiedNtNull : ∀ {r} (nid : Idx sB.st.ntSig r) (b : Bool),
        alphaIds.contains nid.toNat = false →
        NTNullBound sB.st nlB nid b → NTNullBound stCopied nlB nid b := by
      intro r nid b hNot hNb
      have hLk : HList.lookup nid stCopied.nts = HList.lookup nid sB.st.nts :=
        copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hNot
      refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
      · change (HList.lookup nid stCopied.nts).eps.isSome = true at hE; rw [hLk] at hE; exact hNb.1 hE
      · change vp ∈ (HList.lookup nid stCopied.nts).vars at hM; rw [hLk] at hM; exact hNb.2 vp hM hN
    have hCopiedPure : ∀ {r} (nid : Idx stCopied.ntSig r) (vp : VarProd stCopied.ntSig stCopied.loopSig arr r),
        vp ∈ (HList.lookup nid stCopied.nts).vars → nlB vp.varId = true → vp.seq.extractPureMap.isSome = true := by
      intro r nid vp hM hN
      cases hC : alphaIds.contains nid.toNat with
      | false =>
        dsimp only [stCopied, copiedState] at hM
        have hEq := copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC
        have hM' : vp ∈ (HList.lookup nid sB.st.nts).vars := by
          have : (HList.lookup nid (DGNFNorm.copyRecDefs sB.st.nts alphas sB.val)).vars =
              (HList.lookup nid sB.st.nts).vars := congrArg OpenNTDef.vars hEq
          exact this ▸ hM
        exact hB.hSt'.ntPureNull nid vp hM' hN
      | true => exact ((hCopiedBound nid hC).2 vp hM hN).2
    have hStElim : StateInv stElim phOut nlOut :=
      { phEmpty := by
          intro r nid hP
          dsimp only [phOut] at hP
          split at hP
          · cases hP
          · rename_i hNot
            have hF : (DGNFNorm.collectIds alphas).contains nid.toNat = false := by
              cases h : alphaIds.contains nid.toNat with
              | false => rfl
              | true => exfalso; exact hNot h
            have hLkE := elimState_lookup_nt stCopied alphaIds nid
            have hLkC : HList.lookup nid stCopied.nts = HList.lookup nid sB.st.nts :=
              copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hF
            have hE : HList.lookup nid sB.st.nts = OpenNTDef.empty := hB.hSt'.phEmpty nid hP
            exact (hLkE.trans (congrArg (DGNFNorm.substNTDef stCopied.nts alphaIds) (hLkC.trans hE))).trans rfl
        nullImpliesPh := by
          intro r nid hN
          dsimp only [nlOut] at hN
          dsimp only [phOut]
          split at hN
          · cases hN
          · rename_i hNot; simp only [hNot]; exact hB.hSt'.nullImpliesPh nid hN
        ntPureNull := by
          intro r nid vp hM hN
          have hNB : NTNullBound stCopied nlB nid true :=
            ⟨fun _ => rfl, fun vp0 hM0 hN0 => ⟨rfl, hCopiedPure nid vp0 hM0 hN0⟩⟩
          exact ((elimState_ntNullBound_pres alphaIds hCopiedBound nid true hNB).2 vp hM (hNlOutImp vp.varId hN)).2
        loopNoNull := by
          intro acc lid vp hM
          have hB0 := elimState_loopNoNull_pres (st := stCopied) (nl := nlB) alphaIds
            (fun l v hm => hB.hSt'.loopNoNull l v hm) hCopiedBound lid vp hM
          cases hOut : nlOut vp.varId with
          | false => rfl
          | true => have := hNlOutImp vp.varId hOut; rw [hB0] at this; cases this }
    refine ⟨recs.length + kB, phOut, nlOut,
      { hShift := shiftRen_comp (allocPlaceholders_shift st recs) hB.hShift
        hSt' := hStElim
        phPres := fun nid => by
          change (if alphaIds.contains (sB.ren (sP.ren nid)).toNat then false else phB (sB.ren (sP.ren nid))) = ph nid
          rw [hOldNotAlpha nid]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hB.phPres (sP.ren nid)).trans (allocPh_ren st ph recs nid)
        nullPres := fun nid => by
          change (if alphaIds.contains (sB.ren (sP.ren nid)).toNat then false else nlB (sB.ren (sP.ren nid))) = nl nid
          rw [hOldNotAlpha nid]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hB.nullPres (sP.ren nid)).trans (allocNull_ren st nl tps' nid)
        phFresh := fun nid hP => by
          dsimp only [phOut] at hP
          split at hP
          · cases hP
          · rename_i hNot
            rcases hB.phFresh nid hP with ⟨oldP, rfl⟩
            have hPhP : phP oldP = true := (hB.phPres oldP).symm.trans hP
            rcases allocPh_fresh st ph recs oldP hPhP with hInP | ⟨old0, rfl⟩
            · exfalso
              rcases (mem_collectIds_iff sP.val oldP.toNat).mp hInP with ⟨β, i, hi⟩
              rcases idx_toNat_eq (HList.lookup i sP.val) oldP hi with ⟨rfl, rfl⟩
              have hInB : alphaIds.contains (sB.ren (HList.lookup i sP.val)).toNat = true :=
                (mem_collectIds_iff alphas _).mpr ⟨β, i, by rw [hLookupAlpha i]⟩
              exact hNot hInB
            · exact ⟨old0, rfl⟩
        ntNullPres := fun nid b hNb => by
          have h1 := allocPlaceholders_ntNullPres tps' nid b hNb
          have h2 := hB.ntNullPres (sP.ren nid) b h1
          have h3 := hCopiedNtNull (sB.ren (sP.ren nid)) b (hOldNotAlpha nid) h2
          have h4 := elimState_ntNullBound_pres alphaIds hCopiedBound (sB.ren (sP.ren nid)) b h3
          exact ntNullBound_mono_pred (st := stElim) hNlOutImp h4
        valNotPh := by
          change (if alphaIds.contains (HList.lookup idx alphas).toNat then false else phB (HList.lookup idx alphas)) = false
          have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
            (mem_collectIds_iff alphas _).mpr ⟨_, idx, rfl⟩
          rw [hIn]; rfl
        valNullBound := by
          have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
            (mem_collectIds_iff alphas _).mpr ⟨_, idx, rfl⟩
          have hC : NTNullBound stCopied nlB (HList.lookup idx alphas) (nlB (HList.lookup idx alphas)) :=
            hCopiedBound (HList.lookup idx alphas) hIn
          rw [hAlphaNlB idx] at hC
          have hE := elimState_ntNullBound_pres alphaIds hCopiedBound (HList.lookup idx alphas) _ hC
          exact ntNullBound_mono_pred (st := stElim) hNlOutImp hE
        sem := fun Φ' hV' => by
          dsimp only
          -- Step 0: `Φ'` is `none` on all `alphas`, and `stElim` ≡ `stCopied`!
          have hPhiNoneAlpha : ∀ {r} (i : Idx sB.st.ntSig r), alphaIds.contains i.toNat = true → Φ' i = none := by
            intro r i hIn
            exact hV' i (by dsimp only [phOut]; rw [hIn]; rfl)
          have hNTEpsPure : ∀ {r} (nid : Idx stCopied.ntSig r) (vp : VarProd stCopied.ntSig stCopied.loopSig arr r),
              vp ∈ (HList.lookup nid stCopied.nts).vars → alphaIds.contains vp.varId.toNat = true →
              (HList.lookup vp.varId stCopied.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true := by
            intro r nid vp hM hC hEps
            have hNl : nlB vp.varId = true := (hCopiedBound vp.varId hC).1 hEps
            exact hCopiedPure nid vp hM hNl
          have hLoopNoEps : ∀ {acc} (lid : Idx stCopied.loopSig acc)
              (vp : VarProd stCopied.ntSig stCopied.loopSig arr (HList.lookup lid stCopied.loops).elem),
              vp ∈ (HList.lookup lid stCopied.loops).vars → alphaIds.contains vp.varId.toNat = true →
              (HList.lookup vp.varId stCopied.nts).eps = none := by
            intro acc lid vp hM hC
            cases he : (HList.lookup vp.varId stCopied.nts).eps with
            | none => rfl
            | some _ =>
              exfalso
              have hNl : nlB vp.varId = true := (hCopiedBound vp.varId hC).1 (by simp [he])
              have hNo : nlB vp.varId = false := hB.hSt'.loopNoNull lid vp hM
              rw [hNo] at hNl; cases hNl
          have hElimIff : ∀ {r} (nid : Idx sB.st.ntSig r) (w : List Tok),
              MatchesOpen_NT stElim Φ' nid w ↔ MatchesOpen_NT stCopied Φ' nid w :=
            fun nid w => eliminatePlaceholders_NT_iff stCopied Φ' alphaIds hPhiNoneAlpha hNTEpsPure hLoopNoEps nid w
          have hPhiNoneI : ∀ {β} (i : Idx recs β), Φ' (HList.lookup i alphas) = none :=
            fun i => hPhiNoneAlpha (HList.lookup i alphas) ((mem_collectIds_iff alphas _).mpr ⟨_, i, rfl⟩)
          -- Helper: for any `Ls`, `oracleOverride Φ' alphas Ls` is valid w.r.t. `phB`
          have hOvValid : ∀ (Ls : ∀ {β}, Idx recs β → TokLang Tok),
              OracleValid phB (oracleOverride Φ' alphas Ls) := by
            intro Ls r nid hF
            cases hC : alphaIds.contains nid.toNat with
            | false =>
              change oracleOverride Φ' alphas Ls nid = none
              rw [oracleOverride_other Φ' alphas Ls nid hC]
              exact hV' nid (by dsimp only [phOut]; rw [hC]; exact hF)
            | true =>
              rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
              rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
              cases hTy
              dsimp only at hIdx
              subst hIdx
              have hP : phB (HList.lookup i alphas) = true := hAlphaPhB i
              have hContra : true = false := hP.symm.trans hF
              cases hContra
          -- Helper: `recEnv` semantic invariant for any `Ls`
          have hRecEnvSem : ∀ (Ls : ∀ {β}, Idx recs β → TokLang Tok) (ρ : LangEnv Tok _),
              EnvSemInv st (fun i => Φ' (sB.ren (sP.ren i))) ρ env →
              EnvSemInv sP.st (fun i => oracleOverride Φ' alphas Ls (sB.ren i))
                (HList.append (buildLangEnv Ls Ren.id) ρ) recEnv := by
            intro Ls ρ hEnvSem β x
            cases hSp : idxSplit x with
            | inl i =>
              rw [lookup_append_inl x hSp (DGNFNorm.toFixEnv sP.val) _,
                  lookup_append_inl x hSp (buildLangEnv Ls Ren.id) ρ,
                  lookup_toFixEnv, lookup_buildLangEnv]
              change oracleOverride Φ' alphas Ls (sB.ren (HList.lookup i sP.val)) = some (Ls i)
              rw [← hLookupAlpha i]
              exact oracleOverride_alpha Φ' alphas Ls hDist i
            | inr j =>
              rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _,
                  lookup_append_inr x hSp (buildLangEnv Ls Ren.id) ρ, lookup_hlist_map]
              have hJ := hEnvSem j
              cases hLk : HList.lookup j env with
              | envFix alpha =>
                rw [hLk] at hJ
                change oracleOverride Φ' alphas Ls (sB.ren (sP.ren alpha)) = _
                rw [oracleOverride_other Φ' alphas Ls _ (hOldNotAlpha alpha)]
                exact hJ
              | envLet nid =>
                rw [hLk] at hJ
                intro w
                have hOldP := allocPlaceholders_old_nt_iff st recs
                  (fun i => Φ' (sB.ren (sP.ren i)))
                  (fun i => oracleOverride Φ' alphas Ls (sB.ren i))
                  (fun i => oracleOverride_other Φ' alphas Ls _ (hOldNotAlpha i)) nid w
                exact hOldP.trans (hJ w)
          -- First goal (old NT preservation) & second goal (fixRec semantic equivalence):
          -- Notice we prove old NT preservation cleanly even WITHOUT ρ by using `Ls_rec` directly!
          let Ls_rec : ∀ {β}, Idx recs β → TokLang Tok :=
            fun i => MatchesOpen_NT stCopied Φ' (HList.lookup i alphas)
          let Φ_rec : Oracle Tok sB.st.ntSig := oracleOverride Φ' alphas Ls_rec
          have hSemB_rec := hB.sem Φ_rec (hOvValid Ls_rec)
          have hCopiedToRec : ∀ {r} (nid : Idx sB.st.ntSig r) (w : List Tok),
              MatchesOpen_NT stCopied Φ' nid w ↔ MatchesOpen_NT sB.st Φ_rec nid w := by
            intro r nid w
            constructor
            · exact copied_NT_to_orig sB.st Φ' alphas sB.val Ls_rec hDist hDisj hPhiNoneI
                (fun i w' hBody' =>
                  copiedState_body_to_alpha sB.st Φ' alphas sB.val hDist hDisj i
                    (hV' (HList.lookup i sB.val) (by
                      dsimp only [phOut]
                      split
                      · rfl
                      · exact hB.valNotPh i))
                    (orig_NT_to_copied sB.st Φ' alphas sB.val hDist hAlphaEmpty hBody'))
            · exact orig_NT_to_copied sB.st Φ' alphas sB.val hDist hAlphaEmpty
          refine ⟨fun nid w => ?_, fun ρ hSat hEnvSem w => ?_⟩
          · -- Old NT preservation: stElim ≡ stCopied ≡ sB.st(Φ_rec) ≡ sP.st ≡ st!
            have hOldP := allocPlaceholders_old_nt_iff st recs
              (fun i => Φ' (sB.ren (sP.ren i)))
              (fun i => Φ_rec (sB.ren i))
              (fun i => oracleOverride_other Φ' alphas Ls_rec _ (hOldNotAlpha i)) nid w
            exact (hElimIff _ w).trans ((hCopiedToRec _ w).trans ((hSemB_rec.1 (sP.ren nid) w).trans hOldP))
          · -- 3-Step Fixed-Point Bootstrap for `MatchesOpen_NT stElim Φ' (HList.lookup idx alphas) w ↔ MatchesG ρ (.fixRec binds idx) w`!
            let Ls_lfp : ∀ {β}, Idx recs β → TokLang Tok :=
              fun i => MatchesG ρ (.fixRec binds i)
            let Φ_lfp : Oracle Tok sB.st.ntSig := oracleOverride Φ' alphas Ls_lfp
            have hSemB_lfp := hB.sem Φ_lfp (hOvValid Ls_lfp)
            have hSatLfp : EnvSatisfies (HList.append (buildLangEnv Ls_lfp Ren.id) ρ)
                (HList.append (unmarkGuarded tps) Γ) :=
              envSatisfies_append
                (envSatisfies_buildFix Ls_lfp tps tps' hEq (fun j =>
                  hasType_sound hSat (.fixRec (annRecChecked_hasType hRec) hEq hGuard)))
                hSat
            -- Step 1: `Ls_rec ⊆ Ls_lfp` via `copied_NT_to_orig` at `Ls_lfp`!
            have hPostFixLfp : ∀ {β} (i : Idx recs β) (w' : List Tok),
                MatchesOpen_NT sB.st Φ_lfp (HList.lookup i sB.val) w' → Ls_lfp i w' := by
              intro β i w' hM
              have hBody := (hSemB_lfp.2 _ hSatLfp (hRecEnvSem Ls_lfp ρ hEnvSem) i w').mp hM
              exact (matchesG_fixRec (ρ := ρ) (binds := binds) (idx := i) (w := w')).mpr hBody
            have hRecSubLfp : ∀ {β} (i : Idx recs β) (w' : List Tok), Ls_rec i w' → Ls_lfp i w' := by
              intro β i w' hM
              have hInB := copied_NT_to_orig sB.st Φ' alphas sB.val Ls_lfp hDist hDisj hPhiNoneI hPostFixLfp hM
              exact (matchesOpen_NT_empty_iff sB.st Φ_lfp (HList.lookup i alphas) (hAlphaEmpty i)
                (oracleOverride_alpha Φ' alphas Ls_lfp hDist i) w').mp hInB
            -- Step 2: `EnvSatisfies` for `Ls_rec` via subset downward closure!
            have hSatRec : EnvSatisfies (HList.append (buildLangEnv Ls_rec Ren.id) ρ)
                (HList.append (unmarkGuarded tps) Γ) :=
              envSatisfies_append
                (envSatisfies_buildFix Ls_rec tps tps' hEq (fun j =>
                  langSatisfies_of_sub (hRecSubLfp j)
                    (hasType_sound hSat (.fixRec (annRecChecked_hasType hRec) hEq hGuard))))
                hSat
            -- Step 3: `Ls_lfp ⊆ Ls_rec` by induction on Kleene step `k` of `MatchesGStep`!
            have hStepToRec : ∀ (k : Nat) {β} (i : Idx recs β) (w' : List Tok),
                MatchesGStep k ρ (.fixRec binds i) w' → Ls_rec i w' := by
              intro k
              induction k with
              | zero => intro _ _ _ h; exact False.elim h
              | succ n ih =>
                intro β i w' hStep
                have hLe : EnvLe
                    (HList.append (buildLangEnv (fun j => MatchesGStep n ρ (.fixRec binds j)) Ren.id) ρ)
                    (HList.append (buildLangEnv Ls_rec Ren.id) ρ) :=
                  EnvLe.append (fun {γ} j x hx => by
                    rw [lookup_buildLangEnv] at hx ⊢; exact ih j x hx) (EnvLe.refl ρ)
                have hBodyG : MatchesG (HList.append (buildLangEnv Ls_rec Ren.id) ρ) (lookupRecBind i binds) w' :=
                  matchesG_mono (lookupRecBind i binds) hLe ⟨n, hStep⟩
                have hBodyOpen := (hSemB_rec.2 _ hSatRec (hRecEnvSem Ls_rec ρ hEnvSem) i w').mpr hBodyG
                have hBodyCopied := orig_NT_to_copied sB.st Φ' alphas sB.val hDist hAlphaEmpty hBodyOpen
                exact copiedState_body_to_alpha sB.st Φ' alphas sB.val hDist hDisj i
                  (hV' (HList.lookup i sB.val) (by
                    dsimp only [phOut]
                    split
                    · rfl
                    · exact hB.valNotPh i))
                  hBodyCopied
            -- Combine!
            exact (hElimIff (HList.lookup idx alphas) w).trans
              ⟨hRecSubLfp idx w, fun ⟨k, hk⟩ => hStepToRec k idx w hk⟩ }⟩

theorem normRecBinds_sound [Action arr] :
    {fullCtx : List Type} → {Γ : CtxTp Tok fullCtx} →
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {annBinds : AnnRecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    AnnRecChecked Γ binds annBinds tps →
    ∀ (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
      (env : NormEnv st.ntSig fullCtx),
      StateInv st ph nl →
      EnvSynInv st ph nl Γ env →
      NormRecPost st ph nl Γ env binds tps (DGNFNorm.normRecBinds st env annBinds)
  | _, _, _, _, _, _, .nil, st, ph, nl, _, hSt, _ => by
    simp only [DGNFNorm.normRecBinds]
    refine ⟨0, ph, nl,
      { hShift := shiftRen_id
        hSt' := hSt
        phPres := fun _ => rfl
        nullPres := fun _ => rfl
        phFresh := fun i _ => ⟨i, rfl⟩
        ntNullPres := fun _ _ h => h
        valNotPh := fun i => by cases i
        valNullBound := fun i => by cases i
        sem := fun _ _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ {α} i => by cases i⟩ }⟩
  | _, Γ, _, _, _, _, .cons (g := g) (a := a) (rest := rest) (arest := arest) (tps := tpsRest) hG hRest,
      st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.normRecBinds]
    let s1 := DGNFNorm.norm st env a
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
    let env1 : NormEnv s1.st.ntSig _ := HList.map (EnvBind.rename s1.ren) env
    have hEnvSyn1 : EnvSynInv s1.st ph1 nl1 Γ env1 := envSynInv_lift hEnvSyn h1
    let s2 := DGNFNorm.normRecBinds s1.st env1 arest
    rcases normRecBinds_sound hRest s1.st ph1 nl1 env1 h1.hSt' hEnvSyn1 with ⟨k2, ph2, nl2, h2⟩
    refine ⟨k1 + k2, ph2, nl2,
      { hShift := shiftRen_comp h1.hShift h2.hShift
        hSt' := h2.hSt'
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
        phFresh := fun nid hP => by
          rcases h2.phFresh nid hP with ⟨old1, rfl⟩
          have hP1 : ph1 old1 = true := (h2.phPres old1).symm.trans hP
          rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
          exact ⟨old0, rfl⟩
        ntNullPres := fun nid b hB => h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB)
        valNotPh := fun i => by
          cases i with
          | here => change ph2 (s2.ren s1.val) = false; rw [h2.phPres]; exact h1.valNotPh
          | there i' => exact h2.valNotPh i'
        valNullBound := fun i => by
          cases i with
          | here => exact h2.ntNullPres s1.val a.tp.nullable h1.valNullBound
          | there i' => exact h2.valNullBound i'
        sem := fun Φ2 hV2 => by
          have hSem2 := h2.sem Φ2 hV2
          let Φ1 : Oracle Tok s1.st.ntSig := fun i => Φ2 (s2.ren i)
          have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
          have hSem1 := h1.sem Φ1 hV1
          refine ⟨fun nid w => (hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w),
                  fun ρ hSat hEnvSem {α} i w => ?_⟩
          cases i with
          | here =>
            change MatchesOpen_NT s2.st Φ2 (s2.ren s1.val) w ↔ MatchesG ρ g w
            exact (hSem2.1 s1.val w).trans (hSem1.2 ρ hSat hEnvSem w)
          | there i' =>
            exact hSem2.2 ρ hSat (envSemInv_lift hSem1.1 hEnvSem) i' w }⟩
end

end NormSoundSection

-- ---------------------------------------------------------------------------
-- 6. Closing OpenState (`closeNTs`/`closeLoops`), `normalize_sound`, and `compile_pipeline_sound`
-- ---------------------------------------------------------------------------

section CloseAndEndToEnd
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

theorem closeNTs_lookup {ntSig loopSig : List Type} :
    {sig : List Type} →
    {openNTs : HList (OpenNTDef ntSig loopSig arr Tok Payload) sig} →
    {closedNTs : HList (ClosedNTDef ntSig loopSig arr Tok Payload) sig} →
    DGNFNorm.closeNTs openNTs = .ok closedNTs →
    {r : Type} → (i : Idx sig r) →
    (HList.lookup i openNTs).vars = [] ∧
    HList.lookup i closedNTs =
      ⟨(HList.lookup i openNTs).label, (HList.lookup i openNTs).terms, (HList.lookup i openNTs).eps⟩
  | _ :: _, .cons d ds, closedNTs, h, _, i => by
    simp only [DGNFNorm.closeNTs] at h
    split at h
    · cases h
    · rename_i hNotEmpty
      have hVarsNil : d.vars = [] := by
        cases hv : d.vars with
        | nil => rfl
        | cons _ _ => simp [hv] at hNotEmpty
      cases hR : DGNFNorm.closeNTs ds with
      | error _ => simp [hR, bind, Except.bind] at h
      | ok rest =>
        simp only [hR, bind, Except.bind, Except.ok.injEq] at h
        subst h
        cases i with
        | here => exact ⟨hVarsNil, rfl⟩
        | there i' => exact closeNTs_lookup hR i'

theorem closeLoops_lookup {ntSig loopSig : List Type} :
    {sig : List Type} →
    {openLoops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) sig} →
    {closedLoops : HList (ClosedLoopDef ntSig loopSig arr Tok Payload) sig} →
    DGNFNorm.closeLoops openLoops = .ok closedLoops →
    {acc : Type} → (i : Idx sig acc) →
    (HList.lookup i openLoops).vars = [] ∧
    HList.lookup i closedLoops =
      ⟨(HList.lookup i openLoops).label, (HList.lookup i openLoops).elem,
       (HList.lookup i openLoops).step, (HList.lookup i openLoops).terms⟩
  | _ :: _, .cons d ds, closedLoops, h, _, i => by
    simp only [DGNFNorm.closeLoops] at h
    split at h
    · cases h
    · rename_i hNotEmpty
      have hVarsNil : d.vars = [] := by
        cases hv : d.vars with
        | nil => rfl
        | cons _ _ => simp [hv] at hNotEmpty
      cases hR : DGNFNorm.closeLoops ds with
      | error _ => simp [hR, bind, Except.bind] at h
      | ok rest =>
        simp only [hR, bind, Except.bind, Except.ok.injEq] at h
        subst h
        cases i with
        | here => exact ⟨hVarsNil, rfl⟩
        | there i' => exact closeLoops_lookup hR i'

/- Equivalence between closed DGNF semantics (`MatchesDGNF_*`) and placeholder-free open semantics
   (`MatchesOpen_*` with `Oracle.empty`). -/
mutual
theorem closed_NT_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesDGNF_NT ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ nid w →
    MatchesOpen_NT st (Oracle.empty st.ntSig) nid w
  | _, nid, _, .eps (e := e) hE => by
    have hLk := (closeNTs_lookup hNTs nid).2
    change (HList.lookup nid closedNTs).eps = some e at hE
    rw [hLk] at hE
    exact .eps hE
  | _, nid, _, .term (tp := tp) hM hS => by
    have hLk := (closeNTs_lookup hNTs nid).2
    change tp ∈ (HList.lookup nid closedNTs).terms at hM
    rw [hLk] at hM
    exact .term hM (closed_Seq_to_open hNTs hLoops hS)

theorem closed_Loop_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesDGNF_Loop ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ lid w →
    MatchesOpen_Loop st (Oracle.empty st.ntSig) lid w
  | _, _, _, .nil => .nil
  | _, lid, _, .step (tp := tp) (w1 := w1) (w2 := w2) hM hS hR =>
    have ihS := closed_Seq_to_open hNTs hLoops hS
    have ihR := closed_Loop_to_open hNTs hLoops hR
    by
      have hLk := (closeLoops_lookup hLoops lid).2
      have hGo : ∀ (d : ClosedLoopDef st.ntSig st.loopSig arr Tok Payload _),
          d = ⟨(HList.lookup lid st.loops).label, (HList.lookup lid st.loops).elem,
               (HList.lookup lid st.loops).step, (HList.lookup lid st.loops).terms⟩ →
          ∀ (tp' : TermProd st.ntSig st.loopSig arr Tok Payload d.elem),
            tp' ∈ d.terms → MatchesOpen_Seq st (Oracle.empty st.ntSig) tp'.seq w1 →
            MatchesOpen_Loop st (Oracle.empty st.ntSig) lid ((tp'.tok :: w1) ++ w2) := by
        intro d hd tp' hM' hS'
        subst hd
        exact .stepTerm hM' hS' ihR
      exact hGo (HList.lookup lid closedLoops) hLk tp hM ihS

theorem closed_Seq_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesDGNF_Seq ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ s w →
    MatchesOpen_Seq st (Oracle.empty st.ntSig) s w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h => .map (closed_Seq_to_open hNTs hLoops h)
  | _, _, _, _, .cons hN hR =>
      .cons (closed_NT_to_open hNTs hLoops hN) (closed_Seq_to_open hNTs hLoops hR)
  | _, _, _, _, .loop hL hR =>
      .loop (closed_Loop_to_open hNTs hLoops hL) (closed_Seq_to_open hNTs hLoops hR)
end

mutual
theorem open_NT_to_closed
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesOpen_NT st (Oracle.empty st.ntSig) nid w →
    MatchesDGNF_NT ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ nid w
  | _, _, _, .oracle hO _ => by cases hO
  | _, nid, _, .eps (e := e) hE => by
    have hLk := (closeNTs_lookup hNTs nid).2
    exact .eps (by change (HList.lookup nid closedNTs).eps = some e; rw [hLk]; exact hE)
  | _, nid, _, .term (tp := tp) hM hS => by
    have hLk := (closeNTs_lookup hNTs nid).2
    exact .term (by change tp ∈ (HList.lookup nid closedNTs).terms; rw [hLk]; exact hM)
      (open_Seq_to_closed hNTs hLoops hS)
  | _, nid, _, .var hM _ _ => by
    rw [(closeNTs_lookup hNTs nid).1] at hM; cases hM

theorem open_Loop_to_closed
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesOpen_Loop st (Oracle.empty st.ntSig) lid w →
    MatchesDGNF_Loop ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ lid w
  | _, _, _, .nil => .nil
  | _, lid, _, .stepTerm (tp := tp) (w1 := w1) (w2 := w2) hM hS hR =>
    have ihS := open_Seq_to_closed hNTs hLoops hS
    have ihR := open_Loop_to_closed hNTs hLoops hR
    by
      have hLk := (closeLoops_lookup hLoops lid).2
      let dgnf : DGNF arr Tok Payload α := ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩
      have hBuild : ∀ (d : ClosedLoopDef st.ntSig st.loopSig arr Tok Payload _),
          HList.lookup lid dgnf.loops = d →
          (∃ tp' : TermProd st.ntSig st.loopSig arr Tok Payload d.elem,
            tp' ∈ d.terms ∧ tp'.tok = tp.tok ∧ MatchesDGNF_Seq dgnf tp'.seq w1) →
          MatchesDGNF_Loop dgnf lid ((tp.tok :: w1) ++ w2) := by
        intro d hd ⟨tp', hM', hT', hS'⟩
        subst hd; rw [← hT']; exact .step hM' hS' ihR
      apply hBuild _ rfl
      change ∃ tp' : TermProd _ _ _ _ _ (HList.lookup lid closedLoops).elem, _
      rw [hLk]
      exact ⟨tp, hM, rfl, ihS⟩
  | _, lid, _, .stepVar hM _ _ _ => by
    rw [(closeLoops_lookup hLoops lid).1] at hM; cases hM

theorem open_Seq_to_closed
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesOpen_Seq st (Oracle.empty st.ntSig) s w →
    MatchesDGNF_Seq ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ s w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h => .map (open_Seq_to_closed hNTs hLoops h)
  | _, _, _, _, .cons hN hR =>
      .cons (open_NT_to_closed hNTs hLoops hN) (open_Seq_to_closed hNTs hLoops hR)
  | _, _, _, _, .loop hL hR =>
      .loop (open_Loop_to_closed hNTs hLoops hL) (open_Seq_to_closed hNTs hLoops hR)
end

/--
**End-to-End DGNF Normalization Semantic Preservation (`normalize_sound`)**:
For ANY closed grammar `g` (including mutually recursive `fixRec`, `letIn`, `foldL`, `foldL1`)
accepted by `Typecheck.typecheck` and normalized by `DGNFNorm.normalize` into `dgnf`,
the normalized DGNF grammar accepts the EXACT SAME token language as `g`:
```
MatchesDGNF dgnf w ↔ MatchesG .nil g w
```
-/
theorem normalize_sound [DecidableEq Tok] [TokenName Tok] [Action arr]
    {α : Type} {g : Grammar arr Tok Payload [] α}
    {cg : CheckedGrammar arr Tok Payload α}
    {dgnf : DGNF arr Tok Payload α}
    (hTC : Typecheck.typecheck g = .ok cg)
    (hNorm : DGNFNorm.normalize cg = .ok dgnf)
    (w : List Tok) :
    MatchesDGNF dgnf w ↔ MatchesG .nil g w := by
  rcases typecheck_annChecked hTC with ⟨_, hAnn⟩
  unfold DGNFNorm.normalize at hNorm
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  change (do
    let closedNTs ← DGNFNorm.closeNTs res.st.nts
    let closedLoops ← DGNFNorm.closeLoops res.st.loops
    Except.ok ({ ntSig := res.st.ntSig, loopSig := res.st.loopSig, start := res.val,
                 nts := closedNTs, loops := closedLoops } : DGNF arr Tok Payload α)) = .ok dgnf at hNorm
  cases hNTs : DGNFNorm.closeNTs res.st.nts with
  | error _ => simp [hNTs, bind, Except.bind] at hNorm
  | ok closedNTs =>
    simp only [hNTs, bind, Except.bind] at hNorm
    cases hLoops : DGNFNorm.closeLoops res.st.loops with
    | error _ => simp [hLoops] at hNorm
    | ok closedLoops =>
      simp only [hLoops, Except.ok.injEq] at hNorm
      subst hNorm
      have hInitSt : StateInv initSt (NTPred.empty []) (NTPred.empty []) :=
        { phEmpty := fun i => by cases i
          nullImpliesPh := fun i => by cases i
          ntPureNull := fun i => by cases i
          loopNoNull := fun i => by cases i }
      have hInitEnv : EnvSynInv initSt (NTPred.empty []) (NTPred.empty []) .nil .nil :=
        fun i => by cases i
      rcases norm_sound hAnn initSt (NTPred.empty []) (NTPred.empty []) .nil hInitSt hInitEnv with
        ⟨_, ph', _, hPost⟩
      have hEmptyValid : OracleValid ph' (Oracle.empty (Tok := Tok) res.st.ntSig) := fun _ _ => rfl
      have hSem := (hPost.sem (Oracle.empty (Tok := Tok) res.st.ntSig) hEmptyValid).2 .nil trivial (fun i => by cases i) w
      have hClosedIff : MatchesDGNF ⟨res.st.ntSig, res.st.loopSig, res.val, closedNTs, closedLoops⟩ w ↔
          MatchesOpen_NT res.st (Oracle.empty res.st.ntSig) res.val w :=
        ⟨closed_NT_to_open hNTs hLoops, open_NT_to_closed hNTs hLoops⟩
      exact hClosedIff.trans hSem

/--
**Full End-to-End Compilation Pipeline Soundness (`compile_pipeline_sound`)**:
Composing `normalize_sound` (`Grammar → DGNF`) with `fuse_sound` (`DGNF + CanonicalLexer → FusedGrammar`):
for any typechecked grammar `g`, normalized to `dgnf`, and fused with a canonical lexer `lex`,
the fused byte-level parser accepts a byte stream `bs` if and only if `lex` tokenizes `bs`
into a token stream `ts` accepted by the source grammar `g`!
-/
theorem compile_pipeline_sound [DecidableEq Tok] [TokenName Tok] [Action arr]
    {S α : Type} {g : Grammar arr Tok Payload [] α}
    {cg : CheckedGrammar arr Tok Payload α}
    {dgnf : DGNF arr Tok Payload α}
    (lex : CanonicalLexer arr S Tok Payload)
    (hTC : Typecheck.typecheck g = .ok cg)
    (hNorm : DGNFNorm.normalize cg = .ok dgnf)
    (bs : List UInt8) :
    MatchesFusedWithTrail (Fusion.fuse lex dgnf) bs ↔
    ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesG .nil g ts := by
  rw [fuse_sound lex dgnf bs]
  constructor
  · rintro ⟨ts, hLex, hDGNF⟩
    exact ⟨ts, hLex, (normalize_sound hTC hNorm ts).mp hDGNF⟩
  · rintro ⟨ts, hLex, hG⟩
    exact ⟨ts, hLex, (normalize_sound hTC hNorm ts).mpr hG⟩

end CloseAndEndToEnd
end Lasp
