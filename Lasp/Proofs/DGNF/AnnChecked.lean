import Lasp.Typecheck
import Lasp.Proofs.Grammar

/-!
# Lasp.Proofs.DGNF.AnnChecked

Connects `Typecheck.typecheck` to type-annotated `AnnGrammar` ASTs via the
`AnnChecked` / `AnnRecChecked` relations, proving that every subnode's cached
`.tp` matches a valid `HasType` derivation (`annChecked_hasType`,
`typecheck_annChecked`).
-/

namespace Lasp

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
      dsimp only; rw [← htp]; exact .map hAnn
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
          dsimp only; rw [← ht1, ← ht2]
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
          dsimp only; rw [← ht1, ← ht2]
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
        dsimp only; rw [← htb]
        exact .letIn hag (by rw [htg]; exact hab)
  | _, Γ, _, .label _ g, res, h => by
    unfold Typecheck.checkNode at h
    cases hg : Typecheck.checkNode Γ g with
    | error _ => simp [hg, bind, Except.bind] at h
    | ok r =>
      simp only [hg, bind, Except.bind, Except.ok.injEq] at h; subst h
      rcases checkNode_annChecked Γ g r hg with ⟨htp, hAnn⟩
      refine ⟨rfl, ?_⟩
      dsimp only; rw [← htp]; exact .label hAnn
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
        dsimp only; rw [← htb]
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
            dsimp only; rw [← hts, ← htb]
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
        dsimp only; rw [← htg]; exact .cons hag har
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
end Lasp
