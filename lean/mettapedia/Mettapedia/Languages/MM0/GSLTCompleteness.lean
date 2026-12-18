module

public import Mettapedia.Languages.MM0.GSLTSoundness
public import Mettapedia.Languages.MM0.Kernel.ContextExtension

/-!
# General completeness and exact equivalence for MM0 as a GSLT presentation

This file establishes Theorem (ii) of the MM0-to-GSLT bridge:

1. **Purely syntactic MM0 equivalence (`DerivesAlpha`)**: defined purely in terms of
   MM0 `Theory`, `Context`, `Preterm`, `TermDecl`, `boundDeps`, and `TheoremDecl.Instantiates`
   (with zero dependency on `GSLTPresentation` or `ReadsTerm`). It extends `Kernel.Derives`
   with syntactic binder alpha-conversion (`AlphaEq`) and non-strict, non-free dummy
   introduction/elimination (`dummy`).
2. **General exact iff (`derivesAlpha_iff_holds`)**: for every well-formed definition-free
   MM0 table `T` whose term-binder sorts are non-strict and non-free (`binderSortsNonFree T = true`),
   and every well-formed target context `ctx` whose regular binders are ground (`GroundRegular ctx`,
   i.e., `deps = ∅` — while axiom regular formals in `T` still have arbitrary `deps`),
   `DerivesAlpha T ctx hyps concl` holds if and only if
   `(withHypotheses (mm0Presentation T) B hypsJ).Holds (freezeJudgment conclJ)`.
3. **Binder-free collapse (`derives_iff_holds_of_binderFree`)**: when `isBinderFree T = true`,
   `AlphaEq` collapses to literal syntactic equality (`e₁ = e₂`) and `DerivesAlpha` collapses
   to literal `∃ dummies, (∀ d ∈ dummies, DummyAllowedVal T d) ∧ Kernel.Derives ...`.

Why the two sharp conditions `binderSortsNonFree T` and `GroundRegular ctx` are needed:
* Native GSLT binders allocate fresh bound variables inside terms, which MM0 only permits
  for non-strict, non-free sorts (vacuously satisfied when `isBinderFree T = true`, and
  satisfied by `core.mm0 + alpha.mm0`).
* If a target context `ctx` has a regular binder `(r : s y)` with `deps ≠ ∅`, then `B.arity r`
  becomes a unary operation in `signature (mm0Sig T) B.arity`, allowing phantom GSLT terms `r(c)`
  for closed `c` that correspond to no MM0 preterm. All closed contexts and all Arena contexts
  satisfy `GroundRegular ctx`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.GSLTCompleteness

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub
  rename_id rename_comp bind_id bind_rename rename_bind bind_comp sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator
  instantiate instantiateArgs instantiate_rename instantiate_generator instantiate_identity
  instantiate_comp argsToSub_instantiateArgs Judgment Operator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation

/-! ## Section 1: Purely syntactic MM0 definitions (`AlphaEq`, `DerivesAlpha`) -/

/-- A raw sort index `s : Nat` eligible for MM0 dummy variables (non-strict, non-free). -/
def DummyAllowedVal (T : Theory) (s : Nat) : Prop :=
  ∃ info, T.sortSignature s = some info ∧ info.strict = false ∧ info.free = false

theorem dummyAllowed_iff_val {T : Theory} (ms : MM0Sort T) :
    DummyAllowed T ms ↔ DummyAllowedVal T ms.val := Iff.rfl

/-- Every `.bound s` argument of every term declaration in `T` has a non-strict, non-free sort. -/
def binderSortsNonFree (T : Theory) : Bool :=
  T.terms.all fun p => p.2.arguments.all fun b => match b with
    | .bound s => Definition.dummySortAllowed T.sortSignature s
    | .regular _ _ => true

theorem isBinderFree_imp_binderSortsNonFree {T : Theory} (h : isBinderFree T = true) :
    binderSortsNonFree T = true := by
  simp only [isBinderFree, binderSortsNonFree, List.all_eq_true] at h ⊢
  intro p hp b hb
  have h1 := h p hp b hb
  cases b with
  | bound _ => simp at h1
  | regular _ _ => rfl

theorem binderSortsNonFree_term {T : Theory}
    (hbnf : binderSortsNonFree T = true) {tid : Nat} {td : TermDecl}
    (hfound : T.termSignature tid = some td) :
    ∀ s, Binder.bound s ∈ td.arguments → DummyAllowedVal T s := by
  have hmem : (tid, td) ∈ T.terms := by
    unfold Theory.termSignature at hfound
    exact list_lookup_mem hfound
  simp only [binderSortsNonFree, List.all_eq_true] at hbnf
  intro s hs
  have hallow := hbnf (tid, td) hmem (.bound s) hs
  exact (Definition.dummySortAllowed_iff T.sortSignature s).mp hallow

/-- Every `.regular` binder in the target context has empty bound dependencies (`deps = ∅`).
Axiom regular formals in `T` remain completely unrestricted. -/
def GroundRegular (ctx : Context) : Prop :=
  ∀ b ∈ ctx, ∀ s deps, b = .regular s deps → deps = ∅

theorem GroundRegular.append_bound {ctx : Context} (hg : GroundRegular ctx) (s : Nat) :
    GroundRegular (ctx ++ [Binder.bound s]) := by
  intro b hb s0 deps heq
  rcases List.mem_append.mp hb with h1 | h2
  · exact hg b h1 s0 deps heq
  · have := List.mem_singleton.mp h2
    rw [heq] at this; cases this

theorem GroundRegular.append_dummies {ctx : Context} (hg : GroundRegular ctx) (ds : List Nat) :
    GroundRegular (ctx ++ ds.map Binder.bound) := by
  intro b hb s0 deps heq
  rcases List.mem_append.mp hb with h1 | h2
  · exact hg b h1 s0 deps heq
  · obtain ⟨d, _, hd⟩ := List.mem_map.mp h2
    rw [heq] at hd; cases hd

/-- Match two MM0 bound-variable indices under an ordered list of binder pairs
(innermost binder pair first). Purely syntactic; zero GSLT dependencies. -/
def lookupPair : List (Nat × Nat) → Nat → Nat → Prop
  | [], i, j => i = j
  | (x, y) :: rest, i, j => (i = x ∧ j = y) ∨ (i ≠ x ∧ j ≠ y ∧ lookupPair rest i j)

theorem lookupPair_refl_nil (i : Nat) : lookupPair [] i i := rfl

theorem lookupPair_symm : ∀ {ρ : List (Nat × Nat)} {i j : Nat},
    lookupPair ρ i j → lookupPair (ρ.map Prod.swap) j i
  | [], _, _, h => h.symm
  | (_, _) :: _, _, _, Or.inl ⟨rfl, rfl⟩ => Or.inl ⟨rfl, rfl⟩
  | (_, _) :: _, _, _, Or.inr ⟨h1, h2, h3⟩ => Or.inr ⟨h2, h1, lookupPair_symm h3⟩

/-- Extract `(x₁, x₂)` variable pairs from two argument lists at bound-formal positions `ks`. -/
def extractBoundPairs (args₁ args₂ : List Preterm) : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | k :: ks =>
      match args₁[k]?, args₂[k]? with
      | some (Preterm.var x₁), some (Preterm.var x₂) => do
          let rest ← extractBoundPairs args₁ args₂ ks
          some ((x₁, x₂) :: rest)
      | _, _ => none

/-- Purely syntactic MM0 alpha-equivalence under bound-variable pairing `ρ`
(innermost binder pair first). Defined purely over `Kernel.Theory`, `Kernel.Context`,
`Kernel.Preterm`, `Kernel.TermDecl`, and `boundDeps` with zero reference to GSLT syntax
or `ReadsTerm`. -/
inductive AlphaEqUnder (T : Theory) (ctx : Context) :
    List (Nat × Nat) → Preterm → Preterm → Prop where
  | bvar {ρ : List (Nat × Nat)} {i j s : Nat} :
      ctx[i]? = some (Binder.bound s) →
      ctx[j]? = some (Binder.bound s) →
      lookupPair ρ i j →
      AlphaEqUnder T ctx ρ (.var i) (.var j)
  | rvar {ρ : List (Nat × Nat)} {i s : Nat} {deps : Finset Nat} :
      ctx[i]? = some (Binder.regular s deps) →
      (∀ d ∈ boundDeps ctx deps, lookupPair ρ d d) →
      AlphaEqUnder T ctx ρ (.var i) (.var i)
  | term {ρ : List (Nat × Nat)} {tid : Nat} {td : TermDecl}
      {args₁ args₂ : List Preterm} :
      T.termSignature tid = some td →
      args₁.length = td.arguments.length →
      args₂.length = td.arguments.length →
      (∀ (p s : Nat), td.arguments[p]? = some (Binder.bound s) →
        ∃ x₁ x₂, args₁[p]? = some (Preterm.var x₁) ∧ args₂[p]? = some (Preterm.var x₂) ∧
          ctx[x₁]? = some (Binder.bound s) ∧ ctx[x₂]? = some (Binder.bound s)) →
      (∀ (p s : Nat) (deps : Finset Nat) (a₁ a₂ : Preterm) (pairs : List (Nat × Nat)),
        td.arguments[p]? = some (Binder.regular s deps) →
        args₁[p]? = some a₁ → args₂[p]? = some a₂ →
        extractBoundPairs args₁ args₂ (boundDeps td.arguments deps) = some pairs →
        AlphaEqUnder T ctx (pairs ++ ρ) a₁ a₂) →
      AlphaEqUnder T ctx ρ (Preterm.applyArgs (.term tid) args₁)
        (Preterm.applyArgs (.term tid) args₂)

/-- Top-level purely syntactic MM0 alpha-equivalence (`ρ = []`). -/
def AlphaEq (T : Theory) (ctx : Context) (e₁ e₂ : Preterm) : Prop :=
  AlphaEqUnder T ctx [] e₁ e₂

/-- Only the term signature matters to alpha-equivalence. In particular,
introducing a new inference at unchanged syntax preserves this relation. -/
theorem AlphaEqUnder.changeTheory {T U : Theory} {ctx : Context} {ρ : List (Nat × Nat)}
    {x y : Preterm} (h : AlphaEqUnder T ctx ρ x y) (same : T.termSignature = U.termSignature) :
    AlphaEqUnder U ctx ρ x y := by
  induction h with
  | bvar hi hj pair => exact .bvar hi hj pair
  | rvar hi deps => exact .rvar hi deps
  | term found len₁ len₂ slots _ ih => exact .term (same ▸ found) len₁ len₂ slots ih

theorem extractBoundPairs_symm {args₁ args₂ : List Preterm} {ks : List Nat} {pairs : List (Nat × Nat)}
    (h : extractBoundPairs args₁ args₂ ks = some pairs) :
    extractBoundPairs args₂ args₁ ks = some (pairs.map Prod.swap) := by
  induction ks generalizing pairs with
  | nil =>
      simp only [extractBoundPairs, Option.some.injEq] at h
      subst h; rfl
  | cons k ks ih =>
      simp only [extractBoundPairs] at h ⊢
      cases h1 : args₁[k]? <;> rw [h1] at h <;> try cases h
      rename_i a1; cases a1 <;> simp at h
      cases h2 : args₂[k]? <;> rw [h2] at h <;> try cases h
      rename_i a2; cases a2 <;> simp at h
      cases h3 : extractBoundPairs args₁ args₂ ks <;> rw [h3] at h <;> simp at h
      subst h
      rw [ih h3]; rfl

theorem alphaEqUnder_symm {T : Theory} {ctx : Context} {ρ : List (Nat × Nat)} {e₁ e₂ : Preterm}
    (h : AlphaEqUnder T ctx ρ e₁ e₂) :
    AlphaEqUnder T ctx (ρ.map Prod.swap) e₂ e₁ := by
  induction h with
  | bvar hi hj hlp => exact .bvar hj hi (lookupPair_symm hlp)
  | rvar hi hbd => exact .rvar hi (fun d hd => lookupPair_symm (hbd d hd))
  | term hsig hl1 hl2 hb hreg ih =>
      refine .term hsig hl2 hl1 ?_ ?_
      · intro p s hp
        obtain ⟨x₁, x₂, hx1, hx2, hcx1, hcx2⟩ := hb p s hp
        exact ⟨x₂, x₁, hx2, hx1, hcx2, hcx1⟩
      · intro p s deps a₂ a₁ pairs hp ha2 ha1 hext
        have hex' := extractBoundPairs_symm hext
        have := ih p s deps a₁ a₂ (pairs.map Prod.swap) hp ha1 ha2 hex'
        simpa [List.map_append, List.map_map, Function.comp_def, Prod.swap_swap] using this

mutual

/-- Purely syntactic MM0 derivability up to binder alpha-equivalence and
non-strict, non-free dummy introduction/elimination (zero GSLT dependencies). -/
inductive DerivesAlpha (T : Theory) : Context → List Preterm → Preterm → Prop where
  | hypothesis {ctx : Context} {hyps : List Preterm} {e : Preterm} :
      e ∈ hyps →
      DerivesAlpha T ctx hyps e
  | theoremApp {ctx : Context} {hyps : List Preterm}
      {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance} :
      T.theoremSignature index = some decl →
      TheoremDecl.Instantiates T.termSignature ctx decl args inst →
      DerivesAlphaList T ctx hyps inst.hypotheses →
      DerivesAlpha T ctx hyps inst.conclusion
  | alphaConv {ctx : Context} {hyps : List Preterm} {e₁ e₂ : Preterm} :
      AlphaEq T ctx e₁ e₂ →
      DerivesAlpha T ctx hyps e₁ →
      DerivesAlpha T ctx hyps e₂
  | dummy {ctx : Context} {hyps : List Preterm} {s : Nat} {e : Preterm} :
      DummyAllowedVal T s →
      Preterm.VarsBelow ctx.length e →
      DerivesAlpha T (ctx ++ [Binder.bound s]) hyps e →
      DerivesAlpha T ctx hyps e

inductive DerivesAlphaList (T : Theory) : Context → List Preterm → List Preterm → Prop where
  | nil {ctx : Context} {hyps : List Preterm} :
      DerivesAlphaList T ctx hyps []
  | cons {ctx : Context} {hyps : List Preterm} {e : Preterm} {es : List Preterm} :
      DerivesAlpha T ctx hyps e →
      DerivesAlphaList T ctx hyps es →
      DerivesAlphaList T ctx hyps (e :: es)

end

theorem derivesAlphaList_iff {T : Theory} {ctx : Context} {hyps es : List Preterm} :
    DerivesAlphaList T ctx hyps es ↔ ∀ e ∈ es, DerivesAlpha T ctx hyps e := by
  induction es with
  | nil =>
      constructor
      · intro _ e hm; cases hm
      · intro _; exact .nil
  | cons e es ih =>
      constructor
      · intro h x hx
        cases h with
        | cons hd tl =>
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hd
            · exact ih.mp tl x hmem
      · intro h
        exact .cons (h e List.mem_cons_self)
          (ih.mpr fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Monotonicity of `Preterm.VarsBelow` in the upper bound. -/
theorem varsBelow_mono {n m : Nat} (hle : n ≤ m) {e : Preterm} (h : Preterm.VarsBelow n e) :
    Preterm.VarsBelow m e := by
  induction e with
  | var _ => exact Nat.lt_of_lt_of_le h hle
  | term _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩

/-- Peel a list of allowed dummies from `DerivesAlpha`. -/
theorem DerivesAlpha.dummies {T : Theory} {ctx : Context} {hyps : List Preterm} {e : Preterm} :
    ∀ (ds : List Nat),
      (∀ d ∈ ds, DummyAllowedVal T d) →
      Preterm.VarsBelow ctx.length e →
      DerivesAlpha T (ctx ++ ds.map Binder.bound) hyps e →
      DerivesAlpha T ctx hyps e
  | [], _, _, h => by simpa using h
  | d :: ds, hdum, hvb, h => by
      have h1 : DummyAllowedVal T d := hdum d List.mem_cons_self
      have hrest : ∀ x ∈ ds, DummyAllowedVal T x := fun x hx => hdum x (List.mem_cons_of_mem _ hx)
      have hvb' : Preterm.VarsBelow (ctx ++ [Binder.bound d]).length e :=
        varsBelow_mono (by simp) hvb
      have hctx : ctx ++ (d :: ds).map Binder.bound = (ctx ++ [Binder.bound d]) ++ ds.map Binder.bound := by
        simp [List.append_assoc]
      rw [hctx] at h
      exact .dummy h1 hvb (DerivesAlpha.dummies ds hrest hvb' h)

/-- Lift a literal `Kernel.Derives` into `DerivesAlpha`. -/
theorem DerivesAlpha.of_derives {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} {hyps : List Preterm} {concl : Preterm}
    (h : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature ctx hyps concl) :
    DerivesAlpha T ctx hyps concl := by
  induction h using Kernel.Derives.rec
      (motive_2 := fun es _ => DerivesAlphaList T ctx hyps es) with
  | hypothesis hm => exact .hypothesis hm
  | theoremApp hf hi _ ih => exact .theoremApp hf hi ih
  | conversion hc _ ih =>
      have heq := hc.eq_of_no_definitions (tableWF_defFree hwf)
      subst heq
      exact ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

theorem DerivesAlpha.of_derives_with_dummies {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} {ds : List Nat}
    (hallow : ∀ d ∈ ds, DummyAllowedVal T d)
    {hyps : List Preterm} {concl : Preterm} (hvb : Preterm.VarsBelow ctx.length concl)
    (h : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
      (ctx ++ ds.map Binder.bound) hyps concl) :
    DerivesAlpha T ctx hyps concl :=
  DerivesAlpha.dummies ds hallow hvb (DerivesAlpha.of_derives hwf h)

/-! ## Section 2: `RegBijective`, `AlphaEq` ↔ `ReadsTerm`, and `derivesAlpha_sound` -/

/-- Bijectivity of `regMap` between MM0 regular context indices and `B.Names`. -/
structure RegBijective (T : Theory) (B : Frame (mm0Sig T)) (regMap : RegMap T B) : Prop where
  reg_surj : ∀ k : B.Names, ∃ j depIdxs, regMap j = some ⟨k, depIdxs⟩
  reg_inj : ∀ j₁ j₂ k d₁ d₂, regMap j₁ = some ⟨k, d₁⟩ → regMap j₂ = some ⟨k, d₂⟩ → j₁ = j₂

theorem regBijective_of_ctxRegularFrame {T : Theory} {ctx : Context}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (h : ctxRegularFrame T ctx = some ⟨B, regMap⟩) :
    RegBijective T B regMap := by
  unfold ctxRegularFrame at h
  change (match (regularPositions ctx).mapM (regEntryFn T ctx) with
    | none => none
    | some entries => _) = some (⟨B, regMap⟩ : Σ B : Frame (mm0Sig T), RegMap T B) at h
  cases hm : (regularPositions ctx).mapM (regEntryFn T ctx) with
  | none => rw [hm] at h; cases h
  | some entries =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      cases h
      have hfst : entries.map Prod.fst = regularPositions ctx := by
        have hgo : ∀ (ps : List Nat) (es : List (Nat × MetaArity (mm0Sig T) × List Nat)),
            ps.mapM (regEntryFn T ctx) = some es → es.map Prod.fst = ps := by
          intro ps
          induction ps with
          | nil => intro es hes; cases hes; rfl
          | cons p ps ih =>
              intro es hes
              rw [List.mapM_cons] at hes
              simp only [Bind.bind, Option.bind] at hes
              cases hp : regEntryFn T ctx p with
              | none => simp [hp] at hes
              | some e0 =>
                  simp only [hp] at hes
                  cases htl : ps.mapM (regEntryFn T ctx) with
                  | none => simp [htl] at hes
                  | some tl =>
                      simp only [htl, Pure.pure, Option.some.injEq] at hes
                      subst es
                      have hf0 : e0.1 = p := by
                        unfold regEntryFn at hp
                        cases hget : ctx[p]? with
                        | none => simp [hget] at hp
                        | some b =>
                            simp only [hget, Bind.bind, Option.bind] at hp
                            cases b with
                            | bound _ => cases hp
                            | regular s deps =>
                                dsimp only at hp
                                cases hmk : mkSort? T s with
                                | none => simp [hmk] at hp
                                | some ms =>
                                    simp only [hmk] at hp
                                    cases hps : positionsSorts? T ctx (boundDeps ctx deps) with
                                    | none => simp [hps] at hp
                                    | some bs =>
                                        simp only [hps, Pure.pure, Option.some.injEq] at hp
                                        subst hp; rfl
                      simp [hf0, ih tl htl]
        exact hgo _ _ hm
      have hnd : (entries.map Prod.fst).Nodup := hfst ▸ regularPositions_nodup ctx
      refine ⟨?_, ?_⟩
      · intro k
        have hmem : (entries.get k).1 ∈ entries.map Prod.fst :=
          List.mem_map.mpr ⟨entries.get k, List.get_mem entries k, rfl⟩
        obtain ⟨k', hfind, hgk'⟩ := findFinIdx?_eq_some_of_nodup hmem
        have hkk' : k' = k := by
          have hnodupIdx := List.nodup_iff_injective_get.mp hnd
          have heq : (entries.map Prod.fst).get ⟨k'.val, by simp⟩ =
              (entries.map Prod.fst).get ⟨k.val, by simp⟩ := by
            simpa [List.get_eq_getElem] using hgk'
          have hfin := hnodupIdx heq
          exact Fin.ext (by simpa using congrArg Fin.val hfin)
        refine ⟨(entries.get k).1, (entries.get k).2.2, ?_⟩
        dsimp only
        rw [hfind, hkk']
      · intro j₁ j₂ k d₁ d₂ h₁ h₂
        dsimp only at h₁ h₂
        cases hf₁ : entries.findFinIdx? (fun e => e.1 == j₁) with
        | none => simp [hf₁] at h₁
        | some k₁ =>
            simp only [hf₁, Option.some.injEq, Sigma.mk.inj_iff] at h₁
            rcases h₁ with ⟨rfl, _⟩
            cases hf₂ : entries.findFinIdx? (fun e => e.1 == j₂) with
            | none => simp [hf₂] at h₂
            | some k₂ =>
                simp only [hf₂, Option.some.injEq, Sigma.mk.inj_iff] at h₂
                rcases h₂ with ⟨hk, _⟩
                subst hk
                have h1 := eq_of_beq (List.findFinIdx?_eq_some_iff.mp hf₁).1
                have h2 := eq_of_beq (List.findFinIdx?_eq_some_iff.mp hf₂).1
                exact h1.symm.trans h2

/-- Relation tying two `VarEnv`s over the same GSLT context `Γ` to a syntactic binder pairing `ρ`. -/
def EnvRel {T : Theory} {Γ : Ctx (mm0Sig T)}
    (env₁ env₂ : VarEnv (mm0Sig T) Γ) (ρ : List (Nat × Nat)) : Prop :=
  (∀ i j, lookupPair ρ i j → env₁ i = env₂ j) ∧
  (∀ i j s₁ s₂ v₁ v₂, env₁ i = some ⟨s₁, v₁⟩ → env₂ j = some ⟨s₂, v₂⟩ →
    sameVar v₁ v₂ = true → lookupPair ρ i j)

theorem envRel_refl {T : Theory} {ctx : Context} {Γ : Ctx (mm0Sig T)}
    {env : VarEnv (mm0Sig T) Γ} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap) :
    EnvRel env env [] := by
  refine ⟨fun i j hij => ?_, fun i j s₁ s₂ v₁ v₂ h₁ h₂ hs => hcr.env_inj i j s₁ s₂ v₁ v₂ h₁ h₂ hs⟩
  change i = j at hij
  subst hij; rfl

theorem EnvRel.cons {T : Theory} {Γ : Ctx (mm0Sig T)}
    {env₁ env₂ : VarEnv (mm0Sig T) Γ} {ρ : List (Nat × Nat)}
    (hrel : EnvRel env₁ env₂ ρ) (x y : Nat) (s : MM0Sort T) :
    EnvRel (VarEnv.cons (S := mm0Sig T) x s env₁) (VarEnv.cons (S := mm0Sig T) y s env₂) ((x, y) :: ρ) := by
  refine ⟨?_, ?_⟩
  · intro i j hlp
    rcases hlp with ⟨rfl, rfl⟩ | ⟨hix, hjy, hrest⟩
    · simp [VarEnv.cons]
    · simp only [VarEnv.cons, hix, hjy, ↓reduceIte, hrel.1 i j hrest]
  · intro i j s₁ s₂ v₁ v₂ h₁ h₂ hs
    simp only [VarEnv.cons] at h₁ h₂
    by_cases hix : i = x <;> by_cases hjy : j = y
    · exact Or.inl ⟨hix, hjy⟩
    · subst hix
      simp only [↓reduceIte, Option.some.injEq] at h₁
      cases h₁
      simp only [hjy, ↓reduceIte] at h₂
      cases he2 : env₂ j with
      | none => simp [he2] at h₂
      | some sv2 =>
          rcases sv2 with ⟨s2', v2'⟩
          simp only [he2, Option.map_some, Option.some.injEq] at h₂
          cases h₂; simp [sameVar] at hs
    · subst hjy
      simp only [↓reduceIte, Option.some.injEq] at h₂
      cases h₂
      simp only [hix, ↓reduceIte] at h₁
      cases he1 : env₁ i with
      | none => simp [he1] at h₁
      | some sv1 =>
          rcases sv1 with ⟨s1', v1'⟩
          simp only [he1, Option.map_some, Option.some.injEq] at h₁
          cases h₁; simp [sameVar] at hs
    · simp only [hix, hjy, ↓reduceIte] at h₁ h₂
      cases he1 : env₁ i with
      | none => simp [he1] at h₁
      | some sv1 =>
          cases he2 : env₂ j with
          | none => simp [he2] at h₂
          | some sv2 =>
              rcases sv1 with ⟨s1', v1'⟩
              rcases sv2 with ⟨s2', v2'⟩
              simp only [he1, Option.map_some, Option.some.injEq] at h₁
              simp only [he2, Option.map_some, Option.some.injEq] at h₂
              cases h₁; cases h₂
              exact Or.inr ⟨hix, hjy, hrel.2 i j _ _ v1' v2' he1 he2 hs⟩

def castVarEnv {S : Signature} {Δ₁ Δ₂ Γ : Ctx S} (h : Δ₁ = Δ₂)
    (e : VarEnv S (Δ₂ ++ Γ)) : VarEnv S (Δ₁ ++ Γ) :=
  h ▸ e

private theorem envRel_cast_cons {T : Theory} {Γ Δ₁ Δ₂ : Ctx (mm0Sig T)}
    (h : Δ₁ = Δ₂) (x₁ x₂ : Nat) (s : (mm0Sig T).Srt)
    (e₁ : VarEnv (mm0Sig T) (Δ₁ ++ Γ)) (e₂ : VarEnv (mm0Sig T) (Δ₂ ++ Γ)) (ρ : List (Nat × Nat))
    (hrel : EnvRel e₁ (castVarEnv h e₂) ρ) :
    EnvRel (VarEnv.cons (S := mm0Sig T) x₁ s e₁)
      (castVarEnv (congrArg (s :: ·) h) (VarEnv.cons (S := mm0Sig T) x₂ s e₂))
      ((x₁, x₂) :: ρ) := by
  subst h
  exact hrel.cons x₁ x₂ s

theorem EnvRel.extend {T : Theory} {Γ : Ctx (mm0Sig T)}
    {env₁ env₂ : VarEnv (mm0Sig T) Γ} {ρ : List (Nat × Nat)}
    (hrel : EnvRel env₁ env₂ ρ) :
    ∀ {xs₁ xs₂ : List (Nat × MM0Sort T)} {pairs : List (Nat × Nat)}
      (hsnd : (xs₁.map Prod.snd : Ctx (mm0Sig T)) = xs₂.map Prod.snd)
      (_hfa : List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₁.2 = p₂.2)
        (List.zip (xs₁.map Prod.fst) (xs₂.map Prod.fst)) pairs),
      EnvRel (VarEnv.extend (S := mm0Sig T) xs₁ env₁)
        (castVarEnv hsnd (VarEnv.extend (S := mm0Sig T) xs₂ env₂)) (pairs ++ ρ) := by
  intro xs₁
  induction xs₁ with
  | nil =>
      intro xs₂ pairs hsnd hfa
      cases xs₂ with
      | nil => cases hfa; exact hrel
      | cons _ _ => cases hsnd
  | cons p1 xs₁ ih =>
      intro xs₂ pairs hsnd hfa
      rcases p1 with ⟨x₁, s₁⟩
      cases xs₂ with
      | nil => cases hsnd
      | cons p2 xs₂ =>
          rcases p2 with ⟨x₂, s₂⟩
          cases pairs with
          | nil => cases hfa
          | cons pr pairs =>
              cases hfa with
              | cons hhd htl =>
                  rcases pr with ⟨u₁, u₂⟩
                  dsimp only at hhd
                  rcases hhd with ⟨rfl, rfl⟩
                  simp only [List.map_cons] at hsnd
                  have hs12 : s₁ = s₂ := (List.cons.inj hsnd).1
                  have hsndRest : (xs₁.map Prod.snd : Ctx (mm0Sig T)) = xs₂.map Prod.snd := (List.cons.inj hsnd).2
                  subst hs12
                  exact envRel_cast_cons hsndRest x₁ x₂ s₁
                    (VarEnv.extend (S := mm0Sig T) xs₁ env₁)
                    (VarEnv.extend (S := mm0Sig T) xs₂ env₂)
                    (pairs ++ ρ) (ih hsndRest htl)

/-- A bound argument must be a variable, and its declared sort must exist. -/
theorem collectBoundArgs_of_boundSlots {T : Theory} :
    ∀ (pos : Nat) (bs : Context) (args : List Preterm),
      args.length = bs.length →
      (∀ (k s : Nat), bs[k]? = some (Binder.bound s) →
        ∃ x, args[k]? = some (Preterm.var x) ∧ (T.sortSignature s).isSome = true) →
      ∃ bargs, collectBoundArgs T pos bs args = some bargs ∧
        (∀ (k s x : Nat), bs[k]? = some (Binder.bound s) → args[k]? = some (Preterm.var x) →
          ∃ ms : MM0Sort T, ms.val = s ∧ bargs.lookup (pos + k) = some (x, ms)) := by
  intro pos bs
  induction bs generalizing pos with
  | nil =>
      intro args hlen _
      cases args with
      | nil => exact ⟨[], rfl, fun k _ _ hk => by simp at hk⟩
      | cons _ _ => simp at hlen
  | cons b bs ih =>
      intro args hlen hbd
      cases args with
      | nil => simp at hlen
      | cons a args =>
          have hlen' : args.length = bs.length := by simpa using hlen
          have hbd' : ∀ (k s : Nat), bs[k]? = some (Binder.bound s) →
              ∃ x, args[k]? = some (Preterm.var x) ∧ (T.sortSignature s).isSome = true :=
            fun k s hk => hbd (k + 1) s hk
          obtain ⟨rest, hrest, hrestSpec⟩ := ih (pos + 1) args hlen' hbd'
          cases b with
          | regular _ _ =>
              refine ⟨rest, hrest, fun k s x hk ha => ?_⟩
              cases k with
              | zero => simp at hk
              | succ k =>
                  have hadd : pos + (k + 1) = (pos + 1) + k := by omega
                  rw [hadd]
                  exact hrestSpec k s x hk ha
          | bound s0 =>
              obtain ⟨x0, hx0, hs0Ok⟩ := hbd 0 s0 rfl
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hx0
              subst a
              let ms0 : MM0Sort T := ⟨s0, hs0Ok⟩
              refine ⟨(pos, x0, ms0) :: rest, ?_, fun k s x hk ha => ?_⟩
              · unfold collectBoundArgs
                simp only [mkSort?_of_isSome hs0Ok, hrest, Bind.bind, Option.bind]
                rfl
              · cases k with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk ha
                    cases hk; cases ha
                    exact ⟨ms0, rfl, by simp⟩
                | succ k =>
                    have hne : (pos + (k + 1) == pos) = false := beq_false_of_ne (by omega)
                    have hadd : pos + (k + 1) = (pos + 1) + k := by omega
                    simp only [List.lookup_cons, hne]
                    rw [hadd]
                    exact hrestSpec k s x hk ha

theorem collectRegularArgs_of_len (td : TermDecl) :
    ∀ (bs : Context) (args : List Preterm),
      args.length = bs.length →
      ∃ rargs, collectRegularArgs td bs args = some rargs := by
  intro bs
  induction bs with
  | nil =>
      intro args hlen
      cases args with
      | nil => exact ⟨[], rfl⟩
      | cons _ _ => simp at hlen
  | cons b bs ih =>
      intro args hlen
      cases args with
      | nil => simp at hlen
      | cons a args =>
          obtain ⟨rest, hrest⟩ := ih args (by simpa using hlen)
          cases b with
          | bound _ => exact ⟨rest, hrest⟩
          | regular _ deps => exact ⟨(deps, a) :: rest, by simp [collectRegularArgs, hrest]⟩

/-- Helper matching `collectBoundArgs` lookup back to argument indices. -/
theorem collectBoundArgs_lookup_args {T : Theory} :
    ∀ {pos : Nat} {bs : Context} {args : List Preterm} {bargs : List (Nat × Nat × MM0Sort T)},
      collectBoundArgs T pos bs args = some bargs →
      ∀ {k x : Nat} {ms : MM0Sort T},
        bargs.lookup k = some (x, ms) →
        pos ≤ k ∧ bs[k - pos]? = some (Binder.bound ms.val) ∧ args[k - pos]? = some (Preterm.var x) := by
  intro pos bs
  induction bs generalizing pos with
  | nil =>
      intro args bargs h k x ms hlk
      cases args with
      | nil => cases h; simp at hlk
      | cons _ _ => cases h
  | cons b bs ih =>
      intro args bargs h k x ms hlk
      cases args with
      | nil => cases b <;> cases h
      | cons a args =>
          cases b with
          | regular _ _ =>
              obtain ⟨hle, hbs, harg⟩ := ih h hlk
              have hsub : k - pos = (k - (pos + 1)) + 1 := by omega
              rw [hsub]
              exact ⟨by omega, hbs, harg⟩
          | bound s0 =>
              cases a with
              | term _ => cases h
              | app _ _ => cases h
              | var x0 =>
                  simp only [collectBoundArgs, Bind.bind, Option.bind] at h
                  cases hmk : mkSort? T s0 with
                  | none => simp [hmk] at h
                  | some ms0 =>
                      simp only [hmk] at h
                      cases hr : collectBoundArgs T (pos + 1) bs args with
                      | none => simp [hr] at h
                      | some rest =>
                          simp only [hr, Option.some.injEq] at h
                          subst bargs
                          by_cases hkeq : k = pos
                          · subst hkeq
                            simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq,
                              Prod.mk.injEq] at hlk
                            rcases hlk with ⟨rfl, rfl⟩
                            exact ⟨Nat.le_refl _, by simp [mkSort?_eq_some hmk], by simp⟩
                          · have hne : (k == pos) = false := beq_false_of_ne hkeq
                            simp only [List.lookup_cons, hne] at hlk
                            obtain ⟨hle, hbs, harg⟩ := ih hr hlk
                            have hsub : k - pos = (k - (pos + 1)) + 1 := by omega
                            rw [hsub]
                            exact ⟨by omega, hbs, harg⟩

theorem collectBoundArgs_length {T : Theory} :
    ∀ {pos : Nat} {bs : Context} {args : List Preterm} {bargs : List (Nat × Nat × MM0Sort T)},
      collectBoundArgs T pos bs args = some bargs → args.length = bs.length := by
  intro pos bs
  induction bs generalizing pos with
  | nil => intro args bargs h; cases args <;> simp_all [collectBoundArgs]
  | cons b bs ih =>
      intro args bargs h
      cases args with
      | nil => cases b <;> cases h
      | cons a args =>
          cases b with
          | regular _ _ =>
              simp only [List.length_cons, ih h]
          | bound s0 =>
              cases a with
              | term _ => cases h
              | app _ _ => cases h
              | var x0 =>
                  simp only [collectBoundArgs, Bind.bind, Option.bind] at h
                  cases hmk : mkSort? T s0 with
                  | none => simp [hmk] at h
                  | some ms0 =>
                      simp only [hmk] at h
                      cases hr : collectBoundArgs T (pos + 1) bs args with
                      | none => simp [hr] at h
                      | some rest =>
                          simp only [List.length_cons, ih hr]

theorem extractBoundPairs_of_boundSlots {td : TermDecl} {args₁ args₂ : List Preterm}
    (hbd : ∀ (p s : Nat), td.arguments[p]? = some (Binder.bound s) →
      ∃ x₁ x₂, args₁[p]? = some (Preterm.var x₁) ∧ args₂[p]? = some (Preterm.var x₂)) :
    ∀ {ks : List Nat},
      (∀ k ∈ ks, ∃ s, td.arguments[k]? = some (Binder.bound s)) →
      ∃ pairs : List (Nat × Nat),
        extractBoundPairs args₁ args₂ ks = some pairs ∧
        List.Forall₂ (fun k pr =>
          args₁[k]? = some (Preterm.var pr.1) ∧ args₂[k]? = some (Preterm.var pr.2)) ks pairs := by
  intro ks
  induction ks with
  | nil => intro _; exact ⟨[], rfl, .nil⟩
  | cons k ks ih =>
      intro hks
      obtain ⟨s, hs⟩ := hks k List.mem_cons_self
      obtain ⟨x₁, x₂, ha₁, ha₂⟩ := hbd k s hs
      obtain ⟨rest, hrest, hfa⟩ := ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
      refine ⟨(x₁, x₂) :: rest, ?_, .cons ⟨ha₁, ha₂⟩ hfa⟩
      simp [extractBoundPairs, ha₁, ha₂, hrest]

theorem extractBoundPairs_of_forall₂ {args₁ args₂ : List Preterm} :
    ∀ {ks : List Nat} {pairs : List (Nat × Nat)},
      List.Forall₂ (fun k pr =>
        args₁[k]? = some (Preterm.var pr.1) ∧ args₂[k]? = some (Preterm.var pr.2)) ks pairs →
      extractBoundPairs args₁ args₂ ks = some pairs := by
  intro ks pairs hfa
  induction hfa with
  | nil => rfl
  | cons hhd _ ih =>
      rcases hhd with ⟨h1, h2⟩
      simp [extractBoundPairs, h1, h2, ih]

theorem buildBinderList_pair_match {T : Theory}
    {td : TermDecl} {args₁ args₂ : List Preterm}
    {bargs₁ bargs₂ : List (Nat × Nat × MM0Sort T)}
    (hb₂ : collectBoundArgs T 0 td.arguments args₂ = some bargs₂)
    (hbd1 : ∀ (k s x : Nat), td.arguments[k]? = some (Binder.bound s) → args₁[k]? = some (Preterm.var x) →
      ∃ ms : MM0Sort T, ms.val = s ∧ bargs₁.lookup k = some (x, ms)) :
    ∀ {bs : List (MM0Sort T)} {ks : List Nat} {xs₂ : List (Nat × MM0Sort T)} {pairs : List (Nat × Nat)},
      buildBinderList bargs₂ bs ks = some xs₂ →
      List.Forall₂ (fun k pr =>
        args₁[k]? = some (Preterm.var pr.1) ∧ args₂[k]? = some (Preterm.var pr.2)) ks pairs →
      ∃ xs₁ : List (Nat × MM0Sort T),
        buildBinderList bargs₁ bs ks = some xs₁ ∧
        (xs₁.map Prod.snd : Ctx (mm0Sig T)) = xs₂.map Prod.snd ∧
        List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₁.2 = p₂.2)
          (List.zip (xs₁.map Prod.fst) (xs₂.map Prod.fst)) pairs := by
  intro bs
  induction bs with
  | nil =>
      intro ks xs₂ pairs hbl hfa
      cases ks with
      | nil =>
          cases hbl; cases hfa
          exact ⟨[], rfl, rfl, .nil⟩
      | cons _ _ => cases hbl
  | cons s bs ih =>
      intro ks xs₂ pairs hbl hfa
      cases ks with
      | nil => cases hbl
      | cons k ks =>
          cases hfa with
          | @cons _ pr _ prs hpair hfaRest =>
              rcases hpair with ⟨ha1, ha2⟩
              simp only [buildBinderList, Bind.bind, Option.bind] at hbl
              cases hlk2 : bargs₂.lookup k with
              | none => simp [hlk2] at hbl
              | some p2 =>
                  rcases p2 with ⟨x2, s2⟩
                  simp only [hlk2] at hbl
                  by_cases hs : s2 = s
                  · subst hs
                    simp only [↓reduceIte] at hbl
                    cases hrest2 : buildBinderList bargs₂ bs ks with
                    | none => simp [hrest2] at hbl
                    | some xs2Rest =>
                        simp only [hrest2, Option.some.injEq] at hbl
                        subst xs₂
                        obtain ⟨_, htdk, ha2'⟩ := collectBoundArgs_lookup_args hb₂ hlk2
                        simp only [Nat.sub_zero] at htdk ha2'
                        have hx2 : x2 = pr.2 := by
                          have := Option.some.inj (ha2'.symm.trans ha2)
                          cases this; rfl
                        obtain ⟨ms1, hms1, hlk1⟩ := hbd1 k s2.val pr.1 htdk ha1
                        have hms1Eq : ms1 = s2 := Subtype.ext hms1
                        subst hms1Eq
                        obtain ⟨xs1Rest, hbl1Rest, hsndRest, hzipRest⟩ := ih hrest2 hfaRest
                        refine ⟨(pr.1, ms1) :: xs1Rest, ?_, ?_, ?_⟩
                        · simp [buildBinderList, hlk1, hbl1Rest]
                        · exact congrArg (ms1 :: ·) hsndRest
                        · exact .cons ⟨rfl, hx2⟩ hzipRest
                  · simp [hs] at hbl

/-- Regular-slot correspondence between `termArity?` foldr and `collectRegularArgs`. -/
theorem termArity_foldr_regulars {T : Theory} {P : Finset Nat → Preterm → Preterm → Prop} (td : TermDecl) :
    ∀ (rem : Context)
      (as : List (List (MM0Sort T) × MM0Sort T))
      (args₁ args₂ : List Preterm)
      (rs₁ rs₂ : List (Finset Nat × Preterm)),
      rem.foldr (termArityStep T td) (some []) = some as →
      collectRegularArgs td rem args₁ = some rs₁ →
      collectRegularArgs td rem args₂ = some rs₂ →
      (∀ (p s : Nat) (deps : Finset Nat) (a₁ a₂ : Preterm),
        rem[p]? = some (Binder.regular s deps) →
        args₁[p]? = some a₁ → args₂[p]? = some a₂ →
        P deps a₁ a₂) →
      List.Forall₂ (fun r₁ r₂ => r₁.1 = r₂.1 ∧ P r₁.1 r₁.2 r₂.2) rs₁ rs₂ := by
  intro rem
  induction rem with
  | nil =>
      intro _ args₁ args₂ rs₁ rs₂ _ hr₁ hr₂ _
      cases args₁ <;> cases args₂ <;> cases hr₁ <;> cases hr₂
      exact .nil
  | cons b rem ih =>
      intro as args₁ args₂ rs₁ rs₂ har hr₁ hr₂ hP
      cases args₁ with
      | nil => cases b <;> cases hr₁
      | cons a₁ args₁ =>
          cases args₂ with
          | nil => cases b <;> cases hr₂
          | cons a₂ args₂ =>
              cases b with
              | bound _ =>
                  exact ih as args₁ args₂ rs₁ rs₂ har hr₁ hr₂
                    (fun p s deps x₁ x₂ h1 h2 h3 => hP (p + 1) s deps x₁ x₂ h1 h2 h3)
              | regular s deps =>
                  simp only [List.foldr_cons, termArityStep, Bind.bind, Option.bind] at har
                  cases hps : positionsSorts? T td.arguments (boundDeps td.arguments deps) with
                  | none => simp [hps] at har
                  | some bs =>
                      simp only [hps] at har
                      cases hmk : mkSort? T s with
                      | none => simp [hmk] at har
                      | some ms =>
                          simp only [hmk] at har
                          cases hrest : rem.foldr (termArityStep T td) (some []) with
                          | none => simp [hrest] at har
                          | some asRest =>
                              simp only [collectRegularArgs, Bind.bind, Option.bind] at hr₁ hr₂
                              cases h1 : collectRegularArgs td rem args₁ with
                              | none => simp [h1] at hr₁
                              | some r1 =>
                                  simp only [h1, Option.some.injEq] at hr₁
                                  cases h2 : collectRegularArgs td rem args₂ with
                                  | none => simp [h2] at hr₂
                                  | some r2 =>
                                      simp only [h2, Option.some.injEq] at hr₂
                                      subst rs₁; subst rs₂
                                      exact .cons ⟨rfl, hP 0 s deps a₁ a₂ rfl rfl rfl⟩
                                        (ih asRest args₁ args₂ r1 r2 hrest h1 h2
                                          (fun p s' deps' x₁ x₂ h1' h2' h3' =>
                                            hP (p + 1) s' deps' x₁ x₂ h1' h2' h3'))

theorem buildBinderList_mem_lookup {T : Theory} {bargs : List (Nat × Nat × MM0Sort T)} :
    ∀ {bs : List (MM0Sort T)} {ks : List Nat} {xs : List (Nat × MM0Sort T)},
      buildBinderList bargs bs ks = some xs →
      ∀ p ∈ xs, ∃ k, bargs.lookup k = some p := by
  intro bs
  induction bs with
  | nil => intro ks xs h p hp; cases ks <;> cases h; cases hp
  | cons s bs ih =>
      intro ks xs h p hp
      cases ks with
      | nil => cases h
      | cons k ks =>
          simp only [buildBinderList, Bind.bind, Option.bind] at h
          cases hl : bargs.lookup k with
          | none => simp [hl] at h
          | some q =>
              rcases q with ⟨x, s'⟩
              simp only [hl] at h
              by_cases hs : s' = s
              · subst hs
                simp only [↓reduceIte] at h
                cases hr : buildBinderList bargs bs ks with
                | none => simp [hr] at h
                | some rest =>
                    simp only [hr, Option.some.injEq] at h
                    subst xs
                    rcases List.mem_cons.mp hp with rfl | htl
                    · exact ⟨k, hl⟩
                    · exact ih hr p htl
              · simp [hs] at h

theorem collectRegularArgs_map_fst (td : TermDecl) :
    ∀ {bs : Context} {args₁ args₂ : List Preterm} {rs₁ rs₂ : List (Finset Nat × Preterm)},
      collectRegularArgs td bs args₁ = some rs₁ →
      collectRegularArgs td bs args₂ = some rs₂ →
      rs₁.map Prod.fst = rs₂.map Prod.fst := by
  intro bs
  induction bs with
  | nil =>
      intro args₁ args₂ rs₁ rs₂ h₁ h₂
      cases args₁ <;> cases args₂ <;> cases h₁ <;> cases h₂; rfl
  | cons b bs ih =>
      intro args₁ args₂ rs₁ rs₂ h₁ h₂
      cases args₁ with
      | nil => cases b <;> cases h₁
      | cons _ args₁ =>
          cases args₂ with
          | nil => cases b <;> cases h₂
          | cons _ args₂ =>
              cases b with
              | bound _ => exact ih h₁ h₂
              | regular _ deps =>
                  simp only [collectRegularArgs, Bind.bind, Option.bind] at h₁ h₂
                  cases hr1 : collectRegularArgs td bs args₁ with
                  | none => simp [hr1] at h₁
                  | some r1 =>
                      simp only [hr1, Option.some.injEq] at h₁
                      cases hr2 : collectRegularArgs td bs args₂ with
                      | none => simp [hr2] at h₂
                      | some r2 =>
                          simp only [hr2, Option.some.injEq] at h₂
                          subst rs₁; subst rs₂
                          simp [ih hr1 hr2]

theorem buildBinderList_zip_pairs {T : Theory}
    {bargs₁ bargs₂ : List (Nat × Nat × MM0Sort T)} :
    ∀ {bs : List (MM0Sort T)} {ks : List Nat} {xs₁ xs₂ : List (Nat × MM0Sort T)},
      buildBinderList bargs₁ bs ks = some xs₁ →
      buildBinderList bargs₂ bs ks = some xs₂ →
      (xs₁.map Prod.snd : Ctx (mm0Sig T)) = xs₂.map Prod.snd ∧
      List.Forall₂ (fun k pr =>
        (∃ ms, bargs₁.lookup k = some (pr.1, ms)) ∧
        (∃ ms, bargs₂.lookup k = some (pr.2, ms)))
        ks (List.zip (xs₁.map Prod.fst) (xs₂.map Prod.fst)) := by
  intro bs
  induction bs with
  | nil =>
      intro ks xs₁ xs₂ h₁ h₂
      cases ks with
      | nil => cases h₁; cases h₂; exact ⟨rfl, .nil⟩
      | cons _ _ => cases h₁
  | cons s bs ih =>
      intro ks xs₁ xs₂ h₁ h₂
      cases ks with
      | nil => cases h₁
      | cons k ks =>
          simp only [buildBinderList, Bind.bind, Option.bind] at h₁ h₂
          cases hl1 : bargs₁.lookup k with
          | none => simp [hl1] at h₁
          | some p1 =>
              rcases p1 with ⟨x1, s1⟩
              simp only [hl1] at h₁
              by_cases hs1 : s1 = s
              · subst hs1
                simp only [↓reduceIte] at h₁
                cases hr1 : buildBinderList bargs₁ bs ks with
                | none => simp [hr1] at h₁
                | some x1Rest =>
                    simp only [hr1, Option.some.injEq] at h₁
                    subst xs₁
                    cases hl2 : bargs₂.lookup k with
                    | none => simp [hl2] at h₂
                    | some p2 =>
                        rcases p2 with ⟨x2, s2⟩
                        simp only [hl2] at h₂
                        by_cases hs2 : s2 = s1
                        · subst hs2
                          simp only [↓reduceIte] at h₂
                          cases hr2 : buildBinderList bargs₂ bs ks with
                          | none => simp [hr2] at h₂
                          | some x2Rest =>
                              simp only [hr2, Option.some.injEq] at h₂
                              subst xs₂
                              obtain ⟨hsnd, hfa⟩ := ih hr1 hr2
                              exact ⟨congrArg (s2 :: ·) hsnd, .cons ⟨⟨s2, hl1⟩, ⟨s2, hl2⟩⟩ hfa⟩
                        · simp [hs2] at h₂
              · simp [hs1] at h₁

private theorem lookupVarArgs_congr_env {S : Signature} {V : Type} {decl : V → MetaArity S}
    {Γ : Ctx S} [DecidableEq S.Srt] {env₁ env₂ : VarEnv S Γ} :
    ∀ (bs : List S.Srt) (ds : List Nat) (vargs : Args (signature S decl) (bs.map fun s => ([], s)) Γ),
      (∀ d ∈ ds, env₁ d = env₂ d) →
      lookupVarArgs (S := S) (decl := decl) env₂ bs ds = some vargs →
      lookupVarArgs (S := S) (decl := decl) env₁ bs ds = some vargs
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | s' :: bs, d :: ds, vargs, hall, h => by
      simp only [lookupVarArgs, Bind.bind, Option.bind] at h ⊢
      rw [hall d List.mem_cons_self]
      cases he : env₂ d with
      | none => simp [he] at h
      | some sv =>
          rcases sv with ⟨s'', v⟩
          simp only [he] at h ⊢
          by_cases hss : s'' = s'
          · subst hss
            simp only [↓reduceDIte] at h ⊢
            cases hr : lookupVarArgs (S := S) (decl := decl) env₂ bs ds with
            | none => rw [hr] at h; cases h
            | some rest =>
                rw [hr] at h
                rw [lookupVarArgs_congr_env bs ds rest (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hr]
                exact h
          · simp [hss] at h

private theorem lookupVarArgs_eq_envRel {T : Theory} {B : Frame (mm0Sig T)}
    {Γ : Ctx (mm0Sig T)} {env₁ env₂ : VarEnv (mm0Sig T) Γ} {ρ : List (Nat × Nat)}
    (hrel : EnvRel env₁ env₂ ρ) :
    ∀ (bs : List (MM0Sort T)) (ds : List Nat)
      (vargs : Args (signature (mm0Sig T) B.arity) (bs.map fun s => ([], s)) Γ),
      lookupVarArgs (S := mm0Sig T) (decl := B.arity) env₁ bs ds = some vargs →
      lookupVarArgs (S := mm0Sig T) (decl := B.arity) env₂ bs ds = some vargs →
      ∀ d ∈ ds, lookupPair ρ d d
  | [], [], _, _, _, _, hd => by cases hd
  | [], _ :: _, _, h₁, _, _, _ => by cases h₁
  | _ :: _, [], _, h₁, _, _, _ => by cases h₁
  | s0 :: bs, d0 :: ds, vargs, h₁, h₂, d, hd => by
      simp only [lookupVarArgs, Bind.bind, Option.bind] at h₁ h₂
      cases he1 : env₁ d0 with
      | none => simp [he1] at h₁
      | some sv1 =>
          rcases sv1 with ⟨s1', v1⟩
          simp only [he1] at h₁
          by_cases hs1 : s1' = s0
          · subst hs1
            simp only [↓reduceDIte] at h₁
            cases hr1 : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env₁ bs ds with
            | none => rw [hr1] at h₁; cases h₁
            | some rest1 =>
                rw [hr1] at h₁
                cases he2 : env₂ d0 with
                | none => simp [he2] at h₂
                | some sv2 =>
                    rcases sv2 with ⟨s2', v2⟩
                    simp only [he2] at h₂
                    by_cases hs2 : s2' = s1'
                    · subst hs2
                      simp only [↓reduceDIte] at h₂
                      cases hr2 : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env₂ bs ds with
                      | none => rw [hr2] at h₂; cases h₂
                      | some rest2 =>
                          rw [hr2] at h₂
                          simp only [Option.some.injEq] at h₁ h₂
                          have hvEq := h₁.trans h₂.symm
                          cases hvEq
                          rcases List.mem_cons.mp hd with rfl | htl
                          · exact hrel.2 d d s2' s2' v2 v2 he1 he2 (sameVar_self v2)
                          · exact lookupVarArgs_eq_envRel hrel bs ds rest1 hr1 hr2 d htl
                    · simp [hs2] at h₂
          · simp [hs1] at h₁

private theorem lookupPair_append_of_fresh {i : Nat} {ρ pairs : List (Nat × Nat)}
    (fixed : lookupPair ρ i i) (fresh : ∀ p ∈ pairs, i ≠ p.1 ∧ i ≠ p.2) :
    lookupPair (pairs ++ ρ) i i := by
  induction pairs with
  | nil => exact fixed
  | cons p ps ih =>
    obtain ⟨hx,hy⟩ := fresh p List.mem_cons_self
    exact .inr ⟨hx,hy,ih fun q h => fresh q (List.mem_cons_of_mem _ h)⟩

/-- An alpha change preserves term reading even when the reader only
knows some of the free names. The pairing must fix regular variables.
No assumption of a total correspondence between the input context and
the reader's scope is needed. -/
theorem AlphaEqUnder.readsTerm_left {T : Theory} {ctx : Context}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hregCtx : ∀ j k depIdxs, regMap j = some ⟨k, depIdxs⟩ →
      ∃ s deps, ctx[j]? = some (Binder.regular s deps) ∧ (B.arity k).2.val = s ∧
        depIdxs = boundDeps ctx deps)
    {ρ : List (Nat × Nat)} {e₁ e₂ : Preterm}
    (hα : AlphaEqUnder T ctx ρ e₁ e₂) :
    (∀ i s ds, ctx[i]? = some (.regular s ds) → lookupPair ρ i i) →
    ∀ {Γ : Ctx (mm0Sig T)} {env₁ env₂ : VarEnv (mm0Sig T) Γ}
      {s : MM0Sort T} {t : Term (signature (mm0Sig T) B.arity) Γ s},
      EnvRel env₁ env₂ ρ →
      ReadsTerm regMap env₂ e₂ s t →
      ReadsTerm regMap env₁ e₁ s t := by
  induction hα with
  | @bvar ρ i j sb hi hj hlp =>
      intro _ Γ env₁ env₂ s t hrel hread₂
      generalize he₂ : Preterm.var j = e₂' at hread₂
      cases hread₂ with
      | bvar hv₂ =>
          cases he₂
          exact .bvar ((hrel.1 i j hlp).trans hv₂)
      | rvar _ hr =>
          cases he₂
          obtain ⟨_,_,wrong,_⟩ := hregCtx j _ _ hr
          rw [hj] at wrong
          cases wrong
      | term op =>
          exfalso
          have hsp := congrArg spine he₂
          rw [spine_var, spine_applyArgs_term] at hsp
          cases hsp
  | @rvar ρ i sr deps hi hdeps =>
      intro fixed Γ env₁ env₂ s t hrel hread₂
      have same := hrel.1 i i (fixed i sr deps hi)
      generalize he₂ : Preterm.var i = e₂' at hread₂
      cases hread₂ with
      | bvar hv₂ => cases he₂; exact .bvar (same.trans hv₂)
      | @rvar _ _ _ name depIdxs vargs hnone₂ hreg hargs₂ =>
          cases he₂
          obtain ⟨sr', deps', hi', _, hdepEq⟩ := hregCtx i name depIdxs hreg
          have hEq : Binder.regular sr' deps' = Binder.regular sr deps := Option.some.inj (hi'.symm.trans hi)
          cases hEq
          exact .rvar (same.trans hnone₂) hreg
            (lookupVarArgs_congr_env (B.arity name).1 depIdxs vargs
              (fun d hd => hrel.1 d d (hdeps d (hdepEq ▸ hd))) hargs₂)
      | term op =>
          exfalso
          have hsp := congrArg spine he₂
          rw [spine_var, spine_applyArgs_term] at hsp
          cases hsp
  | @term ρ tid td args₁ args₂ hfound hlen₁ hlen₂ hbdSlot hregSlot ih =>
      intro fixed Γ env₁ env₂ s t hrel hread₂
      generalize he₂ : Preterm.applyArgs (.term tid) args₂ = e₂' at hread₂
      cases hread₂ with
      | bvar =>
          exfalso
          have hsp := congrArg spine he₂
          rw [spine_applyArgs_term, spine_var] at hsp; cases hsp
      | rvar =>
          exfalso
          have hsp := congrArg spine he₂
          rw [spine_applyArgs_term, spine_var] at hsp; cases hsp
      | @term _ _ _ op args₂' bargs₂ rargs₂ gargs hb₂ hr₂ hargs₂ =>
          have hsp := congrArg spine he₂
          rw [spine_applyArgs_term, spine_applyArgs_term] at hsp
          cases hsp
          have htdEq : op.decl = td := Option.some.inj (op.found.symm.trans hfound)
          subst htdEq
          obtain ⟨bargs₁, hb₁, hb₁Spec⟩ := collectBoundArgs_of_boundSlots
            (T := T) 0 op.decl.arguments args₁ hlen₁ (fun k s hk => by
              obtain ⟨x, _, ha, _⟩ := hbdSlot k s hk
              obtain ⟨_,ms,eq,_⟩ := collectBoundArgs_lookup_bound _ _ _ _ hb₂ k s hk
              exact ⟨x,ha,eq ▸ ms.property⟩)
          obtain ⟨rargs₁, hr₁⟩ := collectRegularArgs_of_len op.decl op.decl.arguments args₁ hlen₁
          have hfaReg := termArity_foldr_regulars (P := fun deps a₁ a₂ =>
              ∃ pairs : List (Nat × Nat),
                List.Forall₂ (fun k pr =>
                  args₁[k]? = some (Preterm.var pr.1) ∧ args₂[k]? = some (Preterm.var pr.2))
                  (boundDeps op.decl.arguments deps) pairs ∧
                ∀ {Γ' : Ctx (mm0Sig T)} {e1 e2 : VarEnv (mm0Sig T) Γ'}
                  {s' : MM0Sort T} {t' : Term (signature (mm0Sig T) B.arity) Γ' s'},
                  EnvRel e1 e2 (pairs ++ ρ) →
                  ReadsTerm regMap e2 a₂ s' t' →
                  ReadsTerm regMap e1 a₁ s' t')
            op.decl op.decl.arguments op.arity args₁ args₂ rargs₁ rargs₂ op.arityOk hr₁ hr₂
            (fun p s deps a₁ a₂ hp ha₁ ha₂ => by
              obtain ⟨pairs, hex, hfaP⟩ := extractBoundPairs_of_boundSlots
                (td := op.decl) (args₁ := args₁) (args₂ := args₂)
                (fun k sb hk => by obtain ⟨x₁, x₂, h1, h2, _, _⟩ := hbdSlot k sb hk; exact ⟨x₁, x₂, h1, h2⟩)
                (ks := boundDeps op.decl.arguments deps)
                (fun k hk => ((mem_boundDeps_iff op.decl.arguments deps k).mp hk).1)
              refine ⟨pairs,hfaP,?_⟩
              apply ih p s deps a₁ a₂ pairs hp ha₁ ha₂ hex
              intro i sr ds hi
              refine lookupPair_append_of_fresh (fixed i sr ds hi) ?_
              intro pair mem
              obtain ⟨idx,rfl⟩ := List.mem_iff_get.mp mem
              have lt : idx.val < (boundDeps op.decl.arguments deps).length :=
                by rw [hfaP.length_eq]; exact idx.isLt
              let k := (boundDeps op.decl.arguments deps).get ⟨idx.val,lt⟩
              have hk : k ∈ boundDeps op.decl.arguments deps := List.get_mem _ _
              obtain ⟨h₁,h₂⟩ := hfaP.get lt idx.isLt
              obtain ⟨sb,hs⟩ := ((mem_boundDeps_iff op.decl.arguments deps k).mp hk).1
              obtain ⟨x,y,hx,hy,bx,hitY⟩ := hbdSlot k sb hs
              obtain rfl := Preterm.var.inj (Option.some.inj (hx.symm.trans h₁))
              obtain rfl := Preterm.var.inj (Option.some.inj (hy.symm.trans h₂))
              constructor
              · intro eq
                rw [eq,bx] at hi
                cases hi
              · intro eq
                rw [eq,hitY] at hi
                cases hi)
          refine .term op hb₁ hr₁ ?_
          clear hr₁ hr₂ hlen₁ hlen₂ hregSlot ih hfound
          have hgo : ∀ {as : List (List (MM0Sort T) × MM0Sort T)}
              {rs₁ rs₂ : List (Finset Nat × Preterm)}
              {ga : Args (signature (mm0Sig T) B.arity) as Γ},
              ReadsArgs regMap env₂ op.decl bargs₂ as rs₂ ga →
              List.Forall₂ (fun r₁ r₂ => r₁.1 = r₂.1 ∧
                ∃ pairs : List (Nat × Nat),
                  List.Forall₂ (fun k pr =>
                    args₁[k]? = some (Preterm.var pr.1) ∧ args₂[k]? = some (Preterm.var pr.2))
                    (boundDeps op.decl.arguments r₁.1) pairs ∧
                  ∀ {Γ' : Ctx (mm0Sig T)} {e1 e2 : VarEnv (mm0Sig T) Γ'}
                    {s' : MM0Sort T} {t' : Term (signature (mm0Sig T) B.arity) Γ' s'},
                    EnvRel e1 e2 (pairs ++ ρ) →
                    ReadsTerm regMap e2 r₂.2 s' t' →
                    ReadsTerm regMap e1 r₁.2 s' t') rs₁ rs₂ →
              ReadsArgs regMap env₁ op.decl bargs₁ as rs₁ ga := by
            intro as rs₁ rs₂ ga hga hfa
            induction hfa generalizing as with
            | nil =>
                cases hga; exact .nil
            | @cons r1 r2 r1Rest r2Rest hhd hfaRest ihTail =>
                cases hga with
                | @cons _ _ _ _ bs' s' as' deps arg₂ _ xs₂ t' rest hbl₂ hhead₂ htail₂ =>
                    rcases r1 with ⟨deps₁, arg₁⟩
                    rcases hhd with ⟨hdepsEq, pairs, hpr, hihHead⟩
                    dsimp only at hdepsEq
                    subst hdepsEq
                    obtain ⟨xs₁, hbl₁, hsndEq, hzipFA⟩ :=
                      buildBinderList_pair_match hb₂
                        (fun k s x h1 h2 => by simpa [Nat.zero_add] using hb₁Spec k s x h1 h2)
                        hbl₂ hpr
                    have hrelExt := hrel.extend hsndEq hzipFA
                    have hhead₂Cast :
                        ReadsTerm regMap (castVarEnv hsndEq (VarEnv.extend (S := mm0Sig T) xs₂ env₂)) arg₂ s' (hsndEq ▸ t') := by
                      have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂)
                          (e0 : VarEnv (mm0Sig T) (Δ₂ ++ Γ))
                          (u : Term (signature (mm0Sig T) B.arity) (Δ₂ ++ Γ) s'),
                          ReadsTerm regMap e0 arg₂ s' u →
                          ReadsTerm regMap (castVarEnv h e0) arg₂ s' (h ▸ u) := by
                        intro Δ₁ Δ₂ h; subst h; intro _ _ hr; exact hr
                      exact hgen hsndEq (VarEnv.extend (S := mm0Sig T) xs₂ env₂) t' hhead₂
                    have hhead₁ : ReadsTerm regMap (VarEnv.extend (S := mm0Sig T) xs₁ env₁) arg₁ s' (hsndEq ▸ t') :=
                      hihHead hrelExt hhead₂Cast
                    have hcastEq :
                        buildBinderList_map_snd bargs₁ hbl₁ ▸ (hsndEq ▸ t') =
                          buildBinderList_map_snd bargs₂ hbl₂ ▸ t' := by
                      have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h1 : Δ₁ = bs') (h2 : Δ₂ = bs') (h12 : Δ₁ = Δ₂)
                          (u : Term (signature (mm0Sig T) B.arity) (Δ₂ ++ Γ) s'),
                          h1 ▸ (h12 ▸ u) = h2 ▸ u := by
                        intro _ _ h1 h2 _ _; subst h1; subst h2; rfl
                      exact hgen (buildBinderList_map_snd bargs₁ hbl₁) (buildBinderList_map_snd bargs₂ hbl₂) hsndEq t'
                    rw [← hcastEq]
                    exact .cons hbl₁ hhead₁ (ihTail htail₂)
          exact hgo hargs₂ hfaReg

private theorem forall₂_append_local {α β : Type} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hh _ ih => exact .cons hh ih

private def frameOpName? {S : Signature} {B : Frame S} {Γ : Ctx S} :
    (Σ s : S.Srt, Term (signature S B.arity) Γ s) → Option B.Names
  | ⟨_, .op (.inr (.mk n)) _⟩ => some n
  | _ => none

private theorem readsTerm_inv_rvar {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm}
    {name : B.Names} {vargs : Args (signature (mm0Sig T) B.arity) ((B.arity name).1.map fun s => ([], s)) Γ}
    (h : ReadsTerm regMap env e (B.arity name).2 (.op (.inr (.mk name)) vargs)) :
    ∃ (j : Nat) (depIdxs : List Nat),
      e = .var j ∧ env j = none ∧ regMap j = some ⟨name, depIdxs⟩ ∧
      lookupVarArgs (S := mm0Sig T) (decl := B.arity) env (B.arity name).1 depIdxs = some vargs := by
  suffices ∀ {s : MM0Sort T} {t : Term (signature (mm0Sig T) B.arity) Γ s},
      ReadsTerm regMap env e s t →
      s = (B.arity name).2 →
      HEq t (Term.op (S := signature (mm0Sig T) B.arity) (.inr (.mk name)) vargs) →
      ∃ (j : Nat) (depIdxs : List Nat),
        e = .var j ∧ env j = none ∧ regMap j = some ⟨name, depIdxs⟩ ∧
        lookupVarArgs (S := mm0Sig T) (decl := B.arity) env (B.arity name).1 depIdxs = some vargs from
    this h rfl HEq.rfl
  intro s t hr hs hheq
  cases hr with
  | bvar => subst hs; cases eq_of_heq hheq
  | term => subst hs; cases eq_of_heq hheq
  | @rvar _ _ j name₂ depIdxs₂ vargs₂ hnone₂ hreg₂ hlk₂ =>
      have hsig :
          (⟨(B.arity name₂).2, Term.op (S := signature (mm0Sig T) B.arity) (.inr (.mk name₂)) vargs₂⟩ :
            Σ s : (mm0Sig T).Srt, Term (signature (mm0Sig T) B.arity) Γ s) =
          ⟨(B.arity name).2, Term.op (S := signature (mm0Sig T) B.arity) (.inr (.mk name)) vargs⟩ :=
        Sigma.ext hs hheq
      have hnameEq : name₂ = name := Option.some.inj (congrArg frameOpName? hsig)
      subst hnameEq
      have hvEq : vargs₂ = vargs := by cases eq_of_heq hheq; rfl
      subst hvEq
      exact ⟨j, depIdxs₂, rfl, hnone₂, hreg₂, hlk₂⟩

private theorem readsArgs_inv_cons {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {td : TermDecl}
    {bargs : List (Nat × Nat × MM0Sort T)} {bs : Ctx (mm0Sig T)} {s : MM0Sort T}
    {as : List (List (MM0Sort T) × MM0Sort T)} {rs : List (Finset Nat × Preterm)}
    {t : Term (signature (mm0Sig T) B.arity) (bs ++ Γ) s}
    {rest : Args (signature (mm0Sig T) B.arity) as Γ}
    (h : ReadsArgs regMap env td bargs ((bs, s) :: as) rs (.cons t rest)) :
    ∃ (deps : Finset Nat) (arg : Preterm) (rs' : List (Finset Nat × Preterm))
      (xs : List (Nat × MM0Sort T))
      (t0 : Term (signature (mm0Sig T) B.arity) ((xs.map Prod.snd : Ctx (mm0Sig T)) ++ Γ) s)
      (hbl : buildBinderList bargs bs (boundDeps td.arguments deps) = some xs),
      rs = (deps, arg) :: rs' ∧
      (buildBinderList_map_snd bargs hbl ▸ t0) = t ∧
      ReadsTerm regMap (VarEnv.extend (S := mm0Sig T) xs env) arg s t0 ∧
      ReadsArgs regMap env td bargs as rs' rest := by
  suffices ∀ {as' : List (List (MM0Sort T) × MM0Sort T)}
      {ga : Args (signature (mm0Sig T) B.arity) as' Γ},
      ReadsArgs regMap env td bargs as' rs ga →
      as' = (bs, s) :: as →
      HEq ga (Args.cons (S := signature (mm0Sig T) B.arity) t rest) →
      ∃ (deps : Finset Nat) (arg : Preterm) (rs' : List (Finset Nat × Preterm))
        (xs : List (Nat × MM0Sort T))
        (t0 : Term (signature (mm0Sig T) B.arity) ((xs.map Prod.snd : Ctx (mm0Sig T)) ++ Γ) s)
        (hbl : buildBinderList bargs bs (boundDeps td.arguments deps) = some xs),
        rs = (deps, arg) :: rs' ∧
        (buildBinderList_map_snd bargs hbl ▸ t0) = t ∧
        ReadsTerm regMap (VarEnv.extend (S := mm0Sig T) xs env) arg s t0 ∧
        ReadsArgs regMap env td bargs as rs' rest from
    this h rfl HEq.rfl
  intro as' ga hr has hheq
  cases hr with
  | nil => cases has
  | @cons _ _ _ _ bs' s' as0 deps arg rs' xs t0 rest0 hbl hhead htail =>
      cases has
      have hEq := eq_of_heq hheq
      cases hEq
      exact ⟨deps, arg, rs', xs, t0, hbl, rfl, rfl, hhead, htail⟩

/-- Backward direction: two preterms with the identical GSLT reading are `AlphaEqUnder`. -/
theorem readsTerm_eq_imp_alphaEqUnder {T : Theory} {ctx : Context}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hbij : RegBijective T B regMap)
    (hregCtx : ∀ j k depIdxs, regMap j = some ⟨k, depIdxs⟩ →
      ∃ s deps, ctx[j]? = some (Binder.regular s deps) ∧ (B.arity k).2.val = s ∧
        depIdxs = boundDeps ctx deps)
    {Γ : Ctx (mm0Sig T)} {env₁ env₂ : VarEnv (mm0Sig T) Γ}
    {e₁ : Preterm} {s : MM0Sort T} {t : Term (signature (mm0Sig T) B.arity) Γ s}
    (h₁ : ReadsTerm regMap env₁ e₁ s t) :
    ∀ {e₂ : Preterm} {ρ : List (Nat × Nat)},
      EnvRel env₁ env₂ ρ →
      (∀ i ms v, env₁ i = some ⟨ms, v⟩ → ctx[i]? = some (Binder.bound ms.val)) →
      (∀ i ms v, env₂ i = some ⟨ms, v⟩ → ctx[i]? = some (Binder.bound ms.val)) →
      (∀ i sb, ctx[i]? = some (Binder.bound sb) → ∃ ms v, env₁ i = some ⟨ms, v⟩) →
      (∀ i sb, ctx[i]? = some (Binder.bound sb) → ∃ ms v, env₂ i = some ⟨ms, v⟩) →
      Preterm.HasType T.termSignature ctx e₁ [] s.val →
      Preterm.HasType T.termSignature ctx e₂ [] s.val →
      ReadsTerm regMap env₂ e₂ s t →
      AlphaEqUnder T ctx ρ e₁ e₂ := by
  induction h₁ using ReadsTerm.rec
      (motive_2 := fun {Γ} env₁ td bargs₁ as rs₁ gargs _ =>
        ∀ {env₂ : VarEnv (mm0Sig T) Γ} {bargs₂ : List (Nat × Nat × MM0Sort T)}
          {rs₂ : List (Finset Nat × Preterm)} {ρ : List (Nat × Nat)},
          rs₁.map Prod.fst = rs₂.map Prod.fst →
          EnvRel env₁ env₂ ρ →
          (∀ i ms v, env₁ i = some ⟨ms, v⟩ → ctx[i]? = some (Binder.bound ms.val)) →
          (∀ i ms v, env₂ i = some ⟨ms, v⟩ → ctx[i]? = some (Binder.bound ms.val)) →
          (∀ i sb, ctx[i]? = some (Binder.bound sb) → ∃ ms v, env₁ i = some ⟨ms, v⟩) →
          (∀ i sb, ctx[i]? = some (Binder.bound sb) → ∃ ms v, env₂ i = some ⟨ms, v⟩) →
          (∀ k p, bargs₁.lookup k = some p → ctx[p.1]? = some (Binder.bound p.2.val)) →
          (∀ k p, bargs₂.lookup k = some p → ctx[p.1]? = some (Binder.bound p.2.val)) →
          List.Forall₂ (fun a r => Preterm.HasType T.termSignature ctx r.2 [] a.2.val) as rs₁ →
          List.Forall₂ (fun a r => Preterm.HasType T.termSignature ctx r.2 [] a.2.val) as rs₂ →
          ReadsArgs regMap env₂ td bargs₂ as rs₂ gargs →
          List.Forall₂ (fun r₁ r₂ =>
            r₁.1 = r₂.1 ∧
            ∃ pairs : List (Nat × Nat),
              List.Forall₂ (fun k pr =>
                (∃ ms, bargs₁.lookup k = some (pr.1, ms)) ∧
                (∃ ms, bargs₂.lookup k = some (pr.2, ms)))
                (boundDeps td.arguments r₁.1) pairs ∧
              AlphaEqUnder T ctx (pairs ++ ρ) r₁.2 r₂.2) rs₁ rs₂) with
  | @bvar Γ env₁ i s v hv₁ =>
      intro e₂ ρ hrel hbd₁ hbd₂ _ _ _ _ hread₂
      cases hread₂ with
      | bvar hv₂ =>
          exact .bvar (hbd₁ i s v hv₁) (hbd₂ _ s v hv₂) (hrel.2 i _ s s v v hv₁ hv₂ (sameVar_self v))
  | @rvar Γ env₁ i name depIdxs vargs hnone₁ hreg₁ hlk₁ =>
      intro e₂ ρ hrel hbd₁ hbd₂ _ _ _ _ hread₂
      obtain ⟨j, depIdxs₂, rfl, hnone₂, hreg₂, hlk₂⟩ := readsTerm_inv_rvar hread₂
      have hij : i = j := hbij.reg_inj i j name depIdxs depIdxs₂ hreg₁ hreg₂
      subst hij
      obtain ⟨sr, deps, hi, _, hdepEq⟩ := hregCtx i name depIdxs hreg₁
      have hdepEq₂ : depIdxs₂ = depIdxs := by
        have := Option.some.inj (hreg₂.symm.trans hreg₁)
        cases this; rfl
      subst hdepEq₂
      refine .rvar hi ?_
      rw [← hdepEq]
      exact lookupVarArgs_eq_envRel hrel (B.arity name).1 _ vargs hlk₁ hlk₂
  | @term Γ env₁ s op args₁ bargs₁ rargs₁ gargs hb₁ hr₁ hargs₁ ihArgs =>
      intro e₂ ρ hrel hbd₁ hbd₂ hsome₁ hsome₂ ht₁ ht₂ hread₂
      cases hread₂ with
      | @term _ _ _ _ args₂ bargs₂ rargs₂ _ hb₂ hr₂ hargs₂ =>
          have hlen₁ : args₁.length = op.decl.arguments.length := collectBoundArgs_length hb₁
          have hlen₂ : args₂.length = op.decl.arguments.length := collectBoundArgs_length hb₂
          have hfitsOf : ∀ (ags : List Preterm),
              Preterm.HasType T.termSignature ctx (Preterm.applyArgs (.term op.id) ags) [] s.val →
              List.Forall₂ (Preterm.FitsBinder T.termSignature ctx) ags op.decl.arguments := by
            intro ags ht
            have hgo : ∀ (rem : Context) (as : List Preterm) (sv : Nat),
                Preterm.HasType T.termSignature ctx (Preterm.applyArgs (.term op.id) as) rem sv →
                ∃ pref, op.decl.arguments = pref ++ rem ∧
                  List.Forall₂ (Preterm.FitsBinder T.termSignature ctx) as pref := by
              intro rem as
              induction as using List.reverseRecOn generalizing rem with
              | nil =>
                  intro sv h
                  cases h with
                  | term hf =>
                      have hEq := Option.some.inj (hf.symm.trans op.found)
                      subst hEq
                      exact ⟨[], rfl, .nil⟩
              | append_singleton as a ihas =>
                  intro sv h
                  rw [Preterm.applyArgs_append] at h
                  cases h with
                  | bound hfn hx =>
                      obtain ⟨pref, hpref, hfa⟩ := ihas _ _ hfn
                      refine ⟨pref ++ [Binder.bound _], by simpa [List.append_assoc] using hpref,
                        forall₂_append_local hfa (.cons (.bound hx) .nil)⟩
                  | regular hfn harg =>
                      obtain ⟨pref, hpref, hfa⟩ := ihas _ _ hfn
                      refine ⟨pref ++ [Binder.regular _ _], by simpa [List.append_assoc] using hpref,
                        forall₂_append_local hfa (.cons (.regular harg) .nil)⟩
            obtain ⟨pref, hpref, hfa⟩ := hgo [] ags s.val ht
            simp only [List.append_nil] at hpref
            exact hpref ▸ hfa
          have hfits₁ := hfitsOf args₁ ht₁
          have hfits₂ := hfitsOf args₂ ht₂
          have hbargCtx : ∀ {args : List Preterm} {bargs : List (Nat × Nat × MM0Sort T)},
              collectBoundArgs T 0 op.decl.arguments args = some bargs →
              List.Forall₂ (Preterm.FitsBinder T.termSignature ctx) args op.decl.arguments →
              ∀ k p, bargs.lookup k = some p → ctx[p.1]? = some (Binder.bound p.2.val) := by
            intro args bargs hb hfits k p hlk
            obtain ⟨_, htdk, hak⟩ := collectBoundArgs_lookup_args hb hlk
            simp only [Nat.sub_zero] at htdk hak
            obtain ⟨a, ha, hfit⟩ := forall₂_getElem? hfits k htdk
            have := Option.some.inj (hak.symm.trans ha)
            subst a
            cases hfit with
            | bound hctx => exact hctx
          have hregTypes : ∀ {args : List Preterm} {rs : List (Finset Nat × Preterm)},
              collectRegularArgs op.decl op.decl.arguments args = some rs →
              List.Forall₂ (Preterm.FitsBinder T.termSignature ctx) args op.decl.arguments →
              List.Forall₂ (fun a r => Preterm.HasType T.termSignature ctx r.2 [] a.2.val) op.arity rs := by
            intro args rs hcr hfits
            have hgo : ∀ (rem : Context) (as : List (List (MM0Sort T) × MM0Sort T))
                (ags : List Preterm) (r : List (Finset Nat × Preterm)),
                rem.foldr (termArityStep T op.decl) (some []) = some as →
                collectRegularArgs op.decl rem ags = some r →
                List.Forall₂ (Preterm.FitsBinder T.termSignature ctx) ags rem →
                List.Forall₂ (fun a r0 => Preterm.HasType T.termSignature ctx r0.2 [] a.2.val) as r := by
              intro rem
              induction rem with
              | nil =>
                  intro as ags r har hcr' hfits'
                  cases hfits'; cases har; cases hcr'; exact .nil
              | cons b rem ih =>
                  intro as ags r har hcr' hfits'
                  cases hfits' with
                  | cons hfit hfitsRest =>
                      cases b with
                      | bound _ => exact ih as _ r har hcr' hfitsRest
                      | regular s0 deps0 =>
                          cases hfit with
                          | regular hty =>
                              simp only [List.foldr_cons, termArityStep, Bind.bind, Option.bind] at har
                              cases hps : positionsSorts? T op.decl.arguments (boundDeps op.decl.arguments deps0) with
                              | none => simp [hps] at har
                              | some bs =>
                                  simp only [hps] at har
                                  cases hmk : mkSort? T s0 with
                                  | none => simp [hmk] at har
                                  | some ms =>
                                      simp only [hmk] at har
                                      cases hrest : rem.foldr (termArityStep T op.decl) (some []) with
                                      | none => simp [hrest] at har
                                      | some asRest =>
                                          simp only [hrest, Pure.pure, Option.some.injEq] at har
                                          subst as
                                          simp only [collectRegularArgs, Bind.bind, Option.bind] at hcr'
                                          cases hrr : collectRegularArgs op.decl rem _ with
                                          | none => rw [hrr] at hcr'; cases hcr'
                                          | some rRest =>
                                              rw [hrr] at hcr'
                                              cases hcr'
                                              have hmsEq := mkSort?_eq_some hmk
                                              exact .cons (hmsEq.symm ▸ hty) (ih asRest _ rRest hrest hrr hfitsRest)
            exact hgo op.decl.arguments op.arity args rs op.arityOk hcr hfits
          have hfaArgs := ihArgs (collectRegularArgs_map_fst op.decl hr₁ hr₂) hrel hbd₁ hbd₂
            hsome₁ hsome₂ (hbargCtx hb₁ hfits₁) (hbargCtx hb₂ hfits₂)
            (hregTypes hr₁ hfits₁) (hregTypes hr₂ hfits₂) hargs₂
          refine .term op.found hlen₁ hlen₂ ?_ ?_
          · intro p sb hp
            obtain ⟨a₁, ha₁, hf₁⟩ := forall₂_getElem? hfits₁ p hp
            obtain ⟨a₂, ha₂, hf₂⟩ := forall₂_getElem? hfits₂ p hp
            cases hf₁ with
            | bound hc₁ =>
                cases hf₂ with
                | bound hc₂ => exact ⟨_, _, ha₁, ha₂, hc₁, hc₂⟩
          · have hregPick : ∀ (rem : Context) (ags₁ ags₂ : List Preterm)
                (r₁ r₂ : List (Finset Nat × Preterm)),
                collectRegularArgs op.decl rem ags₁ = some r₁ →
                collectRegularArgs op.decl rem ags₂ = some r₂ →
                List.Forall₂ (fun x₁ x₂ =>
                  x₁.1 = x₂.1 ∧
                  ∃ pairs : List (Nat × Nat),
                    List.Forall₂ (fun k pr =>
                      (∃ ms, bargs₁.lookup k = some (pr.1, ms)) ∧
                      (∃ ms, bargs₂.lookup k = some (pr.2, ms)))
                      (boundDeps op.decl.arguments x₁.1) pairs ∧
                    AlphaEqUnder T ctx (pairs ++ ρ) x₁.2 x₂.2) r₁ r₂ →
                ∀ (p sr : Nat) (deps : Finset Nat) (a₁ a₂ : Preterm) (pairs : List (Nat × Nat)),
                  rem[p]? = some (Binder.regular sr deps) →
                  ags₁[p]? = some a₁ → ags₂[p]? = some a₂ →
                  extractBoundPairs args₁ args₂ (boundDeps op.decl.arguments deps) = some pairs →
                  AlphaEqUnder T ctx (pairs ++ ρ) a₁ a₂ := by
              intro rem
              induction rem with
              | nil => intro _ _ _ _ _ _ _ p _ _ _ _ _ hp; simp at hp
              | cons b rem ih =>
                  intro ags₁ ags₂ r₁ r₂ h1 h2 hfa p sr deps a₁ a₂ pairs hp ha₁ ha₂ hex
                  cases ags₁ with
                  | nil => cases b <;> cases h1
                  | cons x₁ ags₁ =>
                      cases ags₂ with
                      | nil => cases b <;> cases h2
                      | cons x₂ ags₂ =>
                          cases b with
                          | bound _ =>
                              cases p with
                              | zero => simp at hp
                              | succ p => exact ih ags₁ ags₂ r₁ r₂ h1 h2 hfa p sr deps a₁ a₂ pairs hp ha₁ ha₂ hex
                          | regular s0 deps0 =>
                              simp only [collectRegularArgs, Bind.bind, Option.bind] at h1 h2
                              cases h1r : collectRegularArgs op.decl rem ags₁ with
                              | none => simp [h1r] at h1
                              | some r1Rest =>
                                  simp only [h1r, Option.some.injEq] at h1
                                  cases h2r : collectRegularArgs op.decl rem ags₂ with
                                  | none => simp [h2r] at h2
                                  | some r2Rest =>
                                      simp only [h2r, Option.some.injEq] at h2
                                      subst r₁; subst r₂
                                      cases hfa with
                                      | cons hhd htl =>
                                          cases p with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ha₁ ha₂
                                              cases hp; subst a₁; subst a₂
                                              obtain ⟨_, pairs', hpr, hα⟩ := hhd
                                              have hprArgs : List.Forall₂ (fun k pr =>
                                                  args₁[k]? = some (Preterm.var pr.1) ∧
                                                  args₂[k]? = some (Preterm.var pr.2))
                                                  (boundDeps op.decl.arguments deps) pairs' := by
                                                refine hpr.imp fun k pr ⟨⟨ms₁, hlk₁⟩, ⟨ms₂, hlk₂⟩⟩ => ?_
                                                obtain ⟨_, _, ha1k⟩ := collectBoundArgs_lookup_args hb₁ hlk₁
                                                obtain ⟨_, _, ha2k⟩ := collectBoundArgs_lookup_args hb₂ hlk₂
                                                simp only [Nat.sub_zero] at ha1k ha2k
                                                exact ⟨ha1k, ha2k⟩
                                              have hex' := extractBoundPairs_of_forall₂ hprArgs
                                              have hpEq : pairs' = pairs := Option.some.inj (hex'.symm.trans hex)
                                              exact hpEq ▸ hα
                                          | succ p =>
                                              exact ih ags₁ ags₂ r1Rest r2Rest h1r h2r htl p sr deps a₁ a₂ pairs hp ha₁ ha₂ hex
            exact hregPick op.decl.arguments args₁ args₂ rargs₁ rargs₂ hr₁ hr₂ hfaArgs
  | nil =>
      rename_i hargs₂
      cases hargs₂; exact .nil
  | @cons Γ env₁ td bargs₁ bs' s' as' deps arg₁ rs₁' xs₁ t' rest hbl₁ hhead₁ htail₁ ihHead ihTail =>
      rename_i env₂ bargs₂ rs₂ ρ hfstEq hrel hbd₁ hbd₂ hsome₁ hsome₂ hbarg₁ hbarg₂ hty₁ hty₂ hargs₂
      obtain ⟨deps₂, arg₂, rs₂', xs₂, t₂', hbl₂, hrs₂Eq, htCastEq, hhead₂, htail₂⟩ :=
        readsArgs_inv_cons hargs₂
      subst hrs₂Eq
      simp only [List.map_cons, List.cons.injEq] at hfstEq
      rcases hfstEq with ⟨hdepsEq, hfstRest⟩
      subst hdepsEq
      cases hty₁ with
      | cons htHead₁ htRest₁ =>
          cases hty₂ with
          | cons htHead₂ htRest₂ =>
              obtain ⟨hsndEq, hzipFA⟩ := buildBinderList_zip_pairs hbl₁ hbl₂
              let pairs := List.zip (xs₁.map Prod.fst) (xs₂.map Prod.fst)
              have hfaId : List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) pairs pairs := by
                clear hzipFA
                induction pairs with
                | nil => exact .nil
                | cons p ps ihp => exact .cons ⟨rfl, rfl⟩ ihp
              have hrelExt := hrel.extend hsndEq hfaId
              have hextBd : ∀ (xs : List (Nat × MM0Sort T)) (e0 : VarEnv (mm0Sig T) Γ),
                  (∀ p ∈ xs, ctx[p.1]? = some (Binder.bound p.2.val)) →
                  (∀ i ms v, e0 i = some ⟨ms, v⟩ → ctx[i]? = some (Binder.bound ms.val)) →
                  ∀ i ms v, VarEnv.extend (S := mm0Sig T) xs e0 i = some ⟨ms, v⟩ →
                    ctx[i]? = some (Binder.bound ms.val) := by
                intro xs e0 hxs he0
                induction xs with
                | nil => exact he0
                | cons p xs ihx =>
                    intro i ms v hv
                    simp only [VarEnv.extend, VarEnv.cons] at hv
                    by_cases hip : i = p.1
                    · subst hip
                      simp only [↓reduceIte, Option.some.injEq] at hv
                      cases hv
                      exact hxs p List.mem_cons_self
                    · simp only [hip, ↓reduceIte] at hv
                      cases he : VarEnv.extend (S := mm0Sig T) xs e0 i with
                      | none => simp [he] at hv
                      | some sv =>
                          rcases sv with ⟨ms', v'⟩
                          simp only [he, Option.map_some, Option.some.injEq] at hv
                          cases hv
                          exact ihx (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) i ms v' he
              have hextSome : ∀ (xs : List (Nat × MM0Sort T)) (e0 : VarEnv (mm0Sig T) Γ),
                  (∀ i sb, ctx[i]? = some (Binder.bound sb) → ∃ ms v, e0 i = some ⟨ms, v⟩) →
                  ∀ i sb, ctx[i]? = some (Binder.bound sb) →
                    ∃ ms v, VarEnv.extend (S := mm0Sig T) xs e0 i = some ⟨ms, v⟩ := by
                intro xs e0 he0
                induction xs with
                | nil => exact he0
                | cons p xs ihx =>
                    intro i sb hi
                    simp only [VarEnv.extend, VarEnv.cons]
                    by_cases hip : i = p.1
                    · exact ⟨p.2, .zero, by simp [hip]⟩
                    · obtain ⟨ms, v, hv⟩ := ihx i sb hi
                      exact ⟨ms, .succ v, by simp [hip, hv]⟩
              have hxs1Bd : ∀ p ∈ xs₁, ctx[p.1]? = some (Binder.bound p.2.val) := fun p hp => by
                obtain ⟨k, hlk⟩ := buildBinderList_mem_lookup hbl₁ p hp
                exact hbarg₁ k p hlk
              have hxs2Bd : ∀ p ∈ xs₂, ctx[p.1]? = some (Binder.bound p.2.val) := fun p hp => by
                obtain ⟨k, hlk⟩ := buildBinderList_mem_lookup hbl₂ p hp
                exact hbarg₂ k p hlk
              have ht₂Cast : hsndEq ▸ t₂' = t' := by
                have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h1 : Δ₁ = bs') (h2 : Δ₂ = bs') (h12 : Δ₁ = Δ₂)
                    (u₁ : Term (signature (mm0Sig T) B.arity) (Δ₁ ++ Γ) s')
                    (u₂ : Term (signature (mm0Sig T) B.arity) (Δ₂ ++ Γ) s'),
                    (h2 ▸ u₂) = (h1 ▸ u₁) → (h12 ▸ u₂) = u₁ := by
                  intro Δ₁ Δ₂ h1 h2 h12 u₁ u₂ heq
                  subst h1; subst h2; exact heq
                exact hgen (buildBinderList_map_snd bargs₁ hbl₁) (buildBinderList_map_snd bargs₂ hbl₂)
                  hsndEq t' t₂' htCastEq
              have hhead₂Cast : ReadsTerm regMap (castVarEnv hsndEq (VarEnv.extend (S := mm0Sig T) xs₂ env₂)) arg₂ s' t' := by
                rw [← ht₂Cast]
                have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂)
                    (e0 : VarEnv (mm0Sig T) (Δ₂ ++ Γ))
                    (u : Term (signature (mm0Sig T) B.arity) (Δ₂ ++ Γ) s'),
                    ReadsTerm regMap e0 arg₂ s' u →
                    ReadsTerm regMap (castVarEnv h e0) arg₂ s' (h ▸ u) := by
                  intro Δ₁ Δ₂ h; subst h; intro _ _ hr; exact hr
                exact hgen hsndEq (VarEnv.extend (S := mm0Sig T) xs₂ env₂) t₂' hhead₂
              have hαHead : AlphaEqUnder T ctx (pairs ++ ρ) arg₁ arg₂ :=
                ihHead hrelExt
                  (hextBd xs₁ env₁ hxs1Bd hbd₁)
                  (by
                    have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂) (e0 : VarEnv (mm0Sig T) (Δ₂ ++ Γ)),
                        (∀ i ms v, e0 i = some ⟨ms, v⟩ → ctx[i]? = some (Binder.bound ms.val)) →
                        ∀ i ms v, (castVarEnv h e0) i = some ⟨ms, v⟩ → ctx[i]? = some (Binder.bound ms.val) := by
                      intro _ _ h _ he; subst h; exact he
                    exact hgen hsndEq _ (hextBd xs₂ env₂ hxs2Bd hbd₂))
                  (hextSome xs₁ env₁ hsome₁)
                  (by
                    have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂) (e0 : VarEnv (mm0Sig T) (Δ₂ ++ Γ)),
                        (∀ i sb, ctx[i]? = some (Binder.bound sb) → ∃ ms v, e0 i = some ⟨ms, v⟩) →
                        ∀ i sb, ctx[i]? = some (Binder.bound sb) → ∃ ms v, (castVarEnv h e0) i = some ⟨ms, v⟩ := by
                      intro _ _ h _ he; subst h; exact he
                    exact hgen hsndEq _ (hextSome xs₂ env₂ hsome₂))
                  htHead₁ htHead₂ hhead₂Cast
              exact .cons ⟨rfl, pairs, hzipFA, hαHead⟩
                (ihTail hfstRest hrel hbd₁ hbd₂ hsome₁ hsome₂ hbarg₁ hbarg₂ htRest₁ htRest₂ htail₂)

/-- Exact characterization of `AlphaEq`: two well-typed preterms in `ctx` are `AlphaEq`
if and only if they have the identical native-binder GSLT reading. -/
theorem alphaEq_iff_readTerm_eq {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    {e₁ e₂ : Preterm} {s : Nat}
    (ht₁ : Preterm.HasType T.termSignature ctx e₁ [] s)
    (ht₂ : Preterm.HasType T.termSignature ctx e₂ [] s) :
    AlphaEq T ctx e₁ e₂ ↔
      ∃ (ms : MM0Sort T) (t : Term (signature (mm0Sig T) B.arity) Γ ms),
        ReadsTerm regMap env e₁ ms t ∧ ReadsTerm regMap env e₂ ms t := by
  constructor
  · intro hα
    obtain ⟨ms, t, _, hread₂⟩ := ReadsTerm.of_hasType hwf hctxWf hcr ht₂
    have hread₁ : ReadsTerm regMap env e₁ ms t :=
      hα.readsTerm_left hcr.reg_some_ctx (fun _ _ _ _ => rfl) (envRel_refl hcr) hread₂
    exact ⟨ms, t, hread₁, hread₂⟩
  · rintro ⟨ms, t, hr₁, hr₂⟩
    obtain ⟨ms', t', hms', hr₁'⟩ := ReadsTerm.of_hasType hwf hctxWf hcr ht₁
    obtain ⟨hmsEq, _⟩ := hr₁.deterministic hr₁'
    have hsEq : ms.val = s := (congrArg Subtype.val hmsEq).trans hms'
    exact readsTerm_eq_imp_alphaEqUnder hbij hcr.reg_some_ctx hr₁ (envRel_refl hcr)
      hcr.env_some_bound hcr.env_some_bound
      (fun i sb hi => by obtain ⟨m, v, _, hv⟩ := hcr.bound_some i sb hi; exact ⟨m, v, hv⟩)
      (fun i sb hi => by obtain ⟨m, v, _, hv⟩ := hcr.bound_some i sb hi; exact ⟨m, v, hv⟩)
      (hsEq ▸ ht₁) (hsEq ▸ ht₂) hr₂

/-- In a binder-free MM0 table (`isBinderFree T = true`), `AlphaEq` collapses to literal equality. -/
theorem alphaEq_eq_of_binderFree {T : Theory} (hbf : isBinderFree T = true)
    {ctx : Context} {e₁ e₂ : Preterm} (h : AlphaEq T ctx e₁ e₂) : e₁ = e₂ := by
  have hgo : ∀ {ρ : List (Nat × Nat)} {a b : Preterm},
      AlphaEqUnder T ctx ρ a b → ρ = [] → a = b := by
    intro ρ a b hα
    induction hα with
    | bvar _ _ hlp =>
        intro hnil; subst hnil; exact congrArg Preterm.var hlp
    | rvar => intro _; rfl
    | @term ρ tid td args₁ args₂ hfound hlen₁ hlen₂ _ hregSlot ih =>
        intro hnil; subst hnil
        have hmem : (tid, td) ∈ T.terms := by
          unfold Theory.termSignature at hfound
          exact list_lookup_mem hfound
        simp only [isBinderFree, List.all_eq_true] at hbf
        have hnoBd : ∀ b ∈ td.arguments, ∀ s, b ≠ Binder.bound s := by
          intro b hb s heq
          have h1 := hbf (tid, td) hmem b hb
          rw [heq] at h1; simp at h1
        have hargsEq : args₁ = args₂ := by
          apply List.ext_getElem (hlen₁.trans hlen₂.symm)
          intro p h1 h2
          have hpLt : p < td.arguments.length := hlen₁ ▸ h1
          cases hb : td.arguments[p]? with
          | none =>
              have := List.getElem?_eq_none_iff.mp hb
              omega
          | some b =>
              cases b with
              | bound s =>
                  exact False.elim (hnoBd (.bound s) (List.mem_of_getElem? hb) s rfl)
              | regular sr deps =>
                  have ha₁ : args₁[p]? = some (args₁[p]'h1) := List.getElem?_eq_getElem h1
                  have ha₂ : args₂[p]? = some (args₂[p]'h2) := List.getElem?_eq_getElem h2
                  have hbdNil : boundDeps td.arguments deps = [] := by
                    by_contra hne
                    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
                    obtain ⟨hbdPos, _⟩ := (mem_boundDeps_iff td.arguments deps k).mp hk
                    obtain ⟨s, hks⟩ := hbdPos
                    exact hnoBd (.bound s) (List.mem_of_getElem? hks) s rfl
                  have hex : extractBoundPairs args₁ args₂ (boundDeps td.arguments deps) = some [] := by
                    rw [hbdNil]; rfl
                  exact ih p sr deps _ _ [] hb ha₁ ha₂ hex rfl
        rw [hargsEq]
  exact hgo h rfl

/-- Soundness of `DerivesAlpha` into `withHypotheses (mm0Presentation T) B hypsJ`. -/
theorem derivesAlpha_sound_at_dummies {T : Theory} (hwf : tableWF T = true)
    {Γ : Ctx (mm0Sig T)} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    {ctx : Context} {e : Preterm}
    (hder : DerivesAlpha T ctx hyps e) :
    ∀ {Δ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) (Δ ++ Γ)},
      Context.WellFormed T.sortSignature ctx →
      CtxReading T ctx (Δ ++ Γ) env B regMap →
      (∀ h ∈ hyps, Preterm.VarsBelow ctx.length h) →
      List.Forall₂
        (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
          ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧
            ReadsTerm regMap env h j.head.val
              (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) t))
        hyps hypsJ →
      ∀ (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) (Δ ++ Γ) hd.val),
        ReadsTerm regMap env e hd.val t →
        (withHypotheses (mm0Presentation T) B hypsJ).Holds
          (B := emptyFrame (signature (mm0Sig T) B.arity))
          (freezeJudgment ⟨hd, Δ ++ Γ, .cons t .nil⟩) := by
  induction hder using DerivesAlpha.rec
      (motive_2 := fun ctx hyps es _ =>
        ∀ {Δ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) (Δ ++ Γ)},
          Context.WellFormed T.sortSignature ctx →
          CtxReading T ctx (Δ ++ Γ) env B regMap →
          (∀ h ∈ hyps, Preterm.VarsBelow ctx.length h) →
          List.Forall₂
            (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
              ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧
                ReadsTerm regMap env h j.head.val
                  (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) t))
            hyps hypsJ →
          ∀ e ∈ es, ∀ (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) (Δ ++ Γ) hd.val),
            ReadsTerm regMap env e hd.val t →
            (withHypotheses (mm0Presentation T) B hypsJ).Holds
              (B := emptyFrame (signature (mm0Sig T) B.arity))
              (freezeJudgment ⟨hd, Δ ++ Γ, .cons t .nil⟩)) with
  | @hypothesis ctx hyps e hmem =>
      intro Δ env _ _ _ hhypsFA hd t hread
      obtain ⟨idx, hilt, hget⟩ := List.mem_iff_getElem.mp hmem
      have hlen : hyps.length = hypsJ.length := hhypsFA.length_eq
      have hpair := (List.forall₂_iff_get.mp hhypsFA).2 idx hilt (hlen ▸ hilt)
      simp only [List.get_eq_getElem, hget] at hpair
      obtain ⟨tH, hjEq, hreadH⟩ := hpair
      obtain ⟨hsEq, htHeq⟩ := hreadH.deterministic hread
      have hhdEq : (hypsJ[idx]'(hlen ▸ hilt)).head = hd := Subtype.ext hsEq
      let finIdx : Fin hypsJ.length := ⟨idx, hlen ▸ hilt⟩
      have hhyp := withHypotheses_hyp (mm0Presentation T) B hypsJ finIdx Δ
      have hJeq : weakenJudgment (S := signature (mm0Sig T) B.arity) Δ (freezeJudgment (hypsJ.get finIdx)) =
          freezeJudgment ⟨hd, Δ ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
        have hgetFin : hypsJ.get finIdx = hypsJ[idx]'(hlen ▸ hilt) := rfl
        rw [hgetFin]
        have hw := weakenJudgment_freeze_of_eq Δ hjEq
        cases hhdEq
        have htEq : rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) tH = t := eq_of_heq htHeq
        rw [hw, htEq]
      rw [← hJeq]
      exact hhyp
  | @theoremApp ctx hyps idx ax args inst hfound hinst _ ih =>
      intro Δ env hctxWf hcr hhypsBelow hhypsFA hd t hread
      obtain ⟨assign, hHead, ok, σ, ⟨tC, hreadC, hconclEq⟩, hpremsFA⟩ :=
        axiomRule?_of_admissible hwf hfound hctxWf hcr hinst
      obtain ⟨hsEq, htHeq⟩ := hreadC.deterministic hread
      have hhdEq : hHead = hd := Subtype.ext hsEq
      cases hhdEq
      have htEq : tC = t := eq_of_heq htHeq
      subst htEq
      let site : MM0Site T := .axiomSite idx ax hfound (Δ ++ Γ) assign hd ok
      rw [← hconclEq]
      refine withHypotheses_inl_rule (mm0Presentation T) B hypsJ site σ fun p hp => ?_
      obtain ⟨k, hlt, hgetP⟩ := List.mem_iff_getElem.mp hp
      have hlen : ((mm0Presentation T).rule site).premises.length = inst.hypotheses.length :=
        hpremsFA.length_eq
      have hpair := (List.forall₂_iff_get.mp hpremsFA).2 k hlt (hlen ▸ hlt)
      simp only [List.get_eq_getElem] at hpair
      obtain ⟨tP, hreadP, hpInst⟩ := hpair
      subst hgetP
      exact (congrArg freezeJudgment hpInst).symm ▸
        ih hctxWf hcr hhypsBelow hhypsFA (inst.hypotheses[k]'(hlen ▸ hlt)) (List.getElem_mem _) _ tP hreadP
  | @alphaConv ctx hyps e₁ e₂ hα _ ih =>
      intro Δ env hctxWf hcr hhypsBelow hhypsFA hd t hread₂
      have hread₁ : ReadsTerm regMap env e₁ hd.val t :=
        hα.readsTerm_left hcr.reg_some_ctx (fun _ _ _ _ => rfl) (envRel_refl hcr) hread₂
      exact ih hctxWf hcr hhypsBelow hhypsFA hd t hread₁
  | @dummy ctx hyps s e hallow hvb _ ih =>
      intro Δ env hctxWf hcr hhypsBelow hhypsFA hd t hread
      obtain ⟨info, hinfo, hns, hnf⟩ := hallow
      have hsOk : (T.sortSignature s).isSome = true := by simp [hinfo]
      let ms : MM0Sort T := ⟨s, hsOk⟩
      have hwf' : Context.WellFormed T.sortSignature (ctx ++ [Binder.bound s]) :=
        context_wf_append_bound hctxWf hinfo hns
      have hcr' : CtxReading T (ctx ++ [Binder.bound s]) ((((ms : (mm0Sig T).Srt) :: Δ) : Ctx (mm0Sig T)) ++ Γ)
          (VarEnv.cons (S := mm0Sig T) ctx.length ms env) B regMap :=
        ctxReading_append_bound hctxWf hcr ms rfl
      have hhypsFA' : List.Forall₂
          (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
            ∃ tH, j = ⟨j.head, Γ, .cons tH .nil⟩ ∧
              ReadsTerm regMap (VarEnv.cons (S := mm0Sig T) ctx.length ms env) h j.head.val
                (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) ((ms : (mm0Sig T).Srt) :: Δ)) tH))
          hyps hypsJ := by
        refine List.forall₂_iff_get.mpr ⟨hhypsFA.length_eq, fun i h1 h2 => ?_⟩
        obtain ⟨tH, hjEq, hreadH⟩ := (List.forall₂_iff_get.mp hhypsFA).2 i h1 h2
        have hreadH' := hreadH.append_bound hcr (hhypsBelow _ (List.getElem_mem h1)) ms
        have hrenEq :
            weaken (S := signature (mm0Sig T) B.arity)
              (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ) tH) =
            rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) ((ms : (mm0Sig T).Srt) :: Δ)) tH :=
          rename_comp (S := signature (mm0Sig T) B.arity)
            (weakenBy (S := mm0Sig T) Δ) (fun _ v => Var.succ (t := (ms : (mm0Sig T).Srt)) v) tH
        rw [hrenEq] at hreadH'
        exact ⟨tH, hjEq, hreadH'⟩
      have hread' := hread.append_bound hcr hvb ms
      have hholds' := ih (Δ := ((ms : (mm0Sig T).Srt) :: Δ : Ctx (mm0Sig T))) hwf' hcr'
        (fun h hh => varsBelow_mono (by simp) (hhypsBelow h hh)) hhypsFA' hd _ hread'
      have hwkEq :
          weaken (S := signature (mm0Sig T) B.arity) (t := ms) t =
            rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) [(ms : (mm0Sig T).Srt)]) t := rfl
      rw [hwkEq] at hholds'
      exact holds_elim_dummies (Δ := [(ms : (mm0Sig T).Srt)]) (Γ := Δ ++ Γ)
        (fun s' hs' => by rw [List.mem_singleton.mp hs']; exact ⟨info, hinfo, hns, hnf⟩)
        hd t hholds'
  | nil =>
      rename_i hm _ _ _; cases hm
  | cons _ _ ihHead ihTail =>
      rename_i Δ env hctxWf hcr hhypsBelow hhypsFA e hm hd t hread
      rcases List.mem_cons.mp hm with rfl | htl
      · exact ihHead hctxWf hcr hhypsBelow hhypsFA hd t hread
      · exact ihTail hctxWf hcr hhypsBelow hhypsFA e htl hd t hread

/-- Soundness of `DerivesAlpha` at the target context `ctx`. -/
theorem derivesAlpha_sound {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {concl : Preterm} {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hreadConcl : ReadsTerm regMap env concl hd.val t)
    (hder : DerivesAlpha T ctx hyps concl) :
    (withHypotheses (mm0Presentation T) B hypsJ).Holds
      (B := emptyFrame (signature (mm0Sig T) B.arity))
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩) := by
  have hhypsFA' : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ tH, j = ⟨j.head, Γ, .cons tH .nil⟩ ∧
          ReadsTerm regMap env h j.head.val
            (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) []) tH))
      hyps hypsJ := by
    refine hhypsFA.imp fun h j ⟨tH, hj, hr⟩ => ⟨tH, hj, ?_⟩
    have hid : rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) []) tH = tH :=
      rename_id (S := signature (mm0Sig T) B.arity) tH
    exact hid.symm ▸ hr
  exact derivesAlpha_sound_at_dummies hwf hder (Δ := []) hctxWf hcr hhypsBelow hhypsFA' hd t hreadConcl

/-! ## Section 3: Context weakening, dummy shifting, and binder-free collapse -/

/-- Weakening a definition-free `Kernel.Derives` by appending extra binders to `ctx`. -/
theorem derives_weakenContext {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} {hyps : List Preterm} {concl : Preterm}
    (h : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature ctx hyps concl)
    (extra : Context) :
    Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature (ctx ++ extra) hyps concl := by
  induction h using Kernel.Derives.rec
      (motive_2 := fun es _ =>
        Kernel.DerivesList T.termSignature T.definitionSignature T.theoremSignature (ctx ++ extra) hyps es) with
  | hypothesis hm => exact .hypothesis hm
  | theoremApp hf hi _ ih => exact .theoremApp hf (hi.weakenContext extra) ih
  | conversion hc _ ih =>
      have heq := hc.eq_of_no_definitions (tableWF_defFree hwf)
      subst heq
      exact ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-- Shift all variable indices `≥ base` upward by `delta`, leaving `< base` fixed. -/
def shiftIdx (base delta i : Nat) : Nat :=
  if i < base then i else i + delta

theorem shiftIdx_lt {base delta i : Nat} (h : i < base) : shiftIdx base delta i = i := by
  simp [shiftIdx, h]

theorem shiftIdx_ge {base delta i : Nat} (h : base ≤ i) : shiftIdx base delta i = i + delta := by
  simp [shiftIdx, Nat.not_lt.mpr h]

theorem shiftIdx_inj {base delta i j : Nat} (h : shiftIdx base delta i = shiftIdx base delta j) :
    i = j := by
  unfold shiftIdx at h
  split at h <;> split at h <;> omega

/-- Shift all variable indices `≥ base` in a `Preterm` upward by `delta`. -/
def shiftAbove (base delta : Nat) : Preterm → Preterm
  | .var i => .var (shiftIdx base delta i)
  | .term t => .term t
  | .app f a => .app (shiftAbove base delta f) (shiftAbove base delta a)

theorem shiftAbove_varsBelow {base delta : Nat} {e : Preterm} (h : Preterm.VarsBelow base e) :
    shiftAbove base delta e = e := by
  induction e with
  | var i => exact congrArg Preterm.var (shiftIdx_lt h)
  | term _ => rfl
  | app f a ihf iha => exact congrArg₂ Preterm.app (ihf h.1) (iha h.2)

theorem shiftIdx_ctx_lookup (ctx : Context) (pref ds : List Nat) (i : Nat) :
    (ctx ++ (pref ++ ds).map Binder.bound)[shiftIdx ctx.length pref.length i]? =
      (ctx ++ ds.map Binder.bound)[i]? := by
  by_cases hilt : i < ctx.length
  · rw [shiftIdx_lt hilt, List.getElem?_append_left hilt, List.getElem?_append_left hilt]
  · have hge : ctx.length ≤ i := Nat.le_of_not_lt hilt
    rw [shiftIdx_ge hge,
      List.getElem?_append_right (by omega),
      List.getElem?_append_right hge]
    simp only [List.map_append]
    have hsub : i + pref.length - ctx.length = pref.length + (i - ctx.length) := by omega
    rw [hsub, List.getElem?_append_right (by simp)]
    simp

theorem shiftAbove_hasType {sig : TermSignature} {ctx : Context} (pref ds : List Nat)
    {e : Preterm} {rem : Context} {s : Nat}
    (ht : Preterm.HasType sig (ctx ++ ds.map Binder.bound) e rem s) :
    Preterm.HasType sig (ctx ++ (pref ++ ds).map Binder.bound)
      (shiftAbove ctx.length pref.length e) rem s := by
  induction ht with
  | var hctx =>
      exact .var ((shiftIdx_ctx_lookup ctx pref ds _).trans hctx)
  | term hfound => exact .term hfound
  | bound _ hctx ih =>
      exact .bound ih ((shiftIdx_ctx_lookup ctx pref ds _).trans hctx)
  | regular _ _ ih1 ih2 => exact .regular ih1 ih2

theorem shiftAbove_fitsBinder {sig : TermSignature} {ctx : Context} (pref ds : List Nat)
    {e : Preterm} {b : Binder}
    (hf : Preterm.FitsBinder sig (ctx ++ ds.map Binder.bound) e b) :
    Preterm.FitsBinder sig (ctx ++ (pref ++ ds).map Binder.bound)
      (shiftAbove ctx.length pref.length e) b := by
  cases hf with
  | bound hctx => exact .bound ((shiftIdx_ctx_lookup ctx pref ds _).trans hctx)
  | regular ht => exact .regular (shiftAbove_hasType pref ds ht)

theorem shiftAbove_hasVar_iff {sorts : SortSignature} {ctx : Context}
    (hctxWf : Context.WellFormed sorts ctx) (pref ds : List Nat)
    {e : Preterm} {z : Nat} :
    Preterm.HasVar (ctx ++ (pref ++ ds).map Binder.bound)
      (shiftIdx ctx.length pref.length z) (shiftAbove ctx.length pref.length e) ↔
    Preterm.HasVar (ctx ++ ds.map Binder.bound) z e := by
  induction e with
  | term _ =>
      constructor <;> (intro h; cases h)
  | app f a ihf iha =>
      constructor
      · intro h
        cases h with
        | function h1 => exact .function (ihf.mp h1)
        | argument h2 => exact .argument (iha.mp h2)
      · intro h
        cases h with
        | function h1 => exact .function (ihf.mpr h1)
        | argument h2 => exact .argument (iha.mpr h2)
  | var i =>
      simp only [shiftAbove, Preterm.hasVar_var_iff]
      constructor
      · rintro (⟨sb, hctx, hEq⟩ | ⟨sr, deps, hctx, hmem⟩)
        · have hiz : z = i := shiftIdx_inj hEq
          subst hiz
          exact Or.inl ⟨sb, (shiftIdx_ctx_lookup ctx pref ds z).symm.trans hctx, rfl⟩
        · have hctx' : (ctx ++ ds.map Binder.bound)[i]? = some (Binder.regular sr deps) :=
            (shiftIdx_ctx_lookup ctx pref ds i).symm.trans hctx
          have hilt : i < ctx.length := by
            by_contra hge
            have hge' : ctx.length ≤ i := Nat.le_of_not_lt hge
            rw [List.getElem?_append_right hge', List.getElem?_map] at hctx'
            cases ds[i - ctx.length]? <;> simp at hctx'
          have hctx0 : ctx[i]? = some (Binder.regular sr deps) := by
            rwa [List.getElem?_append_left hilt] at hctx'
          have hdepLt : shiftIdx ctx.length pref.length z < ctx.length := by
            have hlt := ((context_wf_getElem? hctxWf hctx0).2 sr deps rfl _ hmem).1
            omega
          have hzLt : z < ctx.length := by
            unfold shiftIdx at hdepLt
            split at hdepLt <;> omega
          rw [shiftIdx_lt hzLt] at hmem
          exact Or.inr ⟨sr, deps, hctx', hmem⟩
      · rintro (⟨sb, hctx, rfl⟩ | ⟨sr, deps, hctx, hmem⟩)
        · exact Or.inl ⟨sb, (shiftIdx_ctx_lookup ctx pref ds z).trans hctx, rfl⟩
        · have hilt : i < ctx.length := by
            by_contra hge
            have hge' : ctx.length ≤ i := Nat.le_of_not_lt hge
            rw [List.getElem?_append_right hge', List.getElem?_map] at hctx
            cases ds[i - ctx.length]? <;> simp at hctx
          have hctx0 : ctx[i]? = some (Binder.regular sr deps) := by
            rwa [List.getElem?_append_left hilt] at hctx
          have hzLt : z < ctx.length := by
            have hlt := ((context_wf_getElem? hctxWf hctx0).2 sr deps rfl z hmem).1
            omega
          rw [← shiftIdx_lt (delta := pref.length) hzLt] at hmem
          exact Or.inr ⟨sr, deps, (shiftIdx_ctx_lookup ctx pref ds i).trans hctx, hmem⟩

theorem shiftAbove_substitutes (base delta : Nat) (args : List Preterm) :
    ∀ {src res : Preterm},
      Preterm.Substitutes (Substitution.ofList args) src res →
      Preterm.Substitutes (Substitution.ofList (args.map (shiftAbove base delta)))
        src (shiftAbove base delta res) := by
  intro src res h
  induction h with
  | var hsub =>
      refine .var ?_
      simp only [Substitution.ofList] at hsub ⊢
      rw [List.getElem?_map, hsub]; rfl
  | term => exact .term _
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem mem_entries_iff {formal : Context} {args : List Preterm}
    (hlen : args.length = formal.length) (e : Substitution.Entry) :
    e ∈ Substitution.entries formal args ↔
      ∃ (h : e.2 < formal.length),
        e.1.1 = formal[e.2]'h ∧ e.1.2 = args[e.2]'(hlen ▸ h) := by
  unfold Substitution.entries
  rw [List.mem_zipIdx_iff_getElem?]
  constructor
  · intro hget
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.length_zip, hlen, Nat.min_self] at hlt
    rw [List.getElem?_eq_getElem (by rw [List.length_zip, hlen, Nat.min_self]; exact hlt)] at hget
    have hpair := Option.some.inj hget
    rw [List.getElem_zip] at hpair
    exact ⟨hlt, (congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩
  · rintro ⟨hlt, hb, ha⟩
    have hltz : e.2 < (formal.zip args).length := by
      rw [List.length_zip, hlen, Nat.min_self]; exact hlt
    rw [List.getElem?_eq_getElem hltz, List.getElem_zip]
    exact congrArg some (Prod.ext hb.symm ha.symm)

theorem shiftAbove_admissible {sorts : SortSignature} {sig : TermSignature} {ctx : Context}
    (hctxWf : Context.WellFormed sorts ctx) (pref ds : List Nat)
    {formal : Context} {args : List Preterm}
    (hadm : Substitution.Admissible sig formal (ctx ++ ds.map Binder.bound) args) :
    Substitution.Admissible sig formal (ctx ++ (pref ++ ds).map Binder.bound)
      (args.map (shiftAbove ctx.length pref.length)) := by
  have hlen : args.length = formal.length := hadm.typed.length_eq
  have hlenMap : (args.map (shiftAbove ctx.length pref.length)).length = formal.length := by
    simp [hlen]
  refine ⟨?_, ?_⟩
  · have hfa := hadm.typed
    clear hlen hlenMap hadm
    induction hfa with
    | nil => exact .nil
    | cons h1 _ ih => exact .cons (shiftAbove_fitsBinder pref ds h1) ih
  · intro entry hmem s img hbd other hother hnotDep hhasVar
    obtain ⟨hlt1, hb1, ha1⟩ := (mem_entries_iff hlenMap entry).mp hmem
    obtain ⟨hlt2, hb2, ha2⟩ := (mem_entries_iff hlenMap other).mp hother
    rw [List.getElem_map] at ha1 ha2
    have hfit1 : Preterm.FitsBinder sig (ctx ++ ds.map Binder.bound)
        (args[entry.2]'(hlen ▸ hlt1)) (formal[entry.2]'hlt1) :=
      (List.forall₂_iff_get.mp hadm.typed).2 entry.2 (hlen ▸ hlt1) hlt1
    have hb1Eq : formal[entry.2]'hlt1 = Binder.bound s := by
      rw [← hb1]; exact congrArg Prod.fst hbd
    have ha1Eq : shiftAbove ctx.length pref.length (args[entry.2]'(hlen ▸ hlt1)) = Preterm.var img := by
      rw [← ha1]; exact congrArg Prod.snd hbd
    rw [hb1Eq] at hfit1
    cases harg1 : args[entry.2]'(hlen ▸ hlt1) with
    | term _ => rw [harg1] at hfit1; cases hfit1
    | app _ _ => rw [harg1] at hfit1; cases hfit1
    | var z =>
        rw [harg1] at ha1Eq
        simp only [shiftAbove, Preterm.var.injEq] at ha1Eq
        subst img
        rw [ha2] at hhasVar
        have hhasVar' := (shiftAbove_hasVar_iff hctxWf pref ds).mp hhasVar
        let entry0 : Substitution.Entry := ((formal[entry.2]'hlt1, args[entry.2]'(hlen ▸ hlt1)), entry.2)
        let other0 : Substitution.Entry := ((formal[other.2]'hlt2, args[other.2]'(hlen ▸ hlt2)), other.2)
        have hmem0 : entry0 ∈ Substitution.entries formal args :=
          (mem_entries_iff hlen entry0).mpr ⟨hlt1, rfl, rfl⟩
        have hother0 : other0 ∈ Substitution.entries formal args :=
          (mem_entries_iff hlen other0).mpr ⟨hlt2, rfl, rfl⟩
        exact hadm.independent entry0 hmem0 s z (Prod.ext hb1Eq harg1)
          other0 hother0 (by simpa [other0, hb2] using hnotDep) hhasVar'

/-- Shift the dummy-variable block `ds` upward by `pref.length` inside a definition-free
`Kernel.Derives`, preserving `hyps` and `concl` whenever they use only indices `< ctx.length`. -/
theorem derives_shiftDummies {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    (pref ds : List Nat) {hyps : List Preterm}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    {concl : Preterm}
    (hder : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
      (ctx ++ ds.map Binder.bound) hyps concl) :
    Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
      (ctx ++ (pref ++ ds).map Binder.bound) hyps (shiftAbove ctx.length pref.length concl) := by
  induction hder using Kernel.Derives.rec
      (motive_2 := fun es _ =>
        Kernel.DerivesList T.termSignature T.definitionSignature T.theoremSignature
          (ctx ++ (pref ++ ds).map Binder.bound) hyps (es.map (shiftAbove ctx.length pref.length))) with
  | @hypothesis e hm =>
      rw [shiftAbove_varsBelow (hhypsBelow e hm)]
      exact .hypothesis hm
  | @theoremApp idx decl args inst hfound hinst _ ih =>
      have hinst' : TheoremDecl.Instantiates T.termSignature (ctx ++ (pref ++ ds).map Binder.bound)
          decl (args.map (shiftAbove ctx.length pref.length))
          ⟨inst.hypotheses.map (shiftAbove ctx.length pref.length),
           shiftAbove ctx.length pref.length inst.conclusion⟩ := by
        refine ⟨shiftAbove_admissible hctxWf pref ds hinst.admissible, ?_,
          shiftAbove_substitutes ctx.length pref.length args hinst.conclusion⟩
        have hhy := hinst.hypotheses
        clear hinst ih hfound
        generalize decl.hypotheses = hs at hhy
        generalize inst.hypotheses = hs' at hhy
        induction hhy with
        | nil => exact .nil
        | cons h1 _ ihh => exact .cons (shiftAbove_substitutes ctx.length pref.length args h1) ihh
      exact .theoremApp hfound hinst' ih
  | conversion hc _ ih =>
      have heq := hc.eq_of_no_definitions (tableWF_defFree hwf)
      subst heq
      exact ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-- **Binder-free collapse of `DerivesAlpha`**: when `isBinderFree T = true`,
`DerivesAlpha T ctx hyps concl` collapses to literal `∃ dummies, ... ∧ Kernel.Derives ...`. -/
theorem derivesAlpha_iff_derives_of_binderFree {T : Theory} (hwf : tableWF T = true)
    (hbf : isBinderFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {hyps : List Preterm} (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    {concl : Preterm} (hconclBelow : Preterm.VarsBelow ctx.length concl) :
    DerivesAlpha T ctx hyps concl ↔
      ∃ dummies : List Nat,
        (∀ d ∈ dummies, DummyAllowedVal T d) ∧
        Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
          (ctx ++ dummies.map Binder.bound) hyps concl := by
  constructor
  · intro hder
    have hmain :
        ∀ {c : Context} {hs : List Preterm} {e : Preterm},
          DerivesAlpha T c hs e →
          Context.WellFormed T.sortSignature c →
          (∀ h ∈ hs, Preterm.VarsBelow c.length h) →
          ∃ dummies : List Nat,
            (∀ d ∈ dummies, DummyAllowedVal T d) ∧
            Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
              (c ++ dummies.map Binder.bound) hs e := by
      intro c hs e h
      induction h using DerivesAlpha.rec
          (motive_2 := fun c hs es _ =>
            Context.WellFormed T.sortSignature c →
            (∀ h ∈ hs, Preterm.VarsBelow c.length h) →
            (∀ x ∈ es, Preterm.VarsBelow c.length x) →
            ∃ dummies : List Nat,
              (∀ d ∈ dummies, DummyAllowedVal T d) ∧
              Kernel.DerivesList T.termSignature T.definitionSignature T.theoremSignature
                (c ++ dummies.map Binder.bound) hs es) with
      | hypothesis hm =>
          intro _ _
          exact ⟨[], (fun _ h => by cases h), by simpa using Kernel.Derives.hypothesis hm⟩
      | @theoremApp c hs idx decl args inst hfound hinst _ ih =>
          intro hcWf hhsBelow
          have haxAdm := tableWF_thm hwf hfound
          have hesBelow : ∀ x ∈ inst.hypotheses, Preterm.VarsBelow c.length x := by
            intro x hx
            obtain ⟨k, hlt, rfl⟩ := List.mem_iff_getElem.mp hx
            have hlen := hinst.hypotheses.length_eq
            have hsubK := (List.forall₂_iff_get.mp hinst.hypotheses).2 k (hlen ▸ hlt) hlt
            have hstmt := haxAdm.hypotheses _ (List.getElem_mem (hlen ▸ hlt))
            obtain ⟨_, _, hty, _, _⟩ := hstmt.substitute hinst.admissible hsubK
            exact hty.varsBelow
          obtain ⟨dummies, hallow, hlist⟩ := ih hcWf hhsBelow hesBelow
          exact ⟨dummies, hallow,
            .theoremApp hfound (hinst.weakenContext (dummies.map Binder.bound)) hlist⟩
      | alphaConv hα _ ih =>
          intro hcWf hhsBelow
          have heq := alphaEq_eq_of_binderFree hbf hα
          subst heq
          exact ih hcWf hhsBelow
      | @dummy c hs s e hallow _ _ ih =>
          intro hcWf hhsBelow
          obtain ⟨info, hinfo, hns, hnf⟩ := hallow
          have hcWf' := context_wf_append_bound hcWf hinfo hns
          obtain ⟨dummies, hdum, hder'⟩ := ih hcWf' (fun h hh => varsBelow_mono (by simp) (hhsBelow h hh))
          have hctxEq : (c ++ [Binder.bound s]) ++ dummies.map Binder.bound =
              c ++ (s :: dummies).map Binder.bound := by simp [List.append_assoc]
          refine ⟨s :: dummies, ?_, hctxEq ▸ hder'⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | htl
          · exact ⟨info, hinfo, hns, hnf⟩
          · exact hdum d htl
      | nil =>
          exact ⟨[], (fun _ h => by cases h), .nil⟩
      | @cons c hs e es _ _ ihHead ihTail =>
          rename_i hcWf hhsBelow hesBelow
          obtain ⟨ds₁, ha₁, hd₁⟩ := ihHead hcWf hhsBelow
          obtain ⟨ds₂, ha₂, hd₂⟩ := ihTail hcWf hhsBelow (fun x hx => hesBelow x (List.mem_cons_of_mem _ hx))
          refine ⟨ds₁ ++ ds₂, fun d hd => ?_, .cons ?_ ?_⟩
          · rcases List.mem_append.mp hd with h1 | h2
            · exact ha₁ d h1
            · exact ha₂ d h2
          · have hctxEq : (c ++ ds₁.map Binder.bound) ++ ds₂.map Binder.bound =
                c ++ (ds₁ ++ ds₂).map Binder.bound := by simp [List.map_append, List.append_assoc]
            exact hctxEq ▸ derives_weakenContext hwf hd₁ (ds₂.map Binder.bound)
          · have hpts := (derivesList_iff _ _ _ _ _ _).mp hd₂
            refine (derivesList_iff _ _ _ _ _ _).mpr fun x hx => ?_
            have hsh := derives_shiftDummies hwf hcWf ds₁ ds₂ hhsBelow (hpts x hx)
            rwa [shiftAbove_varsBelow (hesBelow x (List.mem_cons_of_mem _ hx))] at hsh
    exact hmain hder hctxWf hhypsBelow
  · rintro ⟨dummies, hallow, hder⟩
    exact DerivesAlpha.of_derives_with_dummies hwf hallow hconclBelow hder

/-! ## Section 4: Canonical fresh-dummy encoding (`encodeTerm` / `encodeArgs`) -/

/-- Allocate one fresh dummy bound variable per `.bound` formal of a term declaration,
starting at index `cur` and formal position `pos`. Returns `(bargs, dummySorts)`. -/
def allocTermBounds (T : Theory) :
    Nat → Nat → Context → Option (List (Nat × Nat × MM0Sort T) × List Nat)
  | _, _, [] => some ([], [])
  | cur, pos, .bound s :: bs => do
      let ms ← mkSort? T s
      let (bargs, ds) ← allocTermBounds T (cur + 1) (pos + 1) bs
      some ((pos, cur, ms) :: bargs, s :: ds)
  | cur, pos, .regular _ _ :: bs =>
      allocTermBounds T cur (pos + 1) bs

/-- Extract the dependency sets of all `.regular` formals in order. -/
def regularDeps : Context → List (Finset Nat)
  | [] => []
  | .bound _ :: bs => regularDeps bs
  | .regular _ deps :: bs => deps :: regularDeps bs

/-- Interleave freshly allocated bound variables (`bargs`) with encoded regular arguments
according to a term declaration's binder list. -/
def interleaveArgs {T : Theory} (bargs : List (Nat × Nat × MM0Sort T)) :
    Nat → Context → List Preterm → List Preterm
  | _, [], _ => []
  | pos, .bound _ :: bs, regArgs =>
      let x := match bargs.lookup pos with | some (x, _) => x | none => 0
      .var x :: interleaveArgs bargs (pos + 1) bs regArgs
  | pos, .regular _ _ :: bs, a :: regArgs =>
      a :: interleaveArgs bargs (pos + 1) bs regArgs
  | _, .regular _ _ :: _, [] => []

/-- Extend a GSLT-variable-to-MM0-index map by prepending a list of fresh indices for `bs`. -/
def extendVarOfByList {T : Theory} {Θ : Ctx (mm0Sig T)} :
    (bs : Ctx (mm0Sig T)) → List Nat →
    (∀ s : MM0Sort T, Var Θ s → Nat) →
    (∀ s : MM0Sort T, Var (bs ++ Θ) s → Nat)
  | [], _, varOf => varOf
  | _ :: bs, x :: xs, varOf => fun s v =>
      match v with
      | .zero => x
      | .succ v' => extendVarOfByList bs xs varOf s v'
  | _ :: bs, [], varOf => fun s v =>
      match v with
      | .zero => 0
      | .succ v' => extendVarOfByList bs [] varOf s v'

mutual

/-- Canonical fresh-dummy encoding of a GSLT term into an MM0 `Preterm` plus the
list of freshly allocated dummy sorts (all indices `≥ cur`, strictly disjoint from `< cur`). -/
def encodeTerm {T : Theory} {B : Frame (mm0Sig T)}
    (regOf : B.Names → Nat) :
    {Θ : Ctx (mm0Sig T)} → {s : MM0Sort T} →
    (∀ s' : MM0Sort T, Var Θ s' → Nat) → Nat →
    Term (signature (mm0Sig T) B.arity) Θ s → Preterm × List Nat
  | _, _, varOf, _, .var v => (.var (varOf _ v), [])
  | _, _, _, _, .op (.inr (.mk k)) _ => (.var (regOf k), [])
  | _, _, varOf, cur, .op (.inl op) gargs =>
      match allocTermBounds T cur 0 op.decl.arguments with
      | none => (.term op.id, [])
      | some (bargs, bindDs) =>
          let (regPreterms, argDs) :=
            encodeArgs regOf varOf (cur + bindDs.length) op.decl bargs
              (regularDeps op.decl.arguments) gargs
          (Preterm.applyArgs (.term op.id) (interleaveArgs bargs 0 op.decl.arguments regPreterms),
           bindDs ++ argDs)

def encodeArgs {T : Theory} {B : Frame (mm0Sig T)}
    (regOf : B.Names → Nat) :
    {Θ : Ctx (mm0Sig T)} → {as : List (List (MM0Sort T) × MM0Sort T)} →
    (∀ s' : MM0Sort T, Var Θ s' → Nat) → Nat →
    (td : TermDecl) → List (Nat × Nat × MM0Sort T) → List (Finset Nat) →
    Args (signature (mm0Sig T) B.arity) as Θ → List Preterm × List Nat
  | _, _, _, _, _, _, _, .nil => ([], [])
  | _, _, varOf, cur, td, bargs, [], .cons (bs := bs) sub rest =>
      let (a, ds₁) := encodeTerm regOf (extendVarOfByList (bs : Ctx (mm0Sig T)) [] varOf) cur sub
      let (asRest, dsRest) := encodeArgs regOf varOf (cur + ds₁.length) td bargs [] rest
      (a :: asRest, ds₁ ++ dsRest)
  | _, _, varOf, cur, td, bargs, deps :: depsRest, .cons (bs := bs) sub rest =>
      let xs := (buildBinderList bargs bs (boundDeps td.arguments deps)).getD []
      let varOf' := extendVarOfByList (bs : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf
      let (a, ds₁) := encodeTerm regOf varOf' cur sub
      let (asRest, dsRest) := encodeArgs regOf varOf (cur + ds₁.length) td bargs depsRest rest
      (a :: asRest, ds₁ ++ dsRest)

end

/-! ### Helper lemmas for `allocTermBounds`, `interleaveArgs`, and `extendVarOfByList` -/

theorem allocTermBounds_spec {T : Theory} :
    ∀ (bs : Context) (cur pos : Nat),
      (∀ s, Binder.bound s ∈ bs → DummyAllowedVal T s) →
      ∃ bargs ds,
        allocTermBounds T cur pos bs = some (bargs, ds) ∧
        (∀ d ∈ ds, DummyAllowedVal T d) ∧
        (∀ k x ms, bargs.lookup k = some (x, ms) →
          pos ≤ k ∧ cur ≤ x ∧ x < cur + ds.length ∧
          ds[x - cur]? = some ms.val ∧
          bs[k - pos]? = some (Binder.bound ms.val)) ∧
        (∀ k s, bs[k]? = some (Binder.bound s) →
          ∃ x ms, ms.val = s ∧ bargs.lookup (pos + k) = some (x, ms) ∧
            cur ≤ x ∧ x < cur + ds.length) ∧
        (∀ k₁ k₂ x ms₁ ms₂,
          bargs.lookup k₁ = some (x, ms₁) → bargs.lookup k₂ = some (x, ms₂) → k₁ = k₂) := by
  intro bs
  induction bs with
  | nil =>
      intro cur pos _
      refine ⟨[], [], rfl, (fun _ h => by cases h), (fun _ _ _ h => by simp at h),
        (fun _ _ h => by simp at h), (fun _ _ _ _ _ h => by simp at h)⟩
  | cons b bs ih =>
      intro cur pos hallow
      cases b with
      | regular _ _ =>
          obtain ⟨bargs, ds, hal, hds, hlk, hcov, hinj⟩ :=
            ih cur (pos + 1) (fun s hs => hallow s (List.mem_cons_of_mem _ hs))
          refine ⟨bargs, ds, hal, hds, ?_, ?_, hinj⟩
          · intro k x ms h
            obtain ⟨hle, hx1, hx2, hdsx, hbsk⟩ := hlk k x ms h
            have hsub : k - pos = (k - (pos + 1)) + 1 := by omega
            exact ⟨by omega, hx1, hx2, hdsx, by rw [hsub]; exact hbsk⟩
          · intro k s hk
            cases k with
            | zero => simp at hk
            | succ k =>
                have hadd : pos + (k + 1) = (pos + 1) + k := by omega
                rw [hadd]
                exact hcov k s hk
      | bound s0 =>
          have hs0Allow : DummyAllowedVal T s0 := hallow s0 List.mem_cons_self
          obtain ⟨info0, hinfo0, hns0, hnf0⟩ := hs0Allow
          have hs0Ok : (T.sortSignature s0).isSome = true := by simp [hinfo0]
          let ms0 : MM0Sort T := ⟨s0, hs0Ok⟩
          obtain ⟨bargs, ds, hal, hds, hlk, hcov, hinj⟩ :=
            ih (cur + 1) (pos + 1) (fun s hs => hallow s (List.mem_cons_of_mem _ hs))
          refine ⟨(pos, cur, ms0) :: bargs, s0 :: ds, ?_, ?_, ?_, ?_, ?_⟩
          · unfold allocTermBounds
            simp only [mkSort?_of_isSome hs0Ok, hal, Bind.bind, Option.bind]
            rfl
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | htl
            · exact ⟨info0, hinfo0, hns0, hnf0⟩
            · exact hds d htl
          · intro k x ms h
            by_cases hkeq : k = pos
            · subst hkeq
              simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨Nat.le_refl _, Nat.le_refl _, by simp, by simp [ms0], by simp [ms0]⟩
            · have hne : (k == pos) = false := beq_false_of_ne hkeq
              simp only [List.lookup_cons, hne] at h
              obtain ⟨hle, hx1, hx2, hdsx, hbsk⟩ := hlk k x ms h
              have hsubx : x - cur = (x - (cur + 1)) + 1 := by omega
              have hsubk : k - pos = (k - (pos + 1)) + 1 := by omega
              refine ⟨by omega, by omega, by simp; omega, ?_, ?_⟩
              · rw [hsubx]; exact hdsx
              · rw [hsubk]; exact hbsk
          · intro k s hk
            cases k with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                cases hk
                exact ⟨cur, ms0, rfl, by simp, Nat.le_refl _, by simp⟩
            | succ k =>
                have hne : (pos + (k + 1) == pos) = false := beq_false_of_ne (by omega)
                have hadd : pos + (k + 1) = (pos + 1) + k := by omega
                obtain ⟨x, ms, hms, hlk', hx1, hx2⟩ := hcov k s hk
                refine ⟨x, ms, hms, ?_, by omega, by simp; omega⟩
                simp only [List.lookup_cons, hne]
                rw [hadd]
                exact hlk'
          · intro k₁ k₂ x ms₁ ms₂ h₁ h₂
            by_cases hk1 : k₁ = pos <;> by_cases hk2 : k₂ = pos
            · exact hk1.trans hk2.symm
            · subst hk1
              simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h₁
              rcases h₁ with ⟨rfl, rfl⟩
              have hne2 : (k₂ == k₁) = false := beq_false_of_ne hk2
              simp only [List.lookup_cons, hne2] at h₂
              obtain ⟨_, hx1, _, _, _⟩ := hlk k₂ _ _ h₂
              omega
            · subst hk2
              simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h₂
              rcases h₂ with ⟨rfl, rfl⟩
              have hne1 : (k₁ == k₂) = false := beq_false_of_ne hk1
              simp only [List.lookup_cons, hne1] at h₁
              obtain ⟨_, hx1, _, _, _⟩ := hlk k₁ _ _ h₁
              omega
            · have hne1 : (k₁ == pos) = false := beq_false_of_ne hk1
              have hne2 : (k₂ == pos) = false := beq_false_of_ne hk2
              simp only [List.lookup_cons, hne1] at h₁
              simp only [List.lookup_cons, hne2] at h₂
              exact hinj k₁ k₂ x ms₁ ms₂ h₁ h₂

theorem buildBinderList_of_alloc {T : Theory} {td : TermDecl} {cur : Nat}
    {bargs : List (Nat × Nat × MM0Sort T)} {ds : List Nat}
    (hlk : ∀ k x ms, bargs.lookup k = some (x, ms) →
      cur ≤ x ∧ x < cur + ds.length ∧ ds[x - cur]? = some ms.val ∧
      td.arguments[k]? = some (Binder.bound ms.val))
    (hcov : ∀ k s, td.arguments[k]? = some (Binder.bound s) →
      ∃ x ms, ms.val = s ∧ bargs.lookup k = some (x, ms) ∧ cur ≤ x ∧ x < cur + ds.length)
    (hinj : ∀ k₁ k₂ x ms₁ ms₂,
      bargs.lookup k₁ = some (x, ms₁) → bargs.lookup k₂ = some (x, ms₂) → k₁ = k₂) :
    ∀ {ks : List Nat} {bs : List (MM0Sort T)},
      ks.Nodup →
      (∀ k ∈ ks, ∃ s, td.arguments[k]? = some (Binder.bound s)) →
      positionsSorts? T td.arguments ks = some bs →
      ∃ xs : List (Nat × MM0Sort T),
        buildBinderList bargs bs ks = some xs ∧
        xs.map Prod.snd = bs ∧
        (xs.map Prod.fst).Nodup ∧
        (∀ p ∈ xs, cur ≤ p.1 ∧ p.1 < cur + ds.length ∧ ds[p.1 - cur]? = some p.2.val) := by
  intro ks
  induction ks with
  | nil =>
      intro bs _ _ hps
      cases hps
      exact ⟨[], rfl, rfl, List.nodup_nil, fun _ h => by cases h⟩
  | cons k ks ih =>
      intro bs hnd hbd hps
      rw [positionsSorts?_cons] at hps
      obtain ⟨s, hks⟩ := hbd k List.mem_cons_self
      obtain ⟨x, ms, hms, hlkK, hx1, hx2⟩ := hcov k s hks
      have hdsx := (hlk k x ms hlkK).2.2.1
      simp only [hks, Option.bind, Binder.sort, mkSort?_of_isSome (hms ▸ ms.property)] at hps
      cases hpsRest : positionsSorts? T td.arguments ks with
      | none => rw [hpsRest] at hps; cases hps
      | some bsRest =>
          rw [hpsRest] at hps
          cases hps
          have hnd' := List.nodup_cons.mp hnd
          obtain ⟨xsRest, hblRest, hsndRest, hndRest, hallRest⟩ :=
            ih hnd'.2 (fun k' hk' => hbd k' (List.mem_cons_of_mem _ hk')) hpsRest
          have hmsEq : (⟨s, hms ▸ ms.property⟩ : MM0Sort T) = ms := Subtype.ext hms.symm
          have hblStep : buildBinderList bargs (ms :: bsRest) (k :: ks) = some ((x, ms) :: xsRest) := by
            unfold buildBinderList
            simp only [hlkK, hblRest, Bind.bind, Option.bind, ↓reduceIte]
          rw [hmsEq]
          refine ⟨(x, ms) :: xsRest, hblStep, congrArg (ms :: ·) hsndRest, ?_, ?_⟩
          · refine List.nodup_cons.mpr ⟨?_, hndRest⟩
            intro hmem
            obtain ⟨q, hqMem, hqx⟩ := List.mem_map.mp hmem
            -- Show `q` came from some `k' ∈ ks` via `buildBinderList`
            have hfromKs : ∀ {ks0 : List Nat} {bs0 : List (MM0Sort T)} {xs0 : List (Nat × MM0Sort T)},
                buildBinderList bargs bs0 ks0 = some xs0 →
                ∀ p ∈ xs0, ∃ k' ∈ ks0, bargs.lookup k' = some p := by
              intro ks0
              induction ks0 with
              | nil => intro bs0 xs0 h p hp; cases bs0 <;> cases h; cases hp
              | cons k0 ks0 ihk =>
                  intro bs0 xs0 h p hp
                  cases bs0 with
                  | nil => cases h
                  | cons s0 bs0 =>
                      simp only [buildBinderList, Bind.bind, Option.bind] at h
                      cases hl0 : bargs.lookup k0 with
                      | none => simp [hl0] at h
                      | some q0 =>
                          rcases q0 with ⟨x0, s0'⟩
                          simp only [hl0] at h
                          by_cases hs0 : s0' = s0
                          · subst hs0
                            simp only [↓reduceIte] at h
                            cases hr0 : buildBinderList bargs bs0 ks0 with
                            | none => simp [hr0] at h
                            | some xsr =>
                                simp only [hr0, Option.some.injEq] at h
                                subst xs0
                                rcases List.mem_cons.mp hp with rfl | htl
                                · exact ⟨k0, List.mem_cons_self, hl0⟩
                                · obtain ⟨k', hk', hlk'⟩ := ihk hr0 p htl
                                  exact ⟨k', List.mem_cons_of_mem _ hk', hlk'⟩
                          · simp [hs0] at h
            obtain ⟨k', hk', hlkK'⟩ := hfromKs hblRest q hqMem
            rcases q with ⟨qx, qs⟩
            dsimp only at hqx
            subst hqx
            have hkk' : k = k' := hinj k k' qx ms qs hlkK hlkK'
            exact hnd'.1 (hkk' ▸ hk')
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨hx1, hx2, hdsx⟩
            · exact hallRest p htl

theorem termArity?_matches_regularDeps {T : Theory} (td : TermDecl) :
    ∀ (rem : Context) (as : List (List (MM0Sort T) × MM0Sort T)),
      rem.foldr (termArityStep T td) (some []) = some as →
      List.Forall₂ (fun a deps =>
        positionsSorts? T td.arguments (boundDeps td.arguments deps) = some a.1) as (regularDeps rem) := by
  intro rem
  induction rem with
  | nil => intro as h; cases h; exact .nil
  | cons b rem ih =>
      intro as h
      cases b with
      | bound _ => exact ih as h
      | regular s deps =>
          simp only [List.foldr_cons, termArityStep, Bind.bind, Option.bind] at h
          cases hps : positionsSorts? T td.arguments (boundDeps td.arguments deps) with
          | none => simp [hps] at h
          | some bs =>
              simp only [hps] at h
              cases hmk : mkSort? T s with
              | none => simp [hmk] at h
              | some ms =>
                  simp only [hmk] at h
                  cases hrest : rem.foldr (termArityStep T td) (some []) with
                  | none => simp [hrest] at h
                  | some asRest =>
                      simp only [hrest, Pure.pure, Option.some.injEq] at h
                      subst as
                      exact .cons hps (ih asRest hrest)

theorem collectBoundArgs_interleaveArgs {T : Theory} :
    ∀ (bs : Context) (cur pos : Nat) (bargs : List (Nat × Nat × MM0Sort T)) (ds : List Nat)
      (regArgs : List Preterm),
      allocTermBounds T cur pos bs = some (bargs, ds) →
      regArgs.length = (regularDeps bs).length →
      collectBoundArgs T pos bs (interleaveArgs bargs pos bs regArgs) = some bargs := by
  intro bs
  induction bs with
  | nil =>
      intro cur pos bargs ds regArgs hal hlen
      cases regArgs with
      | nil => cases hal; rfl
      | cons _ _ => simp [regularDeps] at hlen
  | cons b bs ih =>
      intro cur pos bargs ds regArgs hal hlen
      cases b with
      | regular s deps =>
          cases regArgs with
          | nil => simp [regularDeps] at hlen
          | cons a regArgs =>
              simp only [regularDeps, List.length_cons, Nat.add_right_cancel_iff] at hlen
              exact ih cur (pos + 1) bargs ds regArgs hal hlen
      | bound s0 =>
          unfold allocTermBounds at hal
          simp only [Bind.bind, Option.bind] at hal
          cases hmk : mkSort? T s0 with
          | none => simp [hmk] at hal
          | some ms0 =>
              simp only [hmk] at hal
              cases hrest : allocTermBounds T (cur + 1) (pos + 1) bs with
              | none => simp [hrest] at hal
              | some p =>
                  rcases p with ⟨bRest, dRest⟩
                  simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hal
                  rcases hal with ⟨rfl, rfl⟩
                  have hinterEq :
                      interleaveArgs ((pos, cur, ms0) :: bRest) (pos + 1) bs regArgs =
                        interleaveArgs bRest (pos + 1) bs regArgs := by
                    have hgo : ∀ (rem : Context) (p0 : Nat) (ra : List Preterm),
                        pos < p0 →
                        interleaveArgs ((pos, cur, ms0) :: bRest) p0 rem ra =
                          interleaveArgs bRest p0 rem ra := by
                      intro rem
                      induction rem with
                      | nil => intro _ _ _; rfl
                      | cons b' rem ihr =>
                          intro p0 ra hlt
                          cases b' with
                          | bound _ =>
                              have hne : (p0 == pos) = false := beq_false_of_ne (by omega)
                              simp only [interleaveArgs, List.lookup_cons, hne]
                              exact congrArg _ (ihr (p0 + 1) ra (by omega))
                          | regular _ _ =>
                              cases ra with
                              | nil => rfl
                              | cons a' ra' =>
                                  exact congrArg (a' :: ·) (ihr (p0 + 1) ra' (by omega))
                    exact hgo bs (pos + 1) regArgs (by omega)
                  have hih := ih (cur + 1) (pos + 1) bRest dRest regArgs hrest hlen
                  unfold interleaveArgs
                  simp only [List.lookup_cons, beq_self_eq_true, hinterEq]
                  unfold collectBoundArgs
                  simp only [hmk, hih, Bind.bind, Option.bind]

theorem collectRegularArgs_interleaveArgs {T : Theory} (td : TermDecl)
    (bargs : List (Nat × Nat × MM0Sort T)) :
    ∀ (bs : Context) (pos : Nat) (regArgs : List Preterm),
      regArgs.length = (regularDeps bs).length →
      collectRegularArgs td bs (interleaveArgs bargs pos bs regArgs) =
        some ((regularDeps bs).zip regArgs) := by
  intro bs
  induction bs with
  | nil =>
      intro pos regArgs hlen
      cases regArgs with
      | nil => rfl
      | cons _ _ => simp [regularDeps] at hlen
  | cons b bs ih =>
      intro pos regArgs hlen
      cases b with
      | bound _ => exact ih (pos + 1) regArgs hlen
      | regular _ deps =>
          cases regArgs with
          | nil => simp [regularDeps] at hlen
          | cons a regArgs =>
              simp only [regularDeps, List.length_cons, Nat.add_right_cancel_iff] at hlen
              simp [interleaveArgs, collectRegularArgs, regularDeps, ih (pos + 1) regArgs hlen]

theorem hasType_applyArgs_of_fits {sig : TermSignature} {ctx : Context}
    {tid : Nat} {td : TermDecl} (hfound : sig tid = some td)
    {args : List Preterm} (hfits : List.Forall₂ (Preterm.FitsBinder sig ctx) args td.arguments) :
    Preterm.HasType sig ctx (Preterm.applyArgs (.term tid) args) [] td.resultSort := by
  have hgo : ∀ {pref rem : Context} {as : List Preterm},
      Preterm.HasType sig ctx (Preterm.applyArgs (.term tid) as) (pref ++ rem) td.resultSort →
      ∀ {bs : List Preterm},
        List.Forall₂ (Preterm.FitsBinder sig ctx) bs pref →
        Preterm.HasType sig ctx (Preterm.applyArgs (.term tid) (as ++ bs)) rem td.resultSort := by
    intro pref rem as hty bs hfa
    induction hfa generalizing as with
    | nil => simpa using hty
    | @cons a b bs' pref' hfit hrest ih =>
        have hstep : Preterm.HasType sig ctx (Preterm.applyArgs (.term tid) (as ++ [a]))
            (pref' ++ rem) td.resultSort := by
          rw [Preterm.applyArgs_append]
          cases hfit with
          | bound hctx => exact .bound hty hctx
          | regular hta => exact .regular hty hta
        have hassoc : as ++ a :: bs' = (as ++ [a]) ++ bs' := by simp [List.append_assoc]
        rw [hassoc]
        exact ih hstep
  have h0 : Preterm.HasType sig ctx (Preterm.applyArgs (.term tid) [])
      (td.arguments ++ []) td.resultSort := by
    simpa using Preterm.HasType.term hfound
  simpa using hgo h0 hfits

theorem fitsBinder_interleaveArgs {T : Theory} {ctx : Context} {td : TermDecl}
    {bargs : List (Nat × Nat × MM0Sort T)} :
    ∀ (rem : Context) (pos : Nat) (as : List (List (MM0Sort T) × MM0Sort T))
      (regArgs : List Preterm),
      rem.foldr (termArityStep T td) (some []) = some as →
      (∀ k s, rem[k]? = some (Binder.bound s) →
        ∃ x ms, ms.val = s ∧ bargs.lookup (pos + k) = some (x, ms) ∧
          ctx[x]? = some (Binder.bound s)) →
      List.Forall₂ (fun a e => Preterm.HasType T.termSignature ctx e [] a.2.val) as regArgs →
      List.Forall₂ (Preterm.FitsBinder T.termSignature ctx)
        (interleaveArgs bargs pos rem regArgs) rem := by
  intro rem
  induction rem with
  | nil =>
      intro pos as regArgs har _ hty
      cases har; cases hty; exact .nil
  | cons b rem ih =>
      intro pos as regArgs har hbd hty
      cases b with
      | bound s0 =>
          obtain ⟨x0, ms0, _, hlk0, hctx0⟩ := hbd 0 s0 rfl
          simp only [Nat.add_zero] at hlk0
          refine .cons ?_ (ih (pos + 1) as regArgs har ?_ hty)
          · simp only [hlk0]; exact .bound hctx0
          · intro k s hk
            have hadd : pos + (k + 1) = (pos + 1) + k := by omega
            rw [← hadd]
            exact hbd (k + 1) s hk
      | regular s0 deps0 =>
          simp only [List.foldr_cons, termArityStep, Bind.bind, Option.bind] at har
          cases hps : positionsSorts? T td.arguments (boundDeps td.arguments deps0) with
          | none => simp [hps] at har
          | some bs =>
              simp only [hps] at har
              cases hmk : mkSort? T s0 with
              | none => simp [hmk] at har
              | some ms0 =>
                  simp only [hmk] at har
                  cases hrest : rem.foldr (termArityStep T td) (some []) with
                  | none => simp [hrest] at har
                  | some asRest =>
                      simp only [hrest, Pure.pure, Option.some.injEq] at har
                      subst as
                      cases hty with
                      | cons htyHead htyRest =>
                          have hmsEq := mkSort?_eq_some hmk
                          refine .cons (.regular (hmsEq ▸ htyHead))
                            (ih (pos + 1) asRest _ hrest ?_ htyRest)
                          intro k s hk
                          have hadd : pos + (k + 1) = (pos + 1) + k := by omega
                          rw [← hadd]
                          exact hbd (k + 1) s hk

theorem occurs_applyArgs_term_iff {y tid : Nat} {args : List Preterm} :
    Preterm.Occurs y (Preterm.applyArgs (.term tid) args) ↔ ∃ a ∈ args, Preterm.Occurs y a := by
  induction args using List.reverseRecOn with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨a, ha, _⟩; cases ha
  | append_singleton args a ih =>
      rw [Preterm.applyArgs_append]
      constructor
      · intro h
        cases h with
        | function hf =>
            obtain ⟨b, hb, hocc⟩ := ih.mp hf
            exact ⟨b, List.mem_append_left _ hb, hocc⟩
        | argument ha =>
            exact ⟨a, List.mem_append_right _ List.mem_cons_self, ha⟩
      · rintro ⟨b, hb, hocc⟩
        rcases List.mem_append.mp hb with h1 | h2
        · exact .function (ih.mpr ⟨b, h1, hocc⟩)
        · rw [List.mem_singleton.mp h2] at hocc
          exact .argument hocc

theorem mem_interleaveArgs {T : Theory} {bargs : List (Nat × Nat × MM0Sort T)} :
    ∀ (rem : Context) (pos : Nat) (regArgs : List Preterm) (a : Preterm),
      a ∈ interleaveArgs bargs pos rem regArgs →
      (∃ p x ms, bargs.lookup p = some (x, ms) ∧ a = .var x) ∨
      a ∈ regArgs ∨ a = .var 0 := by
  intro rem
  induction rem with
  | nil => intro _ _ _ ha; cases ha
  | cons b rem ih =>
      intro pos regArgs a ha
      cases b with
      | bound _ =>
          simp only [interleaveArgs, List.mem_cons] at ha
          rcases ha with rfl | htl
          · cases hlk : bargs.lookup pos with
            | none => exact Or.inr (Or.inr rfl)
            | some p => exact Or.inl ⟨pos, p.1, p.2, hlk, rfl⟩
          · exact ih (pos + 1) regArgs a htl
      | regular _ _ =>
          cases regArgs with
          | nil => cases ha
          | cons r regArgs =>
              simp only [interleaveArgs, List.mem_cons] at ha
              rcases ha with rfl | htl
              · exact Or.inr (Or.inl List.mem_cons_self)
              · rcases ih (pos + 1) regArgs a htl with h1 | h2 | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h2))
                · exact Or.inr (Or.inr h3)

theorem extendVarOfByList_spec {T : Theory} {Θ : Ctx (mm0Sig T)}
    (varOf : ∀ s : MM0Sort T, Var Θ s → Nat) :
    ∀ (xs : List (Nat × MM0Sort T)) (s : MM0Sort T)
      (v : Var ((xs.map Prod.snd : Ctx (mm0Sig T)) ++ Θ) s),
      (extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s v ∈
          xs.map Prod.fst ∧
       ∃ p ∈ xs, p.1 = extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s v ∧
          p.2 = s) ∨
      (∃ v' : Var Θ s,
        extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s v = varOf s v') := by
  intro xs
  induction xs with
  | nil => intro s v; exact Or.inr ⟨v, rfl⟩
  | cons p xs ih =>
      rcases p with ⟨x, s0⟩
      intro s v
      cases v with
      | zero =>
          exact Or.inl ⟨List.mem_cons_self, (x, s0), List.mem_cons_self, rfl, rfl⟩
      | succ v' =>
          rcases ih s v' with ⟨hmem, q, hq, hq1, hq2⟩ | ⟨w, hw⟩
          · exact Or.inl ⟨List.mem_cons_of_mem _ hmem, q, List.mem_cons_of_mem _ hq, hq1, hq2⟩
          · exact Or.inr ⟨w, hw⟩

theorem extendVarOfByList_env {T : Theory} {Θ Γ : Ctx (mm0Sig T)}
    {env : VarEnv (mm0Sig T) Γ} {ρ : Ren (mm0Sig T) Θ Γ}
    {varOf : ∀ s : MM0Sort T, Var Θ s → Nat}
    (hvar : ∀ s (v : Var Θ s), env (varOf s v) = some ⟨s, ρ s v⟩) :
    ∀ (xs : List (Nat × MM0Sort T)),
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, ∀ s (v : Var Θ s), varOf s v ≠ p.1) →
      ∀ s (v : Var ((xs.map Prod.snd : Ctx (mm0Sig T)) ++ Θ) s),
        VarEnv.extend (S := mm0Sig T) xs env
          (extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s v) =
          some ⟨s, liftRen ρ (xs.map Prod.snd) s v⟩ := by
  intro xs
  induction xs with
  | nil => intro _ _ s v; exact hvar s v
  | cons p xs ih =>
      rcases p with ⟨x, s0⟩
      intro hnd hdisj s v
      have hnd' := List.nodup_cons.mp hnd
      cases v with
      | zero =>
          change VarEnv.cons (S := mm0Sig T) x s0 (VarEnv.extend (S := mm0Sig T) xs env) x =
            some ⟨s0, Var.zero⟩
          simp [VarEnv.cons]
      | succ v' =>
          have hne : extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s v' ≠ x := by
            rcases extendVarOfByList_spec varOf xs s v' with ⟨hmem, _⟩ | ⟨w, hw⟩
            · intro heq; exact hnd'.1 (heq ▸ hmem)
            · rw [hw]; exact hdisj (x, s0) List.mem_cons_self s w
          have hih := ih hnd'.2 (fun q hq => hdisj q (List.mem_cons_of_mem _ hq)) s v'
          change VarEnv.cons (S := mm0Sig T) x s0 (VarEnv.extend (S := mm0Sig T) xs env)
            (extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s v') =
            some ⟨s, Var.succ (liftRen ρ (xs.map Prod.snd) s v')⟩
          simp [VarEnv.cons, hne, hih]

theorem extendVarOfByList_cast {T : Theory} {Θ : Ctx (mm0Sig T)}
    {bs₁ bs₂ : Ctx (mm0Sig T)} (h : bs₁ = bs₂) (ns : List Nat)
    (varOf : ∀ s : MM0Sort T, Var Θ s → Nat) (s : MM0Sort T) (v : Var (bs₁ ++ Θ) s) :
    extendVarOfByList bs₁ ns varOf s v = extendVarOfByList bs₂ ns varOf s (h ▸ v) := by
  subst h; rfl

theorem encodeTerm_cast_varOf {T : Theory} {B : Frame (mm0Sig T)}
    (regOf : B.Names → Nat) {Θ : Ctx (mm0Sig T)} {bs₁ bs₂ : Ctx (mm0Sig T)}
    (h : bs₁ = bs₂) (ns : List Nat) (varOf : ∀ s' : MM0Sort T, Var Θ s' → Nat)
    (cur : Nat) {s : MM0Sort T}
    (t : Term (signature (mm0Sig T) B.arity) (bs₂ ++ Θ) s) :
    encodeTerm regOf (extendVarOfByList bs₁ ns varOf) cur (h ▸ t) =
      encodeTerm regOf (extendVarOfByList bs₂ ns varOf) cur t := by
  subst h; rfl

theorem varEnv_extend_none_of_not_mem {T : Theory} {Γ : Ctx (mm0Sig T)}
    {env : VarEnv (mm0Sig T) Γ} {y : Nat} (hnone : env y = none) :
    ∀ (xs : List (Nat × MM0Sort T)),
      y ∉ xs.map Prod.fst →
      VarEnv.extend (S := mm0Sig T) xs env y = none
  | [], _ => hnone
  | (x, _) :: xs, hnot => by
      have hne : y ≠ x := fun h => hnot (by simp [h])
      have hrest : y ∉ xs.map Prod.fst := fun hm => hnot (List.mem_cons_of_mem _ hm)
      simp [VarEnv.extend, VarEnv.cons, hne, varEnv_extend_none_of_not_mem hnone xs hrest]

/-- **Unified specification of `encodeTerm`**: every GSLT term over a ground ambient frame `B`
encodes into a well-typed MM0 preterm using only fresh non-strict, non-free dummies, with
strictly local variable occurrences and exact `ReadsTerm` round-trip under arbitrary renaming. -/
theorem encodeTerm_spec {T : Theory}
    (hbnf : binderSortsNonFree T = true)
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hGround : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    {Θ : Ctx (mm0Sig T)} {s : MM0Sort T}
    (t : Term (signature (mm0Sig T) B.arity) Θ s) :
    ∀ (ctx0 : Context) (varOf : ∀ s' : MM0Sort T, Var Θ s' → Nat),
      Context.WellFormed T.sortSignature ctx0 →
      (∀ k : B.Names, regOf k < ctx0.length ∧
        ctx0[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
        regMap (regOf k) = some ⟨k, []⟩) →
      (∀ s' (v : Var Θ s'), varOf s' v < ctx0.length ∧
        ctx0[varOf s' v]? = some (Binder.bound s'.val)) →
      let res := encodeTerm regOf varOf ctx0.length t
      (∀ d ∈ res.2, DummyAllowedVal T d) ∧
      Preterm.HasType T.termSignature (ctx0 ++ res.2.map Binder.bound) res.1 [] s.val ∧
      (∀ y, Preterm.Occurs y res.1 →
        (∃ s' v, y = varOf s' v) ∨ (∃ k, y = regOf k) ∨
        (ctx0.length ≤ y ∧ y < ctx0.length + res.2.length)) ∧
      (∀ {Γ_big : Ctx (mm0Sig T)} (env_big : VarEnv (mm0Sig T) Γ_big)
        (ρ_g : Ren (mm0Sig T) Θ Γ_big),
        (∀ s' (v : Var Θ s'), env_big (varOf s' v) = some ⟨s', ρ_g s' v⟩) →
        (∀ k : B.Names, env_big (regOf k) = none) →
        ReadsTerm regMap env_big res.1 s (rename (S := signature (mm0Sig T) B.arity) ρ_g t)) := by
  induction t using Term.rec
      (motive_2 := fun as Θ gargs =>
        ∀ (ctx0 : Context) (varOf : ∀ s' : MM0Sort T, Var Θ s' → Nat)
          (td : TermDecl) (bargs : List (Nat × Nat × MM0Sort T)) (bindDs : List Nat)
          (baseLen : Nat) (depsList : List (Finset Nat)),
          Context.WellFormed T.sortSignature ctx0 →
          baseLen + bindDs.length ≤ ctx0.length →
          (∀ k : B.Names, regOf k < baseLen ∧
            ctx0[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
            regMap (regOf k) = some ⟨k, []⟩) →
          (∀ (s' : MM0Sort T) (v : Var Θ s'), varOf s' v < baseLen ∧
            ctx0[varOf s' v]? = some (Binder.bound s'.val)) →
          (∀ k x ms, bargs.lookup k = some (x, ms) →
            baseLen ≤ x ∧ x < baseLen + bindDs.length ∧
            bindDs[x - baseLen]? = some ms.val ∧
            td.arguments[k]? = some (Binder.bound ms.val) ∧
            ctx0[x]? = some (Binder.bound ms.val)) →
          (∀ k s0, td.arguments[k]? = some (Binder.bound s0) →
            ∃ x ms, ms.val = s0 ∧ bargs.lookup k = some (x, ms) ∧
              baseLen ≤ x ∧ x < baseLen + bindDs.length) →
          (∀ k₁ k₂ x ms₁ ms₂,
            bargs.lookup k₁ = some (x, ms₁) → bargs.lookup k₂ = some (x, ms₂) → k₁ = k₂) →
          List.Forall₂ (fun a deps =>
            positionsSorts? T td.arguments (boundDeps td.arguments deps) = some a.1) as depsList →
          let res := encodeArgs regOf varOf ctx0.length td bargs depsList gargs
          res.1.length = depsList.length ∧
          (∀ d ∈ res.2, DummyAllowedVal T d) ∧
          List.Forall₂ (fun (a : List (MM0Sort T) × MM0Sort T) (e : Preterm) =>
            Preterm.HasType T.termSignature (ctx0 ++ res.2.map Binder.bound) e [] a.2.val) as res.1 ∧
          (∀ e ∈ res.1, ∀ y, Preterm.Occurs y e →
            (∃ (s' : MM0Sort T) (v : Var Θ s'), y = varOf s' v) ∨ (∃ k, y = regOf k) ∨
            (baseLen ≤ y ∧ y < ctx0.length + res.2.length)) ∧
          (∀ {Γ_big : Ctx (mm0Sig T)} (env_big : VarEnv (mm0Sig T) Γ_big)
            (ρ_g : Ren (mm0Sig T) Θ Γ_big),
            (∀ (s' : MM0Sort T) (v : Var Θ s'), env_big (varOf s' v) = some ⟨s', ρ_g s' v⟩) →
            (∀ k : B.Names, env_big (regOf k) = none) →
            ReadsArgs regMap env_big td bargs as (depsList.zip res.1)
              (renameArgs (S := signature (mm0Sig T) B.arity) ρ_g gargs))) with
  | @var Θ s v =>
      intro ctx0 varOf _ _ hvar
      refine ⟨(fun _ h => by cases h), ?_, ?_, ?_⟩
      · simpa [encodeTerm, Binder.sort] using Preterm.HasType.var (hvar s v).2
      · intro y hy; cases hy; exact Or.inl ⟨s, v, rfl⟩
      · intro Γ_big env_big ρ_g hvars _
        exact .bvar (hvars s v)
  | @op Θ s o gargs ihArgs =>
      intro ctx0 varOf hwf0 hreg hvar
      cases o with
      | inr opB =>
          have hInr : ∀ {s0 : MM0Sort T} (opB0 : Operator B.arity s0)
              (ga0 : Args (signature (mm0Sig T) B.arity) ((signature (mm0Sig T) B.arity).arity (.inr opB0)) Θ),
              let res := encodeTerm regOf varOf ctx0.length (.op (.inr opB0) ga0)
              (∀ d ∈ res.2, DummyAllowedVal T d) ∧
              Preterm.HasType T.termSignature (ctx0 ++ res.2.map Binder.bound) res.1 [] s0.val ∧
              (∀ y, Preterm.Occurs y res.1 →
                (∃ s' v, y = varOf s' v) ∨ (∃ k, y = regOf k) ∨
                (ctx0.length ≤ y ∧ y < ctx0.length + res.2.length)) ∧
              (∀ {Γ_big : Ctx (mm0Sig T)} (env_big : VarEnv (mm0Sig T) Γ_big)
                (ρ_g : Ren (mm0Sig T) Θ Γ_big),
                (∀ s' (v : Var Θ s'), env_big (varOf s' v) = some ⟨s', ρ_g s' v⟩) →
                (∀ k : B.Names, env_big (regOf k) = none) →
                ReadsTerm regMap env_big res.1 s0
                  (rename (S := signature (mm0Sig T) B.arity) ρ_g (.op (.inr opB0) ga0)))
            | _, .mk k, ga0 => by
                have hgroundK : (B.arity k).1 = [] := hGround k
                refine ⟨(fun _ h => by cases h), ?_, ?_, ?_⟩
                · simpa [encodeTerm, Binder.sort] using Preterm.HasType.var (hreg k).2.1
                · intro y hy; cases hy; exact Or.inr (Or.inl ⟨k, rfl⟩)
                · intro Γ_big env_big ρ_g _ hregs
                  have hlk : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env_big (B.arity k).1 [] =
                      some (renameArgs (S := signature (mm0Sig T) B.arity) ρ_g ga0) := by
                    have hgen : ∀ (bs : List (MM0Sort T)) (hb : bs = [])
                        (ga : Args (signature (mm0Sig T) B.arity) (bs.map fun s => ([], s)) Θ),
                        lookupVarArgs (S := mm0Sig T) (decl := B.arity) env_big bs [] =
                          some (renameArgs (S := signature (mm0Sig T) B.arity) ρ_g ga) := by
                      intro bs hb ga
                      subst hb
                      cases ga
                      rfl
                    exact hgen (B.arity k).1 hgroundK ga0
                  exact .rvar (hregs k) (hreg k).2.2 hlk
          exact hInr opB gargs
      | inl op =>
          have hbdAllow : ∀ sb, Binder.bound sb ∈ op.decl.arguments → DummyAllowedVal T sb :=
            binderSortsNonFree_term hbnf op.found
          obtain ⟨bargs, bindDs, hal, hbindAllow, hlk, hcov, hinj⟩ :=
            allocTermBounds_spec op.decl.arguments ctx0.length 0 hbdAllow
          have hctx1Wf : Context.WellFormed T.sortSignature (ctx0 ++ bindDs.map Binder.bound) :=
            context_wf_append_dummies hwf0 hbindAllow
          have hctx1Len : (ctx0 ++ bindDs.map Binder.bound).length = ctx0.length + bindDs.length := by
            simp
          have hfaDeps := termArity?_matches_regularDeps op.decl op.decl.arguments op.arity op.arityOk
          have hlk1 : ∀ k x ms, bargs.lookup k = some (x, ms) →
              ctx0.length ≤ x ∧ x < ctx0.length + bindDs.length ∧
              bindDs[x - ctx0.length]? = some ms.val ∧
              op.decl.arguments[k]? = some (Binder.bound ms.val) ∧
              (ctx0 ++ bindDs.map Binder.bound)[x]? = some (Binder.bound ms.val) := by
            intro k x ms h
            obtain ⟨_, hx1, hx2, hdsx, htdk⟩ := hlk k x ms h
            simp only [Nat.sub_zero] at htdk
            refine ⟨hx1, hx2, hdsx, htdk, ?_⟩
            rw [List.getElem?_append_right hx1, List.getElem?_map, hdsx]; rfl
          have hcov1 : ∀ k s0, op.decl.arguments[k]? = some (Binder.bound s0) →
              ∃ x ms, ms.val = s0 ∧ bargs.lookup k = some (x, ms) ∧
                ctx0.length ≤ x ∧ x < ctx0.length + bindDs.length := by
            intro k s0 hk
            simpa [Nat.zero_add] using hcov k s0 hk
          have hreg1 : ∀ k : B.Names, regOf k < ctx0.length ∧
              (ctx0 ++ bindDs.map Binder.bound)[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
              regMap (regOf k) = some ⟨k, []⟩ := fun k =>
            ⟨(hreg k).1, by rw [List.getElem?_append_left (hreg k).1]; exact (hreg k).2.1, (hreg k).2.2⟩
          have hvar1 : ∀ s' (v : Var Θ s'), varOf s' v < ctx0.length ∧
              (ctx0 ++ bindDs.map Binder.bound)[varOf s' v]? = some (Binder.bound s'.val) := fun s' v =>
            ⟨(hvar s' v).1, by rw [List.getElem?_append_left (hvar s' v).1]; exact (hvar s' v).2⟩
          have hArgsSpec := ihArgs (ctx0 ++ bindDs.map Binder.bound) varOf op.decl bargs bindDs
            ctx0.length (regularDeps op.decl.arguments) hctx1Wf (by simp) hreg1 hvar1 hlk1 hcov1 hinj hfaDeps
          simp only [hctx1Len] at hArgsSpec
          rcases hArgsSpec with ⟨hregLen, hargAllow, hregTypes, hregOcc, hregReads⟩
          let argRes := encodeArgs regOf varOf (ctx0.length + bindDs.length) op.decl bargs
            (regularDeps op.decl.arguments) gargs
          have hresEq : encodeTerm regOf varOf ctx0.length (.op (.inl op) gargs) =
              (Preterm.applyArgs (.term op.id) (interleaveArgs bargs 0 op.decl.arguments argRes.1),
               bindDs ++ argRes.2) := by
            simp only [encodeTerm, hal]; rfl
          rw [hresEq]
          have hctxBigEq : ctx0 ++ (bindDs ++ argRes.2).map Binder.bound =
              (ctx0 ++ bindDs.map Binder.bound) ++ argRes.2.map Binder.bound := by
            simp [List.map_append, List.append_assoc]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro d hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hbindAllow d h1
            · exact hargAllow d h2
          · rw [hctxBigEq, ← op.retSort]
            refine hasType_applyArgs_of_fits op.found ?_
            refine fitsBinder_interleaveArgs op.decl.arguments 0 op.arity argRes.1 op.arityOk ?_ hregTypes
            intro k s0 hk
            obtain ⟨x, ms, hms, hlkK, hx1, hx2⟩ := hcov1 k s0 hk
            have hxCtx := (hlk1 k x ms hlkK).2.2.2.2
            refine ⟨x, ms, hms, by simpa [Nat.zero_add] using hlkK, ?_⟩
            have hxLt : x < (ctx0 ++ bindDs.map Binder.bound).length := by simp; omega
            rw [List.getElem?_append_left hxLt, hxCtx, hms]
          · intro y hy
            obtain ⟨a, haMem, hyA⟩ := occurs_applyArgs_term_iff.mp hy
            have hnoNone : ∀ (rem : Context) (pos : Nat) (ra : List Preterm),
                (∀ k s0, rem[k]? = some (Binder.bound s0) → ∃ x ms, bargs.lookup (pos + k) = some (x, ms)) →
                ∀ a' ∈ interleaveArgs bargs pos rem ra,
                  (∃ p x ms, bargs.lookup p = some (x, ms) ∧ a' = .var x) ∨ a' ∈ ra := by
              intro rem
              induction rem with
              | nil => intro _ _ _ _ hm; cases hm
              | cons b' rem ihr =>
                  intro pos ra hcb a' hm
                  cases b' with
                  | bound s0 =>
                      obtain ⟨x0, ms0, hlk0⟩ := hcb 0 s0 rfl
                      simp only [Nat.add_zero] at hlk0
                      simp only [interleaveArgs, hlk0, List.mem_cons] at hm
                      rcases hm with rfl | htl
                      · exact Or.inl ⟨pos, x0, ms0, hlk0, rfl⟩
                      · exact ihr (pos + 1) ra (fun k s hk => by
                          have : pos + (k + 1) = (pos + 1) + k := by omega
                          rw [← this]; exact hcb (k + 1) s hk) a' htl
                  | regular _ _ =>
                      cases ra with
                      | nil => cases hm
                      | cons r ra =>
                          simp only [interleaveArgs, List.mem_cons] at hm
                          rcases hm with rfl | htl
                          · exact Or.inr List.mem_cons_self
                          · rcases ihr (pos + 1) ra (fun k s hk => by
                              have : pos + (k + 1) = (pos + 1) + k := by omega
                              rw [← this]; exact hcb (k + 1) s hk) a' htl with h1 | h2
                            · exact Or.inl h1
                            · exact Or.inr (List.mem_cons_of_mem _ h2)
            rcases hnoNone op.decl.arguments 0 argRes.1
              (fun k s0 hk => by obtain ⟨x, ms, _, hlk', _, _⟩ := hcov k s0 hk; exact ⟨x, ms, hlk'⟩)
              a haMem with ⟨p, x, ms, hlkP, rfl⟩ | haReg
            · cases hyA
              obtain ⟨_, hx1, hx2, _, _⟩ := hlk p y ms hlkP
              exact Or.inr (Or.inr ⟨hx1, by simp; omega⟩)
            · rcases hregOcc a haReg y hyA with h1 | h2 | ⟨h3, h4⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · change y < ctx0.length + bindDs.length + argRes.2.length at h4
                exact Or.inr (Or.inr ⟨h3, by simp only [List.length_append]; omega⟩)
          · intro Γ_big env_big ρ_g hvars hregs
            exact .term op
              (collectBoundArgs_interleaveArgs op.decl.arguments ctx0.length 0 bargs bindDs argRes.1 hal hregLen)
              (collectRegularArgs_interleaveArgs op.decl bargs op.decl.arguments 0 argRes.1 hregLen)
              (hregReads env_big ρ_g hvars hregs)
  | nil =>
      rename_i ctx0 varOf td bargs bindDs baseLen depsList _ _ _ _ _ _ _ hfaDeps res
      cases hfaDeps
      refine ⟨rfl, (fun _ h => by cases h), .nil, (fun _ hm => by cases hm), ?_⟩
      intro _ _ _ _ _; exact .nil
  | @cons bs ms as' Θ sub rest ihSub ihRest =>
      rename_i ctx0 varOf td bargs bindDs baseLen depsList hwf0 hleBase hreg hvar hlk hcov hinj hfaDeps res
      cases hfaDeps with
      | @cons _ deps _ depsRest hps hfaRest =>
          have hndDeps : (boundDeps td.arguments deps).Nodup :=
            (boundPositions_nodup td.arguments).filter _
          have hbdDeps : ∀ k ∈ boundDeps td.arguments deps, ∃ s0, td.arguments[k]? = some (Binder.bound s0) :=
            fun k hk => ((mem_boundDeps_iff td.arguments deps k).mp hk).1
          obtain ⟨xs, hbl, hsnd, hndXs, hxsSpec⟩ :=
            buildBinderList_of_alloc (fun k x ms h => by
              obtain ⟨h1, h2, h3, h4, _⟩ := hlk k x ms h; exact ⟨h1, h2, h3, h4⟩)
              hcov hinj hndDeps hbdDeps hps
          let varOf' := extendVarOfByList (bs : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf
          have hvar' : ∀ s' (v : Var ((bs : Ctx (mm0Sig T)) ++ Θ) s'),
              varOf' s' v < ctx0.length ∧ ctx0[varOf' s' v]? = some (Binder.bound s'.val) := by
            intro s' v
            have hcast : varOf' s' v =
                extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s'
                  (hsnd.symm ▸ v) :=
              extendVarOfByList_cast hsnd.symm (xs.map Prod.fst) varOf s' v
            rw [hcast]
            rcases extendVarOfByList_spec varOf xs s' (hsnd.symm ▸ v) with ⟨_, p, hp, hp1, hp2⟩ | ⟨w, hw⟩
            · rw [← hp1]
              obtain ⟨k, hlkK⟩ := buildBinderList_mem_lookup hbl p hp
              obtain ⟨hx1, hx2, _, _, hxCtx⟩ := hlk k p.1 p.2 hlkK
              exact ⟨by omega, hp2 ▸ hxCtx⟩
            · rw [hw]
              exact ⟨Nat.lt_of_lt_of_le (hvar s' w).1 (by omega), (hvar s' w).2⟩
          have hSubSpec := ihSub ctx0 varOf' hwf0
            (fun k => ⟨Nat.lt_of_lt_of_le (hreg k).1 (by omega), (hreg k).2⟩) hvar'
          let subRes := encodeTerm regOf varOf' ctx0.length sub
          rcases hSubSpec with ⟨hds1Allow, hty1, hocc1, hread1⟩
          have hctx1Wf : Context.WellFormed T.sortSignature (ctx0 ++ subRes.2.map Binder.bound) :=
            context_wf_append_dummies hwf0 hds1Allow
          have hRestSpec := ihRest (ctx0 ++ subRes.2.map Binder.bound) varOf td bargs bindDs
            baseLen depsRest hctx1Wf (by simp; omega)
            (fun k => ⟨(hreg k).1, by rw [List.getElem?_append_left (Nat.lt_of_lt_of_le (hreg k).1 (by omega))]; exact (hreg k).2.1, (hreg k).2.2⟩)
            (fun s' v => ⟨(hvar s' v).1, by rw [List.getElem?_append_left (Nat.lt_of_lt_of_le (hvar s' v).1 (by omega))]; exact (hvar s' v).2⟩)
            (fun k x ms h => by
              obtain ⟨h1, h2, h3, h4, h5⟩ := hlk k x ms h
              exact ⟨h1, h2, h3, h4, by rw [List.getElem?_append_left (by omega)]; exact h5⟩)
            hcov hinj hfaRest
          simp only [List.length_append, List.length_map] at hRestSpec
          let restRes := encodeArgs regOf varOf (ctx0.length + subRes.2.length) td bargs depsRest rest
          rcases hRestSpec with ⟨hlenRest, hdsRestAllow, htyRest, hoccRest, hreadRest⟩
          have hencEq : res = (subRes.1 :: restRes.1, subRes.2 ++ restRes.2) := by
            simp only [res, encodeArgs, hbl, Option.getD_some]; rfl
          rw [hencEq]
          have hctxBigEq : ctx0 ++ (subRes.2 ++ restRes.2).map Binder.bound =
              (ctx0 ++ subRes.2.map Binder.bound) ++ restRes.2.map Binder.bound := by
            simp [List.map_append, List.append_assoc]
          refine ⟨congrArg Nat.succ hlenRest, ?_, ?_, ?_, ?_⟩
          · intro d hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hds1Allow d h1
            · exact hdsRestAllow d h2
          · refine .cons ?_ ?_
            · rw [hctxBigEq]
              exact hty1.weakenContext (restRes.2.map Binder.bound)
            · rw [hctxBigEq]
              exact htyRest
          · intro e he y hy
            rcases List.mem_cons.mp he with rfl | htl
            · rcases hocc1 y hy with ⟨s', v, rfl⟩ | h2 | ⟨h3, h4⟩
              · have hcast : varOf' s' v =
                    extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s'
                      (hsnd.symm ▸ v) :=
                  extendVarOfByList_cast hsnd.symm (xs.map Prod.fst) varOf s' v
                rw [hcast]
                rcases extendVarOfByList_spec varOf xs s' (hsnd.symm ▸ v) with ⟨_, p, hp, hp1, _⟩ | ⟨w, hw⟩
                · rw [← hp1]
                  obtain ⟨hp1', hp2', _⟩ := hxsSpec p hp
                  exact Or.inr (Or.inr ⟨hp1', by simp; omega⟩)
                · rw [hw]; exact Or.inl ⟨s', w, rfl⟩
              · exact Or.inr (Or.inl h2)
              · change y < ctx0.length + subRes.2.length at h4
                exact Or.inr (Or.inr ⟨by omega, by simp only [List.length_append]; omega⟩)
            · rcases hoccRest e htl y hy with h1 | h2 | ⟨h3, h4⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · change y < ctx0.length + subRes.2.length + restRes.2.length at h4
                exact Or.inr (Or.inr ⟨h3, by simp only [List.length_append]; omega⟩)
          · intro Γ_big env_big ρ_g hvars hregs
            have hvarsSub : ∀ s' (v : Var ((xs.map Prod.snd : Ctx (mm0Sig T)) ++ Θ) s'),
                VarEnv.extend (S := mm0Sig T) xs env_big
                  (extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s' v) =
                  some ⟨s', liftRen ρ_g (xs.map Prod.snd) s' v⟩ :=
              extendVarOfByList_env hvars xs hndXs fun p hp s' w => by
                have hlt := (hvar s' w).1
                have hge := (hxsSpec p hp).1
                omega
            have hregsSub : ∀ k : B.Names, VarEnv.extend (S := mm0Sig T) xs env_big (regOf k) = none := by
              intro k
              apply varEnv_extend_none_of_not_mem (hregs k) xs
              intro hmem
              obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hmem
              have hlt := (hreg k).1
              have hge := (hxsSpec p hp).1
              omega
            have hreadSub' : ReadsTerm regMap (VarEnv.extend (S := mm0Sig T) xs env_big) subRes.1 ms
                (rename (S := signature (mm0Sig T) B.arity) (liftRen ρ_g (xs.map Prod.snd)) (hsnd.symm ▸ sub)) := by
              let ρSub : Ren (mm0Sig T) (bs ++ Θ) ((xs.map Prod.snd : Ctx (mm0Sig T)) ++ Γ_big) :=
                fun s' v => liftRen ρ_g (xs.map Prod.snd) s' (hsnd.symm ▸ v)
              have hstep := hread1 (VarEnv.extend (S := mm0Sig T) xs env_big) ρSub
                (by
                  intro s' v
                  have h1 : varOf' s' v =
                      extendVarOfByList (xs.map Prod.snd : Ctx (mm0Sig T)) (xs.map Prod.fst) varOf s'
                        (hsnd.symm ▸ v) :=
                    extendVarOfByList_cast hsnd.symm (xs.map Prod.fst) varOf s' v
                  rw [h1, hvarsSub s' (hsnd.symm ▸ v)])
                hregsSub
              have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂)
                  (u : Term (signature (mm0Sig T) B.arity) (Δ₂ ++ Θ) ms),
                  rename (S := signature (mm0Sig T) B.arity)
                    (fun s' v => liftRen ρ_g Δ₁ s' (h.symm ▸ v)) u =
                  rename (S := signature (mm0Sig T) B.arity) (liftRen ρ_g Δ₁) (h.symm ▸ u) := by
                intro _ _ h _; subst h; rfl
              exact (hgen hsnd sub) ▸ hstep
            have hcons := ReadsArgs.cons (bs := bs) hbl hreadSub' (hreadRest env_big ρ_g hvars hregs)
            have hcastRen :
                (buildBinderList_map_snd bargs hbl : (xs.map Prod.snd : Ctx (mm0Sig T)) = bs) ▸
                  rename (S := signature (mm0Sig T) B.arity) (liftRen ρ_g (xs.map Prod.snd)) (hsnd.symm ▸ sub) =
                  rename (S := signature (mm0Sig T) B.arity) (liftRen ρ_g bs) sub := by
              have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂)
                  (u : Term (signature (mm0Sig T) B.arity) (Δ₂ ++ Θ) ms),
                  h ▸ rename (S := signature (mm0Sig T) B.arity) (liftRen ρ_g Δ₁) (h.symm ▸ u) =
                    rename (S := signature (mm0Sig T) B.arity) (liftRen ρ_g Δ₂) u := by
                intro _ _ h _; subst h; rfl
              exact hgen hsnd sub
            change ReadsArgs regMap env_big td bargs ((bs, ms) :: as')
              ((deps, subRes.1) :: depsRest.zip restRes.1)
              (Args.cons (rename (S := signature (mm0Sig T) B.arity) (liftRen ρ_g bs) sub)
                (renameArgs (S := signature (mm0Sig T) B.arity) ρ_g rest))
            rw [← hcastRen]
            exact hcons

/-! ## Section 5: Encoded substitution, completeness (`holds_complete_aux`), and Theorem (ii) -/

/-- Substitution relation connecting an axiom's formal `envF` to an encoded target `envB`
under renaming `ρ : Ren (mm0Sig T) Γf Γb`. Unlike `SubstEnvRel`, this allows freshly
allocated internal dummies inside encoded regular arguments `a_j`. -/
structure EncodedEnvRel {T : Theory} {F B : Frame (mm0Sig T)}
    (regMapF : RegMap T F) (regMapB : RegMap T B)
    (σ : Assignment F.arity B.arity) (sub : Substitution)
    (formalLen : Nat) (boundImg : Nat → Option Nat)
    {Γf Γb : Ctx (mm0Sig T)} (envF : VarEnv (mm0Sig T) Γf)
    (envB : VarEnv (mm0Sig T) Γb) (ρ : Ren (mm0Sig T) Γf Γb) : Prop where
  bound_sub : ∀ u y, boundImg u = some y → u < formalLen ∧ sub u = some (.var y)
  bound_inj : ∀ u₁ u₂ y, boundImg u₁ = some y → boundImg u₂ = some y → u₁ = u₂
  env_bound : ∀ u sv, u < formalLen → envF u = some sv →
    ∃ y, boundImg u = some y ∧ envB y = some ⟨sv.1, ρ sv.1 sv.2⟩
  reg_enc : ∀ j k depIdxs, j < formalLen → regMapF j = some ⟨k, depIdxs⟩ →
    ∃ (a_j : Preterm) (varOf : ∀ s' : MM0Sort T, Var (F.arity k).1 s' → Nat),
      sub j = some a_j ∧
      (∀ (Γ' : Ctx (mm0Sig T)) (env' : VarEnv (mm0Sig T) Γ')
        (ρ' : Ren (mm0Sig T) (F.arity k).1 Γ'),
        (∀ (s' : MM0Sort T) (v : Var (F.arity k).1 s'), env' (varOf s' v) = some ⟨s', ρ' s' v⟩) →
        (∀ y, (∀ u, boundImg u ≠ some y) → envB y = none → env' y = none) →
        ReadsTerm regMapB env' a_j (F.arity k).2
          (rename (S := signature (mm0Sig T) B.arity) ρ' (σ k))) ∧
      (∀ (p : Nat) (s' : MM0Sort T) (v : Var (F.arity k).1 s'),
        (ctxVars (F.arity k).1)[p]? = some ⟨s', v⟩ →
        ∃ d : Nat, depIdxs[p]? = some d ∧
          ((∃ u, d = u ∧ u < formalLen ∧ boundImg u = some (varOf s' v)) ∨
           (formalLen ≤ d ∧ (∀ u, boundImg u ≠ some (varOf s' v)) ∧
             ∀ sv, envF d = some sv → envB (varOf s' v) = some ⟨sv.1, ρ sv.1 sv.2⟩)))

private theorem encodedEnvRel_cast_cons {T : Theory} {F B : Frame (mm0Sig T)}
    {regMapF : RegMap T F} {regMapB : RegMap T B}
    {σ : Assignment F.arity B.arity} {sub : Substitution}
    {formalLen : Nat} {boundImg : Nat → Option Nat}
    {Γf Γb Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂) (u0 y0 : Nat) (s0 : (mm0Sig T).Srt)
    (envF : VarEnv (mm0Sig T) (Δ₁ ++ Γf)) (envB : VarEnv (mm0Sig T) (Δ₂ ++ Γb))
    (ρ : Ren (mm0Sig T) (Δ₁ ++ Γf) (Δ₁ ++ Γb))
    (hbi0 : boundImg u0 = some y0)
    (hrel : EncodedEnvRel regMapF regMapB σ sub formalLen boundImg envF (castVarEnv h envB) ρ) :
    EncodedEnvRel regMapF regMapB σ sub formalLen boundImg
      (VarEnv.cons (S := mm0Sig T) u0 s0 envF)
      (castVarEnv (congrArg (fun d : Ctx (mm0Sig T) => (s0 :: d : Ctx (mm0Sig T))) h)
        (VarEnv.cons (S := mm0Sig T) y0 s0 envB))
      (liftRen ρ [s0]) := by
  subst h
  dsimp only [castVarEnv] at hrel ⊢
  have hu0Lt : u0 < formalLen := (hrel.bound_sub u0 y0 hbi0).1
  refine {
    bound_sub := hrel.bound_sub
    bound_inj := hrel.bound_inj
    env_bound := fun u sv hult hv => by
      simp only [VarEnv.cons] at hv
      by_cases hu : u = u0
      · subst hu
        simp only [↓reduceIte, Option.some.injEq] at hv
        cases hv
        exact ⟨y0, hbi0, by simp [VarEnv.cons, liftRen]⟩
      · simp only [hu, ↓reduceIte] at hv
        cases he : envF u with
        | none => simp [he] at hv
        | some sv0 =>
            rcases sv0 with ⟨s1, v1⟩
            simp only [he, Option.map_some, Option.some.injEq] at hv
            cases hv
            obtain ⟨y, hbi, hby⟩ := hrel.env_bound u ⟨s1, v1⟩ hult he
            have hyne : y ≠ y0 := fun hEq => hu (hrel.bound_inj u u0 y hbi (hEq ▸ hbi0))
            exact ⟨y, hbi, by simp [VarEnv.cons, hyne, hby, liftRen]⟩
    reg_enc := fun j k depIdxs hjlt hreg => by
      obtain ⟨a_j, varOf, hsubJ, hreadJ, hdepsJ⟩ := hrel.reg_enc j k depIdxs hjlt hreg
      refine ⟨a_j, varOf, hsubJ, ?_, ?_⟩
      · intro Γ' env' ρ' hvars hnone
        apply hreadJ Γ' env' ρ' hvars
        intro y hnotImg hyNone
        apply hnone y hnotImg
        have hyne : y ≠ y0 := fun hEq => hnotImg u0 (hEq ▸ hbi0)
        simp [VarEnv.cons, hyne, hyNone]
      · intro p s' v hcv
        obtain ⟨d, hdp, hdisj⟩ := hdepsJ p s' v hcv
        refine ⟨d, hdp, ?_⟩
        rcases hdisj with hL | ⟨hdGe, hnotImg, hmatch⟩
        · exact Or.inl hL
        · refine Or.inr ⟨hdGe, hnotImg, fun sv hfd => ?_⟩
          have hdne : d ≠ u0 := by omega
          simp only [VarEnv.cons, hdne, ↓reduceIte] at hfd
          cases h0 : envF d with
          | none => simp [h0] at hfd
          | some sv0 =>
              rcases sv0 with ⟨s1, v1⟩
              simp only [h0, Option.map_some, Option.some.injEq] at hfd
              cases hfd
              have hyne : varOf s' v ≠ y0 := fun hEq => hnotImg u0 (hEq ▸ hbi0)
              have hm := hmatch ⟨s1, v1⟩ h0
              simp [VarEnv.cons, hyne, hm, liftRen]
  }

theorem EncodedEnvRel.extend {T : Theory} {F B : Frame (mm0Sig T)}
    {regMapF : RegMap T F} {regMapB : RegMap T B}
    {σ : Assignment F.arity B.arity} {sub : Substitution}
    {formalLen : Nat} {boundImg : Nat → Option Nat}
    {Γf Γb : Ctx (mm0Sig T)} {envF : VarEnv (mm0Sig T) Γf}
    {envB : VarEnv (mm0Sig T) Γb} {ρ : Ren (mm0Sig T) Γf Γb}
    (hrel : EncodedEnvRel regMapF regMapB σ sub formalLen boundImg envF envB ρ) :
    ∀ {xs xs' : List (Nat × MM0Sort T)}
      (hfa : List.Forall₂ (fun p p' => p.2 = p'.2 ∧ boundImg p.1 = some p'.1) xs xs'),
      EncodedEnvRel regMapF regMapB σ sub formalLen boundImg
        (VarEnv.extend (S := mm0Sig T) xs envF)
        (castVarEnv (forall₂_map_snd hfa (fun _ _ h => h.1)).symm
          (VarEnv.extend (S := mm0Sig T) xs' envB))
        (liftRen ρ (xs.map Prod.snd)) := by
  intro xs xs' hfa
  induction hfa with
  | nil => exact hrel
  | @cons p p' xsR xsR' hp hrest ih =>
      rcases p with ⟨u0, s0⟩
      rcases p' with ⟨y0, s0'⟩
      have hs0Eq : s0 = s0' := hp.1
      have hbi0 : boundImg u0 = some y0 := hp.2
      subst hs0Eq
      have hstep := encodedEnvRel_cast_cons (forall₂_map_snd hrest (fun _ _ h => h.1)).symm u0 y0 s0
        (VarEnv.extend (S := mm0Sig T) xsR envF)
        (VarEnv.extend (S := mm0Sig T) xsR' envB)
        (liftRen ρ (xsR.map Prod.snd)) hbi0 ih
      have hliftEq :
          liftRen (liftRen ρ (xsR.map Prod.snd)) [s0] =
            liftRen ρ (((u0, s0) :: xsR).map Prod.snd) := by
        funext s' v
        cases v <;> rfl
      exact hliftEq ▸ hstep

/-- Reading a substituted axiom formula under `EncodedEnvRel` yields `rename ρ (instantiate σ t)`. -/
theorem ReadsTerm.instantiate_substitute_encoded {T : Theory} {F B : Frame (mm0Sig T)}
    {regMapF : RegMap T F} {regMapB : RegMap T B}
    (σ : Assignment F.arity B.arity) (sub : Substitution) (formal : Context)
    (boundImg : Nat → Option Nat)
    (hboundFormal : ∀ u s0, formal[u]? = some (Binder.bound s0) → ∃ y, boundImg u = some y)
    {Γf : Ctx (mm0Sig T)} {envF : VarEnv (mm0Sig T) Γf}
    {e : Preterm} {s : MM0Sort T} {t : Term (signature (mm0Sig T) F.arity) Γf s}
    (hread : ReadsTerm regMapF envF e s t) :
    ∀ {Γb : Ctx (mm0Sig T)} {envB : VarEnv (mm0Sig T) Γb} {ρ : Ren (mm0Sig T) Γf Γb} {e' : Preterm},
      (∃ st, Preterm.HasType T.termSignature formal e [] st) →
      Preterm.Substitutes sub e e' →
      EncodedEnvRel regMapF regMapB σ sub formal.length boundImg envF envB ρ →
      ReadsTerm regMapB envB e' s
        (rename (S := signature (mm0Sig T) B.arity) ρ (instantiate (S := mm0Sig T) σ t)) := by
  induction hread using ReadsTerm.rec
      (motive_2 := fun {Γf} envF td bargs as rs gargs _ =>
        ∀ {Γb : Ctx (mm0Sig T)} {envB : VarEnv (mm0Sig T) Γb} {ρ : Ren (mm0Sig T) Γf Γb}
          {bargs' : List (Nat × Nat × MM0Sort T)} {rs' : List (Finset Nat × Preterm)},
          (∀ p ∈ rs, ∃ st, Preterm.HasType T.termSignature formal p.2 [] st) →
          (∀ k x ms, bargs.lookup k = some (x, ms) →
            ∃ y, boundImg x = some y ∧ bargs'.lookup k = some (y, ms)) →
          List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Preterm.Substitutes sub p.2 p'.2) rs rs' →
          EncodedEnvRel regMapF regMapB σ sub formal.length boundImg envF envB ρ →
          ReadsArgs regMapB envB td bargs' as rs'
            (renameArgs (S := signature (mm0Sig T) B.arity) ρ (instantiateArgs (S := mm0Sig T) σ gargs))) with
  | @bvar Γf envF i s v hv =>
      intro Γb envB ρ e' hty hsub hrel
      obtain ⟨_, ht⟩ := hty
      have hilt : i < formal.length := ht.varsBelow
      obtain ⟨y, hbi, hby⟩ := hrel.env_bound i ⟨s, v⟩ hilt hv
      have hsubI := (hrel.bound_sub i y hbi).2
      cases hsub with
      | var hl =>
          have heq : e' = .var y := Option.some.inj (hl.symm.trans hsubI)
          subst heq
          exact .bvar hby
  | @rvar Γf envF i name depIdxs vargs hnone hreg hva =>
      intro Γb envB ρ e' hty hsub hrel
      obtain ⟨_, ht⟩ := hty
      have hilt : i < formal.length := ht.varsBelow
      obtain ⟨a_i, varOf, hsubI, hreadI, hdepsI⟩ := hrel.reg_enc i name depIdxs hilt hreg
      cases hsub with
      | var hl =>
          have heq : e' = a_i := Option.some.inj (hl.symm.trans hsubI)
          subst heq
          let ρ' : Ren (mm0Sig T) (F.arity name).1 Γb :=
            fun s' v => ρ s' (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva s' v)
          have hreadA : ReadsTerm regMapB envB e' (F.arity name).2
              (rename (S := signature (mm0Sig T) B.arity) ρ' (σ name)) := by
            apply hreadI Γb envB ρ'
            · intro s' v
              obtain ⟨p, hplt, hgetP⟩ := List.mem_iff_getElem.mp (mem_ctxVars (S := mm0Sig T) v)
              have hcv : (ctxVars (F.arity name).1)[p]? = some ⟨s', v⟩ := by
                rw [List.getElem?_eq_getElem hplt, hgetP]
              obtain ⟨d, hdp, hdisj⟩ := hdepsI p s' v hcv
              have hrenD := lookupVarArgsRen_spec hva p d s' v hdp hcv
              rcases hdisj with ⟨u, rfl, hult, hbi⟩ | ⟨_, _, hmatch⟩
              · obtain ⟨y', hbi', hby'⟩ := hrel.env_bound d
                  ⟨s', lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva s' v⟩ hult hrenD
                have hyEq : y' = varOf s' v := Option.some.inj (hbi'.symm.trans hbi)
                exact hyEq ▸ hby'
              · exact hmatch _ hrenD
            · intro _ _ h; exact h
          have hinstEq :
              rename (S := signature (mm0Sig T) B.arity) ρ' (σ name) =
              rename (S := signature (mm0Sig T) B.arity) ρ
                (instantiate (S := mm0Sig T) σ (.op (.inr (.mk name)) vargs)) := by
            have hinst : instantiate (S := mm0Sig T) σ (.op (.inr (.mk name)) vargs) =
                rename (S := signature (mm0Sig T) B.arity)
                  (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva) (σ name) := by
              simp only [instantiate]
              have hsubEq : argsToSub (instantiateArgs (S := mm0Sig T) σ vargs) =
                  fun s' v => Term.var (S := signature (mm0Sig T) B.arity)
                    (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva s' v) := by
                funext s' v
                rw [argsToSub_instantiateArgs, argsToSub_lookupVarArgs hva]
                rfl
              rw [hsubEq]
              exact bind_of_ren (S := signature (mm0Sig T) B.arity)
                (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva) (σ name)
            rw [hinst]
            exact (rename_comp (S := signature (mm0Sig T) B.arity)
              (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva) ρ (σ name)).symm
          rw [← hinstEq]
          exact hreadA
  | @term Γf envF s op args bargs rargs gargs hb hr hargs ih =>
      intro Γb envB ρ e' hty hsub hrel
      obtain ⟨_, ht⟩ := hty
      have hsubArgs : ∃ args', e' = Preterm.applyArgs (.term op.id) args' ∧
          List.Forall₂ (Preterm.Substitutes sub) args args' := by
        clear hb hr hargs ih hrel ht
        induction args using List.reverseRecOn generalizing e' with
        | nil =>
            cases hsub; exact ⟨[], rfl, .nil⟩
        | append_singleton args a iha =>
            rw [Preterm.applyArgs_append] at hsub
            cases hsub with
            | app hf ha =>
                obtain ⟨args', hfn, hfa⟩ := iha hf
                refine ⟨args' ++ [_], by rw [Preterm.applyArgs_append, hfn]; rfl,
                  forall₂_append_local hfa (.cons ha .nil)⟩
      obtain ⟨args', rfl, hfaSub⟩ := hsubArgs
      have hfits : List.Forall₂ (Preterm.FitsBinder T.termSignature formal) args op.decl.arguments := by
        have hgo : ∀ (rem : Context) (as : List Preterm) (sv : Nat),
            Preterm.HasType T.termSignature formal (Preterm.applyArgs (.term op.id) as) rem sv →
            ∃ pref, op.decl.arguments = pref ++ rem ∧
              List.Forall₂ (Preterm.FitsBinder T.termSignature formal) as pref := by
          intro rem as
          induction as using List.reverseRecOn generalizing rem with
          | nil =>
              intro sv h
              cases h with
              | term hf =>
                  have hEq := Option.some.inj (hf.symm.trans op.found)
                  subst hEq; exact ⟨[], rfl, .nil⟩
          | append_singleton as a ihas =>
              intro sv h
              rw [Preterm.applyArgs_append] at h
              cases h with
              | bound hfn hx =>
                  obtain ⟨pref, hpref, hfa⟩ := ihas _ _ hfn
                  refine ⟨pref ++ [Binder.bound _], by simpa [List.append_assoc] using hpref,
                    forall₂_append_local hfa (.cons (.bound hx) .nil)⟩
              | regular hfn harg =>
                  obtain ⟨pref, hpref, hfa⟩ := ihas _ _ hfn
                  refine ⟨pref ++ [Binder.regular _ _], by simpa [List.append_assoc] using hpref,
                    forall₂_append_local hfa (.cons (.regular harg) .nil)⟩
        obtain ⟨pref, hpref, hfa⟩ := hgo [] args _ ht
        simp only [List.append_nil] at hpref
        exact hpref ▸ hfa
      have hbdImg : ∀ k x ms, bargs.lookup k = some (x, ms) → ∃ y, boundImg x = some y := by
        intro k x ms hlk
        obtain ⟨_, htdk, hak⟩ := collectBoundArgs_lookup_args hb hlk
        simp only [Nat.sub_zero] at htdk hak
        obtain ⟨a, ha, hfit⟩ := forall₂_getElem? hfits k htdk
        have := Option.some.inj (hak.symm.trans ha)
        subst a
        cases hfit with
        | bound hfx => exact hboundFormal x _ hfx
      obtain ⟨bargs', hb', hb'Spec⟩ := collectBoundArgs_subst sub 0 op.decl.arguments args args' bargs
        hb hfaSub (fun k x ms hlk => by
          obtain ⟨y, hbi⟩ := hbdImg k x ms hlk
          exact ⟨y, (hrel.bound_sub x y hbi).2⟩)
      obtain ⟨rargs', hr', hfaReg⟩ := collectRegularArgs_subst op.decl sub op.decl.arguments args args' rargs hr hfaSub
      have hregTys : ∀ p ∈ rargs, ∃ st, Preterm.HasType T.termSignature formal p.2 [] st :=
        collectRegularArgs_fits op.decl op.decl.arguments args rargs hr hfits
      refine .term op hb' hr' (ih hregTys ?_ hfaReg hrel)
      intro k x ms hlk
      obtain ⟨y, hbi⟩ := hbdImg k x ms hlk
      obtain ⟨y', hsubX, hlk'⟩ := hb'Spec k x ms hlk
      have hyEq : y' = y := by
        have := Option.some.inj (hsubX.symm.trans (hrel.bound_sub x y hbi).2)
        cases this; rfl
      exact ⟨y, hbi, hyEq ▸ hlk'⟩
  | nil =>
      rename_i Γb envB ρ bargs' rs' _ _ hfaReg _
      cases hfaReg; exact .nil
  | @cons Γf envF td bargs bs s as' deps arg rs xs t rest hbl hhead htail ihHead ihTail =>
      rename_i Γb envB ρ bargs' rs' hregTys hb'Spec hfaReg hrel
      cases hfaReg with
      | @cons _ r' _ rsR' hhd htl =>
          rcases r' with ⟨deps', arg'⟩
          rcases hhd with ⟨rfl, hsubArg⟩
          obtain ⟨xs', hbl', hfaXs⟩ := buildBinderList_boundImg boundImg hb'Spec bs (boundDeps td.arguments deps) xs hbl
          have hrelExt := hrel.extend hfaXs
          have hhead' := ihHead (hregTys (deps, arg) List.mem_cons_self) hsubArg hrelExt
          have htail' := ihTail (fun p hp => hregTys p (List.mem_cons_of_mem _ hp)) hb'Spec htl hrel
          have hsndEq : (xs.map Prod.snd : Ctx (mm0Sig T)) = xs'.map Prod.snd :=
            (forall₂_map_snd hfaXs (fun _ _ h => h.1)).symm
          have hheadCast :
              ReadsTerm regMapB (VarEnv.extend (S := mm0Sig T) xs' envB) arg' s
                (hsndEq.symm ▸ rename (S := signature (mm0Sig T) B.arity)
                  (liftRen ρ (xs.map Prod.snd)) (instantiate (S := mm0Sig T) σ t)) := by
            have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h : Δ₁ = Δ₂)
                (e0 : VarEnv (mm0Sig T) (Δ₂ ++ Γb))
                (u : Term (signature (mm0Sig T) B.arity) (Δ₁ ++ Γb) s),
                ReadsTerm regMapB (castVarEnv h e0) arg' s u →
                ReadsTerm regMapB e0 arg' s (h.symm ▸ u) := by
              intro _ _ h _ _ hr; subst h; exact hr
            exact hgen hsndEq (VarEnv.extend (S := mm0Sig T) xs' envB) _ hhead'
          have hcastRen :
              (buildBinderList_map_snd bargs' hbl' : (xs'.map Prod.snd : Ctx (mm0Sig T)) = bs) ▸
                (hsndEq.symm ▸ rename (S := signature (mm0Sig T) B.arity)
                  (liftRen ρ (xs.map Prod.snd)) (instantiate (S := mm0Sig T) σ t)) =
              rename (S := signature (mm0Sig T) B.arity) (liftRen ρ bs)
                (instantiate (S := mm0Sig T) σ (buildBinderList_map_snd bargs hbl ▸ t)) := by
            have hgen : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (h1 : Δ₁ = bs) (h2 : Δ₂ = bs) (h12 : Δ₁ = Δ₂)
                (u : Term (signature (mm0Sig T) F.arity) (Δ₁ ++ Γf) s),
                h2 ▸ (h12.symm ▸ rename (S := signature (mm0Sig T) B.arity)
                  (liftRen ρ Δ₁) (instantiate (S := mm0Sig T) σ u)) =
                rename (S := signature (mm0Sig T) B.arity) (liftRen ρ bs)
                  (instantiate (S := mm0Sig T) σ (h1 ▸ u)) := by
              intro _ _ h1 h2 _ _; subst h1; subst h2; rfl
            exact hgen (buildBinderList_map_snd bargs hbl) (buildBinderList_map_snd bargs' hbl') hsndEq t
          have hcons := ReadsArgs.cons (bs := bs) hbl' hheadCast htail'
          change ReadsArgs regMapB envB td bargs' ((bs, s) :: as') ((deps, arg') :: rsR')
            (Args.cons (rename (S := signature (mm0Sig T) B.arity) (liftRen ρ bs)
                (instantiate (S := mm0Sig T) σ (buildBinderList_map_snd bargs hbl ▸ t)))
              (renameArgs (S := signature (mm0Sig T) B.arity) ρ (instantiateArgs (S := mm0Sig T) σ rest)))
          rw [← hcastRen]
          exact hcons

/-! ### Unpacking `axiomRule?` and encoding axiom substitutions -/

/-- Unpack `axiomRule? T ax Γ assign.bMap hHead = some rule` into its frame `F`,
formal `env0`/`regMapF`, conclusion term `tC`, and premises `prems`. -/
theorem axiomRule?_eq_some_inv {T : Theory} {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)} {hHead : MM0Head T}
    {rule : ContextualInference (mm0JudgeArity T)}
    (h : axiomRule? T ax Γ bMap hHead = some rule) :
    ∃ (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)),
      (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ bMap) = some regEntries ∧
      let F : Frame (mm0Sig T) :=
        ⟨Fin regEntries.length,
         fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
      let env0 : VarEnv (mm0Sig T) Γ := fun i =>
        if i < ax.arguments.length then bMap.lookup i
        else (ctxVars Γ)[i - ax.arguments.length]?
      let regMapF : RegMap T F := fun j =>
        match regEntries.findFinIdx? (fun e => e.1 == j) with
        | none => none
        | some k =>
            let allowed := (regEntries.get k).2.1
            let depIdxs := allowed.map fun (v, pos) =>
              match bMap.find? (fun p => sameVar p.2.2 v.2) with
              | some (u, _) => u
              | none => ax.arguments.length + pos
            some ⟨k, depIdxs⟩
      ∃ (tC : Term (signature (mm0Sig T) F.arity) Γ hHead.val)
        (prems : List (Judgment (mm0JudgeArity T) F)),
        rule = ⟨F, prems, ⟨hHead, Γ, .cons tC .nil⟩⟩ ∧
        ReadsTerm regMapF env0 ax.conclusion hHead.val tC ∧
        List.Forall₂
          (fun (pJ : Judgment (mm0JudgeArity T) F) (hyp : Preterm) =>
            ∃ (tH : Term (signature (mm0Sig T) F.arity) Γ pJ.head.val),
              pJ = ⟨pJ.head, Γ, .cons tH .nil⟩ ∧ ReadsTerm regMapF env0 hyp pJ.head.val tH)
          prems ax.hypotheses := by
  unfold axiomRule? at h
  change (match (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ bMap) with
    | none => none
    | some regEntries => _) = some rule at h
  cases hm : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ bMap) with
  | none => rw [hm] at h; cases h
  | some regEntries =>
      rw [hm] at h
      dsimp only at h
      let F : Frame (mm0Sig T) :=
        ⟨Fin regEntries.length,
         fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
      let env0 : VarEnv (mm0Sig T) Γ := fun i =>
        if i < ax.arguments.length then bMap.lookup i
        else (ctxVars Γ)[i - ax.arguments.length]?
      let regMapF : RegMap T F := fun j =>
        match regEntries.findFinIdx? (fun e => e.1 == j) with
        | none => none
        | some k =>
            let allowed := (regEntries.get k).2.1
            let depIdxs := allowed.map fun (v, pos) =>
              match bMap.find? (fun p => sameVar p.2.2 v.2) with
              | some (u, _) => u
              | none => ax.arguments.length + pos
            some ⟨k, depIdxs⟩
      let premFn : Preterm → Option (Judgment (mm0JudgeArity T) F) := fun hyp => do
        let ⟨s, t⟩ ← readTerm regMapF env0 hyp
        match hs : T.sortSignature s.val with
        | none => none
        | some info =>
            if hp : info.provable = true then
              some (⟨⟨s, ⟨info, hs, hp⟩⟩, Γ, .cons t .nil⟩ : Judgment (mm0JudgeArity T) F)
            else none
      change (match (do
          let concl ← readJudgment regMapF env0 hHead ax.conclusion
          let prems ← ax.hypotheses.mapM premFn
          pure (concl, prems)) with
        | none => none
        | some (concl, prems) => some ⟨F, prems, concl⟩) = some rule at h
      cases hcj : readJudgment regMapF env0 hHead ax.conclusion with
      | none => rw [hcj] at h; cases h
      | some conclJ =>
          obtain ⟨tC, hreadC, rfl⟩ := (readJudgment_eq_some_iff regMapF env0 hHead ax.conclusion conclJ).mp hcj
          rw [hcj] at h
          cases hpm : ax.hypotheses.mapM premFn with
          | none => rw [hpm] at h; cases h
          | some prems =>
              rw [hpm] at h
              cases h
              refine ⟨regEntries, rfl, tC, prems, rfl, hreadC, ?_⟩
              have hfaP : ∀ (hs : List Preterm) (ps : List (Judgment (mm0JudgeArity T) F)),
                  hs.mapM premFn = some ps →
                  List.Forall₂
                    (fun (pJ : Judgment (mm0JudgeArity T) F) (hyp : Preterm) =>
                      ∃ (tH : Term (signature (mm0Sig T) F.arity) Γ pJ.head.val),
                        pJ = ⟨pJ.head, Γ, .cons tH .nil⟩ ∧ ReadsTerm regMapF env0 hyp pJ.head.val tH)
                    ps hs := by
                intro hs
                induction hs with
                | nil => intro ps h0; cases h0; exact .nil
                | cons hyp hs ih =>
                    intro ps h0
                    rw [List.mapM_cons] at h0
                    simp only [Bind.bind, Option.bind] at h0
                    cases hpf : premFn hyp with
                    | none => rw [hpf] at h0; cases h0
                    | some p0 =>
                        rw [hpf] at h0
                        cases hrest : hs.mapM premFn with
                        | none => rw [hrest] at h0; cases h0
                        | some psRest =>
                            rw [hrest] at h0
                            cases h0
                            simp only [premFn, Bind.bind, Option.bind] at hpf
                            cases hrt : readTerm regMapF env0 hyp with
                            | none => rw [hrt] at hpf; cases hpf
                            | some st =>
                                rcases st with ⟨s0, t0⟩
                                rw [hrt] at hpf
                                dsimp only at hpf
                                split at hpf
                                · cases hpf
                                · rename_i info0 hss
                                  split at hpf
                                  · rename_i hp0
                                    cases hpf
                                    have hread0 := (readTerm_eq_some_iff regMapF env0 hyp s0 t0).mp hrt
                                    exact .cons ⟨t0, rfl, hread0⟩ (ih psRest hrest)
                                  · cases hpf
              exact hfaP ax.hypotheses prems hpm

/-- Helper: `listVarRen allowed` applied to the `p`-th element of `ctxVars (allowed.map (·.1.1))`
gives `allowed[p].1.2`. -/
theorem listVarRen_ctxVars_get {S : Signature} {Γ : Ctx S} :
    ∀ (allowed : List ((Σ s : S.Srt, Var Γ s) × Nat)) (p : Nat)
      (s' : S.Srt) (v : Var (allowed.map fun q => q.1.1) s')
      (sv : Σ s : S.Srt, Var Γ s) (pos : Nat),
      allowed[p]? = some (sv, pos) →
      (ctxVars (allowed.map fun q => q.1.1))[p]? = some ⟨s', v⟩ →
      (⟨s', listVarRen allowed s' v⟩ : Σ s : S.Srt, Var Γ s) = sv := by
  intro allowed
  induction allowed with
  | nil => intro p _ _ _ _ hp; simp at hp
  | cons hd tl ih =>
      rcases hd with ⟨⟨s0, v0⟩, pos0⟩
      intro p s' v sv pos hp hcv
      cases p with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          change ((⟨s0, Var.zero⟩ : Σ s : S.Srt, Var (s0 :: tl.map fun q => q.1.1) s) ::
            (ctxVars (tl.map fun q => q.1.1)).map _)[0]? = some ⟨s', v⟩ at hcv
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hcv
          cases hcv
          rfl
      | succ p =>
          simp only [List.getElem?_cons_succ] at hp
          change ((⟨s0, Var.zero⟩ : Σ s : S.Srt, Var (s0 :: tl.map fun q => q.1.1) s) ::
            (ctxVars (tl.map fun q => q.1.1)).map _)[p + 1]? = some ⟨s', v⟩ at hcv
          simp only [List.getElem?_cons_succ, List.getElem?_map] at hcv
          cases h0 : (ctxVars (tl.map fun q => q.1.1))[p]? with
          | none => simp [h0] at hcv
          | some sv' =>
              rcases sv' with ⟨s1, v1⟩
              simp only [h0, Option.map_some, Option.some.injEq] at hcv
              cases hcv
              exact ih p s' v1 sv pos hp h0

/-- Helper: `listVarRen allowed` always returns an element belonging to `allowed.map Prod.fst`. -/
theorem listVarRen_mem {S : Signature} {Γ : Ctx S} :
    ∀ (allowed : List ((Σ s : S.Srt, Var Γ s) × Nat))
      (s' : S.Srt) (v : Var (allowed.map fun q => q.1.1) s'),
      ∃ pos, (⟨s', listVarRen allowed s' v⟩, pos) ∈ allowed := by
  intro allowed
  induction allowed with
  | nil => intro _ v; exact nomatch v
  | cons hd tl ih =>
      rcases hd with ⟨⟨s0, v0⟩, pos0⟩
      intro s' v
      cases v with
      | zero => exact ⟨pos0, List.mem_cons_self⟩
      | succ v' =>
          obtain ⟨pos, hmem⟩ := ih s' v'
          exact ⟨pos, List.mem_cons_of_mem _ hmem⟩

/-- Helper: `weakenBy Δ` is injective with respect to `sameVar`. -/
theorem sameVar_weakenBy_iff {S : Signature} {Γ : Ctx S} :
    ∀ (Δ : Ctx S) {s₁ s₂ : S.Srt} (v₁ : Var Γ s₁) (v₂ : Var Γ s₂),
      sameVar (weakenBy Δ s₁ v₁) (weakenBy Δ s₂ v₂) = sameVar v₁ v₂
  | [], _, _, _, _ => rfl
  | _ :: Δ, _, _, v₁, v₂ => sameVar_weakenBy_iff Δ v₁ v₂

/-- Helper: `liftRen r [s]` preserves injectivity with respect to `sameVar`. -/
theorem liftRen_singleton_inj {S : Signature} {Γ Δ : Ctx S} (r : Ren S Γ Δ)
    (hinj : ∀ s₁ s₂ (v₁ : Var Γ s₁) (v₂ : Var Γ s₂), sameVar (r s₁ v₁) (r s₂ v₂) = true → sameVar v₁ v₂ = true)
    (s0 : S.Srt) :
    ∀ s₁ s₂ (v₁ : Var (s0 :: Γ) s₁) (v₂ : Var (s0 :: Γ) s₂),
      sameVar (liftRen r [s0] s₁ v₁) (liftRen r [s0] s₂ v₂) = true → sameVar v₁ v₂ = true := by
  intro s₁ s₂ v₁ v₂ h
  cases v₁ with
  | zero =>
      cases v₂ with
      | zero => rfl
      | succ w₂ => simp [liftRen, sameVar] at h
  | succ w₁ =>
      cases v₂ with
      | zero => simp [liftRen, sameVar] at h
      | succ w₂ =>
          simp only [liftRen, sameVar] at h ⊢
          exact hinj _ _ w₁ w₂ h

/-- Helper: `GroundRegular ctx` + `CtxReading` + `RegBijective` gives a total `regOf : B.Names → Nat`
with `(B.arity k).1 = []` for every `k : B.Names`. -/
theorem ground_regOf_exists {T : Theory} {ctx : Context}
    (hg : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap) :
    (∀ k : B.Names, (B.arity k).1 = []) ∧
    ∃ regOf : B.Names → Nat,
      ∀ k : B.Names,
        regOf k < ctx.length ∧
        ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
        regMap (regOf k) = some ⟨k, []⟩ := by
  have hall : ∀ k : B.Names, (B.arity k).1 = [] ∧
      ∃ j : Nat, j < ctx.length ∧
        ctx[j]? = some (Binder.regular (B.arity k).2.val ∅) ∧
        regMap j = some ⟨k, []⟩ := by
    intro k
    obtain ⟨j, depIdxs, hreg⟩ := hbij.reg_surj k
    obtain ⟨s, deps, hj, hret, hdepEq⟩ := hcr.reg_some_ctx j k depIdxs hreg
    have hdepsEmpty : deps = ∅ := hg _ (List.mem_of_getElem? hj) s deps rfl
    subst hdepsEmpty
    have hbdNil : boundDeps ctx ∅ = [] := by
      unfold boundDeps
      have : ∀ l : List Nat, l.filter (fun i => decide (i ∈ (∅ : Finset Nat))) = [] := by
        intro l; induction l with | nil => rfl | cons a as ih => simp
      exact this _
    rw [hbdNil] at hdepEq
    subst hdepEq
    obtain ⟨k', d', hreg', _, hdepEq', hfa⟩ := hcr.reg_some j s ∅ hj
    have hkk' : k' = k ∧ d' = [] := by
      have := Option.some.inj (hreg'.symm.trans hreg)
      cases this; exact ⟨rfl, rfl⟩
    rcases hkk' with ⟨rfl, rfl⟩
    have hnil : (B.arity k').1 = [] := by
      generalize (B.arity k').1 = bs at hfa
      cases hfa; rfl
    have hjlt : j < ctx.length := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨hnil, j, hjlt, hret.symm ▸ hj, hreg⟩
  exact ⟨fun k => (hall k).1, fun k => Classical.choose (hall k).2, fun k => Classical.choose_spec (hall k).2⟩

private theorem sameVar_of_sigma_eq {S : Signature} {Γ : Ctx S}
    {s₁ s₂ : S.Srt} {v₁ : Var Γ s₁} {v₂ : Var Γ s₂}
    (h : (⟨s₁, v₁⟩ : Σ s : S.Srt, Var Γ s) = ⟨s₂, v₂⟩) : sameVar v₁ v₂ = true := by
  cases h; exact sameVar_self _

private theorem readsTerm_inv_bvar_var {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {y : Nat} {s : MM0Sort T} {v : Var Γ s}
    (h : ReadsTerm regMap env (.var y) s (.var v)) : env y = some ⟨s, v⟩ := by
  suffices ∀ {e : Preterm} {t : Term (signature (mm0Sig T) B.arity) Γ s},
      ReadsTerm regMap env e s t → e = .var y → t = .var v → env y = some ⟨s, v⟩ from
    this h rfl rfl
  intro e t hr he ht
  cases hr with
  | bvar hv => cases he; cases ht; exact hv
  | rvar => cases ht
  | term => cases ht

/-- **Core completeness induction**: every GSLT derivation in
`withHypotheses (mm0Presentation T) B hypsJ` is realized by `DerivesAlpha` in `T`. -/
theorem holds_complete_aux {T : Theory} (hwf : tableWF T = true)
    (hbnf : binderSortsNonFree T = true)
    {ctx : Context}
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType T.termSignature ctx h [] s)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {j' : Judgment (S := signature (mm0Sig T) B.arity) (mm0JudgeArity T)
      (emptyFrame (signature (mm0Sig T) B.arity))}
    (hholds : (withHypotheses (mm0Presentation T) B hypsJ).Holds
      (B := emptyFrame (signature (mm0Sig T) B.arity)) j') :
    ∀ {hd : MM0Head T} {Δ_cur : Ctx (mm0Sig T)}
      {t : Term (signature (mm0Sig T) B.arity) (Δ_cur ++ Γ) hd.val},
      j' = freezeJudgment ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ →
      ∀ {ds_ext : List Nat} {Γ_ext : Ctx (mm0Sig T)} {env_ext : VarEnv (mm0Sig T) Γ_ext}
        (w_ext : Ren (mm0Sig T) Γ Γ_ext)
        (r : Ren (mm0Sig T) (Δ_cur ++ Γ) Γ_ext),
        (∀ d ∈ ds_ext, DummyAllowedVal T d) →
        Context.WellFormed T.sortSignature (ctx ++ ds_ext.map Binder.bound) →
        CtxReading T (ctx ++ ds_ext.map Binder.bound) Γ_ext env_ext B regMap →
        (∀ e0 s0 t0, Preterm.VarsBelow ctx.length e0 → ReadsTerm regMap env e0 s0 t0 →
          ReadsTerm regMap env_ext e0 s0 (rename (S := signature (mm0Sig T) B.arity) w_ext t0)) →
        (∀ s₁ s₂ (v₁ : Var (Δ_cur ++ Γ) s₁) (v₂ : Var (Δ_cur ++ Γ) s₂),
          sameVar (r s₁ v₁) (r s₂ v₂) = true → sameVar v₁ v₂ = true) →
        (∀ s (v : Var Γ s), r s (weakenBy (S := mm0Sig T) Δ_cur s v) = w_ext s v) →
        ∀ {e : Preterm},
          Preterm.HasType T.termSignature (ctx ++ ds_ext.map Binder.bound) e [] hd.val.val →
          ReadsTerm regMap env_ext e hd.val (rename (S := signature (mm0Sig T) B.arity) r t) →
          DerivesAlpha T (ctx ++ ds_ext.map Binder.bound) hyps e := by
  obtain ⟨hGroundArity, regOf, hregOf⟩ := ground_regOf_exists hground hcr hbij
  induction hholds with
  | @rule site τ hprems ih =>
      intro hd Δ_cur t hjEq ds_ext Γ_ext env_ext w_ext r hdsAllow hwf_ext hcr_ext hweak_ext hr_inj hr_tail e hty_e hread_e
      cases site with
      | inr p =>
          rcases p with ⟨finIdx, Δ_hyp⟩
          have hlen : hyps.length = hypsJ.length := hhypsFA.length_eq
          have hltH : finIdx.val < hyps.length := by omega
          have hpair := (List.forall₂_iff_get.mp hhypsFA).2 finIdx.val hltH finIdx.isLt
          obtain ⟨tH, hjH, hreadH⟩ := hpair
          have hconclEmpty :
              ((withHypotheses (mm0Presentation T) B hypsJ).rule (.inr (finIdx, Δ_hyp))).conclusion.instantiate τ =
                weakenJudgment (S := signature (mm0Sig T) B.arity) Δ_hyp (freezeJudgment (hypsJ.get finIdx)) := by
            change (weakenJudgment (S := signature (mm0Sig T) B.arity) Δ_hyp
              (freezeJudgment (hypsJ.get finIdx))).instantiate τ = _
            cases hypsJ.get finIdx with
            | mk hd0 ctx0 args0 =>
                simp only [weakenJudgment, freezeJudgment, Judgment.instantiate]
                congr 1
                have hrenEq : weakenBy (S := signature (mm0Sig T) B.arity) (Γ := ctx0) Δ_hyp =
                    weakenBy (S := mm0Sig T) (Γ := ctx0) Δ_hyp :=
                  funext fun s' => funext fun v => weakenBy_sig (Γ := ctx0) Δ_hyp s' v
                rw [hrenEq, ← freezeArgs_rename (B := B)]
                exact instantiateArgs_freezeArgs_empty τ
                  (renameArgs (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_hyp) args0)
          rw [hconclEmpty] at hjEq
          have hwEq := weakenJudgment_freeze_of_eq (B := B) Δ_hyp hjH
          change weakenJudgment (S := signature (mm0Sig T) B.arity) Δ_hyp (freezeJudgment (hypsJ.get finIdx)) = _ at hwEq
          rw [hwEq] at hjEq
          have hunf :
              (⟨(hypsJ.get finIdx).head, Δ_hyp ++ Γ,
                Args.cons (bs := []) (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ_hyp) tH) Args.nil⟩ :
                Judgment (mm0JudgeArity T) B) =
              ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
            have := congrArg (unfreezeJudgment (B := B)) hjEq
            simpa [unfreezeJudgment_freezeJudgment] using this
          have hhdEq : (hypsJ.get finIdx).head = hd := congrArg Judgment.head hunf
          have hctxEq : Δ_hyp ++ Γ = Δ_cur ++ Γ := congrArg Judgment.context hunf
          have hΔEq : Δ_hyp = Δ_cur := (List.append_left_inj Γ).mp hctxEq
          subst hΔEq
          have htEq :
              (hhdEq ▸ rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_hyp) tH) = t := by
            have hgen : ∀ {h1 h2 : MM0Head T} (hh : h1 = h2)
                (u₁ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h1.val)
                (u₂ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h2.val),
                (⟨h1, Δ_hyp ++ Γ, Args.cons (bs := []) u₁ Args.nil⟩ : Judgment (mm0JudgeArity T) B) =
                  ⟨h2, Δ_hyp ++ Γ, Args.cons (bs := []) u₂ Args.nil⟩ →
                (hh ▸ u₁) = u₂ := by
              intro h1 h2 hh u₁ u₂ heq
              subst hh; cases heq; rfl
            exact hgen hhdEq _ t hunf
          have hreadHypExt : ReadsTerm regMap env_ext (hyps[finIdx.val]'hltH) hd.val
              (rename (S := signature (mm0Sig T) B.arity) r t) := by
            have h1 := hweak_ext (hyps[finIdx.val]'hltH) (hypsJ.get finIdx).head.val tH
              (hhypsBelow _ (List.getElem_mem hltH)) hreadH
            have hrenEq :
                rename (S := signature (mm0Sig T) B.arity) r
                  (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_hyp) tH) =
                rename (S := signature (mm0Sig T) B.arity) w_ext tH :=
              (rename_comp (S := signature (mm0Sig T) B.arity)
                (weakenBy (S := mm0Sig T) Δ_hyp) r tH).trans
                (congrArg (fun fn => rename (S := signature (mm0Sig T) B.arity) fn tH)
                  (funext fun s' => funext fun v => hr_tail s' v))
            have hgen : ∀ {h1 h2 : MM0Head T} (hh : h1 = h2)
                (u₁ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h1.val)
                (u₂ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h2.val),
                (hh ▸ u₁) = u₂ →
                ReadsTerm regMap env_ext (hyps[finIdx.val]'hltH) h1.val (rename (S := signature (mm0Sig T) B.arity) r u₁) →
                ReadsTerm regMap env_ext (hyps[finIdx.val]'hltH) h2.val (rename (S := signature (mm0Sig T) B.arity) r u₂) := by
              intro _ _ hh _ _ heq hr; subst hh; exact heq ▸ hr
            exact hgen hhdEq _ t htEq (hrenEq.symm ▸ h1)
          have htyHyp : Preterm.HasType T.termSignature (ctx ++ ds_ext.map Binder.bound)
              (hyps[finIdx.val]'hltH) [] hd.val.val := by
            obtain ⟨sH, htH⟩ := hhypsTyped _ (List.getElem_mem hltH)
            have htH' := htH.weakenContext (ds_ext.map Binder.bound)
            obtain ⟨msH, _, hmsH, hreadH'⟩ := ReadsTerm.of_hasType hwf hwf_ext hcr_ext htH'
            obtain ⟨hmsEq, _⟩ := hreadHypExt.deterministic hreadH'
            have hsEq : sH = hd.val.val := ((congrArg Subtype.val hmsEq).trans hmsH).symm
            exact hsEq ▸ htH'
          have hα : AlphaEq T (ctx ++ ds_ext.map Binder.bound) (hyps[finIdx.val]'hltH) e :=
            (alphaEq_iff_readTerm_eq hwf hwf_ext hcr_ext hbij htyHyp hty_e).mpr
              ⟨hd.val, rename (S := signature (mm0Sig T) B.arity) r t, hreadHypExt, hread_e⟩
          exact .alphaConv hα (.hypothesis (List.getElem_mem hltH))
      | inl sSite =>
          let σ : Assignment ((mm0Presentation T).rule sSite).frame.arity B.arity :=
            fun k => unfreezeTerm (τ k)
          have hτ : τ = fun k => freezeTerm (σ k) := by
            funext k; exact (freezeTerm_unfreezeTerm (τ k)).symm
          have hconclUnf :
              ((mm0Presentation T).rule sSite).conclusion.instantiate σ =
                ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
            rw [hτ] at hjEq
            have hinstLift := instantiate_liftRuleJudgment (B := B) σ ((mm0Presentation T).rule sSite).conclusion
            have hj2 : freezeJudgment (((mm0Presentation T).rule sSite).conclusion.instantiate σ) =
                freezeJudgment ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ :=
              hinstLift.symm.trans hjEq
            have := congrArg (unfreezeJudgment (B := B)) hj2
            simpa [unfreezeJudgment_freezeJudgment] using this
          cases sSite with
          | dummySite Γ_d s_d hallow_d hd_d =>
              have hgenInst : instantiate (S := mm0Sig T)
                  (source := (dummyRule T Γ_d s_d hd_d).frame.arity) (target := B.arity) σ
                  (generator (S := mm0Sig T) (declaration := (dummyRule T Γ_d s_d hd_d).frame.arity) ()) = σ () :=
                instantiate_generator (S := mm0Sig T) (source := (dummyRule T Γ_d s_d hd_d).frame.arity)
                  (target := B.arity) σ ()
              simp only [mm0Presentation, dummyRule, Judgment.instantiate, instantiateArgs] at hconclUnf
              have hhdEq : hd_d = hd := congrArg Judgment.head hconclUnf
              have hΓEq : Γ_d = Δ_cur ++ Γ := congrArg Judgment.context hconclUnf
              subst hhdEq
              subst hΓEq
              have hσEq : σ () = t := by
                cases hconclUnf
                exact hgenInst.symm
              let prem0 : Judgment (mm0JudgeArity T) ((dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame) :=
                ⟨hd_d, (s_d : (mm0Sig T).Srt) :: (Δ_cur ++ Γ),
                  Args.cons (bs := []) (weaken (S := signature (mm0Sig T) (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity)
                    (t := s_d) (generator (S := mm0Sig T)
                      (declaration := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) ())) Args.nil⟩
              have hpremMem : liftRuleJudgment (B := B) prem0 ∈
                  ((withHypotheses (mm0Presentation T) B hypsJ).rule
                    (.inl (.dummySite (Δ_cur ++ Γ) s_d hallow_d hd_d))).premises :=
                List.mem_map.mpr ⟨prem0, List.mem_cons_self, rfl⟩
              have hpremInst :
                  (liftRuleJudgment (B := B) prem0).instantiate τ =
                    freezeJudgment ⟨hd_d, ((s_d : (mm0Sig T).Srt) :: Δ_cur : Ctx (mm0Sig T)) ++ Γ,
                      Args.cons (bs := []) (weaken (S := signature (mm0Sig T) B.arity) (t := s_d) t) Args.nil⟩ := by
                rw [hτ]
                refine (instantiate_liftRuleJudgment (B := B) σ prem0).trans ?_
                apply congrArg freezeJudgment
                simp only [prem0, Judgment.instantiate, instantiateArgs]
                have hwk : instantiate (S := mm0Sig T)
                    (source := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) (target := B.arity) σ
                    (weaken (S := signature (mm0Sig T) (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity)
                      (t := s_d) (generator (S := mm0Sig T)
                        (declaration := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) ())) =
                    weaken (S := signature (mm0Sig T) B.arity) (t := s_d) t :=
                  (instantiate_rename (S := mm0Sig T) σ
                    (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v)
                    (generator (S := mm0Sig T)
                      (declaration := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) ())).trans
                    (congrArg (rename (S := signature (mm0Sig T) B.arity)
                      (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v))
                      (hgenInst.trans hσEq))
                exact congrArg (fun x => Judgment.mk (arity := mm0JudgeArity T) (F := B)
                  hd_d (((s_d : (mm0Sig T).Srt) :: Δ_cur : Ctx (mm0Sig T)) ++ Γ)
                  (Args.cons (bs := []) x Args.nil)) hwk
              obtain ⟨info_d, hinfo_d, hns_d, hnf_d⟩ := hallow_d
              let ctx_ext := ctx ++ ds_ext.map Binder.bound
              have hwf_next : Context.WellFormed T.sortSignature (ctx_ext ++ [Binder.bound s_d.val]) :=
                context_wf_append_bound hwf_ext hinfo_d hns_d
              have hcr_next := ctxReading_append_bound hwf_ext hcr_ext s_d rfl
              have hctxAppEq : ctx ++ (ds_ext ++ [s_d.val]).map Binder.bound = ctx_ext ++ [Binder.bound s_d.val] := by
                simp [ctx_ext, List.map_append, List.append_assoc]
              have hderNext : DerivesAlpha T (ctx ++ (ds_ext ++ [s_d.val]).map Binder.bound) hyps e := by
                apply ih (liftRuleJudgment (B := B) prem0) hpremMem hpremInst
                  (ds_ext := ds_ext ++ [s_d.val])
                  (Γ_ext := (s_d : (mm0Sig T).Srt) :: Γ_ext)
                  (env_ext := VarEnv.cons (S := mm0Sig T) ctx_ext.length s_d env_ext)
                  (w_ext := fun s' v => Var.succ (t := (s_d : (mm0Sig T).Srt)) (w_ext s' v))
                  (r := liftRen r [s_d])
                · intro d hdMem
                  rcases List.mem_append.mp hdMem with h1 | h2
                  · exact hdsAllow d h1
                  · rw [List.mem_singleton.mp h2]; exact ⟨info_d, hinfo_d, hns_d, hnf_d⟩
                · exact hctxAppEq.symm ▸ hwf_next
                · exact hctxAppEq.symm ▸ hcr_next
                · intro e0 s0 t0 hvb0 hread0
                  have h1 := hweak_ext e0 s0 t0 hvb0 hread0
                  have hvb0' : Preterm.VarsBelow ctx_ext.length e0 := varsBelow_mono (by simp [ctx_ext]) hvb0
                  have h2 := h1.append_bound hcr_ext hvb0' s_d
                  have hcomp := rename_comp (S := signature (mm0Sig T) B.arity)
                    w_ext (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v) t0
                  exact hcomp ▸ h2
                · exact liftRen_singleton_inj r hr_inj s_d
                · intro s' v
                  simp only [weakenBy]
                  exact congrArg Var.succ (hr_tail s' v)
                · rw [hctxAppEq]
                  exact hty_e.weakenContext [Binder.bound s_d.val]
                · have hreadE' := hread_e.append_bound hcr_ext hty_e.varsBelow s_d
                  have hcomp :
                      weaken (S := signature (mm0Sig T) B.arity) (t := (s_d : (mm0Sig T).Srt))
                        (rename (S := signature (mm0Sig T) B.arity) r t) =
                      rename (S := signature (mm0Sig T) B.arity) (liftRen r [s_d])
                        (weaken (S := signature (mm0Sig T) B.arity) (t := (s_d : (mm0Sig T).Srt)) t) := by
                    have h1 := rename_comp (S := signature (mm0Sig T) B.arity) r
                      (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v) t
                    have h2 := rename_comp (S := signature (mm0Sig T) B.arity)
                      (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v) (liftRen r [s_d]) t
                    exact h1.trans h2.symm
                  rw [hcomp] at hreadE'
                  exact hreadE'
              rw [hctxAppEq] at hderNext
              exact .dummy ⟨info_d, hinfo_d, hns_d, hnf_d⟩ hty_e.varsBelow hderNext
          | axiomSite idx ax hfound Γ_ax assign hHead ruleOk =>
              have haxAdm := tableWF_thm hwf hfound
              have hruleEq : axiomRule? T ax Γ_ax assign.bMap hHead =
                  some ((axiomRule? T ax Γ_ax assign.bMap hHead).get ruleOk) :=
                (Option.some_get ruleOk).symm
              obtain ⟨regEntries, hregEntries, tC, premsF, hruleDef, hreadC, hpremsFA⟩ :=
                axiomRule?_eq_some_inv hruleEq
              let F : Frame (mm0Sig T) :=
                ⟨Fin regEntries.length,
                 fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
              let env0 : VarEnv (mm0Sig T) Γ_ax := fun i =>
                if i < ax.arguments.length then assign.bMap.lookup i
                else (ctxVars Γ_ax)[i - ax.arguments.length]?
              let regMapF : RegMap T F := fun j =>
                match regEntries.findFinIdx? (fun e => e.1 == j) with
                | none => none
                | some k =>
                    let allowed := (regEntries.get k).2.1
                    let depIdxs := allowed.map fun (v, pos) =>
                      match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
                      | some (u, _) => u
                      | none => ax.arguments.length + pos
                    some ⟨k, depIdxs⟩
              -- Cast `σ` across `hruleDef` to `σF : Assignment F.arity B.arity`
              let rule0 : ContextualInference (mm0JudgeArity T) :=
                ⟨F, premsF, ⟨hHead, Γ_ax, .cons tC .nil⟩⟩
              have hruleGetEq : (mm0Presentation T).rule (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk) = rule0 :=
                hruleDef
              let σF : Assignment rule0.frame.arity B.arity := hruleGetEq ▸ σ
              have hconclF : rule0.conclusion.instantiate σF =
                  ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
                have hgen : ∀ (r1 r2 : ContextualInference (mm0JudgeArity T)) (h : r1 = r2)
                    (σ1 : Assignment r1.frame.arity B.arity),
                    r2.conclusion.instantiate (h ▸ σ1) = r1.conclusion.instantiate σ1 := by
                  intro _ _ h _; subst h; rfl
                exact (hgen _ _ hruleGetEq σ).trans hconclUnf
              have hhdEq : hHead = hd := congrArg Judgment.head hconclF
              have hΓEq : Γ_ax = Δ_cur ++ Γ := congrArg Judgment.context hconclF
              subst hhdEq
              subst hΓEq
              have htEq : instantiate (S := mm0Sig T) σF tC = t := by
                simp only [rule0, Judgment.instantiate, instantiateArgs] at hconclF
                cases hconclF; rfl
              -- Build `regEntries` invariants from `mapM_axRegEntries_of_wf`.
              obtain ⟨regEntries', hregEntries', hregFst', hregSpec'⟩ :=
                mapM_axRegEntries_of_wf haxAdm.context assign.bMap (regularPositions ax.arguments)
                  (fun j hj => (mem_regularPositions_iff ax.arguments j).mp hj)
              have hreEq : regEntries = regEntries' := Option.some.inj (hregEntries.symm.trans hregEntries')
              have hregFst : regEntries.map Prod.fst = regularPositions ax.arguments := hreEq ▸ hregFst'
              have hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (Binder.regular s deps) ∧
                  e.2.2.val = s ∧
                  e.2.1 = allowedVarsIdx (S := mm0Sig T)
                    ((boundPositions ax.arguments).filterMap fun u =>
                      if u ∈ deps then none else assign.bMap.lookup u) :=
                hreEq ▸ hregSpec'
              -- Inverse of `env_ext` via `hcr_ext.env_surj`.
              let ctx_ext := ctx ++ ds_ext.map Binder.bound
              let invExt : ∀ (s' : MM0Sort T), Var Γ_ext s' → Nat :=
                fun s' v => Classical.choose (hcr_ext.env_surj s' v)
              have hinvExt : ∀ (s' : MM0Sort T) (v : Var Γ_ext s'),
                  env_ext (invExt s' v) = some ⟨s', v⟩ :=
                fun s' v => Classical.choose_spec (hcr_ext.env_surj s' v)
              have hinvExtCtx : ∀ (s' : MM0Sort T) (v : Var Γ_ext s'),
                  ctx_ext[invExt s' v]? = some (Binder.bound s'.val) ∧ invExt s' v < ctx_ext.length := by
                intro s' v
                have hc := hcr_ext.env_some_bound (invExt s' v) s' v (hinvExt s' v)
                exact ⟨hc, (List.getElem?_eq_some_iff.mp hc).1⟩
              -- Bound formal image `boundImg u` for each `.bound` formal `u` of `ax`.
              let boundImg : Nat → Option Nat := fun u =>
                (assign.bMap.lookup u).map fun ⟨s', v⟩ => invExt s' (r s' v)
              have hboundImg_inj : ∀ u₁ u₂ y, boundImg u₁ = some y → boundImg u₂ = some y → u₁ = u₂ := by
                intro u₁ u₂ y h₁ h₂
                simp only [boundImg] at h₁ h₂
                cases hl1 : assign.bMap.lookup u₁ with
                | none => simp [hl1] at h₁
                | some sv1 =>
                    cases hl2 : assign.bMap.lookup u₂ with
                    | none => simp [hl2] at h₂
                    | some sv2 =>
                        rcases sv1 with ⟨s1, v1⟩
                        rcases sv2 with ⟨s2, v2⟩
                        simp only [hl1, Option.map_some, Option.some.injEq] at h₁
                        simp only [hl2, Option.map_some, Option.some.injEq] at h₂
                        have he1 := hinvExt s1 (r s1 v1)
                        have he2 := hinvExt s2 (r s2 v2)
                        rw [h₁] at he1; rw [h₂] at he2
                        have hEqSV : (⟨s1, r s1 v1⟩ : Σ s : MM0Sort T, Var Γ_ext s) = ⟨s2, r s2 v2⟩ :=
                          Option.some.inj (he1.symm.trans he2)
                        have hsameR : sameVar (r s1 v1) (r s2 v2) = true := sameVar_of_sigma_eq hEqSV
                        exact assign.inj u₁ u₂ s1 s2 v1 v2 hl1 hl2 (hr_inj s1 s2 v1 v2 hsameR)
              -- Local variable map `varOfK k` for each regular formal `k : F.Names`.
              let varOfK : ∀ (k : F.Names) (s' : MM0Sort T), Var (F.arity k).1 s' → Nat :=
                fun k s' v => invExt s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v))
              -- Sequentially encode `ax.arguments` starting at `ctx_ext`, accumulating `extraDummies`.
              have hBuildArgs :
                  ∀ (pos : Nat) (rem : Context) (ctxCur : Context),
                    ax.arguments.drop pos = rem →
                    Context.WellFormed T.sortSignature ctxCur →
                    ctx_ext.length ≤ ctxCur.length →
                    (∀ i < ctx_ext.length, ctxCur[i]? = ctx_ext[i]?) →
                    ∃ (argsRem : List Preterm) (dsRem : List Nat),
                      argsRem.length = rem.length ∧
                      (∀ d ∈ dsRem, DummyAllowedVal T d) ∧
                      List.Forall₂ (Preterm.FitsBinder T.termSignature (ctxCur ++ dsRem.map Binder.bound))
                        argsRem rem ∧
                      (∀ off u s0, off < rem.length → u = pos + off → rem[off]? = some (Binder.bound s0) →
                        ∃ y, boundImg u = some y ∧ argsRem[off]? = some (.var y)) ∧
                      (∀ off j k, off < rem.length → j = pos + off →
                        regEntries.findFinIdx? (fun e => e.1 == j) = some k →
                        ∃ a_j, argsRem[off]? = some a_j ∧
                          (∀ y, Preterm.Occurs y a_j →
                            (∃ s' v, y = varOfK k s' v) ∨ (∃ m, y = regOf m) ∨
                            (ctx_ext.length ≤ y ∧ y < ctxCur.length + dsRem.length)) ∧
                          (∀ {Γ' : Ctx (mm0Sig T)} (env' : VarEnv (mm0Sig T) Γ')
                            (ρ' : Ren (mm0Sig T) (F.arity k).1 Γ'),
                            (∀ (s' : MM0Sort T) (v : Var (F.arity k).1 s'),
                              env' (varOfK k s' v) = some ⟨s', ρ' s' v⟩) →
                            (∀ m : B.Names, env' (regOf m) = none) →
                            ReadsTerm regMap env' a_j (F.arity k).2
                              (rename (S := signature (mm0Sig T) B.arity) ρ' (σF k)))) := by
                intro pos rem
                induction rem generalizing pos with
                | nil =>
                    intro ctxCur _ _ _ _
                    exact ⟨[], [], rfl, (fun _ h => by cases h), .nil,
                      (fun _ _ _ h => by simp at h), (fun _ _ _ h => by simp at h)⟩
                | cons b rem ih =>
                    intro ctxCur hdrop hwfCur hleCur hprefCur
                    have hdropNext : ax.arguments.drop (pos + 1) = rem := by
                      have := congrArg List.tail hdrop
                      simpa [List.tail_drop] using this
                    have haxPos : ax.arguments[pos]? = some b := by
                      have := congrArg (fun l => l[0]?) hdrop
                      simpa using this
                    cases b with
                    | bound s0 =>
                        have hposMem : pos ∈ boundPositions ax.arguments :=
                          (mem_boundPositions_iff ax.arguments pos).mpr ⟨s0, haxPos⟩
                        obtain ⟨ms0, v0, hlk0, hs0⟩ := assign.covers pos hposMem
                        simp only [haxPos, Option.map_some, Binder.sort, Option.some.injEq] at hs0
                        let y0 := invExt ms0 (r ms0 v0)
                        have hbi0 : boundImg pos = some y0 := by simp [boundImg, hlk0, y0]
                        have hy0Ctx : ctxCur[y0]? = some (Binder.bound s0) := by
                          obtain ⟨hc, hlt⟩ := hinvExtCtx ms0 (r ms0 v0)
                          rw [hprefCur y0 hlt, hc, hs0]
                        obtain ⟨argsRest, dsRest, hlenRest, hdsAllowRest, hfitsRest, hbdRest, hregRest⟩ :=
                          ih (pos + 1) ctxCur hdropNext hwfCur hleCur hprefCur
                        refine ⟨.var y0 :: argsRest, dsRest, congrArg Nat.succ hlenRest, hdsAllowRest,
                          .cons (.bound ?_) hfitsRest, ?_, ?_⟩
                        · have hy0Lt : y0 < ctxCur.length := (List.getElem?_eq_some_iff.mp hy0Ctx).1
                          rw [List.getElem?_append_left hy0Lt]; exact hy0Ctx
                        · intro off u s' hoff hu hrem
                          cases off with
                          | zero =>
                              simp only [Nat.add_zero] at hu; subst hu
                              exact ⟨y0, hbi0, rfl⟩
                          | succ off =>
                              have hu' : u = (pos + 1) + off := by omega
                              exact hbdRest off u s' (by simpa using hoff) hu' hrem
                        · intro off j k hoff hj hfindK
                          cases off with
                          | zero =>
                              simp only [Nat.add_zero] at hj; subst hj
                              -- Impossible: `ax.arguments[pos]? = some (.bound s0)` cannot be in `regEntries`!
                              exfalso
                              have hsat := eq_of_beq (List.findFinIdx?_eq_some_iff.mp hfindK).1
                              obtain ⟨sr, ds, hregAx, _, _⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
                              change regEntries[k.val].1 = j at hsat
                              rw [List.get_eq_getElem, hsat, haxPos] at hregAx
                              cases hregAx
                          | succ off =>
                              have hj' : j = (pos + 1) + off := by omega
                              exact hregRest off j k (by simpa using hoff) hj' hfindK
                    | regular s0 deps0 =>
                        have hposMem : pos ∈ regEntries.map Prod.fst := by
                          rw [hregFst]
                          exact (mem_regularPositions_iff ax.arguments pos).mpr ⟨s0, deps0, haxPos⟩
                        obtain ⟨k0, hfind0, hgk0⟩ := findFinIdx?_eq_some_of_nodup hposMem
                        obtain ⟨s0', deps0', hax0', hs0', _⟩ := hregSpec (regEntries.get k0) (List.get_mem regEntries k0)
                        rw [hgk0] at hax0'
                        have hsEq : s0' = s0 := by
                          have := Option.some.inj (hax0'.symm.trans haxPos)
                          cases this; rfl
                        subst hsEq
                        have hregCur : ∀ m : B.Names, regOf m < ctxCur.length ∧
                            ctxCur[regOf m]? = some (Binder.regular (B.arity m).2.val ∅) ∧
                            regMap (regOf m) = some ⟨m, []⟩ := by
                          intro m
                          obtain ⟨hm1, hm2, hm3⟩ := hregOf m
                          have hmLt : regOf m < ctx_ext.length := by simp [ctx_ext]; omega
                          refine ⟨Nat.lt_of_lt_of_le hmLt hleCur, ?_, hm3⟩
                          rw [hprefCur _ hmLt]
                          simp only [ctx_ext, List.getElem?_append_left hm1]
                          exact hm2
                        have hvarCur : ∀ (s' : MM0Sort T) (v : Var (F.arity k0).1 s'),
                            varOfK k0 s' v < ctxCur.length ∧
                            ctxCur[varOfK k0 s' v]? = some (Binder.bound s'.val) := by
                          intro s' v
                          obtain ⟨hc, hlt⟩ := hinvExtCtx s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k0).2.1 s' v))
                          exact ⟨Nat.lt_of_lt_of_le hlt hleCur, by rw [hprefCur _ hlt]; exact hc⟩
                        let enc0 := encodeTerm regOf (varOfK k0) ctxCur.length (σF k0)
                        obtain ⟨hds0Allow, hty0, hocc0, hread0⟩ :=
                          encodeTerm_spec hbnf hGroundArity regOf (σF k0) ctxCur (varOfK k0)
                            hwfCur hregCur hvarCur
                        have hwfNext : Context.WellFormed T.sortSignature (ctxCur ++ enc0.2.map Binder.bound) :=
                          context_wf_append_dummies hwfCur hds0Allow
                        obtain ⟨argsRest, dsRest, hlenRest, hdsAllowRest, hfitsRest, hbdRest, hregRest⟩ :=
                          ih (pos + 1) (ctxCur ++ enc0.2.map Binder.bound) hdropNext hwfNext
                            (by simp; omega)
                            (fun i hi => by
                              rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi hleCur)]
                              exact hprefCur i hi)
                        have hctxEq : ctxCur ++ (enc0.2 ++ dsRest).map Binder.bound =
                            (ctxCur ++ enc0.2.map Binder.bound) ++ dsRest.map Binder.bound := by
                          simp [List.map_append, List.append_assoc]
                        refine ⟨enc0.1 :: argsRest, enc0.2 ++ dsRest, congrArg Nat.succ hlenRest,
                          (fun d hd => by
                            rcases List.mem_append.mp hd with h1 | h2
                            · exact hds0Allow d h1
                            · exact hdsAllowRest d h2),
                          .cons (.regular ?_) (hctxEq ▸ hfitsRest), ?_, ?_⟩
                        · rw [hctxEq]
                          have hty0' := hty0.weakenContext (dsRest.map Binder.bound)
                          exact hs0' ▸ hty0'
                        · intro off u s' hoff hu hrem
                          cases off with
                          | zero => simp at hrem
                          | succ off =>
                              have hu' : u = (pos + 1) + off := by omega
                              exact hbdRest off u s' (by simpa using hoff) hu' hrem
                        · intro off j k hoff hj hfindK
                          cases off with
                          | zero =>
                              simp only [Nat.add_zero] at hj; subst hj
                              have hkEq : k = k0 := Option.some.inj (hfindK.symm.trans hfind0)
                              subst hkEq
                              refine ⟨enc0.1, rfl, ?_, fun env' ρ' hv' hr' => hread0 env' ρ' hv' hr'⟩
                              intro y hy
                              rcases hocc0 y hy with h1 | h2 | ⟨h3, h4⟩
                              · exact Or.inl h1
                              · exact Or.inr (Or.inl h2)
                              · change y < ctxCur.length + enc0.2.length at h4
                                exact Or.inr (Or.inr ⟨by omega, by simp only [List.length_append]; omega⟩)
                          | succ off =>
                              have hj' : j = (pos + 1) + off := by omega
                              obtain ⟨a_j, ha_j, hoccJ, hreadJ⟩ := hregRest off j k (by simpa using hoff) hj' hfindK
                              refine ⟨a_j, ha_j, ?_, hreadJ⟩
                              intro y hy
                              rcases hoccJ y hy with h1 | h2 | ⟨h3, h4⟩
                              · exact Or.inl h1
                              · exact Or.inr (Or.inl h2)
                              · simp only [List.length_append, List.length_map] at h4 ⊢
                                exact Or.inr (Or.inr ⟨h3, by omega⟩)
              obtain ⟨args, extraDs, hargsLen, hextraAllow, hfitsArgs, hbdArgs, hregArgs⟩ :=
                hBuildArgs 0 ax.arguments ctx_ext (by simp) hwf_ext (Nat.le_refl _) (fun _ _ => rfl)
              let ctx_big := ctx_ext ++ extraDs.map Binder.bound
              -- Verify `Substitution.Admissible T.termSignature ax.arguments ctx_big args`.
              have hadmArgs : Substitution.Admissible T.termSignature ax.arguments ctx_big args := by
                refine ⟨hfitsArgs, ?_⟩
                intro entry hmem sB img hbd other hother hnotDep hhasVar
                obtain ⟨hlt1, hb1, ha1⟩ := (mem_entries_iff hargsLen entry).mp hmem
                obtain ⟨hlt2, hb2, ha2⟩ := (mem_entries_iff hargsLen other).mp hother
                have hb1Eq : ax.arguments[entry.2]? = some (Binder.bound sB) := by
                  rw [List.getElem?_eq_getElem hlt1, ← hb1, congrArg Prod.fst hbd]
                obtain ⟨y1, hbi1, harg1⟩ := hbdArgs entry.2 entry.2 sB hlt1 (by omega) hb1Eq
                have hy1Eq : y1 = img := by
                  have h1 : args[entry.2]? = some (.var img) := by
                    rw [List.getElem?_eq_getElem (hargsLen ▸ hlt1), ← ha1, congrArg Prod.snd hbd]
                  have := Option.some.inj (harg1.symm.trans h1)
                  cases this; rfl
                subst hy1Eq
                -- Now analyze `other.1.1 = ax.arguments[other.2]` (either `.bound` or `.regular`).
                cases hb2Case : ax.arguments[other.2]'hlt2 with
                | bound s2 =>
                    have hnePos : entry.2 ≠ other.2 := by
                      intro hEq
                      apply hnotDep
                      rw [hb2, hb2Case, Binder.DependsOn]
                      exact hEq
                    have hb2Q : ax.arguments[other.2]? = some (Binder.bound s2) := by
                      rw [List.getElem?_eq_getElem hlt2, hb2Case]
                    obtain ⟨y2, hbi2, harg2⟩ := hbdArgs other.2 other.2 s2 hlt2 (by omega) hb2Q
                    have hotherArg : other.1.2 = .var y2 := by
                      rw [ha2]
                      have h1 : args[other.2]? = some (args[other.2]'(hargsLen ▸ hlt2)) :=
                        List.getElem?_eq_getElem (hargsLen ▸ hlt2)
                      exact Option.some.inj (h1.symm.trans harg2)
                    rw [hotherArg, Preterm.hasVar_var_iff] at hhasVar
                    rcases hhasVar with ⟨_, _, hyEq⟩ | ⟨sr, ds, hctxY2, _⟩
                    · exact hnePos (hboundImg_inj entry.2 other.2 y1 hbi1 (hyEq ▸ hbi2))
                    · -- Impossible: `y2` is `.bound` in `ctx_ext`!
                      simp only [boundImg] at hbi2
                      cases hl2 : assign.bMap.lookup other.2 with
                      | none => simp [hl2] at hbi2
                      | some sv2 =>
                          rcases sv2 with ⟨ms2, v2⟩
                          simp only [hl2, Option.map_some, Option.some.injEq] at hbi2
                          subst y2
                          obtain ⟨hc2, hltY2⟩ := hinvExtCtx ms2 (r ms2 v2)
                          rw [List.getElem?_append_left hltY2, hc2] at hctxY2
                          cases hctxY2
                | regular sr deps =>
                    have hnotInDeps : entry.2 ∉ deps := by
                      intro hmemD
                      apply hnotDep
                      rw [hb2, hb2Case, Binder.DependsOn]
                      exact hmemD
                    have haxOther : ax.arguments[other.2]? = some (Binder.regular sr deps) := by
                      rw [List.getElem?_eq_getElem hlt2, hb2Case]
                    have hmemPos : other.2 ∈ regEntries.map Prod.fst := by
                      rw [hregFst]
                      exact (mem_regularPositions_iff ax.arguments other.2).mpr ⟨sr, deps, haxOther⟩
                    obtain ⟨k, hfindK, hgk⟩ := findFinIdx?_eq_some_of_nodup hmemPos
                    obtain ⟨a_k, ha_k, hoccK, hreadK⟩ := hregArgs other.2 other.2 k hlt2 (by omega) hfindK
                    have hotherArg : other.1.2 = a_k := by
                      rw [ha2]
                      have h1 : args[other.2]? = some (args[other.2]'(hargsLen ▸ hlt2)) :=
                        List.getElem?_eq_getElem (hargsLen ▸ hlt2)
                      exact Option.some.inj (h1.symm.trans ha_k)
                    rw [hotherArg] at hhasVar
                    have hoccY1 : Preterm.Occurs y1 a_k := by
                      have hgroundBig : GroundRegular ctx_big :=
                        (hground.append_dummies ds_ext).append_dummies extraDs
                      clear hreadK hoccK hotherArg ha_k hfindK hgk hmemPos haxOther hnotInDeps hbi1 harg1 hb1Eq
                      induction a_k with
                      | term _ => cases hhasVar
                      | app f a ihf iha =>
                          cases hhasVar with
                          | function hf => exact .function (ihf hf)
                          | argument ha => exact .argument (iha ha)
                      | var z =>
                          rw [Preterm.hasVar_var_iff] at hhasVar
                          rcases hhasVar with ⟨_, _, rfl⟩ | ⟨s', ds', hzCtx, hmemZ⟩
                          · exact .var
                          · have := hgroundBig _ (List.mem_of_getElem? hzCtx) s' ds' rfl
                            subst this; simp at hmemZ
                    simp only [boundImg] at hbi1
                    cases hl1 : assign.bMap.lookup entry.2 with
                    | none => simp [hl1] at hbi1
                    | some sv1 =>
                        rcases sv1 with ⟨ms1, v1⟩
                        simp only [hl1, Option.map_some, Option.some.injEq] at hbi1
                        subst y1
                        obtain ⟨hc1, hltY1⟩ := hinvExtCtx ms1 (r ms1 v1)
                        rcases hoccK _ hoccY1 with ⟨s', v', hvEq⟩ | ⟨m, hmEq⟩ | ⟨hge, _⟩
                        · have he1 := hinvExt ms1 (r ms1 v1)
                          have he2 := hinvExt s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v'))
                          rw [hvEq] at he1
                          have hEqSV : (⟨ms1, r ms1 v1⟩ : Σ s : MM0Sort T, Var Γ_ext s) =
                              ⟨s', r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v')⟩ :=
                            Option.some.inj (he1.symm.trans he2)
                          have hsameR : sameVar (r ms1 v1)
                              (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v')) = true :=
                            sameVar_of_sigma_eq hEqSV
                          have hsameV := hr_inj _ _ _ _ hsameR
                          obtain ⟨pos', hmemAll⟩ := listVarRen_mem (S := mm0Sig T) (regEntries.get k).2.1 s' v'
                          obtain ⟨sr', deps', haxK, _, hallowEq⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
                          rw [hgk] at haxK
                          have hEqR : Binder.regular sr' deps' = Binder.regular sr deps :=
                            Option.some.inj (haxK.symm.trans haxOther)
                          cases hEqR
                          have hmemAll' : (⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v'⟩, pos') ∈
                              allowedVarsIdx (S := mm0Sig T)
                                ((boundPositions ax.arguments).filterMap fun u =>
                                  if u ∈ deps then none else assign.bMap.lookup u) :=
                            Eq.mp (congrArg (fun L => (⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v'⟩, pos') ∈ L) hallowEq) hmemAll
                          rw [allowedVarsIdx] at hmemAll'
                          have hnotForbid := (List.mem_filter.mp hmemAll').2
                          simp only [Bool.not_eq_true', List.any_eq_false] at hnotForbid
                          have hforbidMem : (⟨ms1, v1⟩ : Σ s : (mm0Sig T).Srt, Var (Δ_cur ++ Γ) s) ∈
                              (boundPositions ax.arguments).filterMap (fun u =>
                                if u ∈ deps then none else assign.bMap.lookup u) := by
                            refine List.mem_filterMap.mpr ⟨entry.2, ?_, ?_⟩
                            · exact (mem_boundPositions_iff ax.arguments entry.2).mpr ⟨sB, hb1Eq⟩
                            · simp only [hnotInDeps, ↓reduceIte]; exact hl1
                          have hfalse := hnotForbid ⟨ms1, v1⟩ hforbidMem
                          exact hfalse hsameV
                        · -- Impossible: `regOf m` is `.regular`, `y1` is `.bound`!
                          obtain ⟨hm1, hm2, _⟩ := hregOf m
                          rw [hmEq] at hc1
                          simp only [ctx_ext, List.getElem?_append_left hm1] at hc1
                          rw [hm2] at hc1; cases hc1
                        · omega
              -- Instantiate `ax` in `ctx_big`!
              have hinstEx : ∃ inst : TheoremInstance,
                  TheoremDecl.Instantiates T.termSignature ctx_big ax args inst := by
                have hsubOf : ∀ (p : Preterm), Preterm.VarsBelow ax.arguments.length p →
                    ∃ p', Preterm.Substitutes (Substitution.ofList args) p p' := by
                  intro p hp
                  induction p with
                  | term tid => exact ⟨.term tid, .term tid⟩
                  | app f a ihf iha =>
                      obtain ⟨f', hf'⟩ := ihf hp.1
                      obtain ⟨a', ha'⟩ := iha hp.2
                      exact ⟨.app f' a', .app hf' ha'⟩
                  | var i =>
                      have hiLt : i < args.length := hargsLen.symm ▸ hp
                      exact ⟨args[i]'hiLt, .var (by simp [Substitution.ofList, List.getElem?_eq_getElem hiLt])⟩
                obtain ⟨_, _, htyC, _, _⟩ := haxAdm.conclusion
                obtain ⟨c', hc'⟩ := hsubOf ax.conclusion htyC.varsBelow
                have hhsEx : ∀ (hs : List Preterm), (∀ h ∈ hs, Preterm.VarsBelow ax.arguments.length h) →
                    ∃ hs', List.Forall₂ (Preterm.Substitutes (Substitution.ofList args)) hs hs' := by
                  intro hs
                  induction hs with
                  | nil => intro _; exact ⟨[], .nil⟩
                  | cons h hs ih =>
                      intro hall
                      obtain ⟨h', hh'⟩ := hsubOf h (hall h List.mem_cons_self)
                      obtain ⟨hs', hhs'⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
                      exact ⟨h' :: hs', .cons hh' hhs'⟩
                obtain ⟨hs', hhs'⟩ := hhsEx ax.hypotheses (fun h hh => by
                  obtain ⟨_, _, hth, _, _⟩ := haxAdm.hypotheses h hh; exact hth.varsBelow)
                exact ⟨⟨hs', c'⟩, hadmArgs, hhs', hc'⟩
              obtain ⟨inst, hinst⟩ := hinstEx
              -- Lift `ctx_ext` to `ctx_big` via `ctxReading_append_dummies`.
              obtain ⟨Δ_ax, env_big, _, hwf_big, hcr_big, hweak_ax⟩ :=
                ctxReading_append_dummies hwf_ext hcr_ext extraDs hextraAllow
              let w_big : Ren (mm0Sig T) Γ (Δ_ax ++ Γ_ext) := fun s' v => weakenBy (S := mm0Sig T) Δ_ax s' (w_ext s' v)
              let r_big : Ren (mm0Sig T) (Δ_cur ++ Γ) (Δ_ax ++ Γ_ext) := fun s' v => weakenBy (S := mm0Sig T) Δ_ax s' (r s' v)
              -- Show `env_big` agrees with `env_ext` weakened by `Δ_ax` on `< ctx_ext.length`!
              have henvBig_ext : ∀ y s' v, env_ext y = some ⟨s', v⟩ →
                  env_big y = some ⟨s', weakenBy (S := mm0Sig T) Δ_ax s' v⟩ := by
                intro y s' v hy
                have hylt : y < ctx_ext.length := (List.getElem?_eq_some_iff.mp (hcr_ext.env_some_bound y s' v hy)).1
                exact readsTerm_inv_bvar_var (hweak_ax (.var y) s' (.var v) hylt (.bvar hy))
              have henvBig_reg : ∀ m : B.Names, env_big (regOf m) = none := by
                intro m
                obtain ⟨hm1, hm2, _⟩ := hregOf m
                have hbig : ctx_big[regOf m]? = some (Binder.regular (B.arity m).2.val ∅) := by
                  simp only [ctx_big, ctx_ext]
                  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hm1]
                  exact hm2
                exact hcr_big.reg_none (regOf m) _ _ hbig
              -- Establish `EncodedEnvRel regMapF regMap σF (Substitution.ofList args) ax.arguments.length boundImg env0 env_big r_big`!
              have hrelBig : EncodedEnvRel regMapF regMap σF (Substitution.ofList args)
                  ax.arguments.length boundImg env0 env_big r_big := {
                bound_sub := fun u y hbi => by
                  have hbiOrig := hbi
                  simp only [boundImg] at hbi
                  cases hl : assign.bMap.lookup u with
                  | none => simp [hl] at hbi
                  | some sv =>
                      have huMem := assign.onlyBound u (by simp [hl])
                      obtain ⟨s0, huAx⟩ := (mem_boundPositions_iff ax.arguments u).mp huMem
                      have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huAx).1
                      obtain ⟨y', hbi', hargU⟩ := hbdArgs u u s0 hult (by omega) huAx
                      have hyEq : y' = y := Option.some.inj (hbi'.symm.trans hbiOrig)
                      exact ⟨hult, by simp only [Substitution.ofList]; rw [hargU, hyEq]⟩
                bound_inj := hboundImg_inj
                env_bound := fun u sv hult hv => by
                  change (if u < ax.arguments.length then assign.bMap.lookup u else _) = some sv at hv
                  simp only [hult, ↓reduceIte] at hv
                  rcases sv with ⟨s', v⟩
                  refine ⟨invExt s' (r s' v), ?_, ?_⟩
                  · unfold boundImg; rw [hv]; rfl
                  · exact henvBig_ext (invExt s' (r s' v)) s' (r s' v) (hinvExt s' (r s' v))
                reg_enc := fun j k depIdxs hjlt hreg => by
                  simp only [regMapF] at hreg
                  cases hf : regEntries.findFinIdx? (fun e => e.1 == j) with
                  | none => simp [hf] at hreg
                  | some k' =>
                      simp only [hf, Option.some.injEq] at hreg
                      cases hreg
                      obtain ⟨a_j, ha_j, _, hreadJ⟩ := hregArgs j j k hjlt (by omega) hf
                      refine ⟨a_j, varOfK k, by simpa [Substitution.ofList] using ha_j, ?_, ?_⟩
                      · intro Γ' env' ρ' hvars' hnone'
                        apply hreadJ env' ρ' hvars'
                        intro m
                        apply hnone' (regOf m)
                        · intro u hbi
                          simp only [boundImg] at hbi
                          cases hl : assign.bMap.lookup u with
                          | none => simp [hl] at hbi
                          | some sv =>
                              rcases sv with ⟨ms', v'⟩
                              simp only [hl, Option.map_some, Option.some.injEq] at hbi
                              obtain ⟨hc', _⟩ := hinvExtCtx ms' (r ms' v')
                              obtain ⟨hm1, hm2, _⟩ := hregOf m
                              rw [hbi] at hc'
                              simp only [ctx_ext, List.getElem?_append_left hm1] at hc'
                              rw [hm2] at hc'; cases hc'
                        · exact henvBig_reg m
                      · intro p s' v hcv
                        have hlenAl : (regEntries.get k).2.1.length = (F.arity k).1.length :=
                          (List.length_map _).symm
                        have hplt : p < (regEntries.get k).2.1.length := by
                          have h1 := (List.getElem?_eq_some_iff.mp hcv).1
                          rw [ctxVars_length] at h1
                          exact hlenAl.symm ▸ h1
                        rcases hget : (regEntries.get k).2.1[p]'hplt with ⟨sv, pos⟩
                        have hget? : (regEntries.get k).2.1[p]? = some (sv, pos) := by
                          rw [List.getElem?_eq_getElem hplt, hget]
                        have hsvEq : (⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v⟩ :
                            Σ s : MM0Sort T, Var (Δ_cur ++ Γ) s) = sv :=
                          listVarRen_ctxVars_get (S := mm0Sig T) (regEntries.get k).2.1 p s' v sv pos hget? hcv
                        cases hfind : assign.bMap.find? (fun q => sameVar q.2.2 sv.2) with
                        | some qu =>
                            rcases qu with ⟨u, ⟨su, vu⟩⟩
                            have hsame : sameVar vu sv.2 = true :=
                              List.find?_some (p := fun q : Nat × (Σ s : MM0Sort T, Var (Δ_cur ++ Γ) s) =>
                                sameVar q.2.2 sv.2) hfind
                            have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfind
                            have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := lookup_of_mem_nodup assign.nodup hmemU
                            have huMem := assign.onlyBound u (by simp [hlkU])
                            obtain ⟨_, huAx⟩ := (mem_boundPositions_iff ax.arguments u).mp huMem
                            have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huAx).1
                            obtain ⟨hsuEq, hheq⟩ := sameVar_eq hsame
                            have hsvU : (⟨su, vu⟩ : Σ s : MM0Sort T, Var (Δ_cur ++ Γ) s) = sv := by
                              rcases sv with ⟨sv1, sv2⟩
                              dsimp only at hsuEq hheq
                              subst hsuEq; cases hheq; rfl
                            have heqBoth : (⟨su, vu⟩ : Σ s : MM0Sort T, Var (Δ_cur ++ Γ) s) =
                                ⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v⟩ :=
                              hsvU.trans hsvEq.symm
                            refine ⟨u, ?_, Or.inl ⟨u, rfl, hult, ?_⟩⟩
                            · rw [List.getElem?_map, hget?]
                              simp [hfind]
                            · simp only [boundImg, hlkU, Option.map_some, varOfK]
                              cases heqBoth; rfl
                        | none =>
                            refine ⟨ax.arguments.length + pos, ?_, Or.inr ⟨Nat.le_add_right _ _, ?_, ?_⟩⟩
                            · rw [List.getElem?_map, hget?]
                              simp [hfind]
                            · intro u hbi
                              simp only [boundImg] at hbi
                              cases hlu : assign.bMap.lookup u with
                              | none => simp [hlu] at hbi
                              | some svu =>
                                  rcases svu with ⟨su, vu⟩
                                  simp only [hlu, Option.map_some, Option.some.injEq] at hbi
                                  have he1 := hinvExt su (r su vu)
                                  have he2 := hinvExt s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v))
                                  rw [hbi] at he1
                                  have hEqSV : (⟨su, r su vu⟩ : Σ s : MM0Sort T, Var Γ_ext s) =
                                      ⟨s', r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v)⟩ :=
                                    Option.some.inj (he1.symm.trans he2)
                                  have hsameR : sameVar (r su vu)
                                      (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v)) = true :=
                                    sameVar_of_sigma_eq hEqSV
                                  have hsameV := hr_inj _ _ _ _ hsameR
                                  have hsameSv : sameVar vu sv.2 = true := by
                                    rw [← hsvEq]; exact hsameV
                                  have hmemU := list_lookup_mem hlu
                                  have hfalse := List.find?_eq_none.mp hfind (u, ⟨su, vu⟩) hmemU
                                  simp [hsameSv] at hfalse
                            · intro sv0 hfd
                              simp only [env0, Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos),
                                ↓reduceIte, Nat.add_sub_cancel_left] at hfd
                              obtain ⟨_, _, _, _, hallowEq⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
                              have hmemAll : (sv, pos) ∈ (regEntries.get k).2.1 := List.mem_of_getElem? hget?
                              rw [hallowEq, allowedVarsIdx] at hmemAll
                              have hctxPos : (ctxVars (Δ_cur ++ Γ))[pos]? = some sv :=
                                List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hmemAll).1
                              have hsv0Eq : sv0 = sv := Option.some.inj (hfd.symm.trans hctxPos)
                              subst hsv0Eq
                              cases hsvEq
                              exact henvBig_ext (varOfK k s' v) s'
                                (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v))
                                (hinvExt s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v)))
              }
              have hboundFormal : ∀ u s0, ax.arguments[u]? = some (Binder.bound s0) → ∃ y, boundImg u = some y := by
                intro u s0 hu
                obtain ⟨ms, v, hlk, _⟩ := assign.covers u ((mem_boundPositions_iff ax.arguments u).mpr ⟨s0, hu⟩)
                exact ⟨invExt ms (r ms v), by simp [boundImg, hlk]⟩
              -- Derive every premise of `inst.hypotheses` via IH at `(ctx_big, Δ_ax ++ Γ_ext, env_big, w_big, r_big)`!
              have hctxBigEq : ctx ++ (ds_ext ++ extraDs).map Binder.bound = ctx_big := by
                simp [ctx_big, ctx_ext, List.map_append, List.append_assoc]
              have hpremsDer : DerivesAlphaList T ctx_big hyps inst.hypotheses := by
                refine derivesAlphaList_iff.mpr fun h' hh' => ?_
                obtain ⟨k, hkLt, rfl⟩ := List.mem_iff_getElem.mp hh'
                have hlen1 := hinst.hypotheses.length_eq
                have hlen2 := hpremsFA.length_eq
                have hsubK := (List.forall₂_iff_get.mp hinst.hypotheses).2 k (hlen1 ▸ hkLt) hkLt
                obtain ⟨tP, hpEq, hreadP⟩ := (List.forall₂_iff_get.mp hpremsFA).2 k (hlen2.symm ▸ hlen1 ▸ hkLt) (hlen1 ▸ hkLt)
                have hstmtP := haxAdm.hypotheses _ (List.getElem_mem (hlen1 ▸ hkLt))
                have htyPEx : ∃ sP, Preterm.HasType T.termSignature ax.arguments (ax.hypotheses[k]'(hlen1 ▸ hkLt)) [] sP := by
                  obtain ⟨sP, _, htyP, _, _⟩ := hstmtP; exact ⟨sP, htyP⟩
                have hreadP' := ReadsTerm.instantiate_substitute_encoded σF (Substitution.ofList args)
                  ax.arguments boundImg hboundFormal hreadP htyPEx hsubK hrelBig
                let premK : Judgment (mm0JudgeArity T) rule0.frame := premsF[k]'(hlen2.symm ▸ hlen1 ▸ hkLt)
                have htyP' : Preterm.HasType T.termSignature ctx_big (inst.hypotheses[k]'hkLt) [] premK.head.val.val := by
                  obtain ⟨sP', _, htyPInst, _, _⟩ := hstmtP.substitute hinst.admissible hsubK
                  obtain ⟨ms', _, hms', hreadCheck⟩ := ReadsTerm.of_hasType hwf hwf_big hcr_big htyPInst
                  obtain ⟨hmsEq, _⟩ := hreadP'.deterministic hreadCheck
                  have hsEq : sP' = premK.head.val.val :=
                    ((congrArg Subtype.val hmsEq).trans hms').symm
                  exact hsEq ▸ htyPInst
                have hpOrigMem : liftRuleJudgment (B := B) (hruleGetEq.symm ▸ premK) ∈
                    ((withHypotheses (mm0Presentation T) B hypsJ).rule
                      (.inl (.axiomSite idx ax hfound (Δ_cur ++ Γ) assign hHead ruleOk))).premises := by
                  refine List.mem_map.mpr ⟨_, ?_, rfl⟩
                  have hgen : ∀ (r1 r2 : ContextualInference (mm0JudgeArity T)) (h : r1 = r2)
                      (p : Judgment (mm0JudgeArity T) r2.frame),
                      p ∈ r2.premises → (h.symm ▸ p) ∈ r1.premises := by
                    intro _ _ h _ hm; subst h; exact hm
                  exact hgen _ _ hruleGetEq premK (List.getElem_mem _)
                have hpInstEq :
                    (liftRuleJudgment (B := B) (hruleGetEq.symm ▸ premK)).instantiate τ =
                      freezeJudgment ⟨premK.head, Δ_cur ++ Γ,
                        Args.cons (bs := []) (instantiate (S := mm0Sig T) σF tP) Args.nil⟩ := by
                  rw [hτ]
                  refine (instantiate_liftRuleJudgment (B := B) σ (hruleGetEq.symm ▸ premK)).trans ?_
                  apply congrArg freezeJudgment
                  have hgen : ∀ (r1 r2 : ContextualInference (mm0JudgeArity T)) (h : r1 = r2)
                      (p : Judgment (mm0JudgeArity T) r2.frame) (σ1 : Assignment r1.frame.arity B.arity),
                      (h.symm ▸ p).instantiate σ1 = p.instantiate (h ▸ σ1) := by
                    intro _ _ h _ _; subst h; rfl
                  rw [hgen _ _ hruleGetEq premK σ]
                  have hinstOfEq : ∀ (j : Judgment (mm0JudgeArity T) F)
                      (t0 : Term (signature (mm0Sig T) F.arity) (Δ_cur ++ Γ) j.head.val),
                      j = ⟨j.head, Δ_cur ++ Γ, .cons t0 .nil⟩ →
                      j.instantiate σF = ⟨j.head, Δ_cur ++ Γ, .cons (instantiate (S := mm0Sig T) σF t0) .nil⟩ := by
                    intro j t0 hj0; rcases j with ⟨hd0, ctx0, args0⟩; dsimp only at t0 hj0; cases hj0; rfl
                  exact hinstOfEq premK tP hpEq
                have hderK := ih _ hpOrigMem hpInstEq
                  (ds_ext := ds_ext ++ extraDs) (Γ_ext := Δ_ax ++ Γ_ext) (env_ext := env_big)
                  w_big r_big
                  (fun d hdMem => by
                    rcases List.mem_append.mp hdMem with h1 | h2
                    · exact hdsAllow d h1
                    · exact hextraAllow d h2)
                  (hctxBigEq.symm ▸ hwf_big) (hctxBigEq.symm ▸ hcr_big)
                  (fun e0 s0 t0 hvb0 hread0 => by
                    have h1 := hweak_ext e0 s0 t0 hvb0 hread0
                    have h2 := hweak_ax e0 s0 _ (varsBelow_mono (by simp) hvb0) h1
                    have hcomp := rename_comp (S := signature (mm0Sig T) B.arity) w_ext (weakenBy (S := mm0Sig T) Δ_ax) t0
                    exact hcomp ▸ h2)
                  (fun s₁ s₂ v₁ v₂ hs => hr_inj s₁ s₂ v₁ v₂ (by simpa [r_big, sameVar_weakenBy_iff] using hs))
                  (fun s' v => congrArg (weakenBy (S := mm0Sig T) Δ_ax s') (hr_tail s' v))
                  (hctxBigEq.symm ▸ htyP') hreadP'
                exact hctxBigEq ▸ hderK
              -- Combine premises into `DerivesAlpha T ctx_big hyps inst.conclusion`, convert to `e`, and peel `extraDs`!
              have hderInst : DerivesAlpha T ctx_big hyps inst.conclusion :=
                .theoremApp hfound hinst hpremsDer
              obtain ⟨sC, _, htyC, _, _⟩ := haxAdm.conclusion
              have hreadInst := ReadsTerm.instantiate_substitute_encoded σF (Substitution.ofList args)
                ax.arguments boundImg hboundFormal hreadC ⟨sC, htyC⟩ hinst.conclusion hrelBig
              rw [htEq] at hreadInst
              have htyInst : Preterm.HasType T.termSignature ctx_big inst.conclusion [] hHead.val.val := by
                obtain ⟨sC', _, htyCInst, _, _⟩ := haxAdm.conclusion.substitute hinst.admissible hinst.conclusion
                obtain ⟨ms', _, hms', hreadCheck⟩ := ReadsTerm.of_hasType hwf hwf_big hcr_big htyCInst
                obtain ⟨hmsEq, _⟩ := hreadInst.deterministic hreadCheck
                have hsEq : sC' = hHead.val.val := ((congrArg Subtype.val hmsEq).trans hms').symm
                exact hsEq ▸ htyCInst
              have hreadEBig : ReadsTerm regMap env_big e hHead.val
                  (rename (S := signature (mm0Sig T) B.arity) r_big t) := by
                have h1 := hweak_ax e hHead.val (rename (S := signature (mm0Sig T) B.arity) r t) hty_e.varsBelow hread_e
                have hcomp := rename_comp (S := signature (mm0Sig T) B.arity) r (weakenBy (S := mm0Sig T) Δ_ax) t
                exact hcomp ▸ h1
              have hαConcl : AlphaEq T ctx_big inst.conclusion e :=
                (alphaEq_iff_readTerm_eq hwf hwf_big hcr_big hbij htyInst (hty_e.weakenContext (extraDs.map Binder.bound))).mpr
                  ⟨hHead.val, rename (S := signature (mm0Sig T) B.arity) r_big t, hreadInst, hreadEBig⟩
              exact DerivesAlpha.dummies extraDs hextraAllow hty_e.varsBelow (.alphaConv hαConcl hderInst)

/-! ### Theorem (ii): General Exact Equivalence and Binder-Free Collapse -/

/-- **Theorem (ii) — General Exact Equivalence (`DerivesAlpha ↔ Presentation.Holds`)**:
for any well-formed definition-free MM0 table `T` whose term-binder sorts are non-strict
and non-free (`binderSortsNonFree T = true`), any well-formed target context `ctx` whose
regular binders are ground (`GroundRegular ctx`), any GSLT context reading `(Γ, env, B, regMap)`
with bijective `regMap`, any well-typed local hypotheses `hyps` reading as `hypsJ`, and any
well-typed conclusion `concl` reading as `⟨hd, Γ, .cons t .nil⟩`:
purely syntactic MM0 `DerivesAlpha` holds if and only if `withHypotheses (mm0Presentation T) B hypsJ`
derives `freezeJudgment ⟨hd, Γ, .cons t .nil⟩`. -/
theorem derivesAlpha_iff_holds {T : Theory} (hwf : tableWF T = true)
    (hbnf : binderSortsNonFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType T.termSignature ctx h [] s)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {concl : Preterm} {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hconclTyped : Preterm.HasType T.termSignature ctx concl [] hd.val.val)
    (hreadConcl : ReadsTerm regMap env concl hd.val t) :
    DerivesAlpha T ctx hyps concl ↔
      (withHypotheses (mm0Presentation T) B hypsJ).Holds
        (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd, Γ, .cons t .nil⟩) := by
  constructor
  · exact derivesAlpha_sound hwf hctxWf hcr hhypsBelow hhypsFA hreadConcl
  · intro hholds
    have hid : rename (S := signature (mm0Sig T) B.arity) (fun _ v => v) t = t :=
      rename_id (S := signature (mm0Sig T) B.arity) t
    have h0 := holds_complete_aux hwf hbnf hground hcr hbij hhypsBelow hhypsTyped hhypsFA hholds
      (Δ_cur := []) (t := t) rfl
      (ds_ext := []) (Γ_ext := Γ) (env_ext := env)
      (fun _ v => v) (fun _ v => v)
      (fun _ h => by cases h) (by simpa using hctxWf) (by simpa using hcr)
      (fun e0 s0 t0 _ hr => (rename_id (S := signature (mm0Sig T) B.arity) t0).symm ▸ hr)
      (fun _ _ _ _ hs => hs) (fun _ _ => rfl)
      (by simpa using hconclTyped) (hid.symm ▸ hreadConcl)
    simpa using h0

/-- Hypothesis-free specialization of Theorem (ii), landing directly in `(mm0Presentation T).Holds`. -/
theorem derivesAlpha_nil_iff_holds {T : Theory} (hwf : tableWF T = true)
    (hbnf : binderSortsNonFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    {concl : Preterm} {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hconclTyped : Preterm.HasType T.termSignature ctx concl [] hd.val.val)
    (hreadConcl : ReadsTerm regMap env concl hd.val t) :
    DerivesAlpha T ctx [] concl ↔
      (mm0Presentation T).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ :=
  (derivesAlpha_iff_holds hwf hbnf hctxWf hground hcr hbij
    (fun _ h => by cases h) (fun _ h => by cases h) .nil hconclTyped hreadConcl).trans
    (withHypotheses_nil_iff (mm0Presentation T) B ⟨hd, Γ, .cons t .nil⟩)

/-- **Binder-Free Literal Exact Equivalence**: for any binder-free well-formed definition-free
MM0 table `T` (`isBinderFree T = true`) and ground target context `ctx`, GSLT derivability
equals literal `Kernel.Derives` with allowed dummies (zero alpha-equivalence needed). -/
theorem derives_iff_holds_of_binderFree {T : Theory} (hwf : tableWF T = true)
    (hbf : isBinderFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType T.termSignature ctx h [] s)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {concl : Preterm} {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hconclTyped : Preterm.HasType T.termSignature ctx concl [] hd.val.val)
    (hreadConcl : ReadsTerm regMap env concl hd.val t) :
    (∃ dummies : List Nat,
      (∀ d ∈ dummies, DummyAllowedVal T d) ∧
      Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
        (ctx ++ dummies.map Binder.bound) hyps concl) ↔
      (withHypotheses (mm0Presentation T) B hypsJ).Holds
        (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd, Γ, .cons t .nil⟩) :=
  (derivesAlpha_iff_derives_of_binderFree hwf hbf hctxWf hhypsBelow hconclTyped.varsBelow).symm.trans
    (derivesAlpha_iff_holds hwf (isBinderFree_imp_binderSortsNonFree hbf) hctxWf hground hcr hbij
      hhypsBelow hhypsTyped hhypsFA hconclTyped hreadConcl)

/-- Hypothesis-free specialization of `derives_iff_holds_of_binderFree`. -/
theorem derives_nil_iff_holds_of_binderFree {T : Theory} (hwf : tableWF T = true)
    (hbf : isBinderFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    {concl : Preterm} {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hconclTyped : Preterm.HasType T.termSignature ctx concl [] hd.val.val)
    (hreadConcl : ReadsTerm regMap env concl hd.val t) :
    (∃ dummies : List Nat,
      (∀ d ∈ dummies, DummyAllowedVal T d) ∧
      Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
        (ctx ++ dummies.map Binder.bound) [] concl) ↔
      (mm0Presentation T).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ :=
  (derives_iff_holds_of_binderFree hwf hbf hctxWf hground hcr hbij
    (fun _ h => by cases h) (fun _ h => by cases h) .nil hconclTyped hreadConcl).trans
    (withHypotheses_nil_iff (mm0Presentation T) B ⟨hd, Γ, .cons t .nil⟩)

end Mettapedia.Languages.MM0.GSLTCompleteness


