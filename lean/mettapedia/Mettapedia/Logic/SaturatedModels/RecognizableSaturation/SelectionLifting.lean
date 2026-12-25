module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralLifting

/-!
# Lifting with selection

A **selection on clauses with variables** (`NSel`) picks at most one negative literal of a clause. It induces a
selection on the ground instances of a set `N` (`inducedSel`): each instance is read as one fixed instance of a
clause of `N`, and selects the instance of the literal selected there (`inducedSel_spec`).

**The non-ground inferences with selection** (`NSelInference`) are those of `NInference`, except that the main
literal of a negative superposition or of an equality resolution may be the selected literal of its clause
instead of a maximal one; a clause that selects a literal is a main premise only with that literal, and a side
premise or a positive main premise selects nothing (`SelCopies`). A set is **saturated with selection**
(`NSelSaturated`) if every such inference from copies of its clauses is redundant: each of its ground instances
that is an inference of the ground calculus with the induced selection is redundant with respect to the ground
instances (`RedundantNSelInference`); this holds when the prover adds the conclusion
(`RedundantNSelInference.of_mem`).

**The lifting theorem** (`NSelSaturated.selSaturated`): the ground instances of a set saturated with selection
are saturated in the ground calculus with the induced selection. The unselected cases are the library's lifting
(`lift_binary`, `lift_unary`); a selected main literal is lifted with the same lemmas applied to the clause that
holds only that literal, for which maximality is empty, and the rest of the clause is put back.

Consequences, for an input whose instances have no computable model:
* `no_run_negative`: a run with a selection that picks a negative literal in every clause that has one does not
  finish on Horn clauses, for every linked order with a primitive recursive ground comparison;
* `no_run_kbo_sel`, `no_run_noMissing_sel`: the same for Knuth–Bendix orders and for missing variables, when
  absence of selection in the induced selection is decided primitive recursively.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Resolution (A)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

universe u v

/-! ## Selections on clauses with variables -/

/-- **A selection on clauses with variables**: at most one literal of the clause, negative. -/
structure NSel (σ : LPSignature.{u, u, v, u}) where
  sel : NClause σ → Option (NLit σ)
  mem : ∀ {C K}, sel C = some K → K ∈ C
  negative : ∀ {C K}, sel C = some K → K.negative = true

section Induced

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)]

open Classical in
/-- **The induced selection on ground instances**: an instance of `N` is read as one fixed instance of a clause
of `N`, and selects the instance of the literal selected there. -/
noncomputable def inducedSel (Sel : NSel σ) (N : Set (NClause σ)) : Selection (GroundTerm σ) where
  sel D := if h : D ∈ groundInstances N then
      (Sel.sel h.choose).map (NLit.ground h.choose_spec.2.choose) else none
  mem := by
    intro D L h
    have key : ∀ (C : NClause σ) (θ : Grounding σ), NClause.ground θ C = D → ∀ K ∈ C, K.ground θ ∈ D :=
      fun C θ e K hK => e ▸ NClause.mem_ground hK
    split at h
    · next hD =>
      obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp h
      exact key _ _ hD.choose_spec.2.choose_spec K (Sel.mem hK)
    · cases h
  negative := by
    intro D L h
    split at h
    · next hD =>
      obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (NLit.ground_negative _ K).trans (Sel.negative hK)
    · cases h

/-- **The fixed representation**: an instance comes from a clause of `N` and selects the instance of the
literal that clause selects. -/
theorem inducedSel_spec (Sel : NSel σ) {N : Set (NClause σ)} {D : Clause (GroundTerm σ)}
    (hD : D ∈ groundInstances N) : ∃ C ∈ N, ∃ θ : Grounding σ, NClause.ground θ C = D ∧
      (inducedSel Sel N).sel D = (Sel.sel C).map (NLit.ground θ) := by
  classical
  refine ⟨hD.choose, hD.choose_spec.1, hD.choose_spec.2.choose, hD.choose_spec.2.choose_spec, ?_⟩
  show (if h : D ∈ groundInstances N then _ else none) = _
  rw [dite_eq_left hD]

end Induced

/-! ## Inferences with selection -/

section Inferences

variable {σ : LPSignature.{u, u, v, u}} (ord : StableOrder σ)

/-- The side conditions of superposition with selection: those of `supConditions`, except that a selected
main literal (`sel`) need not be maximal. -/
def supCondSel (u l r : Term σ) (D' : NClause σ) (L : NLit σ) (C' : NClause σ) (sel : Bool) (τ : Subst σ) :
    Prop :=
  (∀ x, u ≠ .var x) ∧ ¬ ord.geAt r l τ ∧ ¬ ord.geAt L.rhs L.lhs τ ∧
    (∀ M ∈ D', ¬ ord.litGeAt M (posLit l r) τ) ∧
    (L.negative = true → sel = false → ∀ M ∈ C', ¬ ord.litGtAt M L τ) ∧
    (L.negative = false → (∀ M ∈ C', ¬ ord.litGeAt M L τ) ∧ ¬ ord.litGeAt (posLit l r) L τ)

theorem supCondSel_of_supConditions {u l r : Term σ} {D' C' : NClause σ} {L : NLit σ} {τ : Subst σ} (sel : Bool)
    (h : supConditions ord u l r D' L C' τ) : supCondSel ord u l r D' L C' sel τ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun negative _ => h.2.2.2.2.1 negative, h.2.2.2.2.2⟩

/-- The conditions for the clause that holds only the main literal give those of a selected main literal. -/
theorem supCondSel_of_single {u l r : Term σ} {D' : NClause σ} {L : NLit σ} {τ : Subst σ} (C' : NClause σ)
    (h : supConditions ord u l r D' L [] τ) (negative : L.negative = true) : supCondSel ord u l r D' L C' true τ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ unsel => absurd unsel (by decide),
    fun positive => absurd (negative.symm.trans positive) (by decide)⟩

/-- **The non-ground inferences with selection**; `sel` says that the main literal is the selected one. -/
inductive NSelInference : Option (NClause σ) → NClause σ → Subst σ → NClause σ → Bool → Prop
  /-- Superposition of `l ≈ r ∨ D'` into `L ∨ C'` at `L.lhs = c[u]`. -/
  | sup (D' C' : NClause σ) (L : NLit σ) (c : FirstOrderRewriting.Context σ) (u l r : Term σ) (μ : Subst σ)
      (sel : Bool) (atPosition : L.lhs = c.fill u) (principal : (A σ).Principal [(l, u)] μ)
      (conditions : supCondSel ord u l r D' L C' sel μ) :
      NSelInference (some (posLit l r :: D')) (L :: C') μ ((supConclusion c r D' L C').subst μ) sel
  /-- Equality resolution on `L ∨ C'`. -/
  | eqRes (L : NLit σ) (C' : NClause σ) (μ : Subst σ) (sel : Bool) (principal : (A σ).Principal [(L.lhs, L.rhs)] μ)
      (negative : L.negative = true) (maximal : sel = false → ∀ M ∈ C', ¬ ord.litGtAt M L μ) :
      NSelInference none (L :: C') μ (C'.subst μ) sel
  /-- Equality factoring on `L ∨ L' ∨ C'`. -/
  | eqFact (L L' : NLit σ) (C' : NClause σ) (μ : Subst σ) (principal : (A σ).Principal [(L.lhs, L'.lhs)] μ)
      (conditions : eqFactConditions ord L L' C' μ) :
      NSelInference none (L :: L' :: C') μ ((eqFactConclusion L L' C').subst μ) false

/-- **Copies, with the selection of the original clauses**: the main premise is a reoriented renaming of a
clause of `N` whose selected literal is the main literal when `sel`, and which selects nothing otherwise; the
side premise is a reoriented renaming, apart, of a clause of `N` that selects nothing. -/
def SelCopies (Sel : NSel σ) (N : Set (NClause σ)) (side : Option (NClause σ)) (main : NClause σ) (sel : Bool) :
    Prop :=
  ∃ C ∈ N, ∃ π : σ.vars → σ.vars, Function.Injective π ∧ Reorient main (C.rename π) ∧
    (sel = true → ∃ K, Sel.sel C = some K ∧ ∃ L C', main = L :: C' ∧
      (L = K.subst (fun v => .var (π v)) ∨ L = (K.subst (fun v => .var (π v))).flip)) ∧
    (sel = false → Sel.sel C = none) ∧
    ∀ D' ∈ side, ∃ D ∈ N, ∃ π' : σ.vars → σ.vars, Function.Injective π' ∧ (∀ v w, π' v ≠ π w) ∧
      Reorient D' (D.rename π') ∧ Sel.sel D = none

variable [LinearOrder (GroundTerm σ)]

/-- **A redundant inference with selection**: each ground instance that is an inference of the ground calculus
with the selection `S` is redundant with respect to `T`. -/
def RedundantNSelInference (S : Selection (GroundTerm σ)) (T : Set (Clause (GroundTerm σ)))
    (side : Option (NClause σ)) (main : NClause σ) (μ : Subst σ) (concl : NClause σ) : Prop :=
  ∀ ν : Grounding σ,
    SelInference S (side.map fun D => NClause.ground ν (D.subst μ)) (NClause.ground ν (main.subst μ))
      (NClause.ground ν concl) →
    RedundantInference T (NClause.ground ν (main.subst μ)) (NClause.ground ν concl)

/-- **Saturation with selection**: every inference with selection from copies of clauses of `N` is redundant. -/
def NSelSaturated (Sel : NSel σ) (N : Set (NClause σ)) : Prop :=
  ∀ side main μ concl sel, NSelInference ord side main μ concl sel → SelCopies Sel N side main sel →
    RedundantNSelInference (inducedSel Sel N) (groundInstances N) side main μ concl

omit ord in
/-- **An inference whose conclusion is kept is redundant.** -/
theorem RedundantNSelInference.of_mem [GroundSimplification σ] {S : Selection (GroundTerm σ)}
    {N : Set (NClause σ)} {side : Option (NClause σ)} {main : NClause σ} {μ : Subst σ} {concl : NClause σ}
    (member : concl ∈ N) : RedundantNSelInference S (groundInstances N) side main μ concl :=
  fun ν inference => redundant_of_mem inference (ground_mem_groundInstances member ν)

end Inferences

/-! ## Lifting -/

section Lifting

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)]

omit [LinearOrder (GroundTerm σ)] in
theorem reorient_single {X : NClause σ} {K : NLit σ} (h : Reorient X [K]) :
    ∃ L, X = [L] ∧ (L = K ∨ L = K.flip) := by
  obtain ⟨Z, perm, pointwise⟩ := h
  rw [List.perm_singleton] at perm
  subst perm
  cases pointwise with
  | cons choice rest =>
    cases rest
    exact ⟨_, rfl, choice⟩

theorem ground_supConclusion (θ : Grounding σ) (c : FirstOrderRewriting.Context σ) (r : Term σ)
    (D' : NClause σ) (L : NLit σ) (C' : NClause σ) :
    NClause.ground θ (supConclusion c r D' L C') = NClause.ground θ (supConclusion c r D' L []) + NClause.ground θ C' := by
  simp only [supConclusion, NClause.ground_cons, NClause.ground_append, NClause.ground_nil, add_zero,
    Multiset.cons_add]

omit [LinearOrder (GroundTerm σ)] in
theorem rename_selected {π : σ.vars → σ.vars} {C : NClause σ} {K : NLit σ} (hK : K ∈ C) :
    K.subst (fun v => .var (π v)) ∈ C.rename π :=
  List.mem_map_of_mem hK

theorem ground_rename_lit (θ g : Grounding σ) (π : σ.vars → σ.vars) (hθ : ∀ v, θ (π v) = g v) (K : NLit σ) :
    (K.subst (fun v => .var (π v))).ground θ = K.ground g := by
  refine (NLit.ground_subst θ (fun v => .var (π v)) K).trans ?_
  congr 1
  funext v
  exact hθ v

theorem ground_rename_clause (θ g : Grounding σ) (π : σ.vars → σ.vars) (hθ : ∀ v, θ (π v) = g v) (C : NClause σ) :
    NClause.ground θ (C.rename π) = NClause.ground g C := by
  rw [NClause.ground_rename]
  exact congrArg (NClause.ground · C) (funext hθ)

omit [LinearOrder (GroundTerm σ)] in
theorem subst_rename_id (K : NLit σ) : K.subst (fun v => .var (id v)) = K := by
  have h : NClause.rename id [K] = [K] := NClause.rename_id [K]
  simpa [NClause.rename, NClause.subst] using h

variable [GroundSimplification σ] [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- **The lifting theorem with selection**: the ground instances of a set saturated with selection are
saturated in the ground calculus with the induced selection. -/
theorem NSelSaturated.selSaturated (ord : GroundedOrder σ) (supply : VariableSupply σ) (Sel : NSel σ)
    {N : Set (NClause σ)} (saturated : NSelSaturated ord.toStableOrder Sel N) :
    SelSaturated (inducedSel Sel N) (groundInstances N) := by
  intro side main concl inference sides mainIn
  obtain ⟨C, CN, θC, hC, selC⟩ := inducedSel_spec Sel mainIn
  -- a binary inference, unselected: the library's lifting, with both clauses selecting nothing
  have binary : ∀ {D₀ : Clause (GroundTerm σ)}, side = some D₀ → Inference side main concl →
      (inducedSel Sel N).sel D₀ = none → (inducedSel Sel N).sel main = none →
      SelInference (inducedSel Sel N) side main concl → RedundantInference (groundInstances N) main concl := by
    intro D₀ hside plain sideFree mainFree selInf
    obtain ⟨D, DN, θD, hD, selD⟩ := inducedSel_spec Sel (sides D₀ (by rw [hside]; rfl))
    have hSelD : Sel.sel D = none := by
      rw [sideFree] at selD; exact Option.map_eq_none_iff.mp selD.symm
    have hSelC : Sel.sel C = none := by
      rw [mainFree] at selC; exact Option.map_eq_none_iff.mp selC.symm
    obtain ⟨π₁, π₂, inj₁, inj₂, apart⟩ := supply
    obtain ⟨θ, onD, onC⟩ := standardize inj₁ inj₂ apart θD θC
    have groundD : NClause.ground θ (D.rename π₁) = D₀ := (ground_rename_clause θ θD π₁ onD D).trans hD
    have groundC : NClause.ground θ (C.rename π₂) = main := (ground_rename_clause θ θC π₂ onC C).trans hC
    rcases lift_binary ord θ plain (by rw [hside, groundD]) groundC.symm with lifts | overlap
    · refine lifts.elim fun lift => ?_
      have ι := NSelInference.sup lift.D' lift.C' lift.L lift.c lift.u lift.l lift.r lift.μ false lift.at_position
        lift.principal (supCondSel_of_supConditions ord.toStableOrder false lift.conditions)
      have copies : SelCopies Sel N (some (posLit lift.l lift.r :: lift.D')) (lift.L :: lift.C') false :=
        ⟨C, CN, π₂, inj₂, lift.main_reorient, fun h => absurd h (by decide), fun _ => hSelC,
          fun X member => by
            rw [Option.mem_def, Option.some.injEq] at member
            subst member
            exact ⟨D, DN, π₁, inj₁, apart, lift.side_reorient, hSelD⟩⟩
      have sideSame : NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')) = D₀ := by
        rw [NClause.ground_subst, lift.factors, lift.side_reorient.ground θ, groundD]
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: lift.C')) = main := by
        rw [NClause.ground_subst, lift.factors, lift.main_reorient.ground θ, groundC]
      have conclSame : NClause.ground lift.ν ((supConclusion lift.c lift.r lift.D' lift.L lift.C').subst lift.μ) =
          concl := by
        rw [NClause.ground_subst, lift.factors]
        exact lift.conclusion
      have red := saturated _ _ _ _ _ ι copies lift.ν (by
        show SelInference _ (some (NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')))) _ _
        rw [sideSame, mainSame, conclSame, ← hside]
        exact selInf)
      rwa [mainSame, conclSame] at red
    · have red := overlap (groundInstances N) (by rw [groundD]; exact sides D₀ (by rw [hside]; rfl))
        (fun θ' => by
          rw [NClause.ground_rename]
          exact ground_mem_groundInstances CN _)
      rwa [groundC] at red
  -- a unary inference, unselected
  have unary : side = none → Inference side main concl → (inducedSel Sel N).sel main = none →
      SelInference (inducedSel Sel N) side main concl → RedundantInference (groundInstances N) main concl := by
    intro hside plain mainFree selInf
    have hSelC : Sel.sel C = none := by
      rw [mainFree] at selC; exact Option.map_eq_none_iff.mp selC.symm
    rcases lift_unary ord θC plain hside hC.symm with lifts | lifts
    · refine lifts.elim fun lift => ?_
      have ι := NSelInference.eqRes (ord := ord.toStableOrder) lift.L lift.C' lift.μ false lift.principal
        lift.conditions.1 fun _ => lift.conditions.2
      have copies : SelCopies Sel N none (lift.L :: lift.C') false :=
        ⟨C, CN, id, Function.injective_id, by rw [NClause.rename_id]; exact lift.main_reorient,
          fun h => absurd h (by decide), fun _ => hSelC, fun _ h => by cases h⟩
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: lift.C')) = main := by
        rw [NClause.ground_subst, lift.factors]
        exact (lift.main_reorient.ground θC).trans hC
      have conclSame : NClause.ground lift.ν (lift.C'.subst lift.μ) = concl := by
        rw [NClause.ground_subst, lift.factors]
        exact lift.conclusion
      have red := saturated _ _ _ _ _ ι copies lift.ν (by
        show SelInference _ none _ _
        rw [mainSame, conclSame, ← hside]
        exact selInf)
      rwa [mainSame, conclSame] at red
    · refine lifts.elim fun lift => ?_
      have ι := NSelInference.eqFact (ord := ord.toStableOrder) lift.L lift.L' lift.C' lift.μ lift.principal
        lift.conditions
      have copies : SelCopies Sel N none (lift.L :: lift.L' :: lift.C') false :=
        ⟨C, CN, id, Function.injective_id, by rw [NClause.rename_id]; exact lift.main_reorient,
          fun h => absurd h (by decide), fun _ => hSelC, fun _ h => by cases h⟩
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: lift.L' :: lift.C')) = main := by
        rw [NClause.ground_subst, lift.factors]
        exact (lift.main_reorient.ground θC).trans hC
      have conclSame : NClause.ground lift.ν ((eqFactConclusion lift.L lift.L' lift.C').subst lift.μ) = concl := by
        rw [NClause.ground_subst, lift.factors]
        exact lift.conclusion
      have red := saturated _ _ _ _ _ ι copies lift.ν (by
        show SelInference _ none _ _
        rw [mainSame, conclSame, ← hside]
        exact selInf)
      rwa [mainSame, conclSame] at red
  cases inference with
  | @posSup l r D₀ Cg L c decreasing sideFree sideMax positive larger strict mainFree mainMax smaller =>
    exact binary rfl (.posSup D₀ Cg L c decreasing sideMax positive larger strict mainMax smaller) sideFree mainFree
      (.posSup D₀ Cg L c decreasing sideFree sideMax positive larger strict mainFree mainMax smaller)
  | eqFact Cg L L' positive positive' same strict mainFree mainMax =>
    exact unary rfl (.eqFact Cg L L' positive positive' same strict mainMax) mainFree
      (.eqFact Cg L L' positive positive' same strict mainFree mainMax)
  | @negSup l r D₀ Cg L c decreasing sideFree sideMax negative larger strict eligible =>
    rcases eligible with picked | ⟨mainFree, mainMax⟩
    · -- the selected literal: lift the clause that holds only it
      rw [picked] at selC
      obtain ⟨K, hK, groundK⟩ := Option.map_eq_some_iff.mp selC.symm
      obtain ⟨D, DN, θD, hD, selD⟩ := inducedSel_spec Sel (sides _ rfl)
      have hSelD : Sel.sel D = none := by
        rw [sideFree] at selD; exact Option.map_eq_none_iff.mp selD.symm
      obtain ⟨π₁, π₂, inj₁, inj₂, apart⟩ := supply
      obtain ⟨θ, onD, onC⟩ := standardize inj₁ inj₂ apart θD θC
      have groundD : NClause.ground θ (D.rename π₁) = Lit.pos l r decreasing.le ::ₘ D₀ :=
        (ground_rename_clause θ θD π₁ onD D).trans hD
      have groundC : NClause.ground θ (C.rename π₂) = L ::ₘ Cg := (ground_rename_clause θ θC π₂ onC C).trans hC
      obtain ⟨s, t, split⟩ := List.append_of_mem (rename_selected (π := π₂) (Sel.mem hK))
      have groundK' : (K.subst fun v => .var (π₂ v)).ground θ = L := (ground_rename_lit θ θC π₂ onC K).trans groundK
      have rest : NClause.ground θ (s ++ t) = Cg := by
        have := groundC
        rw [split, NClause.ground_middle, groundK'] at this
        exact (Multiset.cons_inj_right L).mp this
      have smaller : Lit.pos l r decreasing.le < L :=
        Lit.pos_lt_of_negative negative ((c.le_fill l).trans_eq larger.symm)
      have single : L ::ₘ (0 : Clause (GroundTerm σ)) = NClause.ground θ [K.subst fun v => .var (π₂ v)] := by
        rw [NClause.ground_cons, groundK', NClause.ground_nil]
      rcases lift_sup_core ord θ (C := 0) decreasing sideMax larger strict smaller
          (fun _ M member => absurd member (Multiset.notMem_zero M))
          (fun positive => absurd (negative.symm.trans positive) (by decide)) groundD.symm single with lifts | overlap
      · refine lifts.elim fun lift => ?_
        obtain ⟨L₁, hL₁, choice⟩ := reorient_single lift.main_reorient
        have hLsame : lift.L = L₁ := (List.cons.inj hL₁).1
        have hCnil : lift.C' = [] := (List.cons.inj hL₁).2
        have negL : lift.L.negative = true := by
          rw [hLsame]
          rcases choice with h | h <;> rw [h] <;> simpa [NLit.subst, NLit.flip] using Sel.negative hK
        have conditions : supConditions ord.toStableOrder lift.u lift.l lift.r lift.D' lift.L [] lift.μ := by
          have := lift.conditions; rwa [hCnil] at this
        have ι := NSelInference.sup lift.D' (s ++ t) lift.L lift.c lift.u lift.l lift.r lift.μ true lift.at_position
          lift.principal (supCondSel_of_single ord.toStableOrder (s ++ t) conditions negL)
        have copies : SelCopies Sel N (some (posLit lift.l lift.r :: lift.D')) (lift.L :: (s ++ t)) true :=
          ⟨C, CN, π₂, inj₂, by rw [split]; exact Reorient.middle (hLsame ▸ choice) s t,
            fun _ => ⟨K, hK, lift.L, s ++ t, rfl, hLsame ▸ choice⟩, fun h => absurd h (by decide),
            fun X member => by
              rw [Option.mem_def, Option.some.injEq] at member
              subst member
              exact ⟨D, DN, π₁, inj₁, apart, lift.side_reorient, hSelD⟩⟩
        have groundL : lift.L.ground θ = L := by
          rw [hLsame]; exact (NLit.ground_of_choice choice).trans groundK'
        have sideSame : NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')) =
            Lit.pos l r decreasing.le ::ₘ D₀ := by
          rw [NClause.ground_subst, lift.factors, lift.side_reorient.ground θ, groundD]
        have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: (s ++ t))) = L ::ₘ Cg := by
          rw [NClause.ground_subst, lift.factors, NClause.ground_cons, groundL, rest]
        have conclSingle : NClause.ground θ (supConclusion lift.c lift.r lift.D' lift.L []) =
            Lit.make L.negative (c.fill r) L.rhs ::ₘ (D₀ + 0) := by
          have := lift.conclusion; rwa [hCnil] at this
        have conclSame : NClause.ground lift.ν ((supConclusion lift.c lift.r lift.D' lift.L (s ++ t)).subst lift.μ) =
            Lit.make true (c.fill r) L.rhs ::ₘ (D₀ + Cg) := by
          rw [NClause.ground_subst, lift.factors, ground_supConclusion, conclSingle, rest, negative, add_zero,
            Multiset.cons_add]
        have red := saturated _ _ _ _ _ ι copies lift.ν (by
          show SelInference _ (some (NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')))) _ _
          rw [sideSame, mainSame, conclSame]
          exact .negSup D₀ Cg L c decreasing sideFree sideMax negative larger strict (Or.inl picked))
        rwa [mainSame, conclSame] at red
      · obtain ⟨l', r', D', s₀, t₀, Lv, M, c', x, d, dec', sideEq', single', choice', below, atVar, atX, concl'⟩ :=
          overlap
        have hs₀ : s₀ = [] := by
          rcases s₀ with _ | ⟨a, s₀⟩
          · rfl
          · simp at single'
        subst hs₀
        have hM : [K.subst fun v => .var (π₂ v)] = [M] ++ t₀ := single'
        obtain ⟨hKM, ht₀⟩ := List.cons.inj hM
        subst ht₀
        have full : AtVariable θ (D.rename π₁) (C.rename π₂)
            (Lit.make Lv.negative ((groundCtx θ c').fill (d.fill r')) (θ.groundTerm Lv.rhs) ::ₘ (D' + Cg)) :=
          ⟨l', r', D', s, t, Lv, M, c', x, d, dec', sideEq', by rw [split, hKM], choice', below, atVar, atX, by
            rw [rest]⟩
        have hE : Lit.make true (c.fill r) L.rhs ::ₘ (D₀ + Cg) =
            Lit.make Lv.negative ((groundCtx θ c').fill (d.fill r')) (θ.groundTerm Lv.rhs) ::ₘ (D' + Cg) := by
          have h1 := congrArg (· + Cg) concl'
          simp only [List.nil_append, NClause.ground_nil, add_zero, Multiset.cons_add] at h1
          rw [negative] at h1
          exact h1
        have red := overlap_redundant full (S := groundInstances N) (by rw [groundD]; exact sides _ rfl)
          (fun θ' => by rw [NClause.ground_rename]; exact ground_mem_groundInstances CN _)
        rw [groundC, ← hE] at red
        exact red
    · exact binary rfl (.negSup D₀ Cg L c decreasing sideMax negative larger strict mainMax) sideFree mainFree
        (.negSup D₀ Cg L c decreasing sideFree sideMax negative larger strict (Or.inr ⟨mainFree, mainMax⟩))
  | eqRes _ L negative trivial eligible =>
    rcases eligible with picked | ⟨mainFree, mainMax⟩
    · rw [picked] at selC
      obtain ⟨K, hK, groundK⟩ := Option.map_eq_some_iff.mp selC.symm
      obtain ⟨s, t, split⟩ := List.append_of_mem (Sel.mem hK)
      have rest : NClause.ground θC (s ++ t) = concl := by
        have := hC
        rw [split, NClause.ground_middle, groundK] at this
        exact (Multiset.cons_inj_right L).mp this
      have single : L ::ₘ (0 : Clause (GroundTerm σ)) = NClause.ground θC [K] := by
        rw [NClause.ground_cons, groundK, NClause.ground_nil]
      obtain ⟨lift⟩ := lift_eqRes ord θC (0 : Clause (GroundTerm σ)) L negative trivial
        (fun M member => absurd member (Multiset.notMem_zero M)) single
      obtain ⟨L₁, hL₁, choice⟩ := reorient_single lift.main_reorient
      have hLsame : lift.L = L₁ := (List.cons.inj hL₁).1
      have negL : lift.L.negative = true := by
        rw [hLsame]
        rcases choice with h | h <;> rw [h] <;> simpa [NLit.flip] using Sel.negative hK
      have ι := NSelInference.eqRes (ord := ord.toStableOrder) lift.L (s ++ t) lift.μ true lift.principal negL
        fun h => absurd h (by decide)
      have copies : SelCopies Sel N none (lift.L :: (s ++ t)) true :=
        ⟨C, CN, id, Function.injective_id, by rw [NClause.rename_id, split]; exact Reorient.middle (hLsame ▸ choice) s t,
          fun _ => ⟨K, hK, lift.L, s ++ t, rfl, by rw [subst_rename_id]; exact hLsame ▸ choice⟩,
          fun h => absurd h (by decide), fun _ h => by cases h⟩
      have groundL : lift.L.ground θC = L := by
        rw [hLsame]; exact (NLit.ground_of_choice choice).trans groundK
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: (s ++ t))) = L ::ₘ concl := by
        rw [NClause.ground_subst, lift.factors, NClause.ground_cons, groundL, rest]
      have conclSame : NClause.ground lift.ν (NClause.subst lift.μ (s ++ t)) = concl := by
        rw [NClause.ground_subst, lift.factors, rest]
      have red := saturated _ _ _ _ _ ι copies lift.ν (by
        show SelInference _ none _ _
        rw [mainSame, conclSame]
        exact .eqRes concl L negative trivial (Or.inl picked))
      rwa [mainSame, conclSame] at red
    · exact unary rfl (.eqRes concl L negative trivial mainMax) mainFree
        (.eqRes concl L negative trivial (Or.inr ⟨mainFree, mainMax⟩))

end Lifting

/-! ## Runs with selection -/

section Runs

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} (Sg : FiniteSig σ) [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols]

theorem selSaturated_instances [LinearOrder (GroundTerm σ)] [GroundSimplification σ] (ord : GroundedOrder σ)
    (supply : VariableSupply σ) (Sel : NSel σ) {N : List (NClause σ)}
    (saturated : NSelSaturated ord.toStableOrder Sel {C | C ∈ N}) :
    SelSaturated (inducedSel Sel {C | C ∈ N}) (instances (fun _ => True) (N.map toV)) := by
  rw [← groundInstances_eq]
  exact saturated.selSaturated ord supply Sel

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem horn_instances [LinearOrder (GroundTerm σ)] {N : List (NClause σ)}
    (horn : ∀ C ∈ N, (C.filter fun L => L.negative = false).length ≤ 1) :
    ∀ D ∈ instances (fun _ => True) (N.map toV), (D.filter fun L => L.negative = false).card ≤ 1 := by
  intro D hD
  rw [← groundInstances_eq] at hD
  obtain ⟨C, hC, θ, rfl⟩ := hD
  unfold NClause.ground
  rw [Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map]
  refine le_trans (le_of_eq ?_) (horn C hC)
  congr 2

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem picks_instances [LinearOrder (GroundTerm σ)] (Sel : NSel σ) {N : List (NClause σ)}
    (picks : ∀ C ∈ N, (∃ L ∈ C, L.negative = true) → Sel.sel C ≠ none) :
    ∀ D ∈ instances (fun _ => True) (N.map toV), (∃ L ∈ D, L.negative = true) →
      (inducedSel Sel {C | C ∈ N}).sel D ≠ none := by
  intro D hD hneg
  rw [← groundInstances_eq] at hD
  obtain ⟨C, hC, θ, hCθ, selC⟩ := inducedSel_spec Sel hD
  obtain ⟨L, hL, hLneg⟩ := hneg
  rw [← hCθ] at hL
  obtain ⟨K, hK, rfl⟩ := NClause.exists_of_mem_ground hL
  have hsel : Sel.sel C ≠ none := picks C hC ⟨K, hK, (NLit.ground_negative θ K).symm.trans hLneg⟩
  rw [selC]
  intro h
  exact hsel (Option.map_eq_none_iff.mp h)

/-- **No run with negative selection finishes on Horn clauses** without a computable model: for every linked
order whose ground comparison is primitive recursive and every selection that picks a negative literal in every
clause that has one, no finite set of Horn clauses saturated in the non-ground calculus with that selection
lacks the empty clause. -/
theorem no_run_negative [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ]
    (ord : GroundedOrder σ) (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b)
    (supply : VariableSupply σ) (d : GroundTerm σ) (Sel : NSel σ) {N : List (NClause σ)}
    (horn : ∀ C ∈ N, (C.filter fun L => L.negative = false).length ≤ 1)
    (picks : ∀ C ∈ N, (∃ L ∈ C, L.negative = true) → Sel.sel C ≠ none)
    (hno : NoComputableModel Sg (fun _ => True) (N.map toV)) :
    ¬ (NSelSaturated ord.toStableOrder Sel {C | C ∈ N} ∧ [] ∉ N) := by
  rintro ⟨saturated, noEmpty⟩
  exact no_saturation_negative Sg (P := fun _ => True) (d := d) (S := inducedSel Sel {C | C ∈ N}) hlt
    (primrecPred_true Sg) trivial (horn_instances horn) (picks_instances Sel picks) hno
    ⟨selSaturated_instances ord supply Sel saturated, empty_not_mem noEmpty⟩

/-- **A finished run with selection has a missing variable**, on an input without a computable model, for every
linked order whose ground comparison is primitive recursive, when absence of selection in the induced
selection is decided primitive recursively. -/
theorem no_run_noMissing_sel [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ]
    (ord : GroundedOrder σ) (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b)
    (supply : VariableSupply σ) (d : GroundTerm σ) (Sel : NSel σ) {N : List (NClause σ)} {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ (inducedSel Sel {C | C ∈ N}).sel (clauseOf D) = none)
    (hselp : letI := Sg.primcodable; Primrec sel) (hno : NoComputableModel Sg (fun _ => True) (N.map toV))
    (saturated : NSelSaturated ord.toStableOrder Sel {C | C ∈ N}) (noEmpty : [] ∉ N) :
    ¬ NoMissing (fun _ => True) (inducedSel Sel {C | C ∈ N}) (N.map toV) :=
  no_saturation_noMissing Sg (d := d) hlt (primrecPred_true Sg) trivial hsel hselp hno
    (selSaturated_instances ord supply Sel saturated) (empty_not_mem noEmpty)

/-- **No run with a Knuth–Bendix order finishes**, with any selection whose induced absence of selection is
decided primitive recursively, on an input without a computable model. -/
theorem no_run_kbo_sel (κ : KBOParams σ) (supply : VariableSupply σ) (d : GroundTerm σ) (Sel : NSel σ)
    {N : List (NClause σ)} {sel : List (Trip σ) → Bool}
    (hsel : letI := κ.order; ∀ D, sel D = true ↔ (inducedSel Sel {C | C ∈ N}).sel (clauseOf D) = none)
    (hselp : letI := Sg.primcodable; Primrec sel)
    (hno : letI := κ.order
      letI : WellFoundedLT (GroundTerm σ) := κ.order_wellFounded
      letI : GroundSimplification σ := κ.order_simplification
      NoComputableModel Sg (fun _ => True) (N.map toV)) :
    letI := κ.order
    ¬ (NSelSaturated κ.grounded.toStableOrder Sel {C | C ∈ N} ∧ [] ∉ N) := by
  let _ := κ.order
  let _ : WellFoundedLT (GroundTerm σ) := κ.order_wellFounded
  let _ : GroundSimplification σ := κ.order_simplification
  rintro ⟨saturated, noEmpty⟩
  exact no_saturation_kbo Sg (P := fun _ => True) (d := d) κ (fun _ _ => Iff.rfl) (primrecPred_true Sg) trivial hsel
    hselp hno ⟨selSaturated_instances κ.grounded supply Sel saturated, empty_not_mem noEmpty⟩

end Runs

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.NSelSaturated.selSaturated
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_run_negative
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_run_kbo_sel
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_run_noMissing_sel
