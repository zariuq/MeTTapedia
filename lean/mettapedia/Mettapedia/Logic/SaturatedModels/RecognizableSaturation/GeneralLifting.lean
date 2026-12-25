module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralSeparations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionLiftingCompleteness

/-!
# From a finished run without selection to the separations

A prover's final set is a finite set `N` of clauses with variables, saturated in the non-ground calculus up
to redundancy (`NSaturated`, the inferences of `SuperpositionFiring`). The library lifts this to the ground
instances: they are saturated in the ground calculus (`NSaturated.saturated`), which is the calculus with
selection when nothing is selected (`selSaturated_none`). The ground instances of `N` are the instances,
with values in all ground terms, of the same clauses written as clauses with variables (`groundInstances_eq`).

So for a run **without selection**, on an input whose instances have no computable model:
* with a Knuth–Bendix order (the library's non-ground one, linked to the ground one) no saturation without
  the empty clause is reached (`no_run_kbo`);
* with any linked order whose ground comparison is primitive recursive, a saturated set without the empty
  clause has a clause and a grounding at which the larger side of a positive literal misses a variable of the
  clause (`no_run_noMissing`).

With selection, the corresponding lifting is not formalized here.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term Grounding)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

universe u v

/-! ## Non-ground clauses as clauses with variables -/

section Clauses

variable {σ : LPSignature.{u, u, v, u}}

/-- A non-ground clause as a clause with variables. -/
def toV (C : NClause σ) : VClause σ := C.map fun L => (L.negative, L.lhs, L.rhs)

theorem groundTerm_eq_termInst (θ : Grounding σ) (t : Term σ) : θ.groundTerm t = termInst θ t := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f ts ih =>
    simp only [Grounding.groundTerm, termInst]
    congr 1
    funext i
    exact ih i

variable [LinearOrder (GroundTerm σ)]

theorem inst_toV (θ : Grounding σ) (C : NClause σ) : VClause.inst θ (toV C) = NClause.ground θ C := by
  unfold VClause.inst toV NClause.ground
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro L _
  simp only [Function.comp, NLit.ground, groundTerm_eq_termInst]

/-- **The ground instances of a list of non-ground clauses are the instances of its translation**, with
values in all ground terms. -/
theorem groundInstances_eq (N : List (NClause σ)) :
    groundInstances {C | C ∈ N} = instances (fun _ => True) (N.map toV) := by
  ext D
  constructor
  · rintro ⟨C, hC, θ, rfl⟩
    exact ⟨toV C, List.mem_map.mpr ⟨C, hC, rfl⟩, θ, fun _ => trivial, (inst_toV θ C).symm⟩
  · rintro ⟨C', hC', θ, -, rfl⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    exact ⟨C, hC, θ, (inst_toV θ C).symm⟩

theorem empty_not_mem {N : List (NClause σ)} (noEmpty : [] ∉ N) :
    (0 : Clause (GroundTerm σ)) ∉ instances (fun _ => True) (N.map toV) := by
  rw [← groundInstances_eq]
  rintro ⟨C, hC, θ, h⟩
  exact noEmpty ((NClause.ground_eq_zero_iff θ C).mp h ▸ hC)

end Clauses

/-! ## Monotonicity of the hypothesis -/

section Mono

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} (Sg : FiniteSig σ) [LinearOrder (GroundTerm σ)]
  [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars]

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
/-- **More values, fewer models**: if the instances with values in `P` have no computable model, neither
have those with values in a larger `Q`. -/
theorem NoComputableModel.mono {P Q : GroundTerm σ → Prop} (hPQ : ∀ t, P t → Q t) {F : List (VClause σ)}
    (h : NoComputableModel Sg P F) : NoComputableModel Sg Q F := fun I hI =>
  h I fun C ⟨C', hC', θ, hθ, e⟩ => hI C ⟨C', hC', θ, fun x => hPQ _ (hθ x), e⟩

end Mono

/-! ## Runs without selection -/

section Runs

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} (Sg : FiniteSig σ) [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols]

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem primrecPred_true : letI := Sg.primcodable; PrimrecPred fun _ : GroundTerm σ => True := by
  let _ := Sg.primcodable
  exact ⟨inferInstance, (Primrec.const true).of_eq fun _ => by simp⟩

/-- **No run with a Knuth–Bendix order and without selection finishes** on an input whose instances have
no computable model: no finite set of clauses saturated in the non-ground calculus with the library's
Knuth–Bendix order lacks the empty clause. -/
theorem no_run_kbo (κ : KBOParams σ) (supply : VariableSupply σ) (d : GroundTerm σ) {N : List (NClause σ)}
    (hno : letI := κ.order
      letI : WellFoundedLT (GroundTerm σ) := κ.order_wellFounded
      letI : GroundSimplification σ := κ.order_simplification
      NoComputableModel Sg (fun _ => True) (N.map toV)) :
    letI := κ.order
    ¬ (NSaturated κ.grounded.toStableOrder {C | C ∈ N} ∧ [] ∉ N) := by
  let _ := κ.order
  let _ : WellFoundedLT (GroundTerm σ) := κ.order_wellFounded
  let _ : GroundSimplification σ := κ.order_simplification
  rintro ⟨saturated, noEmpty⟩
  have hsat : SelSaturated (Selection.none (GroundTerm σ)) (instances (fun _ => True) (N.map toV)) := by
    rw [← groundInstances_eq]
    exact selSaturated_none (saturated.saturated κ.grounded supply)
  exact no_saturation_kbo Sg (P := fun _ => True) (d := d) κ (fun _ _ => Iff.rfl) (primrecPred_true Sg) trivial
    (sel := fun _ => true) (fun _ => by simp [Selection.none]) (by let _ := Sg.primcodable; exact Primrec.const true) hno ⟨hsat, empty_not_mem noEmpty⟩

/-- **A finished run without selection has a missing variable**, on an input whose instances have no
computable model, for every linked order whose ground comparison is primitive recursive: some clause of
the final set has a grounding at which the larger side of a positive literal misses a variable of the
clause. -/
theorem no_run_noMissing [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ]
    (ord : GroundedOrder σ) (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b)
    (supply : VariableSupply σ) (d : GroundTerm σ) {N : List (NClause σ)}
    (hno : NoComputableModel Sg (fun _ => True) (N.map toV))
    (saturated : NSaturated ord.toStableOrder {C | C ∈ N}) (noEmpty : [] ∉ N) :
    ¬ NoMissing (fun _ => True) (Selection.none (GroundTerm σ)) (N.map toV) := by
  have hsat : SelSaturated (Selection.none (GroundTerm σ)) (instances (fun _ => True) (N.map toV)) := by
    rw [← groundInstances_eq]
    exact selSaturated_none (saturated.saturated ord supply)
  exact no_saturation_noMissing Sg (d := d) hlt (primrecPred_true Sg) trivial (sel := fun _ => true)
    (fun _ => by simp [Selection.none]) (by let _ := Sg.primcodable; exact Primrec.const true) hno hsat (empty_not_mem noEmpty)

end Runs

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_run_kbo
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_run_noMissing
