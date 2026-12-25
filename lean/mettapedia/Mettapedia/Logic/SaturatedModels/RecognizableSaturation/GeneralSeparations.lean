module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralKBO
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralMissing

/-!
# Three separations, for every finite signature

Let the instances of a finite list `F` of clauses with variables (values in `P`) have **no model in
which equality of ground terms is decidable** (`NoComputableModel`), as for the clocked theory of a
universal machine. Then no saturation of them without the empty clause is reached

* under a Knuth–Bendix order, whatever the selection (`no_saturation_kbo`);
* with a selection that picks a negative literal in every clause that has one, if they are Horn
  clauses, for every order with a primitive recursive comparison (`no_saturation_negative`);
* without a missing variable, for every order with a primitive recursive comparison and every
  selection decided primitive recursively (`no_saturation_noMissing`).

Each follows from the computable candidate model of `GeneralKBO`, `GeneralUnits` and `GeneralMissing`:
the candidate model of a saturated set without the empty clause satisfies all its instances.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

universe u v

section Separations

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} (Sg : FiniteSig σ) [LinearOrder (GroundTerm σ)]
  [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars]

/-- **No computable model**: no congruence that satisfies all the instances has decidable equality. -/
def NoComputableModel (P : GroundTerm σ → Prop) (F : List (VClause σ)) : Prop :=
  ∀ I : Congruence σ, (∀ C ∈ instances P F, Models I.rel C) →
    letI := Sg.primcodable; ¬ ComputablePred fun p : GroundTerm σ × GroundTerm σ => I.rel p.1 p.2

variable {P : GroundTerm σ → Prop} [DecidablePred P] {d : GroundTerm σ} {S : Selection (GroundTerm σ)}
  {F : List (VClause σ)}

/-- **No run with a Knuth–Bendix order finishes**, whatever the selection, on an input without a
computable model. -/
theorem no_saturation_kbo (κ : KBOParams σ)
    (hκ : ∀ a b : GroundTerm σ, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b))
    (hP : letI := Sg.primcodable; PrimrecPred P) (hd : P d) {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : letI := Sg.primcodable; Primrec sel)
    (hno : NoComputableModel Sg P F) :
    ¬ (SelSaturated S (instances P F) ∧ (0 : Clause (GroundTerm σ)) ∉ instances P F) := by
  rintro ⟨saturated, noEmpty⟩
  exact hno (candidateModel (free S (instances P F))) (instances_model saturated noEmpty)
    (computable_candidate_kbo Sg κ hκ hP hd hsel hselp F)

/-- **No run with negative selection finishes on Horn clauses** without a computable model, for every
order with a primitive recursive comparison. -/
theorem no_saturation_negative (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b)
    (hP : letI := Sg.primcodable; PrimrecPred P) (hd : P d)
    (horn : ∀ C ∈ instances P F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances P F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (hno : NoComputableModel Sg P F) :
    ¬ (SelSaturated S (instances P F) ∧ (0 : Clause (GroundTerm σ)) ∉ instances P F) := by
  rintro ⟨saturated, noEmpty⟩
  exact hno (candidateModel (units P F)) (horn_negative_selection horn picks saturated noEmpty)
    (computable_units_finite Sg hlt hP hd horn picks saturated noEmpty)

/-- **A finished run on an input without a computable model has a missing variable**: for every order
with a primitive recursive comparison and every selection decided primitive recursively, some
instance without selection has a positive literal whose larger side misses a variable of the
clause. -/
theorem no_saturation_noMissing (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b)
    (hP : letI := Sg.primcodable; PrimrecPred P) (hd : P d) {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : letI := Sg.primcodable; Primrec sel)
    (hno : NoComputableModel Sg P F)
    (saturated : SelSaturated S (instances P F)) (noEmpty : (0 : Clause (GroundTerm σ)) ∉ instances P F) :
    ¬ NoMissing P S F := fun hnm =>
  hno (candidateModel (free S (instances P F))) (instances_model saturated noEmpty)
    (computable_noMissing_finite Sg hlt hP hd hsel hselp hnm)

end Separations

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_saturation_kbo
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_saturation_negative
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_saturation_noMissing
