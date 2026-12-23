module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedSearchCodes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProviderCodes

/-!
# Uniform access to the actual lists of inferred answers

The decoder schedule and the assignment schedule give independent
listings of the same proof objects. The assignment schedule is the
one used by the search for authored inferences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL
open EngineCoded.Schematic (TuplesComputable)
open EngineCoded.Schematic.Uniform
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

variable {ι β : Type} [Coded ι] [Coded β]

theorem search_computable {f : ι → Family} (guard : GateComputable fun i => (f i).gate)
    (rs : CodeComputable fun i => table (f i)) {offers : ι → Family.Offers}
    (propose : CodeComputable₂ offers) {q : ∀ i, (f i).Question}
    (target : CodeComputable fun i => goal (f i) (q i)) :
    CodeComputable fun z : Nat × ι => (f z.2).search (offers z.2) z.1 (q z.2) :=
  ((Search.solve_computable guard propose).comp (pair fst
    (pair snd (pair (rs.comp snd) (target.comp snd))))).of_eq fun _ => Search.solve_eq ..

variable {family : ι → Steps}
    (env : TuplesComputable fun i => (family i).env)
    (object : CodeComputable fun i => Conversion.dataOf (family i).language)
    (mode : CodeComputable fun i => policy (family i).mode)
    (rules : CodeComputable fun i => table ((family i).atBound 0))
    {question : ∀ i, β → (family i).system.Judgment}
    (asked : CodeComputable fun z : ι × β => goal ((family z.1).atBound 0) (question z.1 z.2))

include env object mode rules asked

theorem trials_computable :
    CodeComputable fun z : Nat × ι × β => (family z.2.1).trials z.1 (question z.2.1 z.2.2) := by
  have query := pair (pair (fst.comp (snd (α := Nat) (β := ι × β))) fst)
    (pair (rules.comp (fst.comp snd)) (asked.comp snd))
  have solve := Search.solve_computable (stages env object mode)
    (offers := fun z => proposals z.2) (assignments_computable.comp (snd.comp fst))
  exact (solve.comp (pair fst query)).of_eq fun z =>
    Search.solve_eq ((family z.2.1).atBound z.1) (proposals z.1) z.1 (question z.2.1 z.2.2)

theorem succeeds_computable :
    CodeComputable fun z : Nat × ι × β => (family z.2.1).succeeds z.1 (question z.2.1 z.2.2) := by
  refine (nat_lt (const 0) (list_length (trials_computable env object mode rules asked))).of_eq ?_
  intro z
  unfold Steps.succeeds
  cases (family z.2.1).trials z.1 (question z.2.1 z.2.2) <;> rfl

theorem search_enumerates :
    EnumerableOnCodes fun i b => Provable (family i) (question i b) :=
  enumerable_of_test (test := fun n z => (family z.1).succeeds n (question z.1 z.2))
    (succeeds_computable env object mode rules asked)
    fun i b => ((family i).semidecision (question i b)).symm

variable (names : CodeComputable fun i => labels ((family i).atBound 0))

include names in
theorem trial_rows :
    CodeComputable fun z : Nat × ι × β =>
      ((family z.2.1).atBound z.1).rows ((family z.2.1).trials z.1 (question z.2.1 z.2.2)) :=
  (rows_computable (f := fun z : ι × Nat => (family z.1).atBound z.2)
    (stages env object mode) (rules.comp fst) (names.comp fst)).comp
      (pair (pair (fst.comp snd) fst) (trials_computable env object mode rules asked))

include names in
theorem trial_provider :
    TuplesComputable fun z : Nat × ι × β =>
      ((family z.2.1).atBound z.1).provider ((family z.2.1).trials z.1 (question z.2.1 z.2.2)) :=
  (provider_computable (f := fun z : ι × Nat => (family z.1).atBound z.2)
    (stages env object mode) (rules.comp fst) (names.comp fst)).comp
      (pair (pair (pair (fst.comp (snd.comp fst)) (fst.comp fst))
        ((trials_computable env object mode rules asked).comp fst)) snd)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
