module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CandidateInstances
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedInstances
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedSaturation

/-!
# Saturation under an order with finitely many smaller terms

Take any order on the clocked ground terms for which the calculus is complete (linear,
well-founded, a simplification order), with a list of the terms at or below each term, and a finite
set `F` of clauses with variables whose data instances imply the clocked theory of the universal
machine (`hF`). If those instances were saturated for some selection and did not contain the empty
clause, their candidate model would be a model of the theory, and its answer to `sep(t)` would be
`answer below S F t`: a comparison of two entries of one run of `evaluate` over finite lists
(`answer_iff`).

`no_saturation`: if `answer below S F` is computable, no such saturated set exists. A Knuth–Bendix
order with positive weights has finitely many terms below each term, so a finished run with it would
give such a set.

The computability of `answer` is a hypothesis here. It is a first-order function of the lists, the
order and the selection; deriving it from computable comparisons, a computable list of smaller terms
and a computable selection is not done in this file.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-- Membership in `Data` is decidable. -/
instance decData : (t : T) → Decidable (Data t)
  | .const c => inferInstanceAs (Decidable (c ≠ .tt))
  | .app f args =>
      have : ∀ i, Decidable (Data (args i)) := fun i => decData (args i)
      inferInstanceAs (Decidable (f ≠ .sep ∧ ∀ i, Data (args i)))

theorem data_L : Data L := by show Con.l ≠ Con.tt; decide

section Order

/- The statements below are about every order for which the calculus is complete, not about the
order of the recorded run, which is an instance of the same class. The order is therefore a
hypothesis, although one instance exists globally. -/
set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

/-- The answer of the candidate model to `sep(t)`: one run over the terms at or below the larger of
`sep(t)` and the truth constant. -/
def answer (below : T → List T) (S : Selection T) (F : List (VClause sig)) (t : BTree) : Prop :=
  look (evaluate (below (max (Sp (emb t)) Tt))
      (cutList Data F S (max (Sp (emb t)) Tt) (below (max (Sp (emb t)) Tt)) L)).1 (Sp (emb t)) =
    look (evaluate (below (max (Sp (emb t)) Tt))
      (cutList Data F S (max (Sp (emb t)) Tt) (below (max (Sp (emb t)) Tt)) L)).1 Tt

/-- **The computed answer is the answer of the candidate model.** -/
theorem answer_iff (below : T → List T) (sorted : ∀ m, (below m).Pairwise (· < ·))
    (hall : ∀ m u, u ∈ below m ↔ u ≤ m) (S : Selection T) (F : List (VClause sig)) (t : BTree) :
    (quotient (candidateModel (free S (instances Data F)))).sep
        (term (quotient (candidateModel (free S (instances Data F)))) t) ↔ answer below S F t := by
  rw [quotient_term]
  exact instances_joins_iff (sorted _) (hall _) data_L (le_max_left _ _) (le_max_right _ _)

/-- **No saturation with finitely many smaller terms**: if the answers are computable, the data
instances of `F` are not saturated, or contain the empty clause. -/
theorem no_saturation (below : T → List T) (sorted : ∀ m, (below m).Pairwise (· < ·))
    (hall : ∀ m u, u ∈ below m ↔ u ≤ m) (S : Selection T) (F : List (VClause sig))
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I))
    (hcomp : ComputablePred (answer below S F)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) := by
  rintro ⟨saturated, noEmpty⟩
  have theory := hF (candidateModel (free S (instances Data F))) (instances_model saturated noEmpty)
  obtain ⟨q, hq, hno⟩ := machine_no_computable_answers
  apply hno _ ((models_iff _).mpr theory)
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hcomp
  refine ComputablePred.computable_iff.mpr ⟨_, hf.comp hq.to_comp, ?_⟩
  funext e
  rw [← congrFun hfe (q e)]
  exact propext (answer_iff below sorted hall S F (q e))

end Order

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.answer_iff
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation
