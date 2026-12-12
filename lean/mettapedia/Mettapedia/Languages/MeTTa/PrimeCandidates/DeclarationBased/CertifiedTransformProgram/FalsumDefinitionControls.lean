module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CertifiedTransformProgram.Qualification
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SetProfile.FalsumConservativity

import all Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CertifiedTransformProgram.Qualification
import all Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SetProfile.FalsumConservativity
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# The HOTG and qualification controls with `Falsum` defined

The definition `Falsum := ∀p. p` is conservative for sequents that do not
mention `Falsum` (`SetProfile.falsum_definition_conservative`), and for
conversion articles between such terms (`SetProfile.falsum_conversion_conservative`).
Each negative control below is derived from its version modulo the equations of
`add` and `pow` through that theorem; none mentions `Falsum`.

* `HOTGConsumer.closure_needed_defined`: without closure of the universe under
  power sets, membership of a set in its universe does not prove the HOTG step;
* `Qualification.induction_cannot_be_dropped_defined`,
  `Qualification.universe_closure_stays_an_assumption_defined`,
  `Qualification.proof_search_wrong_conclusion_defined` and
  `Qualification.proof_search_altered_equation_defined`: the labeled
  proof-search controls.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CertifiedTransformProgram

open Mettapedia.Logic

namespace HOTGConsumer

/-- **Universe closure is needed, with `Falsum` defined**, from `closure_needed`. -/
theorem closure_needed_defined :
    ¬ Nonempty (HOL.ProofSyntaxModulo SetProfile.definedEquations [univMemAxiom]
      hotgStepStatement) :=
  fun proof => closure_needed ((SetProfile.falsum_definition_conservative
    (SetProfile.noFalsumHyps (by decide)) (SetProfile.noFalsum (by decide))).mp proof)

end HOTGConsumer

namespace Qualification

theorem induction_cannot_be_dropped_defined :
    Labeled .proofSearch
      (¬ Nonempty (HOL.ProofSyntaxModulo SetProfile.definedEquations
        [SetProfile.reflAxiom, SetProfile.substAxiom] SetProfile.zeroAddStatement)) :=
  ⟨fun proof => induction_cannot_be_dropped.established
    ((SetProfile.falsum_definition_conservative (SetProfile.noFalsumHyps (by decide))
      (SetProfile.noFalsum (by decide))).mp proof)⟩

theorem universe_closure_stays_an_assumption_defined :
    Labeled .proofSearch
      (¬ Nonempty (HOL.ProofSyntaxModulo SetProfile.definedEquations
        [HOTGConsumer.univMemAxiom] HOTGConsumer.hotgStepStatement)) :=
  ⟨fun proof => universe_closure_stays_an_assumption.established
    ((SetProfile.falsum_definition_conservative (SetProfile.noFalsumHyps (by decide))
      (SetProfile.noFalsum (by decide))).mp proof)⟩

theorem proof_search_wrong_conclusion_defined :
    Labeled .proofSearch
      (¬ Nonempty (HOL.ProofSyntaxModulo SetProfile.definedEquations
        SetProfile.zeroAddAssumptions SetProfile.Models.wrongStatement)) :=
  ⟨fun proof => proof_search_wrong_conclusion.established
    ((SetProfile.falsum_definition_conservative (SetProfile.noFalsumHyps (by decide))
      (SetProfile.noFalsum (by decide))).mp proof)⟩

theorem proof_search_altered_equation_defined :
    Labeled .proofSearch
      (¬ HOL.CoreConversion SetProfile.definedEquations (Γ := [SetProfile.numTy])
        (SetProfile.addT SetProfile.zeroT (SetProfile.sucT (.var .vz)))
        (SetProfile.sucT (SetProfile.sucT
          (SetProfile.addT SetProfile.zeroT (.var .vz))))) :=
  ⟨fun conversion => proof_search_altered_equation.established
    ((SetProfile.falsum_conversion_conservative (SetProfile.noFalsum (by decide))
      (SetProfile.noFalsum (by decide))).mp conversion)⟩

end Qualification

#print axioms HOTGConsumer.closure_needed_defined
#print axioms Qualification.induction_cannot_be_dropped_defined
#print axioms Qualification.universe_closure_stays_an_assumption_defined
#print axioms Qualification.proof_search_wrong_conclusion_defined
#print axioms Qualification.proof_search_altered_equation_defined

end Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.CertifiedTransformProgram

end
