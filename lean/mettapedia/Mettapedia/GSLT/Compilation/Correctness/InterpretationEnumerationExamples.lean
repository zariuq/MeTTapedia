module

public import Mettapedia.GSLT.Compilation.Correctness.InterpretationEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.ComparisonAndReplayExamples
public import Mettapedia.GSLT.Compilation.Correctness.AdmissibilityControls

/-!
# Finding interpretations with open proofs

The positive example composes two target operations and identifies two
caller parameters. A second candidate has a closed admissibility proof
but no derivation under the actual premise. No supply of proof graphs
can turn that candidate into a valid interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory

namespace Examples

open TheoryMaps.Controls.Doubling

def bits : Fin 2 ≃ Bool where
  toFun i := i == 1
  invFun | false => 0 | true => 1
  left_inv := by decide
  right_inv := by decide

def basis : Basis A where
  sorts := ⟨1,finOneEquiv⟩
  operators _ := ⟨2,bits.trans leftOps.symm⟩
  heads := ⟨1,finOneEquiv.trans judge.symm⟩
  caller := ⟨2,bits⟩
  sites := ⟨2,bits.trans leftSites.symm⟩
  locals
    | .zero => ⟨0,Equiv.equivOfIsEmpty (Fin 0) Empty⟩
    | .twice => ⟨1,finOneEquiv⟩

def description : Description B where
  sorts := inferInstanceAs (Encodable Unit)
  operators _ := Encodable.ofEquiv Bool rightOps
  heads := Encodable.ofEquiv Unit judge
  caller := inferInstanceAs (Encodable Unit)
  sites := Encodable.ofEquiv Bool rightSites
  locals
    | .nil => ⟨0,Equiv.equivOfIsEmpty (Fin 0) Empty⟩
    | .step => ⟨1,finOneEquiv⟩

theorem discovered : ∃ n, basis.atRank description n = some merge :=
  basis.complete description merge

end Examples

namespace Vacuous

open TheoryMaps.Controls.Collapse
open TheoryMaps.Controls.Admissibility

abbrev X := ofTheory conditional closed
abbrev Y := ofTheory empty closed

def candidate : Candidate X Y where
  forms := first.toJudgmentMap
  assign i := Empty.elim i

theorem never {plans : ∀ i, Enumeration (candidate.localTheory i)} (n : Nat) :
    candidate.checkAt plans () n = false := by
  by_contra miss
  have wrong := (candidate.checkAt_iff plans ()).mp ⟨n,Bool.eq_true_of_not_eq_false miss⟩
  change IndCompilation.OpenProof empty
    ((TheoryMaps.JudgmentMap.ident (S := src) judgeArity).inference implication) at wrong
  rw [TheoryMaps.JudgmentMap.inference_ident] at wrong
  exact no_open_proof wrong

end Vacuous

#print axioms Examples.discovered
#print axioms Vacuous.never

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
