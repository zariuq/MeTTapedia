module

public import Mettapedia.Languages.Megalodon.ScopedTransformPremises
import Mettapedia.Tools.KernelReflexivity

/-!
# A polymorphic proof paused with a local hypothesis

The term binder uses the newly opened type variable. The nested proof
binder borrows an assumption. Its earlier evidence is used after pausing
to construct the actual source implication, universal quantifier and
type abstraction.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ScopedTransformPremises.Controls

open MathdataKernel
open ProofJudgment (Context Proves)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ScopedPremiseContinuation

abbrev env := polymorphicEnvironment
abbrev budget := 16
abbrev root : Context := ⟨0, [], []⟩
abbrev ty := root.typeBinder
abbrev tm := ty.termBinder (.var 0)
abbrev leaf := tm.proofBinder (.named "q")

def typeScope : Scope Context := (Openings.empty : Openings Context).opened 1 ty
def termScope : Scope Context := (Openings.empty : Openings Context).opened 2 tm
def hypothesisScope : Scope Context := (Openings.empty : Openings Context).opened 3 leaf

def live : Openings Context :=
  ((Openings.empty.enter 1 ty).enter 2 tm).enter 3 leaf

abbrev source : Pf := .typeLam (.termLam (.var 0) (.proofLam (.named "q") (.hyp 0)))
abbrev goal : Tm := .typeAll (.all (.var 0) (.imp (.named "q") (.named "q")))
abbrev Answer := PLift (Proves env budget root source goal)
abbrev Family := proofJudgments env budget
abbrev LeafProof := Proves env budget leaf (.hyp 0) (.named "q")

theorem is_prop : inferTerm env tm.typeDepth tm.terms (.named "q") = some .prop := by
  kernel_reflexivity

theorem normal : normalize env budget (.named "q") = some (.named "q") := by
  simp [normalize, deltaNormalize, budget, polymorphicEnvironment, Environment.lookupTerm?,
    lookupTermList?, Tm.normalize, Tm.normalizeOne]

theorem borrowed : LeafProof := .hyp rfl

def next (assumption : LeafProof) : Agenda Family Answer :=
  useProof termScope.owner (Proves.proofLam is_prop normal assumption) (fun implication =>
    typeLambda typeScope.owner rfl rfl (Proves.termLam rfl implication))

def start : Pending Family Answer :=
  ⟨[], useProof hypothesisScope.owner borrowed next⟩

def pause : Pending Family Answer := ⟨[hypothesisScope], next borrowed⟩

theorem pauses_with_the_local_assumption :
    run live.read 1 start = .paused pause := by
  kernel_reflexivity

theorem resumes_the_original_judgment :
    resume live.read 2 (.paused pause) = .finished start.next.conclusion := by
  kernel_reflexivity

theorem matches_the_native_proof_checker :
    inferProof env budget root.typeDepth root.terms root.hypotheses source = some goal :=
  result_is_native start.next.conclusion

theorem recreated_hypothesis_refuses_old_witness :
    resume ((live.exit hypothesisScope.owner).enter 3 leaf).read 2 (.paused pause) =
      .expired hypothesisScope := by
  kernel_reflexivity

def wrongHypothesis : Context := {leaf with hypotheses := [.named "unavailable"]}

theorem same_depths_and_counts_do_not_license_another_hypothesis :
    resume ({live with active := Function.update live.active 3 (some wrongHypothesis)}).read
      2 (.paused pause) = .expired hypothesisScope := by
  kernel_reflexivity

theorem forgetting_the_type_family_refuses_completion :
    resume ({live with active := Function.update live.active 1 (some root)}).read
      2 (.paused pause) = .expired typeScope := by
  kernel_reflexivity

theorem type_abstraction_cannot_discard_outer_assumptions :
    inferProof env budget 0 [.prop] [] source = none ∧
      inferProof env budget 0 [] [.named "q"] source = none := by
  constructor <;> kernel_reflexivity

end Mettapedia.Languages.Megalodon.ScopedTransformPremises.Controls
