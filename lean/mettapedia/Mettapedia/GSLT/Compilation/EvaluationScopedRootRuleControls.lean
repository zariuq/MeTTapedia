module

public import Mettapedia.GSLT.Compilation.EvaluationScopedRootCommit
public meta import Mettapedia.GSLT.Compilation.EvaluationScopedRootCommit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiringControls
public meta import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiringControls

/-! # Rigid sibling checks when the same body is available at the same port -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedRootRule.Controls
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph ContextualBinding.Controls
open ScopedRuleUse.Tests (two both desired inner entire reverse_ compound)
open ScopedTransferFiring.Tests (heads)
local instance : DecidableEq Mettapedia.Algorithms.Compression.FramedTree.Tree := RuleDomains.Interchange.Ground.structuralEq
local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)

def rhs := (PartTransfer.atAs? both [0,0,0] (two,())).get (by rfl)
def rule : Rule declaration fId [] two two () := ⟨both,[1,0,0],rhs.1,entire,reverse_⟩

/-- Both inputs still expose the identical right-hand body. Changing the
rigid left sibling prevents issuance, as does a non-variable capture. -/
def siblingChecks : List Bool :=
  let same := fun (q : Ticket declaration fId [] two ()) => decide (ScopedHeapTransfer.coded heads q.result = ScopedHeapTransfer.coded heads desired)
  [(issue? heads rule both).any same,
    (PartTransfer.atAs? desired [1,0,0] (two,())).any (fun b => decide (ScopedHeapTransfer.coded heads b.2 = ScopedHeapTransfer.coded heads inner)),
    (issue? heads rule desired).isNone, (issue? heads {rule with capture := compound} both).isNone]

#guard siblingChecks == List.replicate 4 true

/-- Two occurrences contain the same initial object. The proposal grants
only a root replacement on the first occurrence. The second keeps its
original value. Withholding that root grant returns no successor. -/
def publicationChecks : Option (List Bool) := do
  let q ← issue? heads rule both
  let old := ScopedHeapTransfer.coded heads both
  let new_ := ScopedHeapTransfer.coded heads desired
  let st : Publication.Store Bool := ⟨Finset.univ,fun _ => old⟩
  let before := RuleDomains.Interchange.state () [] st
  let execute := fun grant => RuleDispatch.issue? RuleDomains.ClosedValues.ground RulePositions.anywhere
    grant before (q.clause heads both) (q.proposal heads false)
  let give : Publication.Write Bool → Bool := fun
    | .put (false,[]) _ => true
    | _ => false
  let result ← execute give
  return [decide (result.label false = new_),decide (result.label true = old),result.present == st.live,
    result.knowledge.length == 2,(execute (fun _ => false)).isNone]

#guard publicationChecks == some (List.replicate 5 true)

end Mettapedia.GSLT.Compilation.EvaluationScopedRootRule.Controls
