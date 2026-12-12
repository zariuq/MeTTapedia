module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferBatch
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ContextualTransferControls
import Mettapedia.Tools.KernelReflexivity

/-!
# Transfer from an occurrence taken by the same firing

The source is read before it is taken, while its equal sibling remains.
Refusing the new occurrence must also refuse the take and the rewrite.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Batch.Controls

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.LambdaContextualRung (Srt sig appT lamT)
open Mettapedia.OSLF.Binding.ScopedEncoding (Scope)
open Mettapedia.OSLF.Binding.ScopedMultiPosition (Cut Site)
open Interface.ContextualTransferFamily (Move)
open Interface.ContextualTransferFamily.Controls (redex one twice underLambda partSpine outermost)

local instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Srt)

inductive Root | destination | origin | made | equalSibling
  deriving DecidableEq

def outer (_ : Root) : Scope sig := ([], .term)

def source : Term sig [] .term := lamT (lamT (redex twice))
def oldTarget : Term sig [] .term := lamT (redex one)
def newTarget : Term sig [] .term := lamT (redex (appT (.var .zero) (.var .zero)))
def newAtom : Term sig [] .term := lamT (.var .zero)

def entry : ScopedOccurrences.Roots outer
  | .destination => some oldTarget
  | .origin | .equalSibling => some source
  | .made => none

def selected : Cut sig oldTarget := underLambda (.site (redex one))

def request (p : Site sig selected) : Move sig Root (p.contextAt []) :=
  ⟨.origin, [0, 0], [.term], [.term, .term], partSpine (.var (.succ .zero)),
    partSpine (outermost (p.contextAt []))⟩

def changed : Finset Root := {.destination, .origin, .made}

def plan : Plan outer entry where
  touched := changed
  edit := fun ⟨o, mem⟩ => by
    cases o with
    | destination => exact .replace oldTarget rfl selected request
    | origin => exact .take source rfl
    | made => exact .make newAtom rfl
    | equalSibling => exact False.elim (by
        have unreachable : Root.equalSibling ∉ changed := by decide +kernel
        exact unreachable mem)

def result : ScopedOccurrences.Roots outer
  | .destination => some newTarget
  | .origin => none
  | .made => some newAtom
  | .equalSibling => some source

theorem publishes_joint_transfer :
    plan.publish? (fun _ _ => true) = some result := by
  apply (plan.publish_exact _ _).mpr
  constructor
  · intro selectedRoot
    refine ⟨(Edit.evaluation_exact ..).mp ?_, rfl⟩
    rcases selectedRoot with ⟨key, member⟩
    cases key with
    | destination =>
      have selected : (plan.edit ⟨.destination, by decide +kernel⟩).evaluate =
          some (result .destination) := by kernel_reflexivity
      exact selected
    | origin => rfl
    | made => rfl
    | equalSibling => exact False.elim (by
        have unreachable : Root.equalSibling ∉ plan.touched := by decide +kernel
        exact unreachable member)
  · intro key other
    cases key with
    | destination => exact False.elim (other (by decide +kernel))
    | origin => exact False.elim (other (by decide +kernel))
    | made => exact False.elim (other (by decide +kernel))
    | equalSibling => rfl

theorem denied_make_refuses_the_whole_batch :
    plan.publish? (fun root _ => root != .made) = none := by
  kernel_reflexivity

theorem effect_on_occurrences :
    MeTTaCalculus.OccurrenceCommits.fire
      {Root.destination, .origin, .equalSibling} plan.commit = {Root.destination, .made, .equalSibling} := by
  decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Batch.Controls
