module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedTraceClasses
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.InterchangeControls

/-! # A class backed by actual reads, a count, a collection and two tells
Both writes are to different children of the same host. The address test
is only one premise: both directions of the read audit and joint knowledge
consistency are checked, and the original write grants remain in force. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedTraceClasses.Controls
open Publication RulePositions RuleDomains RuleDomains.Interchange RuleDomains.TraceInterchange
open RuleDomains.Interchange.Examples
open RuleDomains.Controls (ground)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def permit : Write Nat → Bool := fun _ => true
def test (pre : List Bool) (x y : Bool) := pre.isEmpty && x != y

private theorem leftRight :
    Exchange ground anywhere permit [] source [spec true,spec false] [spec false,spec true] := by
  let U := contribution ground anywhere source (event true)
  let V := contribution ground anywhere source (event false)
  have keepR := Ground.audit_sound anywhere source (middle true) (spec false) [] U (by decide +kernel)
  have keepL := Ground.audit_sound anywhere source (middle false) (spec true) [] V (by decide +kernel)
  have joint : ground.Solvable (a := ()) (([]++U)++V) :=
    (Ground.consistent_exact _).mp (by decide +kernel)
  have write (b : Bool) : Batch permit source (spec b).edits (middle b) := by
    apply (batch_exact ..).mp; cases b <;> rfl
  have split : ∀ e ∈ (spec true).edits, ∀ g ∈ (spec false).edits, separated e.address g.address = true := by
    intro e he g hg; cases he with
    | head => cases hg with | head => rfl | tail _ no => cases no
    | tail _ no => cases no
  exact .swap _ _ [] (both_ready true) (both_ready false) (write true) (write false) split keepR keepL joint

theorem certified : Checked ground spec test anywhere permit [] source := by
  intro pre u v ok
  cases pre with
  | cons _ _ => simp [test] at ok
  | nil =>
    refine ⟨[],source,.nil,?_⟩
    cases u <;> cases v <;> first | exact leftRight | exact exchange_symm ground leftRight | simp [test] at ok

theorem same_observation (obs : EquationStore Tree → Store Nat → Prop)
    (stable : ∀ {l l' : EquationStore Tree} (t : Store Nat), l.Perm l' → (obs l t ↔ obs l' t)) :
    End ground anywhere permit [] source ([true,false].map spec) obs ↔
      End ground anywhere permit [] source ([false,true].map spec) obs := by
  exact end_invariant ground anywhere permit [] source
    (class_to_guarded ground spec test certified
      (Relation.ReflTransGen.single (PrefixExchange.Edge.here [] true false [] rfl))) obs stable

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedTraceClasses.Controls
