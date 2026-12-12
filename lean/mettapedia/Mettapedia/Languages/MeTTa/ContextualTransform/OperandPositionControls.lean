module

public import Mettapedia.Languages.MeTTa.ContextualTransform.OperandPositions
public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaApplicationControls

/-! # The same operand is present whether evaluation enters it or not -/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.ContextualTransform.OperandPositions
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open OSLFCore (Atom)
open PeTTaApplicationContexts.Controls (rawRegistry strictRegistry wrapped printMarker argument)
open PeTTa.Unifying

/-- Adding an Atom parameter declaration leaves the written call and the
address untouched. It removes the right to evaluate the first argument. -/
theorem petta_same_port :
    part? (value wrapped) [1] = some (value printMarker) ∧
    (contextShell [.call "echo" []]).path = [1] ∧
    PeTTaApplicationContexts.compile rawRegistry [] [.call "echo" []] printMarker = none ∧
    (step rawRegistry (argument rawRegistry)).map Configuration.control = some (.returned [⟨printMarker,[]⟩]) ∧
    (step strictRegistry (argument strictRegistry)).map Configuration.control = some (.evaluate [] printMarker) :=
  ⟨rfl,rfl,PeTTaApplicationContexts.Controls.typed_raw_argument_is_not_an_evaluation_context.2,
    PeTTaApplicationContexts.Controls.held_and_strict_enter_different_source_phases⟩

open HE.Spec.Eval HE.Spec.Eval.Completed HE.Spec.Eval.Completed.Stateful

/-- The stateful HE source judgment, not just its entry classifier: at Atom
demand the reached operand delivers exactly its read value and retains the
world. The graph observation does not erase the source binding frame. -/
theorem he_same_port {C W : Type} (environment : WorldEnvironment C W) (label : C)
    (before after : W) (live : List Atom) (scope : List String) (policy : Policy)
    (frame : HE.Spec.Eval.Completed.Frame) (operand : Entry.Value) (results : List Result) (head : String) :
    let a := (frame.read policy operand).erase
    part? (value (.expression [.symbol head,a])) [1] = some (value a) ∧
      (AtomRel environment label before live scope operand Atom.atomType frame results after (policy := policy) ↔
       results = [(frame.read policy operand,frame)] ∧ after = before) := by
  exact ⟨rfl,HEArgumentContexts.atom_demand_exact⟩

end Mettapedia.Languages.MeTTa.ContextualTransform.OperandPositions
