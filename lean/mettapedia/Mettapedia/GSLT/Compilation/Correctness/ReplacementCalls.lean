module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementReplyMatching

/-!
# Request and return at a named argument permutation

The same final assignment supplies the missing inputs and reconciles
the child's reply. Information shared with earlier premises stays fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {u v : Pattern} (same : Guarded.together u v)

variable {bs cs : Bindings} (a : Assignment r.action bs cs)

include named same a in
theorem exchange {x y child query : Pattern} {d n : Nat} {reply result : Bindings}
    (linear : y.freeFvarNames.Nodup)
    (issued : Inputs.schematic.request? (implicitFrame u d) bs n x result = some query)
    (matched : reply ∈ Inputs.schematic.outputs (implicitFrame u d) n y child
      (Inputs.schematic.enter? bs x result))
    (doneAt : Inputs.schematic.resolve? bs x reply result = some result) :
    ∃ received out, Assignment r.action reply received ∧ Assignment r.action result out ∧
      Inputs.schematic.request? (implicitFrame v d) cs n (term r.action x) out =
        some (term r.action query) ∧
      received ∈ Inputs.schematic.outputs (implicitFrame v d) n (term r.action y)
        (term r.action child) (Inputs.schematic.enter? cs (term r.action x) out) ∧
      Inputs.schematic.resolve? cs (term r.action x) received out = some out := by
  obtain ⟨received,also,paired⟩ := Replies.output r named same d n y child linear
    (after := none) matched
  obtain ⟨out,ready,asked,returned⟩ := Assignment.resolve r named a paired (u := u) (v := v)
    (depth := d) (d := n) (fun key _ => same key) issued doneAt
  exact ⟨received,out,paired,ready,asked,also,returned⟩

#print axioms exchange

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
