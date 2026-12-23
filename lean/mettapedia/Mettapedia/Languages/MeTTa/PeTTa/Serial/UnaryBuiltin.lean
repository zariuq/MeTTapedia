module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose

/-!
Run a strict unary primitive. The input computation may change the
store before the primitive reads it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s u t : State} {b : Subst} {e a : Atom}

theorem Returns.builtin₁ {head : String} {xs : List Atom}
    (ordinary : DeclarativeSpec.controlForm (form head [e]) = false)
    (nonIO : Eval.ioHead head = false)
    (known : StdLib.known head = true) (arg0 : Eval.argumentIsRaw p head 0 = false)
    (first : Returns p s b e u [a]) (call : StdLib.apply u head [a] = .ok (t,xs)) :
    Returns p s b (form head [e]) t xs := by
  have present : callable p head = true := by simp [callable, known]
  have jump : Jump p s (.evaluate b (form head [e]))
      (.arguments b (.function head) [e] [] 0) :=
    ⟨.call_enter rfl ordinary present, fun _ =>
      .call_enter ((control_agreement _).trans ordinary) present⟩
  apply jump.agrees
  apply Returns.arg (target := .function head) (i := 0) first arg0
  exact primitive head [a] 1 nonIO known call

end Mettapedia.Languages.MeTTa.PeTTa.Serial
