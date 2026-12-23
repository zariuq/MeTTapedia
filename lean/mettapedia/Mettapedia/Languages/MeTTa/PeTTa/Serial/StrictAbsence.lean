module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.NoResults

/-!
# Absence in strict positions

The argument frame has no continuation for an absent result.
This survives an enclosing equality and a conditional. A false value
or a present empty list still has one continuation. The state reached
by the partial computation is retained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open EagerDFS (Control Frame)
variable {p : Program} {s u t : State} {b : Subst} {m : Use}
  {e x y a f : Atom} {head : String}

theorem Push.absent {caller child : Control} {frame : Frame}
    (enter : Push p s caller child frame) (empty : Agrees p .argument s child t []) :
    Agrees p m s caller t [] :=
  enter.agrees empty (cs := []) rfl (.nil _ _ _)

theorem Returns.absent_branch (empty : Returns p s b e t []) :
    Returns p s b (form "if" [e,x,y]) t [] := by
  have enter : Push p s (.evaluate b (form "if" [e,x,y])) (.evaluate b e)
      (.branch b x y) := ⟨.if_enter rfl, fun _ => .if_enter⟩
  exact enter.absent empty

theorem Returns.absent_right
    (ordinary : DeclarativeSpec.controlForm (form head [e,f]) = false)
    (known : StdLib.known head = true)
    (arg0 : Eval.argumentIsRaw p head 0 = false) (arg1 : Eval.argumentIsRaw p head 1 = false)
    (first : Returns p s b e u [a]) (empty : Returns p u b f t []) :
    Returns p s b (form head [e,f]) t [] := by
  have present : callable p head = true := by simp [callable, known]
  have jump : Jump p s (.evaluate b (form head [e,f]))
      (.arguments b (.function head) [e,f] [] 0) :=
    ⟨.call_enter rfl ordinary present, fun _ =>
      .call_enter ((control_agreement _).trans ordinary) present⟩
  exact jump.agrees (Returns.arg first arg0 (Returns.arg_none empty arg1))

theorem absent_test (first : Returns p s b e u [a]) (empty : Returns p u b f t []) :
    Returns p s b (form "if" [form "==" [e,f],x,y]) t [] :=
  Returns.absent_branch (Returns.absent_right rfl rfl rfl rfl first empty)

theorem absent_index {list index : Atom} {xs : List Atom} {i : Int}
    (base : Returns p s b list u [.expression xs])
    (position : Returns p u b index t [.grounded (.int i)])
    (missing : i < 0 ∨ xs.length ≤ i.toNat) :
    Returns p s b (form "index-atom" [list,index]) t [] := by
  apply Returns.builtin₂ rfl rfl rfl rfl rfl base position
  change (if i < 0 then Except.ok (ε := Effects.Fault) (t, [])
    else Except.ok (t,xs[i.toNat]?.toList)) = _
  split
  · rfl
  · rename_i nonnegative
    rw [List.getElem?_eq_none (missing.resolve_left nonnegative)]
    rfl

theorem present_empty_list (p : Program) (s : State) (b : Subst) :
    Returns p s b (form "index-atom" [.expression [.expression []],.grounded (.int 0)]) s
      [.expression []] :=
  Returns.builtin₂ rfl rfl rfl rfl rfl
    (Returns.expression (.cons (Returns.empty _ _ _) (.nil _)) (by intro a b eq; cases eq))
    (Returns.grounded _ _ _ _) rfl

theorem present_false (p : Program) (s : State) (b : Subst) :
    Returns p s b (form "if" [Effects.boolean false,.symbol "left",.symbol "right"]) s
      [.symbol "right"] :=
  Returns.branch (d := false) (Returns.grounded _ _ _ _) (Returns.symbol _ _ _ _)

end Mettapedia.Languages.MeTTa.PeTTa.Serial
