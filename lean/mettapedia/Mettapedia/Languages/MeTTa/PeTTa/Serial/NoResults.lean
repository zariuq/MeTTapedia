module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Compose

/-!
# Propagation of an empty argument

A failed second argument of an eager call leaves no alternatives to
resume. This distinguishes no result from the single empty expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s u t : State} {b : Subst} {e a f : Atom}

theorem Returns.lt {i j : Nat}
    (first : Returns p s b e u [.grounded (.int i)]) (last : Returns p u b f t [.grounded (.int j)]) :
    Returns p s b (form "<" [e,f]) t [Effects.boolean (i < j)] := by
  have result : StdLib.apply t "<" [.grounded (.int i),.grounded (.int j)] =
      .ok (t,[Effects.boolean (i < j)]) := by
    change Except.ok (ε := Effects.Fault) (t, [Effects.boolean ((i : Int) < j)]) = _
    simp
  exact Returns.builtin₂ rfl rfl rfl rfl rfl first last result

theorem Returns.none (p : Program) (s : State) (b : Subst) :
    Returns p s b (form "empty" []) s [] :=
  ⟨Eval.empty_returns _ _ _, fun _ _ => .alternatives .empty_enter⟩

theorem Returns.arg_none {target : Eval.Target} {vs rest : List Atom} {i : Nat} {m : Use}
    (arg : Returns p s b e u []) (demanded : EagerDFS.rawArgument p target i = false) :
    Agrees p m s (.arguments b target (e :: rest) vs i) u [] := by
  have enter : Push p s (.arguments b target (e :: rest) vs i) (.evaluate b e)
      (.argument b target rest vs i) :=
    ⟨by cases target <;> exact .evaluated_argument rfl demanded, fun _ => .evaluated_argument demanded⟩
  exact enter.agrees arg rfl (.nil _ _ _)

theorem Returns.no_cons (first : Returns p s b e u [a]) (last : Returns p u b f t []) :
    Returns p s b (form "cons" [e,f]) t [] := by
  have jump : Jump p s (.evaluate b (form "cons" [e,f]))
      (.arguments b (.function "cons") [e,f] [] 0) :=
    ⟨.call_enter rfl rfl rfl, fun _ => .call_enter rfl rfl⟩
  exact jump.agrees (Returns.arg (target := .function "cons") (i := 0) first rfl
    (Returns.arg_none last rfl))

end Mettapedia.Languages.MeTTa.PeTTa.Serial
