module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Inspection

/-!
# Scalar calls common in protocol code

Inversion on code with evaluated arguments keeps the intermediate stores.
A test can therefore be used in a proof without assuming that evaluating
its operands was free of effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

variable {p : Program} {s t : State} {b : Subst} {e a x y z : Atom}
  {head : String} {xs : List Atom}

theorem Gives.binary_builtin (run : Gives p s b (form head [x,y]) t a)
    (ordinary : DeclarativeSpec.controlForm (form head [x,y]) = false)
    (nonIO : Eval.ioHead head = false)
    (builtin : StdLib.known head = true)
    (left : Eval.argumentIsRaw p head 0 = false) (right : Eval.argumentIsRaw p head 1 = false) :
    ∃ u v q r, Gives p s b x u v ∧ Gives p u b y q r ∧
      StdLib.apply q head [v, r] = .ok (t, [a]) := by
  have dispatch : callable p head = true := by simp [callable, builtin]
  have entered := Computes.function ordinary dispatch run
  obtain ⟨u, v, arg, more⟩ := entered.arg left
  obtain ⟨q, r, arg', call⟩ := more.arg right
  exact ⟨u, v, q, r, arg, arg',
    Invokes.primitive (p := p) nonIO builtin ⟨_, _, call⟩⟩

theorem Gives.equal (run : Gives p s b (form "==" [x,y]) t a) :
    ∃ u v w, Gives p s b x u v ∧ Gives p u b y t w ∧
      a = Effects.boolean (v == w) := by
  obtain ⟨u, v, q, w, left, right, test⟩ :=
    run.binary_builtin rfl rfl rfl rfl rfl
  change Except.ok (ε := Effects.Fault) (q, [Effects.boolean (v == w)]) = .ok (t, [a]) at test
  cases test
  exact ⟨u, v, w, left, right, rfl⟩

theorem Gives.grounded {v : Mettapedia.Languages.MeTTa.OSLFCore.GroundedValue}
    (run : Gives p s b (.grounded v) t a) : t = s ∧ a = .grounded v := by
  have typed : Returns p s b (.grounded v) s [.grounded v] :=
    ⟨Eval.grounded_returns _ _ _ _, fun _ _ => .next .grounded⟩
  simpa only [List.cons.injEq, and_true] using run.identify typed

theorem Gives.argument {v : Atom} {name : String}
    (run : Gives p s b (form head [.var name]) t a)
    (definition : FunctionAt p head 1)
    (ordinary : DeclarativeSpec.controlForm (form head [.var name]) = false)
    (found : b.lookup name = some v) : Invokes p s head [v] t [a] := by
  obtain ⟨u, v, arg, call⟩ := definition.unary_inv ordinary run
  obtain ⟨rfl, rfl⟩ := arg.lookup found
  exact call

theorem Gives.arguments {u v : Atom} {first second : String}
    (run : Gives p s b (form head [.var first, .var second]) t a)
    (definition : FunctionAt p head 2)
    (ordinary : DeclarativeSpec.controlForm (form head [.var first, .var second]) = false)
    (one : b.lookup first = some u) (two : b.lookup second = some v) :
    Invokes p s head [u,v] t [a] := by
  obtain ⟨u', x, v', y, left, right, call⟩ := definition.binary_inv ordinary run
  obtain ⟨rfl, rfl⟩ := left.lookup one
  obtain ⟨rfl, rfl⟩ := right.lookup two
  exact call

theorem Gives.no_empty (run : Gives p s b (form "empty" []) t a) : False := by
  have fail : Returns p s b (form "empty" []) s [] :=
    ⟨Eval.empty_returns _ _ _, fun _ _ => .alternatives .empty_enter⟩
  exact List.cons_ne_nil _ _ (run.identify fail).2

theorem Gives.empty_data (run : Gives p s b (.expression []) t a) :
    t = s ∧ a = .expression [] := by
  have shape : Jump p s (.evaluate b (.expression [])) (.arguments b .data [] [] 0) :=
    ⟨.expression_enter rfl (by simp), fun _ => .expression_enter (by simp)⟩
  have endCall : Returns p s b (.expression []) s [.expression []] :=
    shape.agrees ⟨.step (.construct rfl) (.refl _), fun _ _ => .next .construct⟩
  simpa only [List.cons.injEq, and_true] using run.identify endCall

theorem Gives.only_result (run : Gives p s b (form "collapse" [e]) t (.expression [x])) :
    Gives p s b e t x := by
  obtain ⟨ys, eq, done⟩ := Computes.collect run
  cases eq
  exact done

theorem Definition.ternary_vars {xName yName zName : String}
    (source : Definition p head [.var xName, .var yName, .var zName] e)
    (xy : xName ≠ yName) (yz : yName ≠ zName) (xz : xName ≠ zName)
    (run : Invokes p s head [x,y,z] t xs) :
    Computes p s [(zName,z), (yName,y), (xName,x)] e t xs := by
  have variable_at (b : Subst) (n : String) (a : Atom) (fresh : b.lookup n = none) :
      SpaceSemantics.matchValue b (.var n) a = some ((n, a) :: b) := by
    cases a <;> simp [SpaceSemantics.matchValue,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, fresh]
  refine source.invoked ?_ run
  simp only [SpaceSemantics.matchValue.matchValues, variable_at [] xName x rfl,
    bind, Option.bind, variable_at [(xName,x)] yName y (by simp [Subst.lookup, xy]),
    variable_at [(yName,y), (xName,x)] zName z (by simp [Subst.lookup, yz, xz])]

end Mettapedia.Languages.MeTTa.PeTTa.Serial
