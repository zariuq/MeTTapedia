module

public import Mettapedia.Languages.Lean.Spec.InferenceMemo
public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# An application with a discarded argument

A preview skips the argument of a constant function. A loose variable
there prevents every typing derivation, irrespective of how much search
is available. A depth limit can also give no answer on a valid input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView.MemoControls

open Lean4Lean Mettapedia.Machines.TypeMemo

def domain : Expr := .sort (.succ .zero)
def discard (x : Expr) := Expr.app (.lam domain (.sort .zero)) x
def input (x : Expr) (depth : Nat) : Request Expr :=
  ⟨discard x, [], Env.empty, true, 0, .safe, depth⟩

def probe : Routine Nat Expr Expr Failure (Option Expr × Option Expr)
  := .read ⟨0,false,false⟩ fun r =>
    match r with
    | .error _ => .pure (none,none)
    | .ok (t,_) => .read ⟨0,true,false⟩ fun verified =>
      match verified with
      | .error _ => .pure (some t,none)
      | .ok (u,_) => .pure (some t,some u)

def run (x : Expr) (depth : Nat) :=
  execute (service tree (fun _ => input x depth)) (fun _ _ => true) (fun _ => none) probe

theorem unused_argument :
    (run (.bvar 0) 3).result = (some domain, none) ∧
    (run (.bvar 0) 3).searches = 2 := by
  exact ⟨rfl,rfl⟩

theorem discarded_untypable {pg : ProjGuardPolicy} {t : Expr} :
    ¬TypedHasType true pg Env.empty (fun _ => False) 0 .safe [] (discard (.bvar 0)) t := by
  intro typed
  have scope := (TypedDefEq.closedN envClosed_empty typed trivial).1
  exact Nat.lt_irrefl 0 scope.2

theorem restored :
    (run (.sort .zero) 3).result = (some domain, some domain) ∧
    (run (.sort .zero) 2).result = (none, none) := by
  exact ⟨rfl,rfl⟩

theorem restored_typable {pg : ProjGuardPolicy} :
    TypedHasType true pg Env.empty (fun _ => False) 0 .safe [] (discard (.sort .zero)) domain := by
  apply infer_sound (fuel := 3)
  rfl

end Mettapedia.Languages.Lean.Spec.ExpressionView.MemoControls
