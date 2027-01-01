module

public import Mettapedia.Languages.Lean.Spec.ValidateMemo
public import Mettapedia.Languages.Lean.Spec.InferenceMemoControls
public import Mettapedia.Machines.TypeMemoDemandMinimum

/-!
# Receiving type information in opposite orders

An unused argument can have a preview even where a loose variable
precludes a derivation. A failed validation preserves that preview
without upgrading it. A correct term can also have a successful
validation without a stored type. Both orders converge to the same
two facts on a successful input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView.Validation.Controls

open Mettapedia.Machines.TypeMemo.Demand
open MemoControls (input domain discard)

abbrev Message := Except Failure (Option Expr)
abbrev Calls := Routine Nat Expr Failure (List Message)

def ask (qs : List Ask) : Calls :=
  match qs with
  | [] => .pure []
  | q :: later => .read (0, q) fun reply =>
    Mettapedia.Machines.ReadOnlyQuery.map (List.cons reply) (ask later)

def evaluate (value : Expr) (depth : Nat) (qs : List Ask) :=
  let requests := fun _ : Nat => input value depth
  execute (service tree requests) (test syntaxTree requests) (fun _ _ _ => true)
    (fun _ => empty) (ask qs)

theorem validated :
    let result := evaluate (.sort .zero) 3 [.validate, .validate]
    result.answer = [.ok none, .ok none] ∧
    result.cache 0 = ⟨true, none⟩ ∧ result.checks = 1 ∧ result.types = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem delayed :
    let result := evaluate (.sort .zero) 3 [.validate, .infer, .preview, .validate]
    result.answer = [.ok none, .ok (some domain), .ok (some domain), .ok none] ∧
    result.cache 0 = ⟨true, some domain⟩ ∧ result.checks = 1 ∧ result.types = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem opposite :
    let result := evaluate (.sort .zero) 3 [.preview, .infer, .validate]
    result.answer = [.ok (some domain), .ok (some domain), .ok none] ∧
    result.cache 0 = ⟨true, some domain⟩ ∧ result.checks = 1 ∧ result.types = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem no_promotion :
    let result := evaluate (.bvar 0) 3 [.preview, .validate, .infer, .preview]
    result.answer = [.ok (some domain), .error .noResult, .error .noResult, .ok (some domain)] ∧
    result.cache 0 = ⟨false, some domain⟩ ∧ result.checks = 2 ∧ result.types = 1 ∧
    (∀ t, ¬TypedHasType true .strictNeverZero Env.empty (fun _ => False) 0 .safe []
      (discard (.bvar 0)) t) :=
  ⟨rfl,rfl,rfl,rfl,fun _ => MemoControls.discarded_untypable⟩

theorem inconclusive :
    let result := evaluate (.sort .zero) 2 [.validate]
    result.answer = [.error .noResult] ∧ result.cache 0 = empty ∧
      TypedHasType true .strictNeverZero Env.empty (fun _ => False) 0 .safe []
        (discard (.sort .zero)) domain :=
  ⟨rfl,rfl,MemoControls.restored_typable⟩

end Mettapedia.Languages.Lean.Spec.ExpressionView.Validation.Controls
