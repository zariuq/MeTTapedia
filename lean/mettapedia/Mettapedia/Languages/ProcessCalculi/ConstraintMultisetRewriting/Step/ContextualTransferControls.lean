module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ContextualTransferFamily
public import Mettapedia.OSLF.Syntax.LambdaContextualRung
import Mettapedia.Tools.KernelReflexivity

/-!
# Joint transfer controls

Swap two parts through differently deep binders. The parts depend on
their outer binder and have different shapes. Serial read-then-write at
each destination would no longer be a swap.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualTransferFamily.Controls

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.LambdaContextualRung (Srt Op sig appT lamT)
open Mettapedia.OSLF.Binding.PartTransfer (Spine)
open Mettapedia.OSLF.Binding.ScopedEncoding (argumentsAt)
open Mettapedia.OSLF.Binding.ScopedMultiPosition
open Mettapedia.OSLF.Binding.ScopedMultiPosition.Cut (ScopedValue)

local instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Srt)

def redex {Γ : Ctx sig} (arg : Term sig Γ .term) : Term sig Γ .term :=
  appT (lamT (.var .zero)) arg

def one : Term sig [.term] .term := .var .zero

def twice : Term sig [.term, .term] .term :=
  appT (.var (.succ .zero)) (.var (.succ .zero))

def original : Term sig [] .term := appT (lamT (redex one)) (lamT (lamT (redex twice)))

def swapped : Term sig [] .term :=
  appT (lamT (redex (appT (.var .zero) (.var .zero))))
    (lamT (lamT (redex (.var (.succ .zero)))))

def underLambda {Γ : Ctx sig} {t : Term sig (.term :: Γ) .term} (child : Cut sig t) :
    Cut sig (lamT t) :=
  let args := @Args.cons sig [Srt.term] Srt.term [] Γ t Args.nil
  @Cut.branch sig Γ Srt.term Op.lam args
    (Fin.cases (motive := fun i => Cut sig (argumentsAt args i)) child (fun i => Fin.elim0 i))

def underApplication {Γ : Ctx sig} {a b : Term sig Γ .term} (left : Cut sig a) (right : Cut sig b) :
    Cut sig (appT a b) :=
  let args : Args sig (sig.arity Op.app) Γ := .cons (bs := []) a (.cons (bs := []) b .nil)
  @Cut.branch sig Γ Srt.term Op.app args
    (Fin.cases (motive := fun i => Cut sig (argumentsAt args i)) left
      (Fin.cases right (fun i => Fin.elim0 i)))

def chosen : Cut sig original :=
  underApplication (underLambda (.site (redex one)))
    (underLambda (underLambda (.site (redex twice))))

def partSpine {Γ : Ctx sig} (arg : Term sig Γ .term) : Spine sig [.term] Γ :=
  .cons (bs := []) arg .nil

def outermost : (Γ : Ctx sig) → Term sig Γ .term
  | [] => lamT (.var .zero)
  | .term :: [] => .var .zero
  | .term :: .term :: Γ => weaken (S := sig) (t := Srt.term) (outermost (.term :: Γ))

def requests (wrongOuter : Bool) (p : Site sig chosen) : Move sig Unit (p.contextAt []) :=
  let useArgs := partSpine (outermost (p.contextAt []))
  if p.path = [0, 0] then
    ⟨(), [1, 0, 0], [.term], [.term, .term],
      partSpine (if wrongOuter then .var .zero else .var (.succ .zero)), useArgs⟩
  else ⟨(), [0, 0], [.term], [.term], partSpine (.var .zero), useArgs⟩

def entry : Unit → Option (ScopedValue sig) := fun _ => some ⟨([], .term), original⟩

theorem swap_uses_two_entry_reads :
    moves? entry chosen (requests false) = some swapped := by
  kernel_reflexivity

theorem wrong_parameter_refuses_whole_firing :
    moves? entry chosen (requests true) = none := by
  rfl

theorem missing_occurrence_refuses_whole_firing :
    moves? (fun _ => none) chosen (requests false) = none := by
  rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.ContextualTransferFamily.Controls
