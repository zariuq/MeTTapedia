module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineInventory
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLive

/-!
# Exchanging a proof at one of two binders

The exchange acts on complete event histories, including all step
premises and binder openings. In the two-box example, exchange
interchanges the two proofs on the left and fixes the right one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace TwoBoxes

open Exchange.Box (installed)
open Exchange (Rule swap)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

/-- Only the proof at the first box changes. The address, including
the outer argument, matters. -/
noncomputable def toggle : Rule installed :=
  swap (left .body) (left (.port "x")) rfl

theorem turn_body : toggle.flip (left .body) = left (.port "x") :=
  Exchange.swap_first ..

theorem turn_port : toggle.flip (left (.port "x")) = left .body :=
  Exchange.swap_second ..

theorem keep_right (m : Mode) : toggle.flip (right m) = right m := by
  classical
  have diff (n : Mode) : right m ≠ left n := by
    intro eq
    have place := congrArg (fun e : Firing installed => e.val.place) eq
    have neq : (1 : ℕ) ≠ 0 := by decide
    exact neq (by injection (List.cons.inj place).1)
  exact Equiv.swap_apply_of_ne_of_ne (diff .body) (diff (.port "x"))

theorem first_image (m n : Mode) (change : toggle.flip (left m) = left n) :
    imageOf toggle.act (firstBox m) = some (firstBox n) := by
  rw [firstBox,Exchange.image_unit,change]
  rfl

theorem walk_labels {x y : State A} (rule : Rule A) (p q : Trace A x y)
    (read : Action.walk rule.act p = some q) :
    q.sites _ = (p.sites _).map rule.flip := by
  induction p with
  | nil => cases read; rfl
  | @cons a b c e h p ih =>
    rw [Action.walk] at read
    obtain ⟨r,first,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨d,later,rfl⟩ := Option.map_eq_some_iff.mp tail
    cases first
    exact congrArg (rule.flip e :: ·) (ih _ later)

theorem labels (rule : Rule A) (p q : History A) (read : imageOf rule.act p = some q) :
    authentic q.block.val = (authentic p.block.val).map rule.flip := by
  obtain ⟨d,seen,rfl⟩ := Option.map_eq_some_iff.mp read
  have before := Action.carry_val rule.act p.block
  rw [seen,Option.map_some] at before
  exact walk_labels rule _ _ before.symm

theorem pair_image (m n r : Mode) (change : toggle.flip (left m) = left n) :
    imageOf toggle.act (both m r) = some (both n r) := by
  obtain ⟨q,read⟩ := Option.isSome_iff_exists.mp (Total.image (Exchange.total toggle) (both m r))
  have events := labels toggle _ _ read
  change authentic q.block.val = [toggle.flip (left m),toggle.flip (right r)] at events
  rw [change,keep_right] at events
  have eq := same_history q (both n r) (congrArg (List.map Subtype.val) events)
  exact read.trans (congrArg some eq)

end TwoBoxes

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
