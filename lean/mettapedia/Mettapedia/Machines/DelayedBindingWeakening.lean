module

public import Mettapedia.Machines.DelayedWeakening
public import Mettapedia.Machines.DelayedBindingTrees

/-!
# Delaying weakening on Transform application trees

A shift can pass both children of application. It has to respect the
binding depth inside an argument. Reading the plan does this once on
each leaf and produces the same tree as weakening each intermediate
application. In particular the delayed argument machine sees the
same answers, also for open trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Signature

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {H : Type} (S : Signature H)

def materialize (t : DelayedWeakening (Term H)) (n : Nat := 0) : Term H :=
  t.read (Term.lift 0) S.apply n

theorem materialize_add (t : DelayedWeakening (Term H)) (i j : Nat) :
    S.materialize t (i+j) = Term.lift 0 j (S.materialize t i) :=
  DelayedWeakening.merge (Term.lift 0) S.apply (Term.lift 0)
    (fun x m n => (lift_zero_comp n m x).symm) (fun _ _ _ => rfl) t i j

def eager : DelayedWeakening (Term H) → Term H
  | .leaf x => x
  | .app f a => S.apply (eager f) (eager a)
  | .shift n q => Term.lift 0 n (eager q)

/-- A shift is a context extension. An application introduces no
binder of its own. -/
theorem materialize_correct (t : DelayedWeakening (Term H)) :
    S.materialize t = S.eager t := by
  induction t with
  | leaf x =>
    change Term.lift 0 0 x = x
    rw [lift_zero_eq_renameMany]
    have ids : (fun i : Nat => 0+i) = id := funext Nat.zero_add
    rw [ids,Term.renameMany_id]
  | app f a ihf iha =>
    change S.apply (S.materialize f) (S.materialize a) = _
    rw [ihf,iha,eager]
  | shift n q ih =>
    change S.materialize q (n+0) = Term.lift 0 n (S.eager q)
    rw [← ih,← S.materialize_add,Nat.add_zero,Nat.zero_add]

theorem materialize_adequate [SizeOf H] (t : DelayedWeakening (Term H)) (y : Term H) :
    (∃ n final, run S.inspect n (load (S.materialize t)) = some final ∧
        S.language.readback final = y) ↔
      S.language.Reduces (S.eager t) y ∧ S.language.next y = none := by
  rw [materialize_correct]
  exact run_iff S.language _ _

/-- Under a new binder, zero remains bound while the old free name
moves. Moving the bound occurrence would capture a different argument. -/
theorem retain_bound (lam : H) (n : Nat) :
    S.materialize (.shift (n+1) (.leaf
      (.node lam (.cons 1 (S.apply (.idx 0) (.idx 1)) .nil)))) =
      .node lam (.cons 1 (S.apply (.idx 0) (.idx (n+2))) .nil) := by
  rw [materialize_correct,eager,eager]
  simp [apply,Term.lift,Term.Fields.lift]
  omega

theorem no_capture (lam : H) (n : Nat) :
    S.materialize (.shift (n+1) (.leaf
      (.node lam (.cons 1 (S.apply (.idx 0) (.idx 1)) .nil)))) ≠
      .node lam (.cons 1 (S.apply (.idx (n+1)) (.idx (n+2))) .nil) := by
  rw [retain_bound]
  simp [apply]

end Mettapedia.Machines.Delayed.BindingTrees.Signature
