module

public import Mettapedia.Machines.RegisterCode.TailRegionLoop
public import Mettapedia.Machines.RegisterCodePromotion
public import Mathlib.Basic.Nontrivial.Defs

/-!
# Revalidate at each tail transfer, resume at the current call

Each turn offers a possibly different source and a fragment valid for
that source. The turn is committed only on an answer or a complete
transfer. Refused work leaves the current call and the current source
available to the ordinary evaluator. There is no replay of accepted
turns, even if a later definition has changed.

The reference runs a succession of source layers with an arbitrary
continuation. Only the finite *committed* prefix is removed. A run
may have failed to enter, failed inside a primitive or simply reached
its polling limit. No allocation, clock or arithmetic overflow behavior
of a particular engine is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.TailRegion

open Refinement Promotion

variable {V L O P H : Type}

theorem resolve_open {S : Sem V L O P H} {plan : Layout S} (scopeOK : EntersScoped S)
    (ok : Admitted S plan) (k : Calls H V) (h : H) (vs : List V) (frame : Regs V) :
    answer (resolve k (enter S plan h vs frame).1) = layer S k h vs := by
  rw [layer,enter]
  cases found : S.enter h vs with
  | none => rfl
  | some e =>
    change answer (resolve _ (walk S (plan.emit e) (e.fill frame)).1) = _
    rw [walk_eq S _ _ (ok h vs e found)]
    exact ((plan.built h vs e found).correct k (scopeOK _ _ _ found).1
      (fun i hi => by simp [Entered.fill,hi])).answer_eq

/-- An operation may decline but may never return a changed value.
The same is required of the selected equation in the current revision. -/
structure Offer (V L O P H : Type) where
  source : Sem V L O P H
  trial : Fragment source
  code : Layout (engine trial)
  scopeOK : EntersScoped source
  direct : Admitted (engine trial) code
  permit : H → List V → Bool

def readback (k : Calls H V) : State V H → Option V
  | .finish v => v
  | .request h vs _ => k h vs

namespace Offer

variable (o : Offer V L O P H)

def tick : State V H → Option (State V H)
  | .finish _ => none
  | .request h vs r =>
    if o.permit h vs then
      match (enter (engine o.trial) o.code h vs r).1 with
      | some (.ordinary (.ret v)) => some (.finish (some v))
      | some (.transfer g args frame) => some (.request g args frame)
      | _ => none
    else none

private theorem refines {S : Sem V L O P H} (F : Fragment S) {k l : Calls H V}
    (calls : ∀ h vs, Extends (k h vs) (l h vs)) (h : H) (vs : List V) :
    Extends (layer (engine F) k h vs) (layer S l h vs) := by
  apply (F.exact_entry h vs).bind
  exact fun e => (node F k l calls e.body e.regs).map _

/-- A transfer does not inspect its callee. Even if the continuation
declines at that call, the larger source cannot invent a result.
Two distinct values suffice to separate a return from a transfer. -/
private theorem transferred [Nontrivial V] {h g : H} {vs args : List V}
    (sent : ∀ k, layer (engine o.trial) k h vs = k g args) (k : Calls H V) :
    layer o.source k h vs = k g args := by
  have preserve (l : Calls H V) : Extends (l g args) (layer o.source l h vs) := by
    rw [← sent l]
    exact refines o.trial (fun _ _ => .refl _) h vs
  cases result : k g args with
  | some a => exact preserve k a result
  | none =>
    cases actual : layer o.source k h vs with
    | none => rfl
    | some a =>
      obtain ⟨b,ne⟩ := exists_ne a
      let extra : Calls H V := fun j xs => some ((k j xs).getD b)
      have higher : ∀ j xs, Extends (k j xs) (extra j xs) := by
        intro j xs v val
        simp [extra,val]
      let full : Fragment o.source :=
        ⟨o.source.op,o.source.enter,fun _ _ => .refl _,fun _ _ => .refl _⟩
      have promoted : layer o.source extra h vs = some a :=
        refines full higher h vs a actual
      rw [preserve extra b (by simp [extra,result])] at promoted
      exact False.elim (ne (Option.some.inj promoted))

theorem tick_exact [Nontrivial V] (k : Calls H V) {s t : State V H}
    (advanced : o.tick s = some t) : readback (layer o.source k) s = readback k t := by
  cases s with
  | finish => cases advanced
  | request h vs r =>
    rw [tick] at advanced
    split at advanced
    · have eq (l : Calls H V) :=
        resolve_open (entered o.trial o.scopeOK) o.direct l h vs r
      split at advanced
      · rename_i v produced
        cases advanced
        exact refines o.trial (k := k) (fun _ _ => .refl _) h vs v (by
          rw [← eq,produced]
          rfl)
      · rename_i g args frame sent
        cases advanced
        apply o.transferred (h := h) (vs := vs) (g := g) (args := args) _ k
        intro l
        rw [← eq,sent,resolve]
        cases l g args <;> rfl
      · cases advanced
    · cases advanced

end Offer

def reference (k : Calls H V) : List (Offer V L O P H) → Calls H V
  | [] => k
  | o :: os => layer o.source (reference k os)

/-- The count is the number of committed source calls. An attempted
but declined turn can still incur an implementation cost. -/
def batch : List (Offer V L O P H) → State V H → State V H × Nat
  | [], s => (s,0)
  | o::os, s =>
    match o.tick s with
    | none => (s,0)
    | some t => let b := batch os t; (b.1,b.2+1)

theorem current [Nontrivial V] (k : Calls H V) (offers : List (Offer V L O P H)) (s : State V H) :
    let b := batch offers s
    b.2 ≤ offers.length ∧
      readback (reference k (offers.drop b.2)) b.1 = readback (reference k offers) s := by
  induction offers generalizing s with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons o os ih =>
    rw [batch]
    cases hit : o.tick s with
    | none => exact ⟨Nat.zero_le _,rfl⟩
    | some t =>
      obtain ⟨le,eq⟩ := ih t
      exact ⟨Nat.succ_le_succ le,eq.trans (o.tick_exact (reference k os) hit).symm⟩

end Mettapedia.Machines.RegisterCode.TailRegion
