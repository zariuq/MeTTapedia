module

public import Mettapedia.Machines.ContextFactorization

/-! # Separating observations for scoped reuse -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScopedReuseControls

open ScopedFactReads
open ContextFactorization
open ReadOnlyQuery (Program run)
open PositiveWitnesses

def ask (n : Nat) : Query Nat := ⟨∅,fun x => x == n⟩

/-- Try the left branch before the right. The first successful
read fixes the answer. -/
def first : Program (Query Nat) (Finset Nat) (Option Nat) :=
  .read (ask 1) fun xs =>
    if 1 ∈ xs then .pure (some 1)
    else .read (ask 2) fun ys =>
      if 2 ∈ ys then .pure (some 2) else .pure none

def before := summarize (run (read {2}) first).reads

theorem consumed : before.used = {2} ∧ before.asked 1 = true ∧ before.asked 2 = true ∧
    before.asked 3 = false := by decide +kernel

theorem unrelated : before.accept {2,3} = true ∧
    run (read {2,3}) first = run (read {2}) first := by
  have yes : before.accept {2,3} = true := by decide +kernel
  exact ⟨yes,(run_iff first).mp yes⟩

theorem removed : before.accept ∅ = false ∧
    (run (read ∅) first).answer = none := by decide +kernel

theorem earlier : before.used ⊆ {1,2} ∧ before.accept {1,2} = false ∧
    (run (read {2}) first).answer = some 2 ∧
    (run (read {1,2}) first).answer = some 1 := by decide +kernel

theorem new_class :
    (mask id (fun n => n == 2) before.asked before).accept {1,2} = true ∧
    before.accept {1,2} = false := by decide +kernel

theorem shadow :
    let localOne : Query Nat := ⟨{1}, fun x => x == 1⟩
    let p : Program (Query Nat) (Finset Nat) (Finset Nat) := .read localOne .pure
    let frame := summarize (run (read {1}) p).reads
    frame.used = ∅ ∧ frame.accept ∅ = true ∧
      (run (read ∅) p).answer = {1} := by decide +kernel

def note : Nat → ContextVisibility.Fact Nat
  | 0 => ⟨none,[],[]⟩
  | 1 => ⟨some 0,[0],[1]⟩
  | 2 => ⟨some 0,[1],[2]⟩
  | _ => ⟨some 0,[],[]⟩

theorem binding_order :
    named note [0,3,1,1,4,2] = [0,1,1,2] ∧
    named note [0,3,1,1,4,2] ≠ named note [0,3,2,1,1,4] ∧
    facts note [0,3,1,1,4,2] = {3,4} := by decide +kernel

/-- An idempotent lookup may forget multiplicity. An occurrence
counter still sees the two copies. -/
theorem multiplicity : facts note [3] = facts note [3,3] ∧
    named note [3] = named note [3,3] ∧ ([3] : List Nat).length ≠ [3,3].length :=
  by decide +kernel

def pick : Theory Nat Bool Nat
  | true => .ask (.facts ⟨∅,fun _ => true⟩ id) .give
  | false => .ask (.call true {1}) .give

theorem choices (facts : Finset Nat) (n : Nat) :
    Provable pick facts true n ↔ n ∈ facts := by
  rw [unfolding]
  simp [pick,ReadOnlyAlternatives.Layer.Yields,Replies,visible]

theorem selected : Uses pick (pick true) 2 {2} := by
  have hit := Uses.fact (body := pick) (q := ⟨∅,fun _ => true⟩) (f := 2)
    (project := id) (next := .give) rfl (.give _)
  simpa only [pick,id_eq,Finset.sdiff_empty,Finset.union_empty] using hit

theorem narrow :
    Provable pick ∅ false 1 ∧ ¬Provable pick ∅ true 1 := by
  rw [unfolding,choices]
  simp [pick,ReadOnlyAlternatives.Layer.Yields,Replies,choices]

theorem alternative : Provable pick {1,2} true 2 ∧
    (∃ z, Provable pick {1,2} true z ∧ z = 1) ∧ (2 : Nat) ≠ 1 :=
  ⟨reuse selected (by decide),⟨1,(choices ..).mpr (by decide),rfl⟩,by decide⟩

theorem first_changes :
    ¬∀ xs, [1,2].Perm xs → xs.head?.map id = some (2 : Nat) := by
  have full : ∀ n : Nat, n ∈ [1,2] ↔ Provable pick {1,2} true n := by simp [choices]
  intro keep
  have unique := (first_iff [1,2] full alternative.1 id).mp keep
  exact (by decide : (1 : Nat) ≠ 2) (unique 1 ((choices ..).mpr (by decide)))

def cycle : Theory Nat Bool Nat :=
  fun key => .ask (.call (!key) ∅) .give

theorem unsupported (key : Bool) (x : Finset Nat) (n : Nat) :
    ¬ Provable cycle x key n := by
  intro got
  exact got (fun _ _ _ => False) (by
    intro world q v proof
    obtain ⟨_,bad,_⟩ := proof
    exact bad)

end Mettapedia.Machines.ScopedReuseControls
