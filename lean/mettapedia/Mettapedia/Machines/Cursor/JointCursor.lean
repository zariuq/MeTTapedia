module

public import Mettapedia.Machines.Cursor.JointScheduleCost
public import Mettapedia.Machines.Cursor.PollingBounds

/-!
# A maximal-choice cursor that can pause between branches

There is one pending record per unexplored sibling plus the current
branch. Popping one record produces a choice or makes progress. No
schedule or list of answers is computed by the transition. The size
and the contents of the remaining traversal are used only in its proof.

A branch visit counts once. The general polling protocol also observes
an empty stack with a final poll. A caller that owns the stack can see
emptiness without a further branch visit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices.Plan

open Mettapedia.TypeTheory
open Polling

variable {α : Type} [DecidableEq α] (p : Plan α) (pick : Pivot α)

structure Pending (α : Type) where
  available : Finset α
  skipped : Finset α
  selected : Finset α

abbrev Stack (α : Type) := List (Pending α)

def initial (s : Finset α) : Stack α := [⟨s,∅,∅⟩]

open Classical in
noncomputable def pollBranch : Pull (Stack α) (Finset α)
  | [] => (.exhausted,[])
  | ⟨s,x,a⟩ :: rest =>
    if p.Blocked s x then (.progress,rest)
    else if h : s.Nonempty then
      let i := (pick s h).val
      let later := if p.Forced s i then rest else ⟨s.erase i,insert i x,a⟩ :: rest
      (.progress,⟨p.after s i,p.after x i,insert i a⟩ :: later)
    else (.item a,rest)

noncomputable def work : Stack α → Nat
  | [] => 0
  | ⟨s,x,_⟩ :: rest => (p.schedule pick s x).visits + work rest

noncomputable def contents : Stack α → List (Finset α)
  | [] => []
  | ⟨s,x,a⟩ :: rest =>
    (p.schedule pick s x).answers.map (a ∪ ·) ++ contents rest

private theorem join_eq (a : Finset α) (i : α) :
    (fun s : Finset α => a ∪ s) ∘ insert i = fun s => insert i a ∪ s := by
  funext s
  ext j
  simp only [Function.comp_apply,Finset.mem_union,Finset.mem_insert]
  tauto

theorem visit (task : Pending α) (tail : Stack α) :
    let r := p.pollBranch pick (task :: tail)
    p.work pick (task :: tail) = p.work pick r.2 + 1 ∧
    match r.1 with
    | .item a => p.contents pick (task :: tail) = a :: p.contents pick r.2
    | .progress => p.contents pick (task :: tail) = p.contents pick r.2
    | _ => False := by
  classical
  rcases task with ⟨s,x,a⟩
  simp only [pollBranch,work,contents]
  rw [schedule]
  split
  · simp [Nat.add_comm]
  split
  · next _ h =>
    by_cases forced : p.Forced s (pick s h).val <;>
      simp [forced,work,contents,join_eq, List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  · simp [Nat.add_comm]

theorem drain (jobs : Stack α) :
    Reads (p.pollBranch pick) .all jobs (p.work pick jobs + 1)
      (p.contents pick jobs) .exhausted [] := by
  cases jobs with
  | nil => exact .empty rfl
  | cons task tail =>
    have step := p.visit pick task tail
    generalize h : p.pollBranch pick (task :: tail) = r at step
    rcases r with ⟨reply,next⟩
    obtain ⟨charged,observed⟩ := step
    change p.work pick (task :: tail) = p.work pick next + 1 at charged
    have more := drain next
    rw [charged]
    cases reply with
    | progress =>
      change p.contents pick (task :: tail) = p.contents pick next at observed
      rw [observed]
      exact .progress h more
    | item t =>
      change p.contents pick (task :: tail) = t :: p.contents pick next at observed
      rw [observed]
      exact .item h more
    | exhausted | failed => exact False.elim observed
termination_by p.work pick jobs
decreasing_by omega

theorem complete (s : Finset α) :
    Reads (p.pollBranch pick) .all (initial s) ((p.schedule pick s ∅).visits + 1)
      (p.schedule pick s ∅).answers .exhausted [] := by
  simpa [initial,work,contents] using p.drain pick (initial s)

/-- Exact exhaustion after any division of the scheduler fuel, including
a cut in the middle of a sequence of unsuccessful branches. -/
theorem resumed (s : Finset α) (a b : Nat) (n : Nat) (xs : List (Finset α)) :
    resume (provider (p.pollBranch pick)) (client (Finset α) .all) (fun _ _ => 1) b
        (start (p.pollBranch pick) .all a (initial s)) =
      result (p.pollBranch pick) .all n xs .exhausted [] ↔
      n < a + b ∧ n = (p.schedule pick s ∅).visits + 1 ∧ xs = (p.schedule pick s ∅).answers := by
  rw [resumed_iff]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro observed
    have same := observed.unique (p.complete pick s)
    exact ⟨same.1,same.2.1⟩
  · rintro ⟨rfl,rfl⟩
    exact p.complete pick s

theorem maximal_results (s : Finset α) {n : ℕ} {xs : List (Finset α)} {t : Stack α}
    (seen : Reads (p.pollBranch pick) .all (initial s) n xs .exhausted t) :
    xs.Nodup ∧ ∀ u, u ∈ xs ↔ u ∈ p.search s ∅ := by
  obtain ⟨_,rfl,_,_⟩ := seen.unique (p.complete pick s)
  obtain ⟨distinct,ok⟩ := p.schedule_correct pick s ∅
  exact ⟨distinct,fun u => (ok u).trans (p.search_exact ..).symm⟩

end Mettapedia.Machines.Cursor.JointChoices.Plan
