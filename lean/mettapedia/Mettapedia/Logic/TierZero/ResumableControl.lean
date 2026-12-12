module

public import Mettapedia.Logic.TierZero.TransactionalControl

/-! # Interruptible transactional search

Each pending alternative owns its private store and its continuation (including
bound values). Fuel counts visits to agenda entries. An interruption exposes
the pending agenda without publishing a store. A revision check at publication
serializes competing successful plans against the original snapshot.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.TransactionalControl.Resumable
open TransactionalControl

universe u v
variable {J : Type u} [DecidableEq J] {A : Type v}

abbrev Agenda (J : Type u) (A : Type v) := List (Plan J A × Store J)

inductive State (J : Type u) (A : Type v) where
  | pending (jobs : Agenda J A)
  | done (answer : Option (A × Store J))

def children (order : Order J) (op : Action J) (k : Option J → Plan J A) (s : Store J) : Agenda J A :=
  (candidates order s op).map fun (v,t) => (k v,t)

def tick (order : Order J) : State J A → State J A
  | .done a => .done a
  | .pending [] => .done none
  | .pending ((.yield a,s) :: _) => .done (some (a,s))
  | .pending ((.fail,_) :: rest) => .pending rest
  | .pending ((.choose l r,s) :: rest) => .pending ((l,s) :: (r,s) :: rest)
  | .pending ((.act op k,s) :: rest) => .pending (children order op k s ++ rest)

def advance (order : Order J) : Nat → State J A → State J A
  | 0,q => q
  | n+1,q => advance order n (tick order q)

theorem advance_add (order : Order J) (m n : Nat) (q : State J A) :
    advance order (m+n) q = advance order n (advance order m q) := by
  induction m generalizing q with
  | zero => simp [advance]
  | succ m ih => simpa only [Nat.succ_add,advance] using ih (tick order q)

def outcomes (order : Order J) : State J A → Option (A × Store J)
  | .done a => a
  | .pending jobs => (jobs.flatMap fun (p,s) => all order p s).head?

theorem tick_outcomes (order : Order J) (q : State J A) :
    outcomes order (tick order q) = outcomes order q := by
  cases q with
  | done => rfl
  | pending jobs =>
    cases jobs with
    | nil => rfl
    | cons job rest =>
      obtain ⟨p,s⟩ := job
      cases p <;> simp [tick,outcomes,all,children,List.flatMap_append,List.flatMap_map,
        List.append_assoc]

theorem advance_outcomes (order : Order J) (n : Nat) (q : State J A) :
    outcomes order (advance order n q) = outcomes order q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => exact (ih (tick order q)).trans (tick_outcomes order q)

def start (p : Plan J A) (s : Store J) : State J A := .pending [(p,s)]

theorem completed_first (order : Order J) (n : Nat) (p : Plan J A) (s : Store J)
    {out : Option (A × Store J)} (finished : advance order n (start p s) = .done out) :
    first order p s = out := by
  have agrees := advance_outcomes order n (start p s)
  rw [finished] at agrees
  simpa [start,outcomes,first_eq_head] using agrees.symm

/-- Count all remaining private jobs, including those after a possible winner. -/
def visits (order : Order J) : Plan J A → Store J → Nat
  | .yield _,_ | .fail,_ => 1
  | .choose l r,s => visits order l s + visits order r s + 1
  | .act op k,s => ((candidates order s op).map (fun (v,t) => visits order (k v) t)).sum + 1

def cost (order : Order J) : State J A → Nat
  | .done _ => 0
  | .pending jobs => (jobs.map (fun (p,s) => visits order p s)).sum + 1

theorem tick_decreases (order : Order J) (jobs : Agenda J A) :
    cost order (tick order (.pending jobs)) < cost order (.pending jobs) := by
  cases jobs with
  | nil => simp [cost,tick]
  | cons job rest =>
    obtain ⟨p,s⟩ := job
    cases p <;> simp [tick,cost,visits,children,List.sum_append,List.map_map,Function.comp_def]; omega

theorem completes (order : Order J) (n : Nat) (q : State J A) (enough : cost order q ≤ n) :
    ∃ a, advance order n q = .done a := by
  induction n generalizing q with
  | zero => cases q with
            | done a => exact ⟨a,rfl⟩
            | pending jobs => simp [cost] at enough
  | succ n ih =>
    cases q with
    | done a => exact ih (.done a) (Nat.zero_le _)
    | pending jobs =>
      have lt := tick_decreases order jobs
      exact ih _ (by omega)

structure Version (J : Type u) where
  revision : Nat
  store : Store J

inductive Outcome (J : Type u) (A : Type v) where
  | paused (jobs : Agenda J A)
  | stale
  | exhausted
  | committed (answer : A)

def publishAt (base : Nat) (q : State J A) (live : Version J) : Outcome J A × Version J :=
  if base ≠ live.revision then (.stale,live) else
  match q with
  | .pending jobs => (.paused jobs,live)
  | .done none => (.exhausted,live)
  | .done (some (a,t)) => (.committed a,⟨live.revision+1,t⟩)

omit [DecidableEq J] in
theorem stale_rollback {base : Nat} {live : Version J} (q : State J A)
    (changed : base ≠ live.revision) : publishAt base q live = (.stale,live) := by
  simp [publishAt,changed]

omit [DecidableEq J] in
theorem pause_private (live : Version J) (jobs : Agenda J A) :
    publishAt live.revision (.pending jobs) live = (.paused jobs,live) := by simp [publishAt]

theorem winning_commit (order : Order J) (covers : Covers order) (live next : Version J)
    (p : Plan J A) (n : Nat) (answer : A)
    (won : publishAt live.revision (advance order n (start p live.store)) live =
      (.committed answer,next)) :
    Succeeds p live.store answer next.store ∧ next.revision = live.revision+1 := by
  cases h : advance order n (start p live.store) with
  | pending => simp [publishAt,h] at won
  | done out =>
    cases out with
    | none => simp [publishAt,h] at won
    | some result =>
      obtain ⟨a,t⟩ := result
      simp [publishAt,h] at won
      obtain ⟨rfl,rfl⟩ := won
      have firstOK := completed_first order n p live.store h
      have member := List.head?_eq_some_iff.mp ((first_eq_head order p live.store).symm.trans firstOK)
      obtain ⟨rest,eq⟩ := member
      exact ⟨(all_iff order covers ..).mp (eq ▸ List.mem_cons_self),rfl⟩

inductive Commit (order : Order J) (s t : Version J) : Prop
  | won (p : Plan J A) (fuel : Nat) (a : A) :
    publishAt s.revision (advance order fuel (start p s.store)) s = (.committed a,t) → Commit order s t

theorem commit_increases (order : Order J) (covers : Covers order) {s t : Version J}
    (c : Commit (A := A) order s t) : t.revision = s.revision+1 := by
  obtain ⟨p,n,a,h⟩ := c
  exact (winning_commit order covers s t p n a h).2

theorem history_version (order : Order J) (covers : Covers order) {s t : Version J}
    (h : Relation.ReflTransGen (Commit (A := A) order) s t) :
    s = t ∨ s.revision < t.revision := by
  induction h with
  | refl => exact .inl rfl
  | tail _ step ih =>
    have inc := commit_increases order covers step
    rcases ih with rfl | lt <;> exact .inr (by omega)

/-- A cursor resumed after another client's winning commit cannot publish its
old candidate. With no intervening commit it publishes only the original
plan's complete answer and complete store. -/
theorem resumed_publication (order : Order J) (covers : Covers order)
    (base live next : Version J) (p : Plan J A) (m n : Nat) (answer : A)
    (history : Relation.ReflTransGen (Commit (A := A) order) base live)
    (won : publishAt base.revision (advance order n (advance order m (start p base.store))) live =
      (.committed answer,next)) :
    base = live ∧ Succeeds p live.store answer next.store ∧ next.revision = live.revision+1 := by
  rcases history_version order covers history with rfl | newer
  · rw [← advance_add] at won
    exact ⟨rfl,winning_commit order covers _ _ _ _ _ won⟩
  · rw [stale_rollback _ (by omega)] at won
    cases won

end Mettapedia.Logic.TierZero.TransactionalControl.Resumable
