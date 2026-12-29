module

public import Mettapedia.Machines.ScopedCommit

/-!
# Returns through pending alternatives

A protected call has returned, but can still be entered again on retry.
An eager observer keeps the depth at return. A cut caps the depth of every
surviving record, and a retry cancels every return that depended on the
popped choice.

Give choices strictly increasing serials and stamp each return with the
latest serial issued. The stamps of pending returns are ordered by time
of return, which can differ from the nesting order of the calls. A cut
needs no changes to surviving stamps. On retry just the newest matching
prefix disappears. The statements concern live scopes only. Ending a
scope independently removes its record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScopedCommit.Returns

variable {α : Type*}

/-- Read a return stamp as a depth on the current newest-first stack. -/
def depth (stack : List Nat) (stamp : Nat) : Nat :=
  (stack.filter fun k => decide (k ≤ stamp)).length

theorem issued (stack : List Nat) (stamp : Nat) (past : ∀ k ∈ stack, k ≤ stamp) :
    depth stack stamp = stack.length := by
  unfold depth
  rw [List.filter_eq_self.mpr fun k h => decide_eq_true (past k h)]

theorem push (stack : List Nat) {fresh stamp : Nat} (later : stamp < fresh) :
    depth (fresh :: stack) stamp = depth stack stamp := by
  simp [depth, Nat.not_le.mpr later]

theorem full {k stamp : Nat} {stack : List Nat}
    (ordered : (k :: stack).Pairwise (· > ·)) (old : k ≤ stamp) :
    depth (k :: stack) stamp = stack.length + 1 := by
  rw [issued, List.length_cons]
  intro j hj
  rcases List.mem_cons.mp hj with rfl | mem
  · exact old
  · exact Nat.le_trans (Nat.le_of_lt ((List.pairwise_cons.mp ordered).1 j mem)) old

/-- Keeping a bottom segment gives precisely the eager depth cap. -/
theorem cut (stack : List Nat) (ordered : stack.Pairwise (· > ·)) (bound stamp : Nat) :
    depth (retainBottom bound stack) stamp = min bound (depth stack stamp) := by
  induction stack with
  | nil => simp [retainBottom, depth]
  | cons k ks ih =>
    by_cases small : bound ≤ ks.length
    · have unchanged : retainBottom bound (k :: ks) = retainBottom bound ks := by
        unfold retainBottom
        rw [List.length_cons, show ks.length + 1 - bound = ks.length - bound + 1 by omega,
          List.drop_succ_cons]
      rw [unchanged, ih (List.pairwise_cons.mp ordered).2]
      by_cases old : k ≤ stamp
      · have rest := issued ks stamp fun j mem =>
          Nat.le_trans (Nat.le_of_lt ((List.pairwise_cons.mp ordered).1 j mem)) old
        rw [full ordered old, rest]
        omega
      · rw [push ks (Nat.lt_of_not_ge old)]
    · have le : depth (k :: ks) stamp ≤ ks.length + 1 :=
        List.length_filter_le _ (k :: ks)
      simp [retainBottom, show ks.length + 1 - bound = 0 by omega, Nat.min_eq_right (by omega :
        depth (k :: ks) stamp ≤ bound)]

/-- Project to the records a client would maintain by rewriting depths. -/
def project (stack : List Nat) (pending : List (α × Nat)) : List (α × Nat) :=
  pending.map fun r => (r.1, depth stack r.2)

theorem cut_project (stack : List Nat) (ordered : stack.Pairwise (· > ·)) (bound : Nat)
    (pending : List (α × Nat)) :
    project (retainBottom bound stack) pending =
      (project stack pending).map (fun r => (r.1, min bound r.2)) := by
  simp [project, List.map_map, Function.comp_def, cut stack ordered]

theorem remove_project (stack : List Nat) (pending : List (α × Nat)) (keep : α → Bool) :
    project stack (pending.filter fun r => keep r.1) =
      (project stack pending).filter (fun r => keep r.1) := by
  simp [project, List.filter_map, Function.comp_def]

def Recent (pending : List (α × Nat)) : Prop :=
  pending.Pairwise fun r s => s.2 ≤ r.2

theorem return_recent (label : α) (stamp : Nat) (pending : List (α × Nat))
    (recent : Recent pending) (latest : ∀ r ∈ pending, r.2 ≤ stamp) :
    Recent ((label,stamp) :: pending) :=
  List.pairwise_cons.mpr ⟨latest, recent⟩

theorem remove_recent (pending : List (α × Nat)) (recent : Recent pending) (keep : α → Bool) :
    Recent (pending.filter fun r => keep r.1) :=
  recent.sublist (List.filter_sublist)

theorem push_project (stack : List Nat) (pending : List (α × Nat)) (fresh : Nat)
    (later : ∀ r ∈ pending, r.2 < fresh) :
    project (fresh :: stack) pending = project stack pending := by
  apply List.map_congr_left
  intro r mem
  simp [push stack (later r mem)]

def retry (k : Nat) (pending : List (α × Nat)) : List (α × Nat) :=
  pending.dropWhile fun r => decide (k ≤ r.2)

theorem retry_filter (k : Nat) (pending : List (α × Nat)) (recent : Recent pending) :
    retry k pending = pending.filter (fun r => decide (r.2 < k)) := by
  induction pending with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp recent
    by_cases old : k ≤ r.2
    · simpa [retry, old, Nat.not_lt.mpr old] using ih tail
    · have kept : rs.filter (fun s => decide (s.2 < k)) = rs :=
        List.filter_eq_self.mpr fun s mem => decide_eq_true
          (Nat.lt_of_le_of_lt (le s mem) (Nat.lt_of_not_ge old))
      simp [retry, old, Nat.lt_of_not_ge old, kept]

theorem retry_recent (k : Nat) (pending : List (α × Nat)) (recent : Recent pending) :
    Recent (retry k pending) :=
  recent.sublist (List.dropWhile_sublist _)

/-- The eager retry traverses all pending calls. Both observations
include identities, order, multiplicity and the remaining depths. -/
theorem retry_project {k : Nat} {stack : List Nat} (ordered : (k :: stack).Pairwise (· > ·))
    (pending : List (α × Nat)) (recent : Recent pending) :
    project stack (retry k pending) =
      (project (k :: stack) pending).filter (fun r => decide (r.2 ≤ stack.length)) := by
  rw [retry_filter k pending recent]
  clear recent
  induction pending with
  | nil => rfl
  | cons r rs ih =>
    have view (xs : List (α × Nat)) : project (k :: stack) (r :: xs) =
        (r.1, depth (k :: stack) r.2) :: project (k :: stack) xs := rfl
    by_cases old : k ≤ r.2
    · simp [view, full ordered old, Nat.not_lt.mpr old, ih]
    · have le : depth stack r.2 ≤ stack.length := List.length_filter_le _ _
      have later := Nat.lt_of_not_ge old
      simp only [view, List.filter_cons, push stack later, later, le, decide_true, ↓reduceIte]
      rw [← ih]
      rfl

/-- Charge one comparison per discarded record and at most one for
the surviving prefix boundary. -/
def probes (k : Nat) : List (α × Nat) → Nat
  | [] => 0
  | r :: rs => if k ≤ r.2 then 1 + probes k rs else 1

theorem retry_cost (k : Nat) (pending : List (α × Nat)) :
    probes k pending + (retry k pending).length ≤ 1 + pending.length := by
  induction pending with
  | nil => simp [probes, retry]
  | cons r rs ih =>
    by_cases h : k ≤ r.2
    · change probes k rs + (rs.dropWhile _).length ≤ _ at ih
      simp [probes, retry, h]
      omega
    · simp [probes, retry, h]

/-- Total tests over an arbitrary succession of retries. A return
removed on one retry cannot be charged again on the next. -/
def totalProbes : List Nat → List (α × Nat) → Nat
  | [], _ => 0
  | k :: ks, pending => probes k pending + totalProbes ks (retry k pending)

theorem total_bound (popped : List Nat) (pending : List (α × Nat)) :
    totalProbes popped pending ≤ popped.length + pending.length := by
  induction popped generalizing pending with
  | nil => simp [totalProbes]
  | cons k ks ih =>
    have tail := ih (retry k pending)
    have here := retry_cost k pending
    rw [totalProbes, List.length_cons]
    omega

/-- At the same numeric depth the replacement choice belongs to the
caller. Retrying it must leave the earlier return intact. -/
theorem recycled_depth :
    depth [2,1] 2 = depth [3,1] 3 ∧
    retry 3 [(true,2)] = [(true,2)] ∧ retry 2 [(true,2)] = [] := by
  decide

end Mettapedia.Machines.ScopedCommit.Returns
