module

public import Mettapedia.Machines.ReachableTests

/-!
# Watch observations of a tentative equation

A raw equation either fails before publication or proposes a sequence
of writes. In the latter case the observer might run a hook before it
rolls the bindings back. Failure of the hook can change the truth of
negation. An effect or exception is also observable.

Only the coordinates actually written matter for deciding silence.
For a table with arbitrary watch bits, even an adaptive reader needs
every distinct written coordinate on a silent run. On a noisy run
one witness suffices to resume the ordinary observer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SilentTrials

open ConstraintPropagation (TableState)
open ConstraintPropagation.ClosedCall ReadOnlyQuery

variable {V A G : Type} [DecidableEq V]

theorem grows (s : TableState V A G) (writes : List (V × A)) :
    s.woken.length ≤ (individual s writes).woken.length := by
  induction writes generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨v,a⟩ := x
    refine Nat.le_trans ?_ (ih (s.bind v a))
    simp [TableState.bind]

/-- A hook indexed at several coordinates may disappear from the later
watch lists. Its first awakening is still visible in the queue. -/
theorem silent_iff (s : TableState V A G) (writes : List (V × A)) :
    (individual s writes).woken = s.woken ↔ ∀ w ∈ writes, s.watching w.1 = [] := by
  refine ⟨?_, fun quiet => by rw [unwatched s writes quiet]; rfl⟩
  induction writes generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨v,a⟩ := x
    intro same
    have le := grows (s.bind v a) xs
    rw [individual] at same
    rw [same] at le
    have first : s.watching v = [] := by
      simpa [TableState.bind] using le
    rw [one s v a first] at same
    exact List.forall_mem_cons.mpr ⟨first, ih (batch s [(v,a)]) same⟩

omit [DecidableEq V] in
def ask : List V → Program V Bool Bool
  | [] => .pure true
  | v :: tail => .read v fun ok => if ok then ask tail else .pure false

omit [DecidableEq V] in
theorem tested (cells : V → Bool) (keys : List V) :
    (run cells (ask keys)).answer = ReachableTests.clear keys cells := by
  induction keys with
  | nil => rfl
  | cons v tail ih =>
    cases h : cells v <;> simp [ask, run, h, ih, ReachableTests.clear]

omit [DecidableEq V] in
theorem all_if_clear (cells : V → Bool) (keys : List V)
    (ok : ReachableTests.clear keys cells = true) :
    (run cells (ask keys)).reads.map Prod.fst = keys := by
  induction keys with
  | nil => rfl
  | cons v tail ih =>
    simp only [ReachableTests.clear, List.all_cons, Bool.and_eq_true] at ok
    simp [ask, run, ok.1, ih ok.2]

omit [DecidableEq V] in
theorem hit_if_blocked (cells : V → Bool) (keys : List V)
    (no : (run cells (ask keys)).answer = false) :
    ∃ pre k, (run cells (ask keys)).reads = pre ++ [(k,false)] ∧
      k ∈ keys ∧ cells k = false := by
  induction keys with
  | nil => simp [ask, run] at no
  | cons v tail ih =>
    cases h : cells v with
    | false => exact ⟨[], v, by simp [ask, run, h], by simp, h⟩
    | true =>
      simp [ask, run, h] at no
      obtain ⟨pre,k,eq,mem,absent⟩ := ih no
      exact ⟨(v,true) :: pre, k, by simp [ask, run, h, eq], by simp [mem], absent⟩

/-- On a clear input this reader meets the lower bound against all
read-only decision trees, including trees inspecting other locations. -/
theorem minimum (cells : V → Bool) (keys : List V)
    (ok : ReachableTests.clear keys cells = true) (tree : Program V Bool Bool)
    (correct : ∀ bits, (run bits tree).answer = ReachableTests.clear keys bits) :
    (run cells (ask keys.dedup)).reads.length ≤ (run cells tree).reads.length := by
  have clear : ReachableTests.clear keys.dedup cells = true := by
    simpa [ReachableTests.clear, List.all_eq_true] using ok
  have sub : keys.dedup ⊆ (run cells tree).reads.map Prod.fst := by
    intro k mem
    exact ReachableTests.necessary keys tree correct cells ok k (List.mem_dedup.mp mem)
  have length := List.Nodup.length_le_of_subset (List.nodup_dedup keys) sub
  rw [← all_if_clear cells _ clear] at length
  simpa only [List.length_map] using length

omit [DecidableEq V] in
def quietAt (s : TableState V A G) (v : V) := (s.watching v).isEmpty

theorem decide_queue (s : TableState V A G) (writes : List (V × A)) :
    (run (quietAt s) (ask (writes.map Prod.fst))).answer = true ↔
      (individual s writes).woken = s.woken := by
  rw [tested, silent_iff]
  simp [ReachableTests.clear, List.all_eq_true, quietAt]

/-- No result of a watched trial is predicted. The observer determines
both the verdict and the externally visible events, in order. -/
inductive Verdict (E : Type)
  | succeeds
  | fails
  | raises (reason : E)
  deriving DecidableEq

variable {E T : Type}

/-- An absent proposal is a failed raw unification. A successful one is
discarded by negation, after any newly awakened goals have had a turn. -/
def negateTrial (s : TableState V A G)
    (observe : TableState V A G → Verdict E × List T)
    (proposal : Option (List (V × A))) : Verdict E × List T :=
  match proposal with
  | none => (.succeeds, [])
  | some ws =>
    let t := individual s ws
    if t.woken = s.woken then (.fails, []) else observe t

def inspectTrial (s : TableState V A G)
    (proposal : Option (List (V × A))) : Option (Verdict E × List T) :=
  match proposal with
  | none => some (.succeeds, [])
  | some ws =>
    if (run (quietAt s) (ask (ws.map Prod.fst))).answer then some (.fails, []) else none

theorem answers (s : TableState V A G) (proposal : Option (List (V × A)))
    (observe : TableState V A G → Verdict E × List T) :
    (inspectTrial s proposal).getD (negateTrial s observe proposal) =
      negateTrial s observe proposal := by
  cases proposal with
  | none => rfl
  | some ws =>
    simp only [inspectTrial, negateTrial, decide_queue]
    split <;> rfl

/-- Whenever the check defers, no single answer can replace the observer
for every hook implementation. -/
theorem distinct_hooks (s : TableState V A G) (writes : List (V × A))
    (defer : inspectTrial (E := Nat) (T := Nat) s (some writes) = none) :
    negateTrial s (fun _ => (.raises 7, [1])) (some writes) ≠
      negateTrial s (fun _ => (.succeeds, [])) (some writes) := by
  have ne : (individual s writes).woken ≠ s.woken := by
    intro eq
    simp [inspectTrial, (decide_queue s writes).mpr eq] at defer
  simp [negateTrial, ne]

theorem probes :
    inspectTrial (E := Nat) (T := Nat) waiting (some [(4,9),(4,7)]) = some (.fails,[]) ∧
    inspectTrial (E := Nat) (T := Nat) waiting (some [(4,9),(2,7)]) = none ∧
    inspectTrial (E := Nat) (T := Nat) waiting none = some (.succeeds,[]) := by decide

end Mettapedia.Machines.SilentTrials
