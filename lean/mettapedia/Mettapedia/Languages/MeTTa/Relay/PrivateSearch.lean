module

public import Mettapedia.Machines.ValidatedCommit

/-!
# The work before the first publication

An adaptive transaction reads a store and proposes writes. Other clients can
commit a batch between reading and validation. Only an unobserved, pure
proposal can be discarded. After a successful validation there is exactly
one publication and the remaining clients continue on its result.

Every finite schedule has a last gap free of interference. No assumption
is made that an infinite execution will eventually have such a gap.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PrivateSearch

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ValidatedCommit

universe u v
variable {K : Type u} {V : Type v}

structure Result (K : Type u) (V : Type v) where
  discarded : List (Proposal K V)
  accepted : Proposal K V
  final : K → V

variable [DecidableEq K]

/-- Each batch lists the other transactions executed before the next
validation. If the schedule runs out we have an uncontended attempt. -/
def visit [DecidableEq V] (q : Transaction K V) (s : K → V) :
    List (List (Transaction K V)) → Result K V
  | [] => ⟨[], propose s q, write s (propose s q).writes⟩
  | gap :: more =>
    let now := serial s gap
    let candidate := propose s q
    match commit now candidate with
    | some next => ⟨[], candidate, serial next more.flatten⟩
    | none =>
      let later := visit q now more
      {later with discarded := candidate :: later.discarded}

/-- A concrete disagreement for each discarded proposal, in order. -/
inductive Misses (q : Transaction K V) :
    (K → V) → List (List (Transaction K V)) → List (Proposal K V) → Prop
  | nil (s) : Misses q s [] []
  | cons {s gap rest seen} (r : K × V) (asked : r ∈ (propose s q).reads)
      (changed : serial s gap r.1 ≠ r.2)
      (later : Misses q (serial s gap) rest seen) :
      Misses q s (gap :: rest) (propose s q :: seen)

variable {q : Transaction K V} {s : K → V}
    {gaps : List (List (Transaction K V))} {seen : List (Proposal K V)}

theorem Misses.length (h : Misses q s gaps seen) : seen.length = gaps.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem append (s : K → V) (a b : List (Transaction K V)) :
    serial s (a ++ b) = serial (serial s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

variable [DecidableEq V]

/-- Insert the accepted transaction exactly once in the competitors'
schedule. Its complete adaptive observation agrees there, including its
read order and multiplicity. There is a reason for every earlier miss. -/
theorem placement (q : Transaction K V) (s : K → V)
    (gaps : List (List (Transaction K V))) :
    ∃ lost last rest, gaps ++ [[]] = lost ++ last :: rest ∧
      Misses q s lost (visit q s gaps).discarded ∧
      (visit q s gaps).accepted = propose (serial s (lost.flatten ++ last)) q ∧
      (visit q s gaps).final = serial s (lost.flatten ++ last ++ q :: rest.flatten) := by
  induction gaps generalizing s with
  | nil => exact ⟨[], [], [], rfl, .nil s, rfl, rfl⟩
  | cons gap more ih =>
    cases h : commit (serial s gap) (propose s q) with
    | some t =>
      have same : run (serial s gap) q = run s q := by
        apply run_eq_of_agrees
        by_contra changed
        rw [(commit_refused_iff s (serial s gap) q).mpr changed] at h
        contradiction
      refine ⟨[], gap, more ++ [[]], rfl, ?_, ?_, ?_⟩
      · simpa only [visit, h] using Misses.nil (q := q) s
      · simp only [visit, h]
        simp [propose, same]
      · have step := commit_fresh s (serial s gap) q t h
        simp [visit, h, append, serial, step]
    | none =>
      have changed := (commit_refused_iff s (serial s gap) q).mp h
      unfold Agrees at changed
      push Not at changed
      obtain ⟨r, mem, diff⟩ := changed
      obtain ⟨lost, last, rest, eq, misses, same, final⟩ := ih (serial s gap)
      refine ⟨gap :: lost, last, rest, by rw [List.cons_append, List.cons_append, eq], ?_, ?_, ?_⟩
      · simpa only [visit, h] using Misses.cons r mem diff misses
      · simp only [visit, h, List.flatten_cons, List.append_assoc, append, same]
      · simp only [visit, h, List.flatten_cons, List.append_assoc, append] at final ⊢
        exact final

theorem bound (q : Transaction K V) (s : K → V) (gaps : List (List (Transaction K V))) :
    (visit q s gaps).discarded.length + 1 ≤ gaps.length + 1 := by
  obtain ⟨lost, last, rest, eq, misses, _⟩ := placement q s gaps
  rw [misses.length]
  have sizes := congrArg List.length eq
  simp at sizes
  omega

open Mettapedia.Machines.ValidatedCommit.Controls (increment)

/-- Every rival step changes the queried key. It forces a new computation,
and every one of those computations counts towards the cost. -/
theorem competing (i : Nat) (s : Nat → Nat) (n : Nat) :
    let result := visit (increment i) s (List.replicate n [increment i])
    result.discarded.length = n ∧ result.final i = s i + n + 1 := by
  induction n generalizing s with
  | zero => simp [visit, increment, propose, run, write]
  | succ n ih =>
    let t := serial s [increment i]
    have atKey : t i = s i + 1 := by simp [t, serial, increment, run, write]
    have missed : commit t (propose s (increment i)) = none := by
      rw [commit_refused_iff]
      intro agrees
      have wrong : t i = s i := agrees (i, s i) (by simp [increment, run])
      omega
    rw [List.replicate_succ]
    simp only [visit, show serial s [increment i] = t from rfl, missed]
    obtain ⟨len, endAt⟩ := ih t
    exact ⟨congrArg Nat.succ len, endAt.trans (by rw [atKey]; omega)⟩

/-- A rival touching a different key costs no retry. -/
theorem apart (s : Nat → Nat) (i j : Nat) (different : i ≠ j) :
    (visit (increment i) s [[increment j]]).discarded = [] := by
  have ok : commit (serial s [increment j]) (propose s (increment i)) ≠ none := by
    rw [Ne, commit_refused_iff, not_not]
    simp [Agrees, run, increment, serial, write, different]
  cases h : commit (serial s [increment j]) (propose s (increment i)) with
  | none => exact (ok h).elim
  | some _ => simp only [visit, h]

end Mettapedia.Languages.MeTTa.Relay.PrivateSearch
