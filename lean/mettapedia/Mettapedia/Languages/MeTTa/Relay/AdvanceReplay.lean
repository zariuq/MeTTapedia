module

public import Mettapedia.Languages.MeTTa.Relay.ReplayMemory
public import Mathlib.Data.Fintype.Prod

/-!
# Pricing a replay decision before the edit is known

An edit can lose many replies. Single withdrawals detect exactly the
dependencies on old replies, including those from failed branches.
If every old reply was used, either the assignment grows (every stack
is safe) or the producer is stale (no stack is safe). Only when there
is a spare key can the consumer's selective use of it reveal membership
in the answer support.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.AdvanceReplay

open Handler AllResults RetainedAnswers RequestFrontier ContinuationFlow ReplayMemory
open Mettapedia.GSLT.Core

variable {Q A B : Type} {R : Q → Type} {old new : Known R}

/-- Only the number of already answered questions enters the bound.
Unanswered questions and reply types need not be finite. -/
abbrev Key (old : Known R) := {q // ∃ a, old q = some a}

noncomputable def dropKey (old : Known R) (i : Key old) : Known R := by
  classical
  exact fun q => if i.val = q then none else old q

theorem single_edits (p : Program Q R A) :
    Preserves old new p ↔
      ∀ i : Key old, new i.val ≠ old i.val → Preserves old (dropKey old i) p := by
  induction p with
  | ret | fail => simp [Preserves]
  | choose p q ip iq =>
    rw [Preserves, ip, iq]
    simp only [Preserves, forall_and]
  | ask q k ih =>
    cases h : old q with
    | none => simp [Preserves, h]
    | some a =>
      simp only [Preserves, h, Option.some.injEq, forall_eq']
      rw [ih]
      constructor
      · rintro ⟨eq, more⟩ i lost
        have ne : i.val ≠ q := by
          intro e
          exact lost (by rw [e, eq, h])
        exact ⟨by simp [dropKey, ne, h], more i lost⟩
      · intro all
        refine ⟨?_, fun i lost => (all i lost).2⟩
        by_contra changed
        have bad := (all ⟨q, a, h⟩ (by simpa [h] using changed)).1
        simp [dropKey] at bad

theorem cut_iff (s : Snapshot old A) :
    CurrentCut new s ↔
      ∀ i : Key old, new i.val ≠ old i.val → CurrentCut (dropKey old i) s := by
  obtain ⟨p, d⟩ := s.property
  simpa [CurrentCut, d.reusable, Current] using (single_edits (old := old) (new := new) p)

def testsBefore (old : Known R) (A : Type) : PolicyFamily (Snapshot old A) where
  Policy := Known R × (Σ B : Type, Stack Q R A B)
  Result _ := Prop
  decide t s := CanReuse t.1 s t.2.2

def spare (s : Snapshot old A) : Set (Key old) :=
  { i | CurrentCut (dropKey old i) s }

abbrev Record (old : Known R) (A : Type) :=
  Option ({u : Set (Key old) // u ≠ ∅} × Finset A)

variable [DecidableEq A]

noncomputable def retain (s : Snapshot old A) : Record old A := by
  classical
  exact if h : spare s = ∅ then none
    else some (⟨spare s, h⟩, (ready (visible s.val)).toFinset)

def read (new : Known R) (c : Stack Q R A B) : Record old A → Prop
  | none => Refines old new
  | some (u, xs) =>
      (∀ i : Key old, new i.val ≠ old i.val → i ∈ u.val) ∧ admits old new c (some xs)

theorem read_iff (s : Snapshot old A) (c : Stack Q R A B) :
    read new c (retain s) ↔ CanReuse new s c := by
  classical
  rw [retain, reuse_iff, cut_iff]
  split
  · rename_i h
    rw [read]
    constructor
    · exact fun grow => ⟨fun i lost => by
        obtain ⟨a, h⟩ := i.property
        exact (lost ((grow _ _ h).trans h.symm)).elim, fun _ _ => grow.preserves _⟩
    · rintro ⟨ok, _⟩ q a ha
      by_contra changed
      have impossible : (⟨q, a, ha⟩ : Key old) ∈ spare s :=
        ok _ (by simpa [ha] using changed)
      simp [h] at impossible
  · simp [read, admits, spare, StableAtAnswers]

theorem stores (old : Known R) (A : Type) [DecidableEq A] :
    (testsBefore old A).SupportsReadout retain :=
  ⟨{ run := fun t => read t.1 t.2.2
     agrees := fun t s => propext (read_iff s t.2.2) }⟩

/-- A single deleted key and at most one frame separate any two records. -/
theorem characterize (s t : Snapshot old A) :
    (testsBefore old A).PolicyEquivalent s t ↔ retain s = retain t := by
  classical
  constructor
  · intro h
    have single (i : Key old) : summary (dropKey old i) s = summary (dropKey old i) t := by
      obtain ⟨a, read⟩ := i.property
      refine (separates read (new := dropKey old i) (by simp [dropKey]) s t).mp ?_
      exact fun c => h (dropKey old i, c)
    have eq : spare s = spare t := by
      ext i
      have u := single i
      change CurrentCut (dropKey old i) s ↔ CurrentCut (dropKey old i) t
      simp only [summary] at u
      split_ifs at u <;> simp_all only [iff_self]
    unfold retain
    by_cases empty : spare s = ∅
    · simp [← eq, empty]
    · obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr empty
      have hs : CurrentCut (dropKey old i) s := hi
      have ht : CurrentCut (dropKey old i) t := (show i ∈ spare t by rwa [← eq])
      have same := single i
      simp [summary, hs, ht] at same
      simp [← eq, empty, same]
  · intro h t'
    change CanReuse t'.1 s t'.2.2 = CanReuse t'.1 t t'.2.2
    exact propext (by rw [← read_iff, ← read_iff, h])

section Witness

/-- Ask exactly the selected keys and discard the replies. Choosing
which results to return is independent of the earlier questions. -/
def consult (old : Known R) (xs : List A) : List (Key old) → Program Q R A
  | [] => offer xs
  | i :: is => .ask i.val (fun _ => consult old xs is)

omit [DecidableEq A] in
theorem consult_ready (old : Known R) (xs : List A) (is : List (Key old)) :
    ready (run old (consult old xs is)) = (xs : Multiset A) := by
  induction is with
  | nil =>
    rw [consult, ← (offered old xs).visible_eq]
    exact actual xs
  | cons i is ih =>
    obtain ⟨a, read⟩ := i.property
    simp [consult, run, read, ih]

omit [DecidableEq A] in
theorem consult_spare (old : Known R) (xs : List A) (is : List (Key old)) (i : Key old) :
    Preserves old (dropKey old i) (consult old xs is) ↔ i ∉ is := by
  induction is with
  | nil =>
    simp only [consult, List.not_mem_nil, not_false_eq_true, iff_true]
    induction xs <;> simp_all [offer, Preserves]
  | cons j is ih =>
    obtain ⟨a, read⟩ := j.property
    by_cases same : i = j
    · subst j
      simp [consult, Preserves, dropKey, read]
    · have ne : i.val ≠ j.val := fun h => same (Subtype.ext h)
      have good : dropKey old i j.val = some a := by simp [dropKey, ne, read]
      simp [consult, Preserves, good, read, ih, same]

theorem realize [Fintype (Key old)] (u : Set (Key old)) (xs : Finset A) :
    ∃ s : Snapshot old A, spare s = u ∧ (ready (visible s.val)).toFinset = xs := by
  classical
  let is := uᶜ.toFinset.toList
  obtain ⟨f, d⟩ := realizes old [] (consult old xs.toList is)
  refine ⟨⟨f, _, d⟩, ?_, ?_⟩
  · ext i
    change (∃ h, Resumes (dropKey old i) f h) ↔ i ∈ u
    rw [d.reusable, consult_spare]
    simp [Current, is]
  · change (ready (visible f)).toFinset = xs
    rw [d.visible_eq, consult_ready]
    simp

end Witness

variable [Fintype (Key old)]

theorem attainable : Function.Surjective (retain (old := old) (A := A)) := by
  classical
  rintro (_ | ⟨⟨u, h⟩, xs⟩)
  · obtain ⟨s, eq, _⟩ := realize (old := old) ∅ (∅ : Finset A)
    exact ⟨s, by simp [retain, eq]⟩
  · obtain ⟨s, eq, seen⟩ := realize u xs
    exact ⟨s, by simp [retain, eq, h, seen]⟩

open scoped Classical in
omit [DecidableEq A] in
theorem labels [Fintype A] :
    Fintype.card (Record old A) =
      (2 ^ Fintype.card (Key old) - 1) * 2 ^ Fintype.card A + 1 := by
  classical
  have n : Fintype.card {u : Set (Key old) // u ≠ ∅} =
      2 ^ Fintype.card (Key old) - 1 := by
    rw [Fintype.card_subtype_compl (fun u : Set (Key old) => u = ∅)]
    simp
  unfold Record
  rw [Fintype.card_option, Fintype.card_prod, n, Fintype.card_finset]

/-- Exact budget before the next assignment and consumer are revealed.
Counts labels, not bits and not the space required to resume a search. -/
theorem capacity [Fintype A] (M : Type) [Fintype M] :
    (∃ encode : Snapshot old A → M, (testsBefore old A).SupportsReadout encode) ↔
      (2 ^ Fintype.card (Key old) - 1) * 2 ^ Fintype.card A + 1 ≤ Fintype.card M := by
  classical
  have inhabited : Nonempty (Snapshot old A) := ⟨offeredCut old []⟩
  rw [← labels (A := A) (old := old)]
  exact label_budget _ _ attainable characterize M

end Mettapedia.Languages.MeTTa.Relay.AdvanceReplay
