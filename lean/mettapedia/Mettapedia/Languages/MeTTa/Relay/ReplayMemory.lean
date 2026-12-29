module

public import Mettapedia.Languages.MeTTa.Relay.ContinuationFlow
public import Mettapedia.GSLT.Core.PolicyFamilySufficiency
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset

/-!
# Memory for a question about replay

Fix the old and proposed assignments. Which information about a derived
frontier determines, for every typed consumer, whether its already derived
result can be reused? This is a question about *permission to replay a
derivation*, not a request for its result or for the witnesses of its origin.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ReplayMemory

open Handler AllResults RetainedAnswers RequestFrontier ContinuationFlow
open Mettapedia.GSLT.Core

variable {Q A B : Type} {R : Q → Type} {old new : Known R}

/-- Restrict the lower bound to frontiers that can actually be reached. -/
abbrev Snapshot (old : Known R) (A : Type) :=
  { f : Tree Q R A // ∃ p, Runs old [] p f }

def CanReuse (new : Known R) (s : Snapshot old A) (c : Stack Q R A B) : Prop :=
  ∃ g h, Follow old c s.val g ∧ Resumes new g h

def CurrentCut (new : Known R) (s : Snapshot old A) : Prop :=
  ∃ f, Resumes new s.val f

theorem reuse_iff (s : Snapshot old A) (c : Stack Q R A B) :
    CanReuse new s c ↔ CurrentCut new s ∧ StableAtAnswers old new c s.val := by
  obtain ⟨p, d⟩ := s.property
  constructor
  · rintro ⟨g, h, used, replay⟩
    obtain ⟨safe, next, r, _⟩ := (square d used h).mp replay
    exact ⟨⟨next, r⟩, safe⟩
  · rintro ⟨⟨next, r⟩, safe⟩
    obtain ⟨g, before⟩ := realizes old [] (plug c p)
    have used := (follow_iff d c).mpr before
    obtain ⟨_, _, d'⟩ := d.replay_iff.mp r
    obtain ⟨h, now⟩ := realizes new [] (plug c p)
    exact ⟨g, h, used, (square d used h).mpr ⟨safe, next, r, (follow_iff d' c).mpr now⟩⟩

def tests (old new : Known R) (A : Type) : PolicyFamily (Snapshot old A) where
  Policy := Σ B : Type, Stack Q R A B
  Result _ := Prop
  decide t s := CanReuse new s t.2

section Observations

variable [DecidableEq A]

/-- An invalid parent, or the support of the answers at a valid parent.
The cut check is semantic, not a purported executable decision procedure. -/
noncomputable def summary (new : Known R) (s : Snapshot old A) : Option (Finset A) := by
  classical
  exact if CurrentCut new s then some (ready (visible s.val)).toFinset else none

def admits (old new : Known R) (c : Stack Q R A B) : Option (Finset A) → Prop
  | none => False
  | some xs => ∀ x ∈ xs, Preserves old new (plug c (.ret x))

theorem read_summary (s : Snapshot old A) (c : Stack Q R A B) :
    admits old new c (summary new s) ↔ CanReuse new s c := by
  rw [reuse_iff]
  by_cases h : CurrentCut new s <;> simp [h, admits, summary, StableAtAnswers]

theorem sufficient (old new : Known R) (A : Type) [DecidableEq A] :
    (tests old new A).SupportsReadout (summary new) :=
  ⟨{ run := fun t => admits old new t.2
     agrees := fun t s => propext (read_summary s t.2) }⟩

/-- A one-frame observer can condition its only request on one chosen value. -/
def probe (q : Q) (x : A) : Stack Q R A A :=
  .frame (fun y => if y = x then .ask q (fun _ => .ret y) else .ret y) .here

theorem probe_iff {q : Q} {a : R q} (read : old q = some a) (lost : new q ≠ some a)
    (xs : Finset A) (x : A) :
    admits old new (probe q x) (some xs) ↔ x ∉ xs := by
  rw [admits]
  constructor
  · intro h inside
    have u := h x inside
    simp [probe, plug, continueWith, Preserves, read, lost] at u
  · intro outside y inside
    have different : y ≠ x := by rintro rfl; contradiction
    simp [probe, plug, continueWith, Preserves, different]

theorem separates {q : Q} {a : R q} (read : old q = some a) (lost : new q ≠ some a)
    (s t : Snapshot old A) :
    (tests old new A).PolicyEquivalent s t ↔ summary new s = summary new t := by
  constructor
  · intro h
    have eq (c : Stack Q R A A) :
        admits old new c (summary new s) ↔ admits old new c (summary new t) := by
      rw [read_summary, read_summary]
      exact Iff.of_eq (h ⟨A, c⟩)
    generalize summary new s = l, summary new t = r at *
    cases l <;> cases r
    · rfl
    · specialize eq .here
      simp [admits, plug, Preserves] at eq
    · specialize eq .here
      simp [admits, plug, Preserves] at eq
    · congr 1
      ext x
      specialize eq (probe q x)
      rw [probe_iff read lost, probe_iff read lost] at eq
      exact not_iff_not.mp eq
  · intro h t'
    change CanReuse new s t'.2 = CanReuse new t t'.2
    exact propext (by rw [← read_summary, ← read_summary, h])

end Observations

def leaves : List A → Tree Q R A
  | [] => .noneLeft []
  | x :: xs => .both (.answer x []) (leaves xs)

def offer : List A → Program Q R A
  | [] => .fail
  | x :: xs => .choose (.ret x) (offer xs)

theorem offered (old : Known R) (xs : List A) :
    Runs old [] (offer xs) (leaves xs) := by
  induction xs with
  | nil => exact .failed
  | cons _ _ ih => exact .fork .done ih

def offeredCut (old : Known R) (xs : List A) : Snapshot old A :=
  ⟨leaves xs, _, offered old xs⟩

theorem actual (xs : List A) :
    ready (visible (leaves (Q := Q) (R := R) xs)) = (xs : Multiset A) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [leaves, visible, ready, Multiset.add_bind]
    unfold ready at ih
    rw [ih]
    simp [visible]

variable [DecidableEq A]

theorem present (old new : Known R) (xs : List A) :
    summary new (offeredCut old xs) = some xs.toFinset := by
  have stable : CurrentCut new (offeredCut old xs) := by
    change ∃ g, Resumes new (leaves xs) g
    rw [(offered old xs).reusable]
    refine ⟨by simp [Current], ?_⟩
    induction xs <;> simp_all [offer, Preserves]
  simp only [summary, stable, ↓reduceIte]
  simp [offeredCut, actual]

theorem onto {q : Q} {a : R q} (read : old q = some a) (lost : new q ≠ some a) :
    Function.Surjective (summary (old := old) (A := A) new) := by
  rintro (_ | xs)
  · let f : Tree Q R A := .noneLeft [⟨q,a⟩]
    have used : Runs old [] (.ask q (fun _ => .fail)) f := .reply read .failed
    let s : Snapshot old A := ⟨f, _, used⟩
    have stale : ¬ CurrentCut new s := by
      change ¬ ∃ g, Resumes new f g
      rw [used.reusable]
      simp [Preserves, read, lost]
    exact ⟨s, by simp [summary, stale]⟩
  · exact ⟨offeredCut old xs.toList, by simp [present]⟩

/-- Count a policy quotient without assuming that all retained states
are finite or that the encoder uses a particular representation. -/
theorem label_budget {S L : Type} [Nonempty S] [Fintype L]
    (family : PolicyFamily S) (key : S → L)
    (onto : Function.Surjective key)
    (fibres : ∀ s t, family.PolicyEquivalent s t ↔ key s = key t)
    (M : Type) [Fintype M] :
    (∃ encode : S → M, family.SupportsReadout encode) ↔
      Fintype.card L ≤ Fintype.card M := by
  constructor
  · rintro ⟨e, good⟩
    obtain ⟨select, right⟩ := Function.surjective_iff_hasRightInverse.mp onto
    apply Fintype.card_le_of_injective (e ∘ select)
    intro x y he
    have same := (fibres (select x) (select y)).mp
      ((family.supportsReadout_iff_compatible e).mp good _ _ he)
    exact (right x).symm.trans (same.trans (right y))
  · intro enough
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le enough
    refine ⟨i ∘ key, ?_⟩
    rw [PolicyFamily.supportsReadout_iff_compatible]
    intro s t eq
    exact (fibres s t).mpr (i.injective eq)

/-- Exact number of labels for an edit losing at least one reply. The
lower bound allows arbitrary encoders. No decoder has to predict the
new value, only whether the old composed derivation can be replayed. -/
theorem capacity [Fintype A] {q : Q} {a : R q}
    (read : old q = some a) (lost : new q ≠ some a) (M : Type) [Fintype M] :
    (∃ encode : Snapshot old A → M, (tests old new A).SupportsReadout encode) ↔
      2 ^ Fintype.card A + 1 ≤ Fintype.card M := by
  classical
  have inhabited : Nonempty (Snapshot old A) := ⟨offeredCut old []⟩
  have amount : Fintype.card (Option (Finset A)) = 2 ^ Fintype.card A + 1 := by
    rw [Fintype.card_option, Fintype.card_finset]
  rw [← amount]
  exact label_budget _ _ (onto read lost) (separates read lost) M

/-- Repeating an answer cannot change the safety verdict, but does
change the answer bag. -/
theorem multiplicity (old new : Known R) (x : A) :
    summary new (offeredCut old [x]) = summary new (offeredCut old [x,x]) ∧
    ready (visible (offeredCut old [x]).val) ≠ ready (visible (offeredCut old [x,x]).val) := by
  constructor
  · simp [present]
  · simp only [offeredCut, actual]
    intro h
    have impossible := congrArg Multiset.card h
    simp at impossible

/-- Under pure information growth all composed derivations are reusable.
A single label suffices, even if the answer type is infinite. -/
theorem growth (h : Refines old new) (A : Type) (M : Type) :
    (∃ encode : Snapshot old A → M, (tests old new A).SupportsReadout encode) ↔
      Nonempty M := by
  constructor
  · rintro ⟨encode, _⟩
    exact ⟨encode (offeredCut old [])⟩
  · rintro ⟨m⟩
    refine ⟨fun _ => m, ⟨{run := fun _ _ => True, agrees := ?_}⟩⟩
    intro t s
    change True = CanReuse new s t.2
    rw [reuse_iff]
    obtain ⟨p, d⟩ := s.property
    apply propext
    refine iff_of_true trivial ⟨?_, fun _ _ => h.preserves _⟩
    exact d.reusable.mpr ⟨by simp [Current], h.preserves p⟩

end Mettapedia.Languages.MeTTa.Relay.ReplayMemory
