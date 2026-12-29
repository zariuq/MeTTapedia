module

public import Mathlib.Data.Set.Basic

/-!
# Keeping the conditions of an answer through projection and retry

A reader knows some of the suspended operations directly. Reading one
operation can reveal further variables and hence further operations.
The dependency relation is directed. For a proof, operations posted or
changed since entry also count as roots, even for an empty projection.

An ordered list records occurrences. A store can discard a family of
records before reading, in which case reachability must be recomputed.
The least sufficient retention set takes account of every saved reader
with its own live occurrences and its own dependency relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.ResidualReach

variable {A I : Type*}

/-- An element can include the identity and current version of a suspension. -/
structure Reader (A : Type*) where
  live : List A
  direct : Set A
  leads : A → A → Prop

inductive Seen (r : Reader A) : A → Prop where
  | start {x} : x ∈ r.live → x ∈ r.direct → Seen r x
  | step {x y} : Seen r x → r.leads x y → y ∈ r.live → Seen r y

theorem Seen.live {r : Reader A} {x} (hx : Seen r x) : x ∈ r.live := by
  cases hx with
  | start h _ => exact h
  | step _ _ h => exact h

/-- Preserve duplicates and their order. A second path to an operation
does not by itself create a second occurrence. -/
noncomputable def read (r : Reader A) : List A := by
  classical
  exact r.live.filter fun x => decide (Seen r x)

@[simp] theorem mem_read {r : Reader A} {x} : x ∈ read r ↔ Seen r x := by
  classical
  simp only [read, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨h.live, h⟩⟩

def add (r : Reader A) (posted : Set A) : Reader A :=
  { r with direct := r.direct ∪ posted }

theorem Seen.add {r : Reader A} {x} (hx : Seen r x) (posted : Set A) :
    Seen (ResidualReach.add r posted) x := by
  induction hx with
  | start h d => exact .start h (.inl d)
  | step _ e h ih => exact .step ih e h

/-- Every path started at an argument or at a new obligation.
The witnesses can share intermediate operations. -/
theorem seen_add (r : Reader A) (posted : Set A) (x : A) :
    Seen (add r posted) x ↔ Seen r x ∨ Seen {r with direct := posted} x := by
  constructor
  · intro hx
    induction hx with
    | start h d =>
      rcases d with d | d
      · exact .inl (.start h d)
      · exact .inr (.start h d)
    | step _ e h ih => exact ih.imp (fun a => .step a e h) (fun a => .step a e h)
  · rintro (h | h)
    · exact h.add posted
    · induction h with
      | start h d => exact .start h (.inr d)
      | step _ e h ih => exact .step ih e h

/-- The caller can resume all new obligations through its arguments. -/
def Connected (r : Reader A) (posted : Set A) : Prop :=
  ∀ x ∈ r.live, x ∈ posted → Seen r x

theorem connected_iff (r : Reader A) (posted : Set A) :
    Connected r posted ↔ ∀ x, Seen (add r posted) x → Seen r x := by
  constructor
  · intro h x reached
    induction reached with
    | start l d => exact Or.elim d (.start l) (h _ l)
    | step _ e l ih => exact .step ih e l
  · intro h x l d
    exact h x (.start l (.inr d))

/-- The argument-only view is a subsequence of the proof view. -/
theorem read_filter (r : Reader A) (posted : Set A) :
    letI := Classical.propDecidable
    (read (add r posted)).filter (fun x => decide (Seen r x)) = read r := by
  classical
  simp only [read, List.filter_filter, add]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨And.left, fun h => ⟨h, decide_eq_true (h.add posted)⟩⟩

/-- Since one observation is a restriction of the other, equality
of lengths detects precisely when the extra roots are redundant. -/
theorem length_iff (r : Reader A) (posted : Set A) :
    (read (add r posted)).length = (read r).length ↔ Connected r posted := by
  classical
  rw [connected_iff, ← read_filter r posted, eq_comm, List.length_filter_eq_length_iff]
  simp only [mem_read, decide_eq_true_eq]

theorem transfer_iff (r : Reader A) (posted : Set A) :
    read (add r posted) = read r ↔ Connected r posted := by
  classical
  constructor
  · exact fun h => (length_iff r posted).mp (congrArg List.length h)
  · intro h
    conv => rhs; rw [← read_filter r posted]
    exact (List.filter_eq_self.mpr fun x hx =>
      decide_eq_true ((connected_iff r posted).mp h x (mem_read.mp hx))).symm

/-- If the transfer criterion fails, a pure test alone can distinguish
the results, even with no visible variables in the returned value. -/
theorem separating_test (r : Reader A) (posted : Set A) (lost : ¬ Connected r posted) :
    ∃ holds : A → Prop, (∀ x ∈ read r, holds x) ∧ ¬ (∀ x ∈ read (add r posted), holds x) := by
  refine ⟨Seen r, fun _ h => mem_read.mp h, ?_⟩
  intro h
  exact lost ((connected_iff r posted).mpr fun x hx => h x (mem_read.mpr hx))

noncomputable def retain (r : Reader A) (keep : Set A) : Reader A := by
  classical
  exact { r with live := r.live.filter fun x => decide (x ∈ keep) }

@[simp] theorem retained {r : Reader A} {keep : Set A} {x} :
    x ∈ (retain r keep).live ↔ x ∈ r.live ∧ x ∈ keep := by
  classical
  simp [retain]

theorem Seen.original {r : Reader A} {keep : Set A} {x} (hx : Seen (retain r keep) x) :
    Seen r x := by
  induction hx with
  | start l d => exact .start (retained.mp l).1 d
  | step _ e l ih => exact .step ih e (retained.mp l).1

theorem Seen.survives {r : Reader A} {keep : Set A} {x} (hx : Seen r x)
    (enough : ∀ a, Seen r a → a ∈ keep) : Seen (retain r keep) x := by
  induction hx with
  | start l d => exact .start (retained.mpr ⟨l, enough _ (.start l d)⟩) d
  | step h e l ih => exact .step ih e (retained.mpr ⟨l, enough _ (.step h e l)⟩)

/-- Dropping invisible records before tracing preserves exactly the
same ordered readout if and only if every reachable record survives. -/
theorem retain_iff (r : Reader A) (keep : Set A) :
    read (retain r keep) = read r ↔ ∀ x, Seen r x → x ∈ keep := by
  classical
  constructor
  · intro eq x hx
    have h : x ∈ read (retain r keep) := eq.symm ▸ (mem_read.mpr hx)
    exact (retained.mp (mem_read.mp h).live).2
  · intro enough
    unfold read
    change List.filter _ (List.filter (fun x => decide (x ∈ keep)) r.live) = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.1.original, fun h => ⟨h.survives enough, enough x h⟩⟩

def required (readers : I → Reader A) : Set A := {x | ∃ i, Seen (readers i) x}

/-- Saved alternatives can disagree about which operations are live.
The union of their closures is the least sufficient retention set. -/
theorem all_readers_iff (readers : I → Reader A) (keep : Set A) :
    (∀ i, read (retain (readers i) keep) = read (readers i)) ↔ required readers ⊆ keep := by
  constructor
  · rintro h x ⟨i, seen⟩
    exact (retain_iff _ _).mp (h i) x seen
  · intro h i
    exact (retain_iff _ _).mpr fun _ hx => h ⟨i, hx⟩

theorem retry_preserved (readers : I → Reader A) (i : I) :
    read (retain (readers i) (required readers)) = read (readers i) :=
  (all_readers_iff _ _).mpr (Set.Subset.refl _) i

/-- One step exposes a second operation, including both its occurrences. -/
theorem linked :
    let r : Reader Bool := ⟨[true, false, true], {false}, fun x y => x = false ∧ y = true⟩
    read (add r {true}) = [true, false, true] ∧ Connected r {true} := by
  classical
  intro r
  have all : ∀ x, Seen r x := by
    have base : Seen r false := .start (by simp [r]) rfl
    intro x
    cases x
    · exact base
    · exact .step base ⟨rfl, rfl⟩ (by simp [r])
  exact ⟨List.filter_eq_self.mpr fun x _ => decide_eq_true ((all x).add _),
         fun x _ _ => all x⟩

/-- A hidden local suspension alone can invalidate a plain answer. -/
theorem closed_payload :
    let r : Reader Bool := ⟨[true], ∅, fun _ _ => False⟩
    read r = [] ∧ read (add r {true}) = [true] := by
  classical
  intro r
  have unseen : ¬ Seen r true := by
    intro h
    cases h with
    | start _ d => exact d
    | step _ e _ => exact e
  have reached : Seen (add r {true}) true := .start (by simp [add, r]) (.inr rfl)
  change List.filter (fun x => decide (Seen r x)) [true] = [] ∧
    List.filter (fun x => decide (Seen (add r {true}) x)) [true] = [true]
  simp [unseen, reached]

/-- A wait that already fired in one reader can be the only pending
operation of a different alternative. -/
theorem current_alone_loses_retry :
    ∃ readers : Bool → Reader Bool,
      read (retain (readers true) (Set.ofPred (Seen (readers true)))) = read (readers true) ∧
      read (retain (readers false) (Set.ofPred (Seen (readers true)))) ≠ read (readers false) := by
  let readers : Bool → Reader Bool :=
    fun fired => ⟨if fired then [] else [false], {false}, fun _ _ => False⟩
  refine ⟨readers, (retain_iff _ _).mpr (fun _ hx => hx), ?_⟩
  intro h
  have bad : Seen (readers true) false :=
    (retain_iff _ _).mp h false (.start (by simp [readers]) rfl)
  simpa [readers] using bad.live

end Mettapedia.Machines.ConstraintPropagation.ResidualReach
