module

public import Mettapedia.Machines.BranchLocalNeed.Worlds
public import Mathlib.Data.Multiset.Bind

/-!
# When can a bag forget its branch receipts?

Rejoining an occurrence adds the causal support of its observations.
Incompatible occurrences make no contribution. A reader of plain
values instead applies the continuation in the unchanged calling world.
The two readers agree for every continuation of a given observation
precisely when each occurrence rejoins and leaves that view unchanged.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.BranchLocalNeed.NeedWorlds.ReceiptProjection

variable {E A V B : Type} [DecidableEq E] {basis : FiniteCausalBasis E}
  {conflict : E → E → Prop} (world : Configuration basis conflict)
  (view : Finset E → V) (bag : Multiset (A × DependencyReceipt E))

def resumeAt (r : DependencyReceipt E) : Finset E :=
  basis.close (world.events ∪ r.roots)

open scoped Classical in
noncomputable def resume (k : A → V → Multiset B) : Multiset B :=
  bag.bind fun row =>
    let next := resumeAt world row.2
    if ConflictFree conflict next then k row.1 (view next) else 0

def project (k : A → V → Multiset B) : Multiset B :=
  (bag.map Prod.fst).bind fun a => k a (view world.events)

def Transparent (r : DependencyReceipt E) : Prop :=
  ConflictFree conflict (resumeAt world r) ∧ view (resumeAt world r) = view world.events

theorem sufficient (ok : ∀ row ∈ bag, Transparent world view row.2)
    (k : A → V → Multiset B) :
    resume world view bag k = project world view bag k := by
  rw [project, Multiset.bind_map]
  apply Multiset.bind_congr
  intro r mem
  obtain ⟨compatible, same⟩ := ok r mem
  simp only [compatible, ↓reduceIte, same]

open scoped Classical

/-- Count one precisely when the observer still sees the initial view.
Two occurrences of the same value must pass independently. -/
noncomputable def test (_ : A) (v : V) : Multiset Unit :=
  if v = view world.events then {()} else 0

theorem count_resume :
    (resume world view bag (test world view)).card =
      (bag.filter (fun row => Transparent world view row.2)).card := by
  let p := fun row : A × DependencyReceipt E => Transparent world view row.2
  have eq : resume world view bag (test world view) =
      (bag.filter p).map (fun _ => ()) := by
    rw [Multiset.filter_eq_bind, Multiset.map_bind]
    apply Multiset.bind_congr
    intro row _
    by_cases h : ConflictFree conflict (resumeAt world row.2)
    · by_cases e : view (resumeAt world row.2) = view world.events <;>
        simp [p, Transparent, h, test, e]
    · simp [p, Transparent, h]
  rw [eq, Multiset.card_map]

theorem test_iff :
    (resume world view bag (test world view)).card = bag.card ↔
      ∀ row ∈ bag, Transparent world view row.2 := by
  rw [count_resume]
  constructor
  · intro eq
    exact Multiset.filter_eq_self.mp
      (Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) eq.ge)
  · intro ok
    rw [Multiset.filter_eq_self.mpr ok]

/-- Exact for the chosen view and all bag-valued continuations. -/
theorem projection_iff :
    (∀ (B : Type) (k : A → V → Multiset B),
      resume world view bag k = project world view bag k) ↔
    ∀ row ∈ bag, Transparent world view row.2 := by
  constructor
  · intro all
    rw [← test_iff, all]
    simp [project, test, Multiset.bind_singleton]
  · exact fun ok _ k => sufficient world view bag ok k

/-- With full event visibility it is enough to compare the roots
to the caller. Closure of the caller supplies all predecessors. -/
theorem full_iff (r : DependencyReceipt E) :
    Transparent world id r ↔ r.roots ⊆ world.events := by
  constructor
  · intro h
    have incl := basis.subset_close (world.events ∪ r.roots)
    have eq : basis.close (world.events ∪ r.roots) = world.events := h.2
    rw [eq] at incl
    exact Finset.Subset.trans Finset.subset_union_right incl
  · intro incl
    have eq : resumeAt world r = world.events := by
      rw [resumeAt, Finset.union_eq_left.mpr incl]
      exact world.closed
    simpa only [Transparent, eq, id_eq, and_true] using world.consistent

theorem full_projection_iff :
    (∀ (B : Type) (k : A → Finset E → Multiset B),
      resume world id bag k = project world id bag k) ↔
    ∀ row ∈ bag, row.2.roots ⊆ world.events := by
  simp only [projection_iff, full_iff]

/-- A reader ignoring all events still loses incompatible occurrences. -/
theorem value_projection_iff :
    (∀ (B : Type) (k : A → Unit → Multiset B),
      resume world (fun _ => ()) bag k = project world (fun _ => ()) bag k) ↔
    ∀ row ∈ bag, ConflictFree conflict (resumeAt world row.2) := by
  simp only [projection_iff, Transparent, and_true]

/-- Keeping an old bag across a growing world requires no new
check once its projections are valid at full event visibility. -/
theorem persists {later : Configuration basis conflict} (grows : world ≤ later)
    (ok : ∀ row ∈ bag, Transparent world id row.2)
    (k : A → V → Multiset B) :
    resume later view bag k = project later view bag k := by
  apply sufficient
  intro row mem
  have roots := (full_iff world _).mp (ok row mem)
  obtain ⟨cf, eq⟩ := (full_iff later _).mpr (Finset.Subset.trans roots grows)
  exact ⟨cf, congrArg view eq⟩

/-- Seeing only a chosen family of events still exposes the causes
of a hidden observation whenever those causes are visible. -/
theorem visible_iff (seen : Finset E) (r : DependencyReceipt E) :
    Transparent world (fun events => events ∩ seen) r ↔
      ConflictFree conflict (resumeAt world r) ∧ basis.close r.roots ∩ seen ⊆ world.events := by
  refine and_congr_right fun _ => ?_
  have closed : basis.close world.events = world.events := world.closed
  simp only [resumeAt, basis.close_union, closed, Finset.union_inter_distrib_right]
  constructor
  · intro eq
    have sub := Finset.union_eq_left.mp eq
    exact Finset.Subset.trans sub Finset.inter_subset_left
  · intro sub
    exact Finset.union_eq_left.mpr (Finset.subset_inter sub Finset.inter_subset_right)

namespace Coin

/-- Two mutually exclusive observations of one question. -/
abbrev W := Configuration (FiniteCausalBasis.discrete (Event := Bool)) (· ≠ ·)

def before : W where
  events := ∅
  closed := by simp [FiniteCausalBasis.Closed, FiniteCausalBasis.close]
  consistent := by simp [ConflictFree]

def after : W where
  events := {true}
  closed := by simp [FiniteCausalBasis.Closed, FiniteCausalBasis.close, FiniteCausalBasis.discrete]
  consistent := by simp [ConflictFree]

def twin (b : Bool) : Nat × DependencyReceipt Bool := (7, ⟨{b}⟩)
def twins : Multiset (Nat × DependencyReceipt Bool) := {twin true, twin false}

theorem can_hide_initially :
    ∀ (B : Type) (k : Nat → Unit → Multiset B),
      resume before (fun _ => ()) twins k = project before (fun _ => ()) twins k := by
  rw [value_projection_iff]
  simp [twins, resumeAt, before, twin, ConflictFree, FiniteCausalBasis.close,
    FiniteCausalBasis.discrete]

theorem not_for_full :
    ¬ (∀ (B : Type) (k : Nat → Finset Bool → Multiset B),
      resume before id twins k = project before id twins k) := by
  rw [full_projection_iff]
  simp [twins, before, twin]

/-- The newer world is an extension. Both supports still say 7,
but after the edit only one of the two receipts can rejoin. -/
theorem one_survives :
    before ≤ after ∧
    resume after (fun _ => ()) twins (fun a _ => {a}) = {7} ∧
    project after (fun _ => ()) twins (fun a _ => {a}) = {7, 7} := by
  refine ⟨Finset.empty_subset _, ?_, ?_⟩
  · have no : ¬ ConflictFree (fun a b : Bool => a ≠ b) {true, false} := by
      intro h
      exact h (left := true) (right := false) (by simp) (by simp) (by decide)
    have yes : ConflictFree (fun a b : Bool => a ≠ b) {true} := by simp [ConflictFree]
    simp [resume, twins, twin, resumeAt, after, FiniteCausalBasis.close,
      FiniteCausalBasis.discrete, yes, no]
  · simp [project, twins, twin]

end Coin

end Mettapedia.Machines.BranchLocalNeed.NeedWorlds.ReceiptProjection
