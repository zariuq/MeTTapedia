module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SerialOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Serial order for disjoint multiset reactions

A global state is one bag. A row is either shared and read-only, or
belongs to one location. An instance takes and produces arbitrary finite
multisets at its location, retaining every other occurrence. The rule
may inspect both the shared rows and its complete local bag. This allows
local absence and count tests. It has no access to the other locations.

The proof recovers the independent factors from this bag semantics. Each
local firing has a global context and each global firing lifts to exactly
one changed factor, even if the input and output multisets coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder.Multisets

open Mettapedia.Logic.Relation
open StrategyNeed (results)
open KeyedInterleaving (Step)

universe u v
variable {Key : Type u} {A : Type v}

abbrev Store (Key : Type u) (A : Type v) := Multiset (Option Key × A)

/-- Location, shared rows, local rows before firing, taken rows, made rows. -/
abbrev Rules (Key : Type u) (A : Type v) :=
  Key → Multiset A → Multiset A → Multiset A → Multiset A → Prop

def place (where_ : Option Key) : Multiset A →+ Store Key A where
  toFun := Multiset.map (Prod.mk where_)
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

variable [DecidableEq Key]

def slice (where_ : Option Key) : Store Key A →+ Multiset A where
  toFun := Multiset.filterMap (fun entry => if entry.1 = where_ then some entry.2 else none)
  map_zero' := Multiset.filterMap_zero _
  map_add' := Multiset.filterMap_add _

@[simp] theorem slice_place (a b : Option Key) (xs : Multiset A) :
    slice a (place b xs) = if b = a then xs else 0 := by
  change Multiset.filterMap _ (Multiset.map _ xs) = _
  rw [Multiset.filterMap_map]
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    by_cases same : b = a <;> simp [Function.comp_def,same] at ih ⊢
    exact ih

variable (rules : Rules Key A)

/-- Global firing, specified by a single framed multiset difference. -/
def fires (i : Key) (s t : Store Key A) : Prop :=
  ∃ taken made rest, rules i (slice none s) (slice (some i) s) taken made ∧
    s = place (some i) taken + rest ∧ t = place (some i) made + rest

/-- The factor retained for a worker includes every unconsumed local row. -/
def reacts (shared : Multiset A) (i : Key) (s t : Multiset A) : Prop :=
  ∃ taken made kept, rules i shared s taken made ∧ s = taken + kept ∧ t = made + kept

theorem framed {i : Key} {s t : Store Key A} (action : fires rules i s t)
    {k : Option Key} (other : some i ≠ k) : slice k t = slice k s := by
  obtain ⟨taken,made,rest,_,hs,ht⟩ := action
  simp [ht,hs,other]

variable [Fintype Key]

/-- Reassemble the local outcomes with a single copy of the shared remainder. -/
def assemble (shared : Multiset A) (cells : Key → Multiset A) : Store Key A :=
  place none shared + ∑ i, place (some i) (cells i)

@[simp] theorem shared_assemble (shared : Multiset A) (cells : Key → Multiset A) :
    slice none (assemble shared cells) = shared := by
  simp [assemble,map_sum]

@[simp] theorem slice_assemble (shared : Multiset A) (cells : Key → Multiset A) (i : Key) :
    slice (some i) (assemble shared cells) = cells i := by
  simp [assemble,map_sum]
  rw [Finset.sum_eq_single i] <;> simp
  intro j ne
  simp [ne]

/-- Split and reassemble all rows, with multiplicity. -/
theorem assemble_slices (s : Store Key A) :
    assemble (slice none s) (fun i => slice (some i) s) = s := by
  induction s using Multiset.induction_on with
  | empty => simp [assemble]
  | cons row rest ih =>
    obtain ⟨k,x⟩ := row
    have one : assemble (slice none {(k,x)}) (fun i => slice (some i) {(k,x)}) = {(k,x)} := by
      have tagged : ({(k,x)} : Store Key A) = place k {x} := (Multiset.map_singleton _ _).symm
      rw [tagged]
      cases k with
      | none => simp [assemble]
      | some i =>
        simp [assemble]
        rw [Finset.sum_eq_single i] <;> simp
        intro j ne
        simp [Ne.symm ne]
    rw [← Multiset.singleton_add]
    unfold assemble at *
    simp only [map_add,Finset.sum_add_distrib]
    rw [add_add_add_comm,one,ih]

private def outside (shared : Multiset A) (cells : Key → Multiset A) (i : Key) : Store Key A :=
  place none shared + ∑ j ∈ Finset.univ.erase i, place (some j) (cells j)

private theorem separate (shared : Multiset A) (cells : Key → Multiset A) (i : Key) :
    assemble shared cells = place (some i) (cells i) + outside shared cells i := by
  unfold assemble outside
  rw [add_left_comm,Finset.add_sum_erase Finset.univ (fun j => place (some j) (cells j))
    (Finset.mem_univ i)]

private theorem outside_eq (shared : Multiset A) {x y : Key → Multiset A} {i : Key}
    (unchanged : ∀ j, j ≠ i → y j = x j) :
    outside shared y i = outside shared x i := by
  unfold outside
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [unchanged j (Finset.mem_erase.mp hj).1]

/-- Lifting reflects the precise multiset consumed by a global reaction.
Neither direction requires injective payloads, unique matches or linear rules. -/
theorem assemble_bisimulation (shared : Multiset A) (i : Key) :
    FunctionalBisimulation (atKey (reacts rules shared) i) (fires rules i) (assemble shared) where
  map := by
    rintro x y ⟨⟨taken,made,kept,allowed,hx,hy⟩,frame⟩
    refine ⟨taken,made,place (some i) kept + outside shared x i,?_,?_,?_⟩
    · rwa [shared_assemble,slice_assemble]
    · rw [separate shared x i,hx,map_add,add_assoc]
    · rw [separate shared y i,hy,map_add,add_assoc,outside_eq shared frame]
  lift := by
    rintro x y ⟨taken,made,rest,allowed,hx,hy⟩
    rw [shared_assemble,slice_assemble] at allowed
    let kept := slice (some i) rest
    have split : x i = taken + kept := by
      have h := congrArg (slice (some i)) hx
      simpa [kept] using h
    let z := Function.update x i (made + kept)
    have frame : ∀ j, j ≠ i → z j = x j := fun j ne => Function.update_of_ne ne ..
    have change : z i = made + kept := Function.update_self ..
    refine ⟨z,⟨⟨taken,made,kept,allowed,split,change⟩,frame⟩,?_⟩
    have rem : place (some i) kept + outside shared x i = rest := by
      apply add_left_cancel (a := place (some i) taken)
      rw [← add_assoc,← map_add,← split,← separate,hx]
    rw [separate shared z i,change,map_add,add_assoc,outside_eq shared frame,rem,hy]

/-- Terminality in the original multiset is precisely pointwise terminality. -/
theorem halted_iff (s : Store Key A) :
    IsNormal (anyKey (fires rules)) s ↔
      ∀ i, IsNormal (reacts rules (slice none s) i) (slice (some i) s) := by
  have eq := (any_bisimulation (assemble_bisimulation rules (slice none s))).normal_iff
    (x := fun i => slice (some i) s)
  rw [assemble_slices] at eq
  exact eq.trans KeyedInterleaving.normal_iff

/-- Restricting the original multiset relation to one enabled location
at a time preserves its entire set of reachable terminal bags. -/
theorem results_eq {keys : List Key} (covers : ∀ i, i ∈ keys) (s : Store Key A) :
    results (priority (fires rules) keys) s = results (anyKey (fires rules)) s := by
  let shared := slice none s
  let cells := fun i => slice (some i) s
  have priorityImage := (priority_bisimulation (assemble_bisimulation rules shared) keys).image (x := cells)
  have originalImage := (any_bisimulation (assemble_bisimulation rules shared)).image (x := cells)
  have source : assemble shared cells = s := assemble_slices _
  rw [source] at priorityImage originalImage
  exact priorityImage.trans ((congrArg (Set.image (assemble shared)) (serial_results covers)).trans
    originalImage.symm)

/-- Both directions of the product formula. Distinct outcomes at a
location can be combined with every outcome at every other location. -/
theorem outcomes_iff (s t : Store Key A) :
    t ∈ results (anyKey (fires rules)) s ↔
      ∃ last : Key → Multiset A, (∀ i, last i ∈ results (reacts rules (slice none s) i)
        (slice (some i) s)) ∧ assemble (slice none s) last = t := by
  have image := (any_bisimulation (assemble_bisimulation rules (slice none s))).image
    (x := fun i => slice (some i) s)
  rw [assemble_slices] at image
  rw [image]
  apply exists_congr
  intro last
  refine and_congr ?_ Iff.rfl
  rw [show anyKey (atKey (reacts rules (slice none s))) = Step (reacts rules (slice none s)) from rfl,
    KeyedInterleaving.outcome_iff]
  exact and_iff_right ⟨Finset.univ,by simp⟩

/-- In the original coordinates the shared slice is preserved exactly,
including its multiplicity. -/
theorem final_iff (s t : Store Key A) :
    t ∈ results (anyKey (fires rules)) s ↔ slice none t = slice none s ∧
      ∀ i, slice (some i) t ∈ results (reacts rules (slice none s) i) (slice (some i) s) := by
  rw [outcomes_iff]
  constructor
  · rintro ⟨last,each,rfl⟩
    exact ⟨shared_assemble ..,fun i => by rw [slice_assemble]; exact each i⟩
  · rintro ⟨shared,each⟩
    exact ⟨_,each,by rw [← shared,assemble_slices]⟩

theorem serial_halted_iff {keys : List Key} (covers : ∀ i, i ∈ keys) (s : Store Key A) :
    IsNormal (priority (fires rules) keys) s ↔
      ∀ i, IsNormal (reacts rules (slice none s) i) (slice (some i) s) := by
  rw [← halted_iff,priority_normal]
  constructor
  · rintro idle t ⟨i,step⟩
    exact idle i (covers i) t step
  · exact fun idle i _ t h => idle t ⟨i,h⟩

theorem serial_final_iff {keys : List Key} (covers : ∀ i, i ∈ keys) (s t : Store Key A) :
    t ∈ results (priority (fires rules) keys) s ↔ slice none t = slice none s ∧
      ∀ i, slice (some i) t ∈ results (reacts rules (slice none s) i) (slice (some i) s) := by
  rw [results_eq rules covers,final_iff]

/-- Evaluate the postcondition on the reassembled bag. It can compare
outcomes at different keys and inspect the shared rows. -/
theorem observations (store : NativeStructure (Store Key A)) (semantics : moves store = anyKey (fires rules))
    {keys : List Key} (covers : ∀ i, i ∈ keys) (s : Store Key A) (test : Formula 0) :
    let finals := results (priority (fires rules) keys) s
    (store.sat Env.closed (mayFinish test) s ↔ ∃ last ∈ finals, store.sat Env.closed test last) ∧
    (store.sat Env.closed (allResults test) s ↔ ∀ last ∈ finals, store.sat Env.closed test last) := by
  simp only [mayFinish_iff,allResults_iff,semantics,results_eq rules covers,and_self]

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder.Multisets
