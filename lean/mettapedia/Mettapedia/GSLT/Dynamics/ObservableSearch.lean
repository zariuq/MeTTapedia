module

public import Mettapedia.GSLT.Core.SearchMultiplicity
public import Mettapedia.Logic.Metaphysics.UltrainfiniteJointObservation

/-!
# Which callers respect replacement of an open search?

Searches publish increasing bags at finite cuts. A caller sees a finite
prefix of the reports for each world, with multiplicity but without
a deadline. A new search may answer earlier or later. A single invisible
insertion in a stream suffices to test the universal replacement law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObservableSearch

open Mettapedia.Logic.Metaphysics.Ultrainfinite JointObservation
open Mettapedia.GSLT.Core.SearchMultiplicity

variable {X Y Z : Type*}

def answersAt (f : X → Y) (p : ℕ → Multiset X) :=
  observations fun n => (p n).map f

def readAt (m : X → Tape) (d : ℕ) (x : X) := depth d (m x)

def preserves (m : X → Tape) (f : X → Y) :=
  ∀ p q : ℕ → Multiset X, Monotone p → Monotone q →
    (∀ d, answersAt (readAt m d) p = answersAt (readAt m d) q) →
      answersAt f p = answersAt f q

/-- No common query bound over all inputs is assumed. -/
def localRead (m : X → Tape) (f : X → Y) :=
  ∀ x, ∃ d, ∀ y, readAt m d y = readAt m d x → f y = f x

variable {m : X → Tape} {f : X → Y}

/-- A finite demand needs only the largest of the finitely many local
depths for the occurrences in that demand. -/
theorem finite_demand (h : localRead m f) (s : Multiset X) :
    ∃ k, ∀ d ≥ k, ∀ t : Multiset X,
      s.map (readAt m d) ≤ t.map (readAt m d) → s.map f ≤ t.map f := by
  induction s using Multiset.induction with
  | empty => exact ⟨0,fun _ _ _ _ => by simp⟩
  | cons x s ih =>
    obtain ⟨k,read⟩ := h x
    obtain ⟨j,rest⟩ := ih
    refine ⟨max k j,?_⟩
    intro d later t le
    rw [Multiset.map_cons] at le
    obtain ⟨y,mem,same⟩ := Multiset.mem_map.mp
      (Multiset.mem_of_le le (Multiset.mem_cons_self _ _))
    have picked : f y = f x := read y (depth_eq_depth_iff.mpr fun i hi =>
      depth_eq_depth_iff.mp same i (by omega))
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem mem
    rw [Multiset.map_cons,same,Multiset.cons_le_cons_iff] at le
    rw [Multiset.map_cons,Multiset.map_cons,picked,Multiset.cons_le_cons_iff]
    exact rest d (by omega) u le

theorem project (h : localRead m f) {p q : ℕ → Multiset X}
    (seen : ∀ d, answersAt (readAt m d) p ⊆ answersAt (readAt m d) q) :
    answersAt f p ⊆ answersAt f q := by
  rintro want ⟨n,inside⟩
  obtain ⟨d,test⟩ := finite_demand h (p n)
  obtain ⟨k,more⟩ := seen d (show (p n).map (readAt m d) ∈ answersAt (readAt m d) p from
    ⟨n,le_rfl⟩)
  exact ⟨k,inside.trans (test d le_rfl _ more)⟩

theorem localRead.preserves (h : localRead m f) : preserves m f := by
  intro p q _ _ matchAt
  exact Set.Subset.antisymm (project h fun d => (matchAt d).le)
    (project h fun d => (matchAt d).ge)

/-- A producer releasing one occurrence at each step. -/
def batch (a : ℕ → X) : ℕ → Multiset X
  | 0 => 0
  | n+1 => a n ::ₘ batch a n

def before (x : X) (a : ℕ → X) : ℕ → X
  | 0 => x
  | n+1 => a n

theorem batch_grows (a : ℕ → X) : Monotone (batch a) :=
  monotone_nat_of_le_succ fun _ => Multiset.le_cons_self ..

theorem inserted (x : X) (a : ℕ → X) (n : ℕ) :
    batch (before x a) (n+1) = x ::ₘ batch a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [batch,ih,before,batch]
    exact Multiset.cons_swap ..

theorem absorb {x : X} {a : ℕ → X} (often : ∀ i, ∃ j ≥ i, f (a j) = f x) :
    answersAt f (batch (before x a)) = answersAt f (batch a) := by
  ext want
  constructor
  · rintro ⟨n,ok⟩
    cases n with
    | zero => exact ⟨0,ok⟩
    | succ n =>
      obtain ⟨j,le,yes⟩ := often n
      refine ⟨j+1,ok.trans ?_⟩
      dsimp only
      rw [inserted,Multiset.map_cons,batch,Multiset.map_cons,yes,Multiset.cons_le_cons_iff]
      exact Multiset.map_le_map (batch_grows a le)
  rintro ⟨n,ok⟩
  exact ⟨n+1,ok.trans (by dsimp only; rw [inserted,Multiset.map_cons]; exact Multiset.le_cons_self ..)⟩

/-- Exactly the additions hidden from all finite multiplicity tests. -/
theorem insertion_iff (f : X → Y) (x : X) (a : ℕ → X) :
    answersAt f (batch (before x a)) = answersAt f (batch a) ↔
      ∀ i, ∃ j ≥ i, f (a j) = f x := by
  refine ⟨?_,absorb⟩
  classical
  intro same i
  by_contra absent
  push Not at absent
  let want := (batch (before x a) (i+1)).map f
  have hit : want ∈ answersAt f (batch a) := by
    rw [← same]
    exact ⟨i+1,le_rfl⟩
  obtain ⟨n,h⟩ := hit
  have le : want ≤ (batch a (max n i)).map f :=
    h.trans (Multiset.map_le_map (batch_grows a (le_max_left ..)))
  have after (j : ℕ) (large : i ≤ j) :
      ((batch a j).map f).count (f x) = ((batch a i).map f).count (f x) := by
    induction j,large using Nat.le_induction with
    | base => rfl
    | succ j k ih =>
      rw [batch,Multiset.map_cons,Multiset.count_cons_of_ne (Ne.symm (absent j k))]
      exact ih
  have impossible := Multiset.count_le_of_le (f x) le
  rw [after _ (le_max_right ..),show want = _ from congrArg (Multiset.map f)
    (inserted x a i),Multiset.map_cons,Multiset.count_cons_self] at impossible
  exact Nat.not_succ_le_self _ impossible

def insertionSafe (m : X → Tape) (f : X → Y) :=
  ∀ (x : X) (a : ℕ → X), (∀ d,
      answersAt (readAt m d) (batch (before x a)) = answersAt (readAt m d) (batch a)) →
    answersAt f (batch (before x a)) = answersAt f (batch a)

theorem preserves.only_insert (h : preserves m f) : insertionSafe m f :=
  fun x a => h _ _ (batch_grows (before x a)) (batch_grows a)

theorem insertionSafe.local (safe : insertionSafe m f) : localRead m f := by
  intro x
  by_contra nowhere
  push Not at nowhere
  choose a agrees differs using nowhere
  have hide (d : ℕ) :
      answersAt (readAt m d) (batch (before x a)) = answersAt (readAt m d) (batch a) := by
    apply absorb
    intro i
    exact ⟨max d i,le_max_right ..,depth_eq_depth_iff.mpr fun k hk =>
      depth_eq_depth_iff.mp (agrees (max d i)) k (hk.trans_le (le_max_left ..))⟩
  obtain ⟨n,_,same⟩ := (insertion_iff ..).mp (safe x a hide) 0
  exact differs n same

theorem preserves_iff : preserves m f ↔ localRead m f :=
  ⟨fun h => h.only_insert.local,localRead.preserves⟩

theorem one_insertion : insertionSafe m f ↔ preserves m f :=
  ⟨fun h => h.local.preserves,preserves.only_insert⟩

theorem topology [TopologicalSpace Y] [DiscreteTopology Y] :
    localRead m f ↔ @Continuous X Y (reportTopology m) _ f := by
  let _ : TopologicalSpace X := reportTopology m
  rw [continuous_def]
  constructor
  · intro h V _
    apply isOpen_iff_forall_mem_open.mpr
    intro x hit
    obtain ⟨d,test⟩ := h x
    refine ⟨_,?_,(cylinder d (m x)).preimage continuous_induced_dom,rfl⟩
    intro y inY
    change f y ∈ V
    rwa [test _ inY]
  intro h x
  obtain ⟨U,opened,eq⟩ := isOpen_induced_iff.mp (h {f x} (isOpen_discrete _))
  have mem : x ∈ m ⁻¹' U := by rw [eq]; exact rfl
  obtain ⟨d,depthOk⟩ := exists_depth_subset opened (show m x ∈ U from mem)
  refine ⟨d,?_⟩
  intro y same
  have yes : y ∈ m ⁻¹' U := depthOk _ same
  rw [eq] at yes
  exact yes

/-- Two comparisons not referring to one another: replacement of one
producer by another and joint reproducibility with an arbitrary partner. -/
theorem pairing_iff :
    preserves m f ↔
      ∀ g : X → Bool, reliableOn m g → reliableOn m (fun x => (f x,g x)) := by
  let _ : TopologicalSpace Y := ⊥
  let _ : DiscreteTopology Y := ⟨rfl⟩
  exact preserves_iff.trans (topology.trans pair_report_iff.symm)

namespace Pulses

/-- Pulse at an arbitrarily late odd time. Unlike the augmented
producer, this one never emits permanent silence. -/
def delayed (n : ℕ) : Tape := fun i => decide (i = 2*n+1)

theorem same_input (d : ℕ) :
    answersAt (readAt id d) (batch (before silent delayed)) =
      answersAt (readAt id d) (batch delayed) := by
  apply absorb
  intro i
  refine ⟨d+i,by omega,depth_eq_depth_iff.mpr ?_⟩
  intro j lt
  exact decide_eq_false (by omega : j ≠ 2*(d+i)+1)

theorem rejected (n : ℕ) : accepts false (delayed n) = false := by
  have yes : first (2*n+1) (delayed n) :=
    ⟨decide_eq_true rfl,fun _ earlier => decide_eq_false (ne_of_lt earlier)⟩
  rw [Bool.eq_false_iff,Ne,accepts_iff]
  rintro (⟨j,h,e⟩|silentAt)
  · rw [unique_first h yes] at e
    simp at e
  · have bit := congrFun silentAt (2*n+1)
    simp [delayed,silent] at bit

theorem exposed :
    answersAt (accepts false) (batch (before silent delayed)) ≠
      answersAt (accepts false) (batch delayed) := by
  intro eq
  obtain ⟨i,_,e⟩ := (insertion_iff ..).mp eq 0
  rw [rejected,(accepts_iff ..).mpr (.inr rfl)] at e
  contradiction

theorem not_enough : reliable (accepts false) ∧ ¬ preserves id (accepts false) :=
  ⟨individual false,fun h => exposed (h.only_insert _ _ same_input)⟩

/-- At fixed time even a two-bit caller notices the insertion. -/
theorem first_cut :
    (batch (before silent delayed) 1).map (fun x => x 1) ≠
      (batch delayed 1).map (fun x => x 1) := by decide

theorem later_agrees :
    answersAt (fun x : Tape => x 1) (batch (before silent delayed)) =
      answersAt (fun x : Tape => x 1) (batch delayed) :=
  localRead.preserves (m := id) (f := fun x : Tape => x 1)
    (fun _ => ⟨2,fun _ e => depth_eq_depth_iff.mp e 1 (by decide)⟩)
    _ _ (batch_grows _) (batch_grows _) same_input

end Pulses

end Mettapedia.GSLT.Dynamics.ObservableSearch
