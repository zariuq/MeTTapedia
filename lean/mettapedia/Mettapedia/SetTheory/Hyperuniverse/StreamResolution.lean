module

public import Mettapedia.SetTheory.Hyperuniverse.Continuation
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.NaturalOrdinalModel
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.Streams

/-!
# The cost of observing a labelled stream through membership

One edge is stored as a singleton containing a Kuratowski pair.
Consequently three levels expose one more label; the remaining
depth controls the resolution of the label itself. This is a law
of this reading, not an intrinsic cost of observing streams.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.StreamResolution

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open NaturalOrdinalModel (ordinal)

universe u

noncomputable section

/-- Fill every unresolved frontier point with the empty set. -/
def cut (d : ℕ) (x : HSet.{u}) := Continuation.fill (∅ : HSet.{u}) d (shadowAt x d)

theorem cut_eq (d : ℕ) (x y : HSet.{u}) :
    cut d x = cut d y ↔ shadowAt x d = shadowAt y d :=
  ⟨fun h => Continuation.recover_child h, fun h => by rw [cut, cut, h]⟩

theorem mem_cut {d : ℕ} {x y : HSet.{u}} :
    y ∈ cut (d+1) x ↔ ∃ z ∈ x, cut d z = y := by
  rw [cut,Continuation.mem_fill]
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨z,hz,rfl⟩ := mem_shadowAt.mp ha
    exact ⟨z,hz,eq⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,mem_shadowAt.mpr ⟨z,hz,rfl⟩,rfl⟩

theorem singleton (x : HSet.{u}) (d : ℕ) : cut (d+1) {x} = {cut d x} := by
  apply HSet.ext
  intro z
  simp [mem_cut,HSet.mem_singleton,eq_comm]

theorem pair (x y : HSet.{u}) (d : ℕ) : cut (d+1) {x,y} = {cut d x,cut d y} := by
  apply HSet.ext
  intro z
  simp only [mem_cut,HSet.mem_pair]
  grind

theorem ordered (x y : HSet.{u}) (d : ℕ) :
    cut (d+2) (HSet.kpair x y) = HSet.kpair (cut d x) (cut d y) := by
  rw [HSet.kpair,pair,singleton,pair,HSet.kpair]

theorem number (i d : ℕ) :
    cut d (ordinal.{u} i) = ordinal (min i d) := by
  induction d generalizing i with
  | zero =>
    rw [Nat.min_zero,NaturalOrdinalModel.ordinal_zero]
    rfl
  | succ d ih =>
    apply HSet.ext
    intro y
    rw [mem_cut,NaturalOrdinalModel.member_ordinal]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨j,h,rfl⟩ := (NaturalOrdinalModel.member_ordinal ..).mp hz
      exact ⟨min j d,by omega,(ih _).symm⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨ordinal j,(NaturalOrdinalModel.ordinal_member_ordinal ..).mpr (by omega),
        by rw [ih,Nat.min_eq_left (by omega : j ≤ d)]⟩

def label (i : ULift.{u} ℕ) := ordinal.{u} i.down

def stream (s : ℕ → ℕ) := HSet.streamOf label.{u} (fun i => ⟨s i⟩)

def tail (s : ℕ → ℕ) : ℕ → ℕ := fun i => s (i+1)

theorem read (s : ℕ → ℕ) :
    stream.{u} s = {HSet.kpair (ordinal (s 0)) (stream (tail s))} :=
  HSet.streamOf_cons _

theorem step (s : ℕ → ℕ) (d : ℕ) :
    cut (d+3) (stream.{u} s) =
      {HSet.kpair (ordinal (min (s 0) d)) (cut d (stream (tail s)))} := by
  rw [read, singleton, ordered, number]

theorem blind (s : ℕ → ℕ) {d : ℕ} (h : d ≤ 3) :
    cut d (stream.{u} s) = cut d HSet.quineAtom := by
  have three : cut 3 (stream.{u} s) = cut 3 HSet.quineAtom := by
    rw [step s 0,Nat.min_zero,NaturalOrdinalModel.ordinal_zero]
    have same : cut 0 (stream.{u} (tail s)) = (∅ : HSet.{u}) := rfl
    rw [same,HSet.kpair_self,HSet.quineAtom_eq_singleton,singleton]
    congr 1
    rw [HSet.quineAtom_eq_singleton,singleton]
    congr 1
    rw [HSet.quineAtom_eq_singleton,singleton]
    rfl
  rw [cut_eq] at three ⊢
  have low := congrArg (fun t => below 3 t d h) three
  change below _ (proj _ (shadow _)) _ _ = below _ (proj _ (shadow _)) _ _ at low
  rwa [proj_below,proj_below] at low

end

/-- What is left for the label at position i. -/
def budget (d i : ℕ) := d - 3*(i+1)

def atDepth (d : ℕ) (s : ℕ → ℕ) (i : ℕ) := min (s i) (budget d i)

theorem atDepth_tail (d : ℕ) (s : ℕ → ℕ) (i : ℕ) :
    atDepth (d+3) s (i+1) = atDepth d (tail s) i := by
  simp only [atDepth,tail,budget,show d+3-3*(i+1+1) = d-3*(i+1) by omega]

/-- Comparison by a bounded pointwise observation, for arbitrary
natural signals with neither periodicity nor decidability assumptions. -/
theorem observation (s t : ℕ → ℕ) (d : ℕ) :
    shadowAt (stream.{u} s) d = shadowAt (stream.{u} t) d ↔
      ∀ i, atDepth d s i = atDepth d t i := by
  induction d using Nat.strong_induction_on generalizing s t with
  | ind d ih =>
    rw [← cut_eq]
    by_cases small : d ≤ 3
    · rw [blind s small,blind t small]
      exact ⟨fun _ i => by simp [atDepth,show budget d i = 0 by unfold budget; omega],
             fun _ => rfl⟩
    obtain ⟨k,rfl⟩ : ∃ k, d = k + 3 := ⟨d-3,by omega⟩
    rw [step,step,HSet.singleton_inj,HSet.kpair_inj,
        NaturalOrdinalModel.ordinal_injective.eq_iff,cut_eq,ih k (by omega)]
    have first (s : ℕ → ℕ) : atDepth (k+3) s 0 = min (s 0) k := by
      simp [atDepth,budget]
    constructor
    · rintro ⟨head,more⟩ (_|i)
      · rwa [first,first]
      · rw [atDepth_tail,atDepth_tail]; exact more i
    · intro h
      constructor
      · simpa only [first] using h 0
      · intro i
        simpa only [atDepth_tail] using h (i+1)

/-- A finite distinguishing experiment. A later label can have
a smaller threshold than the first unequal one. -/
theorem detects (s t : ℕ → ℕ) (d : ℕ) :
    shadowAt (stream.{u} s) d ≠ shadowAt (stream.{u} t) d ↔
      ∃ i, s i ≠ t i ∧ 3*(i+1) + min (s i) (t i) < d := by
  rw [Ne,observation,not_forall]
  exact exists_congr fun i => by unfold atDepth budget; omega

def seenLabels (d : ℕ) := (d-1)/3

theorem asks (d i : ℕ) : 0 < budget d i ↔ i < seenLabels d := by
  unfold budget seenLabels; omega

def window (s : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (List.range (seenLabels d)).map (atDepth d s)

theorem window_iff (s t : ℕ → ℕ) (d : ℕ) :
    window s d = window t d ↔
      shadowAt (stream.{u} s) d = shadowAt (stream.{u} t) d := by
  rw [observation]
  constructor
  · intro eq i
    by_cases h : i < seenLabels d
    · have e := congrArg (fun l : List ℕ => l[i]?) eq
      simpa only [window,List.getElem?_map,List.getElem?_range h,Option.map_some,
        Option.some.injEq] using e
    · have room := (asks d i).not.mpr h
      simp only [atDepth,show budget d i = 0 by omega,Nat.min_zero]
  · intro eq
    rw [window,window,funext eq]

theorem late_label :
    (let s : ℕ → ℕ := fun i => if i = 0 then 10 else 0
     let t : ℕ → ℕ := fun i => if i = 0 then 11 else 1
     s 0 ≠ t 0 ∧ atDepth 7 s 0 = atDepth 7 t 0 ∧
       shadowAt (stream.{u} s) 6 = shadowAt (stream.{u} t) 6 ∧
       shadowAt (stream.{u} s) 7 ≠ shadowAt (stream.{u} t) 7) := by
  dsimp only
  refine ⟨by decide,by decide,(window_iff ..).mp ?_,(window_iff ..).not.mp ?_⟩ <;> decide

/-- A direct necessity test. Even a single missed, observable label
prevents an exact comparison on all streams. -/
theorem spike (d i n : ℕ) :
    shadowAt (stream.{u} fun _ => n) d ≠
      shadowAt (stream.{u} fun k => if k = i then n+1 else n) d ↔
    n < budget d i := by
  rw [detects]
  constructor
  · rintro ⟨k,diff,lt⟩
    by_cases same : k = i
    · subst k
      simp at lt
      unfold budget
      omega
    · simp [same] at diff
  · intro h
    unfold budget at h
    refine ⟨i,by simp,?_⟩
    simp
    omega

theorem visibility (d i : ℕ) :
    (∃ s t : ℕ → ℕ, (∀ j, j ≠ i → s j = t j) ∧
        shadowAt (stream.{u} s) d ≠ shadowAt (stream.{u} t) d) ↔ i < seenLabels d := by
  rw [← asks]
  constructor
  · rintro ⟨s,t,same,diff⟩
    obtain ⟨j,ne,lt⟩ := (detects ..).mp diff
    have e : j = i := by by_contra h; exact ne (same j h)
    subst j
    unfold budget
    omega
  · intro h
    exact ⟨_,_,fun j ne => by simp [ne],(spike d i 0).mpr h⟩

theorem window_cons (s : ℕ → ℕ) {d : ℕ} (h : 0 < d) :
    window s (d+3) = min (s 0) d :: window (tail s) d := by
  apply List.ext_getElem?
  intro i
  have n : seenLabels (d+3) = seenLabels d + 1 := by unfold seenLabels; omega
  cases i with
  | zero =>
    simp [window,n,atDepth,budget]
  | succ i =>
    simp only [window,n,List.getElem?_map,List.getElem?_cons_succ]
    by_cases h : i < seenLabels d
    · simp only [List.getElem?_range h,List.getElem?_range (Nat.succ_lt_succ h),
        Option.map_some,atDepth_tail]
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
      rfl

/-- One compact, shared end suffices. It is not a prediction of
the next label. -/
noncomputable def withLoop : List ℕ → HSet.{u}
  | [] => HSet.quineAtom
  | n :: ns => {HSet.kpair (ordinal n) (withLoop ns)}

theorem display (s : ℕ → ℕ) (d : ℕ) :
    shadowAt (stream.{u} s) d = shadowAt (withLoop.{u} (window s d)) d := by
  induction d using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    rw [← cut_eq]
    by_cases h : d ≤ 3
    · have e : seenLabels d = 0 := by unfold seenLabels; omega
      simpa only [window,e,List.range_zero,List.map_nil,withLoop] using blind.{u} s h
    · obtain ⟨k,rfl⟩ : ∃ k, d = k + 3 := ⟨d-3,by omega⟩
      rw [window_cons _ (by omega),withLoop,step,singleton,ordered,number,
          Nat.min_eq_left (Nat.min_le_right ..),(cut_eq ..).mpr (ih k (by omega) (tail s))]

def tighten (s t : ℕ → ℕ) (i bound : ℕ) : ℕ :=
  if s i = t i then bound else min bound (3*(i+1) + min (s i) (t i) + 1)

theorem tighten_le (s t : ℕ → ℕ) (i bound : ℕ) : tighten s t i bound ≤ bound := by
  unfold tighten; split <;> omega

/-- The current best depth (or a strict upper bound) is passed along.
Reaching its lower bound for all remaining positions stops the scan. -/
def scan (s t : ℕ → ℕ) (i bound : ℕ) : ℕ :=
  if 3*(i+1)+1 < bound then
    scan s t (i+1) (tighten s t i bound)
  else bound
termination_by bound - 3*i
decreasing_by have := tighten_le s t i bound; omega

theorem scan_iff (s t : ℕ → ℕ) (i bound d : ℕ) :
    scan s t i bound ≤ d ↔ bound ≤ d ∨
      ∃ j ≥ i, s j ≠ t j ∧ 3*(j+1) + min (s j) (t j) < d := by
  rw [scan]
  split
  · rw [scan_iff s t (i+1) (tighten s t i bound) d]
    constructor
    · rintro (best|⟨j,le,rest⟩)
      · unfold tighten at best
        split at best
        · exact .inl best
        · rename_i ne
          by_cases h : bound ≤ d
          · exact .inl h
          · exact .inr ⟨i,le_rfl,ne,by omega⟩
      · exact .inr ⟨j,by omega,rest⟩
    · rintro (known|⟨j,le,ne,lt⟩)
      · exact .inl (le_trans (tighten_le ..) known)
      · by_cases eq : i = j
        · subst j
          left
          rw [tighten,ite_eq_right ne]
          omega
        · exact .inr ⟨j,by omega,ne,lt⟩
  · refine ⟨Or.inl,?_⟩
    rintro (h|⟨j,le,ne,lt⟩)
    · exact h
    · omega
termination_by bound - 3*i
decreasing_by have := tighten_le s t i bound; omega

/-- All smaller questions are answered by this one returned depth. -/
theorem first_difference (s t : ℕ → ℕ) {d cap : ℕ} (limit : d ≤ cap) :
    scan s t 0 (cap+1) ≤ d ↔
      shadowAt (stream.{u} s) d ≠ shadowAt (stream.{u} t) d := by
  rw [scan_iff,detects]
  simp [show ¬ cap+1 ≤ d by omega]

end Mettapedia.SetTheory.Hyperuniverse.StreamResolution
