module

public import Mettapedia.Logic.WorldModel.Indexed.ProofProfiles
public import Mettapedia.Logic.WorldModel.Indexed.Gluing
public import Mettapedia.GSLT.Logic.ObserverPresheaf

/-!
# Coverage is about whole proof footprints

Compatibility on overlaps suffices to realize the separate local reports.
If a proof needs premises observed only in different groups, its count is
a free parameter of such a realization. This gives a precise distinction
between reconciling all local questions and answering a new joint one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.Indexed.ProofProfiles

open _root_.CategoryTheory
open Mettapedia.GSLT.AdmissibleContextCongruence

variable {P I : Type} [DecidableEq P] (scope : I → Finset P)

def Visible (s : Finset P) := ∃ i, s ⊆ scope i

def pool (m : Histogram P) := fun i => answer (scope i) m

theorem pooled_iff (m n : Histogram P) :
    pool scope m = pool scope n ↔ ∀ s, Visible scope s → m s = n s := by
  constructor
  · rintro e s ⟨i,h⟩
    exact (finite_resolution ..).mp (congrFun e i) s h
  · intro test
    funext i
    exact (finite_resolution ..).mpr fun s h => test s ⟨i,h⟩

/-- An operationally chosen vocabulary of possible proof footprints,
not a blanket assumption that arbitrary correlations can occur. -/
def Allowed (family : Set (Finset P)) (m : Histogram P) := ∀ s, s ∉ family → m s = 0

theorem coverage_iff (family : Set (Finset P)) (W : Finset P) :
    (∀ m n, Allowed family m → Allowed family n →
      pool scope m = pool scope n → answer W m = answer W n) ↔
      ∀ s ∈ family, s ⊆ W → Visible scope s := by
  constructor
  · intro transfer s permitted used
    by_contra hidden
    let spike : Histogram P := fun t => if t = s then 1 else 0
    have allowed : Allowed family spike := by
      intro t off
      exact ite_eq_right (by rintro rfl; contradiction)
    have invisible : pool scope spike = pool scope 0 := by
      apply (pooled_iff ..).mpr
      exact fun _ seen => ite_eq_right (by rintro rfl; contradiction)
    have e := (finite_resolution ..).mp
      (transfer spike 0 allowed (fun _ _ => rfl) invisible) s used
    simp [spike] at e
  · intro covers m n hm hn same
    apply (finite_resolution ..).mpr
    intro s sub
    by_cases ok : s ∈ family
    · exact (pooled_iff ..).mp same s (covers s ok sub)
    · rw [hm s ok,hn s ok]

theorem glue_iff (m : I → Histogram P) :
    (∃ h, ∀ i, answer (scope i) h = answer (scope i) (m i)) ↔
      ∀ i j, answer (scope i ∩ scope j) (m i) = answer (scope i ∩ scope j) (m j) := by
  constructor
  · rintro ⟨h,works⟩ i j
    apply (finite_resolution ..).mpr
    intro s le
    obtain ⟨a,b⟩ := Finset.subset_inter_iff.mp le
    exact ((finite_resolution ..).mp (works i) s a).symm.trans
      ((finite_resolution ..).mp (works j) s b)
  · intro agree
    classical
    let h := fun s => if v : Visible scope s then m v.choose s else 0
    refine ⟨h,fun i => (finite_resolution ..).mpr ?_⟩
    intro s sub
    have v : Visible scope s := ⟨i,sub⟩
    dsimp only [h]
    rw [dite_eq_left v]
    exact (finite_resolution ..).mp (agree v.choose i) s
      (Finset.subset_inter v.choose_spec sub)

abbrev Local (W : Finset P) := Set.range (answer W)

def observe (W : Finset P) (m : Histogram P) : Local W := ⟨_,m,rfl⟩

def narrow {W V : Finset P} (le : W ⊆ V) (x : Local V) : Local W :=
  ⟨restrictProfile questions Sources.counts (homOfLE le) x.1, by
    obtain ⟨_,m,rfl⟩ := x
    exact ⟨m, (restrict (homOfLE le) m).symm⟩⟩

omit [DecidableEq P] in
theorem narrow_observe {W V : Finset P} (le : W ⊆ V) (m : Histogram P) :
    narrow le (observe V m) = observe W m := Subtype.ext (restrict (homOfLE le) m)

theorem pullback (W V : Finset P) :
    IsWeakPullback (observe W) (observe V)
      (narrow (Finset.inter_subset_left (s₂ := V)))
      (narrow (Finset.inter_subset_right (s₁ := W))) := by
  rintro ⟨_,m,rfl⟩ ⟨_,n,rfl⟩ h
  have same : answer (W ∩ V) m = answer (W ∩ V) n := by
    exact congrArg Subtype.val h
  let zones := fun i : Bool => if i then W else V
  let values := fun i : Bool => if i then m else n
  have compat : ∀ i j, answer (zones i ∩ zones j) (values i) =
      answer (zones i ∩ zones j) (values j) := by
    intro i j
    cases i <;> cases j <;> simp [values,zones,same]
    exact (finite_resolution ..).mpr fun t ht =>
      (finite_resolution ..).mp same.symm t (by rwa [Finset.inter_comm V W] at ht)
  obtain ⟨t,localEq⟩ := (glue_iff zones values).mpr compat
  exact ⟨t,Subtype.ext (localEq true),Subtype.ext (localEq false)⟩

/-- The observer-presheaf change-of-view law now applies to actual
query results with proofs of local realizability. -/
theorem lift_predicates (W V : Finset P) (U : Set (Local W)) :
    narrow (Finset.inter_subset_right (s₁ := W)) ⁻¹'
        (narrow (Finset.inter_subset_left (s₂ := V)) '' U) =
      observe V '' (observe W ⁻¹' U) := by
  apply (beckChevalley_exists_iff (observe W) (observe V)
      (narrow Finset.inter_subset_left) (narrow Finset.inter_subset_right) ?_).mpr
    (pullback W V) U
  intro m
  rw [narrow_observe, narrow_observe]

namespace Split

def privateSite (i : Bool) : Finset Bool := {i}

/-- Counting only unary proofs can be federated without a joint site. -/
theorem singles (m n : Histogram Bool)
    (left : Allowed {s | s.card ≤ 1} m) (right : Allowed {s | s.card ≤ 1} n)
    (eq : pool privateSite m = pool privateSite n) :
    answer {false,true} m = answer {false,true} n := by
  apply (coverage_iff privateSite _ _).mpr _ m n left right eq
  intro s one _
  obtain ⟨i,h⟩ := Finset.card_le_one_iff_subset_singleton.mp one
  exact ⟨i,h⟩

/-- Add one two-site explanation: no function of the two separate
tables can in general recover even its existence. -/
theorem joint :
    ∃ m n, pool privateSite m = pool privateSite n ∧
      count m {false,true} = 1 ∧ count n {false,true} = 0 := by
  refine ⟨fun s => if s = {false,true} then 1 else 0, 0, (pooled_iff ..).mpr ?_, ?_, ?_⟩
  · rintro s ⟨i,h⟩
    apply ite_eq_right
    intro e
    subst s
    have no : ∀ i, ¬ ({false,true} : Finset Bool) ⊆ privateSite i := by decide
    exact no i h
  · simp [count]
  · simp [count]

end Split
end Mettapedia.Logic.WorldModel.Indexed.ProofProfiles
