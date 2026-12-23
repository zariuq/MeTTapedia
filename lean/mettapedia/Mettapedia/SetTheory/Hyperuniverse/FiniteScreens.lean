module

public import Mettapedia.SetTheory.Hyperuniverse.PositiveTests

/-!
# Finite observations by deleting incompatible pairs

One relation table suffices for comparing any two nodes in the
supplied pictures. It computes exactly the corresponding coordinate
of membership behaviour, including before the table stabilizes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveTests

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Finite
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open TopologicalSpace

variable (p q : Checked)

theorem at_round (n : ℕ) (x : Node p) (y : Node q) :
    (x,y) ∈ rounds (edge p) (edge q) n ↔
      shadowAt (HSet.decorate (edge p) x) n = shadowAt (HSet.decorate (edge q) y) n := by
  induction n generalizing x y with
  | zero => exact ⟨fun _ => Subsingleton.elim _ _,fun _ => Mettapedia.SetTheory.Profiles.ConstructiveFinite.pair_complete x y⟩
  | succ n ih =>
    rw [rounds,mem_refine]
    constructor
    · rintro ⟨_,fw,bw⟩
      apply Compacts.ext
      ext t
      rw [mem_shadowAt,mem_shadowAt]
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨i,hi,rfl⟩ := HSet.mem_decorate.mp ha
        obtain ⟨j,hj,inTable⟩ := fw i hi
        exact ⟨_,HSet.mem_decorate.mpr ⟨j,hj,rfl⟩,((ih _ _).mp inTable).symm⟩
      · rintro ⟨b,hb,rfl⟩
        obtain ⟨j,hj,rfl⟩ := HSet.mem_decorate.mp hb
        obtain ⟨i,hi,inTable⟩ := bw j hj
        exact ⟨_,HSet.mem_decorate.mpr ⟨i,hi,rfl⟩,(ih _ _).mp inTable⟩
    · intro same
      refine ⟨(ih _ _).mpr ?_,?_,?_⟩
      · rw [← shadowAt_compat _ n,same,shadowAt_compat]
      · intro i hi
        have mem : shadowAt (HSet.decorate (edge p) i) n ∈
            (shadowAt (HSet.decorate (edge p) x) (n+1) : Set (Stage n)) :=
          mem_shadowAt.mpr ⟨_,HSet.mem_decorate.mpr ⟨i,hi,rfl⟩,rfl⟩
        rw [same,mem_shadowAt] at mem
        obtain ⟨u,hu,e⟩ := mem
        obtain ⟨j,hj,rfl⟩ := HSet.mem_decorate.mp hu
        exact ⟨j,hj,(ih _ _).mpr e.symm⟩
      · intro j hj
        have mem : shadowAt (HSet.decorate (edge q) j) n ∈
            (shadowAt (HSet.decorate (edge q) y) (n+1) : Set (Stage n)) :=
          mem_shadowAt.mpr ⟨_,HSet.mem_decorate.mpr ⟨j,hj,rfl⟩,rfl⟩
        rw [← same,mem_shadowAt] at mem
        obtain ⟨u,hu,e⟩ := mem
        obtain ⟨i,hi,rfl⟩ := HSet.mem_decorate.mp hu
        exact ⟨i,hi,(ih _ _).mpr e⟩

def insideAt (n : ℕ) : Bool :=
  decide (∃ j, edge q (root q) j ∧ (root p,j) ∈ rounds (edge p) (edge q) n)

def equalAt (n : ℕ) : Bool :=
  decide ((root p,root q) ∈ rounds (edge p) (edge q) n)

theorem insideAt_exact (n : ℕ) :
    insideAt p q n = true ↔ proj n (point p) ∈ (proj (n+1) (point q) : Set (Stage n)) := by
  rw [insideAt,decide_eq_true_eq]
  change _ ↔ shadowAt (material p) n ∈ (shadowAt (material q) (n+1) : Set (Stage n))
  rw [mem_shadowAt]
  constructor
  · rintro ⟨j,hj,inTable⟩
    exact ⟨_,HSet.mem_decorate.mpr ⟨j,hj,rfl⟩,((at_round _ _ _ _ _).mp inTable).symm⟩
  · rintro ⟨y,hy,e⟩
    obtain ⟨j,hj,rfl⟩ := HSet.mem_decorate.mp hy
    exact ⟨j,hj,(at_round ..).mpr e.symm⟩

theorem equalAt_exact (n : ℕ) :
    equalAt p q n = true ↔ proj n (point p) = proj n (point q) := by
  rw [equalAt,decide_eq_true_eq]
  exact at_round ..

def screen (n : ℕ) : Query Checked → Bool
  | .all => true
  | .self => insideAt p p n
  | .equal t => equalAt p t (n+1)
  | .inside t => insideAt p t n
  | .contains t => insideAt t p n
  | .both a b => screen n a && screen n b
  | .either a b => screen n a || screen n b

theorem screen_exact (n : ℕ) (f : Query Checked) :
    screen p n f = true ↔ test point n (point p) f := by
  induction f with
  | all => simp [screen,test]
  | self => exact insideAt_exact p p n
  | equal a => exact equalAt_exact p a (n+1)
  | inside a => exact insideAt_exact p a n
  | contains a => exact insideAt_exact a p n
  | both _ _ a b => rw [screen,Bool.and_eq_true,a,b,test]
  | either _ _ a b => rw [screen,Bool.or_eq_true,a,b,test]

theorem passing_all (f : Query Checked) :
    decideAt p f = true ↔ ∀ n : ℕ, screen p n f = true := by
  simp only [decides,all_tests,screen_exact]

theorem exclusion (f : Query Checked) {n : ℕ} (failed : screen p n f = false) :
    decideAt p f = false := by
  exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
    (failed.symm.trans ((passing_all p f).mp h n))

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations.Controls

theorem joint_control :
    let both := Query.both (.equal loop) (.equal chain)
    screen loop 0 both = true ∧ screen loop 1 both = false ∧ decideAt loop both = false := by
  decide +kernel

/-- A bound for finite presentations, not a way to infer finiteness
from having received a finite prefix. -/
def bound : Query Checked → ℕ
  | .all => 0
  | .self => p.val.rows.length * p.val.rows.length
  | .equal t | .inside t => p.val.rows.length * t.val.rows.length
  | .contains t => t.val.rows.length * p.val.rows.length
  | .both a b | .either a b => max (bound a) (bound b)

open Mettapedia.SetTheory.Profiles.ConstructiveFinite
theorem enough (n : ℕ) (h : p.val.rows.length * q.val.rows.length ≤ n) :
    rounds (edge p) (edge q) n = stable (edge p) (edge q) := by
  induction n, h using Nat.le_induction with
  | base =>
    have size_eq (g : Checked) : size (α := Node g) = g.val.rows.length :=
      size_fin _
    rw [stable,size_eq,size_eq]
  | succ n _ ih =>
    rw [rounds,ih,stable_fixed]

theorem enough_mem (n : ℕ) (h : p.val.rows.length * q.val.rows.length ≤ n) :
    insideAt p q n = membership p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [insideAt,membership,equivalent,decide_eq_true_eq,enough p q n h]

theorem enough_eq (n : ℕ) (h : p.val.rows.length * q.val.rows.length ≤ n) :
    equalAt p q n = equality p q := by
  unfold equalAt Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations.equality equivalent
  simp only [enough p q n h]

theorem bounded (f : Query Checked) {n : ℕ} (h : bound p f ≤ n) :
    screen p n f = decideAt p f := by
  induction f with
  | all => rfl
  | self => exact enough_mem p p n h
  | equal a => exact enough_eq p a (n+1) (Nat.le_succ_of_le h)
  | inside a => exact enough_mem p a n h
  | contains a => exact enough_mem a p n h
  | both _ _ a b | either _ _ a b =>
    rw [bound,max_le_iff] at h
    rw [screen,decideAt,a h.1,b h.2]

/-- The arithmetic bound can be applied before constructing any
relation tables. -/
theorem cap (f : Query Checked) (n : ℕ) :
    screen p (min n (bound p f)) f = screen p n f := by
  rcases le_total n (bound p f) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h,bounded _ _ le_rfl,bounded _ _ h]

end Mettapedia.SetTheory.Hyperuniverse.PositiveTests
