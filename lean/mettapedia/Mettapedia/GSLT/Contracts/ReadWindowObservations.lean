module

public import Mettapedia.GSLT.Contracts.ReadWindowCuts
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# What a stamped read permits one to observe

Fix a monotone stamp history and the regions supporting each key.
The contract permits exactly the readers of the key and its local stamps.
A Boolean reader separates any two distinct such records. An observer
testing only agreement of two replies has a coarser contract.

These are uniform laws over readers satisfying the frame condition.
A particular reader can ignore some or all of its declared support.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Contracts.ReadWindowCuts

open Mettapedia.GSLT.Core.NonFactorization

variable {Key Region Value Stamp : Type*} {n : ℕ}
  (footprint : Key → Set Region) (stamp : Cut n → Region → Stamp)

/-- The set of coordinates depends on the key, not on all keys
available to the reader. -/
def record (q : Cut n × Key) : Σ k : Key, (↥(footprint k) → Stamp) :=
  ⟨q.2, fun r => stamp q.1 r⟩

theorem record_same_key (k : Key) (x y : Cut n) :
    record footprint stamp (x, k) = record footprint stamp (y, k) ↔
      Set.EqOn (stamp x) (stamp y) (footprint k) := by
  simp only [record, Sigma.mk.injEq, heq_eq_eq, true_and, funext_iff]
  exact ⟨fun h r hr => h ⟨r, hr⟩, fun h r => h r.2⟩

section Classification

variable [PartialOrder Stamp] (advances : ∀ i : Fin n, ∀ r, stamp i.castSucc r ≤ stamp i.succ r)

include advances

theorem discipline_iff_factors (view : Cut n → Key → Value) :
    Discipline view footprint stamp ↔
      Factors (record footprint stamp) (Function.uncurry view) := by
  constructor
  · intro step
    refine (factors_iff_fibres_and_nonempty ..).mpr ⟨?_, ?_⟩
    · rintro ⟨x, i⟩ ⟨y, j⟩ eq
      have keys : i = j := congrArg Sigma.fst eq
      subst j
      have same := (record_same_key footprint stamp i x y).mp eq
      rcases le_total x y with h | h
      · exact step.same_of_stamps i h same
      · exact (step.same_of_stamps i h same.symm).symm
    · rintro ⟨⟨k, _⟩⟩
      exact ⟨view 0 k⟩
  · intro factors
    refine ⟨advances, fun i k agree => ?_⟩
    exact factors.constantOnFibers (i.castSucc, k) (i.succ, k)
      ((record_same_key footprint stamp k _ _).mpr agree)

theorem read_eq_iff (p q : Cut n × Key) :
    (∀ v : Cut n → Key → Bool, Discipline v footprint stamp →
      Function.uncurry v p = Function.uncurry v q) ↔
      record footprint stamp p = record footprint stamp q := by
  classical
  constructor
  · intro test
    let ask := fun r => decide (record footprint stamp p = r)
    have h := test (fun t k => ask (record footprint stamp (t,k)))
      ((discipline_iff_factors footprint stamp advances _).mpr ⟨ask, fun _ => rfl⟩)
    change ask (record footprint stamp p) = ask (record footprint stamp q) at h
    simpa [ask] using h
  · intro eq v d
    exact ((discipline_iff_factors footprint stamp advances _).mp d).constantOnFibers p q eq

omit advances in
private theorem contrast_iff {X : Type*} (a b c d : X) :
    (∀ f : X → Bool, (f a = f b ↔ f c = f d)) ↔
      (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  constructor
  · intro h
    have test (u : X) : ((u = a ↔ u = b) ↔ (u = c ↔ u = d)) := by
      simpa only [decide_eq_decide] using h (fun v => decide (u = v))
    have ha := test a
    have hb := test b
    have hc := test c
    grind
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) f <;> simp [eq_comm]

/-- A correlation test may interchange the two records. Also all
diagonals are indistinguishable, even those on different keys. -/
theorem agreement_iff (p q r s : Cut n × Key) :
    (∀ v : Cut n → Key → Bool, Discipline v footprint stamp →
      (Function.uncurry v p = Function.uncurry v q ↔
       Function.uncurry v r = Function.uncurry v s)) ↔
    let m := record footprint stamp
    (m p = m q ∧ m r = m s) ∨ (m p = m r ∧ m q = m s) ∨ (m p = m s ∧ m q = m r) := by
  dsimp only
  rw [← contrast_iff]
  constructor
  · intro test f
    exact test (fun t k => f (record footprint stamp (t,k)))
      ((discipline_iff_factors footprint stamp advances _).mpr ⟨f, fun _ => rfl⟩)
  · intro test v d
    obtain ⟨f, hf⟩ := (discipline_iff_factors footprint stamp advances _).mp d
    simpa only [hf] using test f

end Classification

namespace Edits

/-- Boundary i permits a change starting *at* cut i. -/
def seen (allowed : Key → Set ℕ) (t : Cut n) (k : Key) : Set ℕ :=
  {i | i ∈ allowed k ∧ i ≤ t.val}

variable (allowed : Key → Set ℕ)

theorem advances (i : Fin n) (k : Key) :
    seen allowed i.castSucc k ≤ seen allowed i.succ k :=
  fun _ h => ⟨h.1, h.2.trans (Nat.le_succ _)⟩

def Admissible (view : Cut n → Key → Value) : Prop :=
  ∀ (i : Fin n) k, i.val + 1 ∉ allowed k → view i.castSucc k = view i.succ k

theorem admissible_iff (view : Cut n → Key → Value) :
    Admissible allowed view ↔ Discipline view (fun k => {k}) (seen allowed) := by
  constructor
  · intro h
    refine ⟨advances allowed, fun i k same => h i k ?_⟩
    intro permitted
    have right : i.val + 1 ∈ seen allowed i.succ k := ⟨permitted, le_rfl⟩
    rw [← same (Set.mem_singleton k)] at right
    exact (Nat.not_succ_le_self i.val) right.2
  · intro h i k blocked
    apply h.frame i k
    rintro r (rfl : r = k)
    ext j
    simp only [seen, Set.mem_ofPred, Fin.val_castSucc, Fin.val_succ]
    constructor
    · exact fun ⟨inSet, le⟩ => ⟨inSet, Nat.le_succ_of_le le⟩
    · rintro ⟨inSet, le⟩
      have ne : j ≠ i.val + 1 := fun eq => blocked (eq ▸ inSet)
      exact ⟨inSet, by omega⟩

theorem seen_eq_iff (k : Key) (x y : Cut n) :
    record (fun k : Key => {k}) (seen allowed) (x,k) =
        record (fun k : Key => {k}) (seen allowed) (y,k) ↔
      ∀ i ∈ allowed k, (i ≤ x.val ↔ i ≤ y.val) := by
  rw [record_same_key]
  constructor
  · intro same i allowedAt
    have mem := Set.ext_iff.mp (same (Set.mem_singleton k)) i
    simpa [seen, allowedAt] using mem
  · intro tests r hr
    have eq : r = k := hr
    subst r
    ext i
    exact and_congr_right (tests i)

/-- Distinct times are interchangeable exactly when they see the
same permitted edit boundaries. One binary change suffices to refute
any claimed uniform movement across such a boundary. -/
theorem move_iff (k : Key) (x y : Cut n) :
    (∀ v : Cut n → Key → Bool, Admissible allowed v → v x k = v y k) ↔
      ∀ i ∈ allowed k, (i ≤ x.val ↔ i ≤ y.val) := by
  simp only [admissible_iff, ← seen_eq_iff allowed k x y]
  exact read_eq_iff _ _ (advances allowed) (x,k) (y,k)

theorem move {k : Key} {x y : Cut n} {v : Cut n → Key → Value}
    (admitted : Admissible allowed v)
    (safe : ∀ i ∈ allowed k, (i ≤ x.val ↔ i ≤ y.val)) :
    v x k = v y k :=
  ((discipline_iff_factors _ _ (advances allowed) _).mp
    ((admissible_iff allowed v).mp admitted)).constantOnFibers (x,k) (y,k)
      ((seen_eq_iff allowed k x y).mpr safe)

/-- A single edit visible to just one of the reads. -/
def toggle (k : Key) (i : ℕ) [DecidableEq Key] (t : Cut n) (r : Key) : Bool :=
  decide (r = k ∧ i ≤ t.val)

theorem toggle_admitted [DecidableEq Key] {k : Key} {i : ℕ} (permitted : i ∈ allowed k) :
    Admissible allowed (toggle (n := n) k i) := by
  intro t r blocked
  simp only [toggle, Fin.val_castSucc, Fin.val_succ, decide_eq_decide]
  by_cases same : r = k
  · subst r
    have ne : i ≠ t.val + 1 := fun eq => blocked (eq ▸ permitted)
    simp only [true_and]
    omega
  · simp [same]

/-- For an agreement-only observer, it is the permitted *between*
edits that matter, not the absolute location of a constant pair. -/
theorem between_iff (k : Key) (x y z w : Cut n) (xy : x ≤ y) (zw : z ≤ w) :
    (∀ v : Cut n → Key → Bool, Admissible allowed v → (v x k = v y k ↔ v z k = v w k)) ↔
      ∀ i ∈ allowed k, (x.val < i ∧ i ≤ y.val ↔ z.val < i ∧ i ≤ w.val) := by
  classical
  change x.val ≤ y.val at xy
  change z.val ≤ w.val at zw
  constructor
  · intro test i hi
    have same := test _ (toggle_admitted allowed hi)
    simp only [toggle, true_and, decide_eq_decide] at same
    omega
  · intro same v ok
    by_cases nonempty : ∃ i ∈ allowed k, x.val < i ∧ i ≤ y.val
    · obtain ⟨i, hi, bx⟩ := nonempty
      have bz := (same i hi).mp bx
      have left : v x k = v z k := by
        apply move allowed ok
        intro j hj
        have := same j hj
        omega
      have right : v y k = v w k := by
        apply move allowed ok
        intro j hj
        have := same j hj
        omega
      rw [left, right]
    · have left : v x k = v y k := by
        apply move allowed ok
        intro j hj
        have missing : ¬ (x.val < j ∧ j ≤ y.val) := fun h => nonempty ⟨j,hj,h⟩
        omega
      have right : v z k = v w k := by
        apply move allowed ok
        intro j hj
        have missing : ¬ (z.val < j ∧ j ≤ w.val) := fun h => nonempty ⟨j,hj,(same j hj).mpr h⟩
        omega
      exact iff_of_true left right

end Edits

end Mettapedia.GSLT.Contracts.ReadWindowCuts
