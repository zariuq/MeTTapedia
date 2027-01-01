module

public import Mettapedia.Machines.VersionedValidation.ConcurrentStamps
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq

/-!
# Returning a validation with one word

Take the sum of a finite family of monotone epochs modulo the number
of available codes. Between two collects in one history the components
can only advance. A sum can certify equality in this order even though
it cannot name a vector in isolation. A bound on the total advance,
including any jumps, controls wraparound.

The per-component samples need not be simultaneous. The validation
follows one invocation from before its reads to after them. The caller
must preserve the instance identity and respect the publication
discipline. There is no inference across different histories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.CombinedEpoch

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut Discipline Window Captured recordedReads)
open Mettapedia.Machines.ReadOnlyQuery (Reads Agrees Program Observation run)

variable {C K D A T : Type*} [Fintype C]

def total (a : C → ℕ) := ∑ i, a i

def tag (m : ℕ) (a : C → ℕ) := total a % m

variable {a b : C → ℕ} {m d : ℕ}

theorem collision_iff (grow : ∀ i, a i ≤ b i) :
    tag m a = tag m b ↔ m ∣ total b - total a :=
  Nat.modEq_iff_dvd' (Finset.sum_le_sum (fun i _ => grow i))

theorem same_iff (grow : ∀ i, a i ≤ b i) (span : total b - total a < m) :
    tag m a = tag m b ↔ a = b := by
  refine ⟨fun eq => ?_,by rintro rfl; rfl⟩
  have div := (collision_iff grow).mp eq
  have bound : total a ≤ total b := Finset.sum_le_sum fun i _ => grow i
  have same : total a = total b := by
    by_contra changed
    exact (Nat.not_le_of_lt span) (Nat.le_of_dvd (by omega) div)
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => grow j)).mp same i (Finset.mem_univ _)

/-- Any label distinguishing comparable vectors up to drift d must
distinguish a chain of length d + 1 in any one coordinate. -/
def Separates (code : (C → ℕ) → T) (d : ℕ) : Prop :=
  ∀ a b, (∀ i, a i ≤ b i) → total b - total a ≤ d → code a = code b → a = b

theorem lower_bound [Fintype T] (axis : C) {code : (C → ℕ) → T}
    (protect : Separates code d) : d + 1 ≤ Fintype.card T := by
  classical
  let row : Fin (d+1) → C → ℕ := fun k i => if i = axis then k.val else 0
  have extent (k) : total (row k) = k.val := by simp [total,row]
  have line {x y : Fin (d+1)} (ord : x ≤ y) (eq : code (row x) = code (row y)) : x = y := by
    have grow : ∀ i, row x i ≤ row y i := by
      intro i
      unfold row
      split
      · exact ord
      · exact le_rfl
    have span : total (row y) - total (row x) ≤ d := by rw [extent,extent]; omega
    have same := protect _ _ grow span eq
    exact Fin.ext ((extent x).symm.trans ((congrArg total same).trans (extent y)))
  have inj : Function.Injective (fun i => code (row i)) := by
    intro x y eq
    rcases le_total x y with h|h
    · exact line h eq
    · exact (line h eq.symm).symm
  simpa using Fintype.card_le_of_injective _ inj

def encode (d : ℕ) (a : C → ℕ) : Fin (d+1) :=
  ⟨tag (d+1) a, Nat.mod_lt _ (Nat.succ_pos d)⟩

theorem attained (d : ℕ) : Separates (encode (C := C) d) d := by
  intro x y grow span eq
  exact (same_iff grow (Nat.lt_succ_of_le span)).mp (congrArg Fin.val eq)

/-- The two coordinates may be local changes and the epoch inherited
from dependencies. -/
theorem pair (c : Bool → ℕ) : tag m c = (c true + c false) % m := by
  simp [tag,total]

theorem wrap (positive : 0 < m) :
    ∃ a b : Bool → ℕ, (∀ i, a i ≤ b i) ∧ total b - total a = m ∧
      tag m a = tag m b ∧ a ≠ b := by
  let a := fun _ : Bool => 0
  let b := fun i : Bool => if i then m else 0
  refine ⟨a,b,fun _ => Nat.zero_le _,?_,?_,?_⟩
  · simp [total,a,b]
  · simp [pair,a,b]
  · intro eq
    exact (Nat.ne_of_gt positive) (congrFun eq true).symm

theorem distinct_histories (m : ℕ) :
    ∃ a b : Bool → ℕ, tag m a = tag m b ∧ a true ≠ b true := by
  refine ⟨fun i => if i then 1 else 0, fun i => if i then 0 else 1,?_,by decide⟩
  simp [pair]

variable {steps : ℕ} {store : History steps K D} {support : K → Set C}
    {epoch : Cut steps → C → ℕ} {first last : C → Cut steps} {now : Cut steps}

/-- The two sums may have been collected in different orders.
A matching tag forces each component to agree throughout its own
interval. The first collect belongs to this invocation. -/
structure WindowCheck (epoch : Cut steps → C → ℕ) (first last : C → Cut steps)
    (now : Cut steps) (m : ℕ) : Prop where
  begins : ∀ i, first i ≤ now
  ends : ∀ i, now ≤ last i
  span : total (collect epoch last) - total (collect epoch first) < m
  equal : tag m (collect epoch first) = tag m (collect epoch last)

theorem WindowCheck.stable (valid : WindowCheck epoch first last now m)
    (law : Discipline store support epoch) {key : K} {seen : Cut steps}
    (after : ∀ i ∈ support key, first i ≤ seen) (before : seen ≤ now) :
    store now key = store seen key := by
  have grow (i) : collect epoch first i ≤ collect epoch last i :=
    law.stamp_mono i ((valid.begins i).trans (valid.ends i))
  have same := (same_iff grow valid.span).mp valid.equal
  symm
  apply law.same_of_stamps key before
  intro i hi
  have mono := law.stamp_mono i
  apply le_antisymm (mono before)
  exact (mono (valid.ends i)).trans ((congrFun same i).symm.le.trans (mono (after i hi)))

/-- An adaptive query need not have read its dependencies all at once.
At the common cut it obtains exactly its old result and reads. -/
theorem WindowCheck.replay (valid : WindowCheck epoch first last now m)
    (law : Discipline store support epoch)
    {q : Program K D A} {reads : List (K × Window (Cut steps))} {answer : A}
    (record : Captured store q reads answer)
    (within : ∀ e ∈ reads, e.2.sample ≤ now ∧ ∀ i ∈ support e.1, first i ≤ e.2.sample) :
    run (store now) q = (⟨answer,recordedReads store reads⟩ : Observation K D A) := by
  apply record.replay_of_agrees
  intro item member
  obtain ⟨e,inside,rfl⟩ := List.mem_map.mp member
  exact valid.stable law (within e inside).2 (within e inside).1

/-- A validator can re-read the saved keys at distinct cuts. Agreement
plus this caller's returning word certifies the reads at publication. -/
theorem WindowCheck.rechecked (valid : WindowCheck epoch first last now m)
    (law : Discipline store support epoch) {reads : Reads K D}
    (verified : ∀ e ∈ reads, ∃ t, t ≤ now ∧
      (∀ i ∈ support e.1, first i ≤ t) ∧ store t e.1 = e.2) :
    Agrees (store now) reads := by
  intro e member
  obtain ⟨t,earlier,after,equal⟩ := verified e member
  exact (valid.stable law after earlier).trans equal

end Mettapedia.Machines.VersionedValidation.CombinedEpoch
