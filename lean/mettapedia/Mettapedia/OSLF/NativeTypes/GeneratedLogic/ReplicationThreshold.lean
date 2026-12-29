module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Semantics
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Finite spatial tests in the presence of replication

A component can occur a finite number of times or be persistently
available. At a parallel split, multiplicities add in ℕ∞. In particular
a persistent component can appear on both sides, or on one side beside
arbitrarily many linear copies on the other.

A test has threshold n if increasing any finite multiplicity already at
least n cannot change its truth. Infinity stays distinct. Thresholds
combine by maximum for Boolean tests and by addition for separation.
This gives a finite exact search for both split modalities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ReplicationThreshold

/-- Keep infinity separate from every finite truncation. -/
def cap (k : ℕ) : ℕ∞ → ℕ∞ :=
  ENat.recTopCoe ⊤ (fun n => ↑(min k n))

@[simp] theorem cap_top (k : ℕ) : cap k ⊤ = ⊤ := rfl
@[simp] theorem cap_nat (k n : ℕ) : cap k n = (min k n : ℕ) := rfl

theorem cap_smaller {k l : ℕ} (le : k ≤ l) (x : ℕ∞) : cap k (cap l x) = cap k x := by
  cases x using ENat.recTopCoe with
  | top => rfl
  | coe x => simp only [cap_nat, ENat.natCast_inj]; omega

private theorem finite_split {k l a b n : ℕ}
    (eq : min (k + l) (a + b) = min (k + l) n) :
    ∃ c d : ℕ, c + d = n ∧ min k a = min k c ∧ min l b = min l d := by
  by_cases same : a+b = n
  · exact ⟨a, b, same, rfl, rfl⟩
  by_cases small : a < k
  · exact ⟨a, n-a, by omega, rfl, by omega⟩
  by_cases right : b < l
  · exact ⟨n-b, b, by omega, by omega, rfl⟩
  exact ⟨k, n-k, by omega, by omega, by omega⟩

/-- Any split can be matched on a total with the same truncated count.
The two tests see the original counts at their own thresholds. -/
theorem move_split {k l : ℕ} {a b n : ℕ∞} (eq : cap (k+l) (a+b) = cap (k+l) n) :
    ∃ c d : ℕ∞, c + d = n ∧ cap k a = cap k c ∧ cap l b = cap l d := by
  by_cases inf : a+b = ⊤
  · rw [inf, cap_top] at eq
    have top : n = ⊤ := by
      cases n using ENat.recTopCoe with
      | top => rfl
      | coe x => exact (ENat.top_ne_natCast _ eq).elim
    exact ⟨a, b, inf.trans top.symm, rfl, rfl⟩
  have ha := (not_or.mp (mt ENat.add_eq_top.mpr inf)).1
  have hb := (not_or.mp (mt ENat.add_eq_top.mpr inf)).2
  obtain ⟨x, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := ENat.ne_top_iff_exists.mp hb
  rw [← ENat.natCast_add, cap_nat] at eq
  cases n using ENat.recTopCoe with
  | top => exact (ENat.natCast_ne_top _ eq).elim
  | coe n =>
    rw [cap_nat, ENat.natCast_inj] at eq
    obtain ⟨c,d,total,first,last⟩ := finite_split eq
    exact ⟨c,d,by rw [← ENat.natCast_add, total], by simp only [cap_nat, first], by simp only [cap_nat, last]⟩

variable {Key : Type*}

abbrev Bag (Key : Type*) := Key → ℕ∞

def Agrees (k : ℕ) (x y : Bag Key) : Prop := ∀ i, cap k (x i) = cap k (y i)

def Stable (k : ℕ) (test : Bag Key → Prop) : Prop :=
  ∀ ⦃x y⦄, Agrees k x y → (test x ↔ test y)

def Split (p q : Bag Key → Prop) (x : Bag Key) : Prop :=
  ∃ a b, a + b = x ∧ p a ∧ q b

variable {k l : ℕ} {p q : Bag Key → Prop}

theorem Stable.mono (hp : Stable k p) (le : k ≤ l) : Stable l p := by
  intro x y eq
  exact hp fun i => by rw [← cap_smaller le, eq i, cap_smaller le]

theorem Stable.neg (hp : Stable k p) : Stable k (fun x => ¬ p x) :=
  fun _ _ eq => not_congr (hp eq)

theorem Stable.and (hp : Stable k p) (hq : Stable l q) : Stable (max k l) (fun x => p x ∧ q x) :=
  fun _ _ eq => and_congr (hp.mono (le_max_left k l) eq) (hq.mono (le_max_right k l) eq)

theorem Stable.or (hp : Stable k p) (hq : Stable l q) : Stable (max k l) (fun x => p x ∨ q x) :=
  fun _ _ eq => or_congr (hp.mono (le_max_left k l) eq) (hq.mono (le_max_right k l) eq)

private theorem transport (hp : Stable k p) (hq : Stable l q) {x y : Bag Key} (eq : Agrees (k+l) x y)
    (existsSplit : Split p q x) : Split p q y := by
  obtain ⟨a,b,rfl,left,right⟩ := existsSplit
  choose c d total first last using fun i => move_split (a := a i) (b := b i) (eq i)
  exact ⟨c, d, funext total, (hp first).mp left, (hq last).mp right⟩

theorem Stable.split (hp : Stable k p) (hq : Stable l q) : Stable (k+l) (Split p q) :=
  fun _ _ eq => ⟨transport hp hq eq, transport hp hq (fun i => (eq i).symm)⟩

/-- Upper bounds for an exact class test. A persistent coordinate
has no finite size and is distinguished even at threshold zero. -/
def Bounded (k : ℕ) (x : Bag Key) : Prop :=
  ∀ i, ∀ n : ℕ, x i = n → n < k

theorem exact_class {x : Bag Key} (bounded : Bounded k x) : Stable k (fun z => z = x) := by
  have reflect : ∀ y, Agrees k x y → x = y := by
    intro y eq
    funext i
    have same := eq i
    cases ex : x i using ENat.recTopCoe <;> cases ey : y i using ENat.recTopCoe <;>
      simp only [ex, ey, cap_nat, cap_top, ENat.top_ne_natCast, ENat.natCast_ne_top,
        ENat.natCast_inj] at same ⊢
    have small := bounded i _ ex
    omega
  intro y z eq
  constructor
  · rintro rfl
    exact (reflect _ eq).symm
  · rintro rfl
    exact (reflect _ (fun i => (eq i).symm)).symm

/-- A finite multiplicity has all its ordinary partitions. For a
persistent resource retain the persistent pair and a finite prefix
of each of the two remaining families. -/
def choices (bound : ℕ) (n : ℕ∞) : Finset (ℕ∞ × ℕ∞) :=
  ENat.recTopCoe
    (insert (⊤, ⊤)
      (((Finset.range (bound+1)).image (fun i => (i, ⊤) : ℕ → ℕ∞ × ℕ∞)) ∪
       ((Finset.range (bound+1)).image (fun i => (⊤, i) : ℕ → ℕ∞ × ℕ∞))))
    (fun m => (Finset.range (m+1)).image (fun i => (↑i, ↑(m-i : ℕ)) : ℕ → ℕ∞ × ℕ∞)) n

theorem choices_sound {n : ℕ∞} {pair : ℕ∞ × ℕ∞} (member : pair ∈ choices k n) :
    pair.1 + pair.2 = n := by
  cases n using ENat.recTopCoe with
  | top =>
    simp only [choices, ENat.recTopCoe_top, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at member
    rcases member with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  | coe n =>
    simp only [choices, ENat.recTopCoe_natCast, Finset.mem_image, Finset.mem_range] at member
    obtain ⟨i, within, rfl⟩ := member
    exact (ENat.natCast_add i (n-i)).symm.trans (by rw [Nat.add_sub_of_le (by omega)])

theorem choices_complete (a b : ℕ∞) (k : ℕ) :
    ∃ pair ∈ choices k (a+b), cap k a = cap k pair.1 ∧ cap k b = cap k pair.2 := by
  cases a using ENat.recTopCoe with
  | top =>
    rw [show (⊤ : ℕ∞) + b = ⊤ from ENat.add_eq_top.mpr (.inl rfl)]
    cases b using ENat.recTopCoe with
    | top => exact ⟨(⊤,⊤), Finset.mem_insert_self .., rfl, rfl⟩
    | coe b =>
      refine ⟨(⊤, ↑(min k b)), ?_, rfl, ?_⟩
      · simp only [choices, ENat.recTopCoe_top, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_range]
        exact .inr (.inr ⟨min k b, by omega, rfl⟩)
      · exact (cap_smaller le_rfl _).symm
  | coe a =>
    cases b using ENat.recTopCoe with
    | top =>
      rw [show (a : ℕ∞) + ⊤ = ⊤ from ENat.add_eq_top.mpr (.inr rfl)]
      refine ⟨(↑(min k a), ⊤), ?_, ?_, rfl⟩
      · simp only [choices, ENat.recTopCoe_top, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_range]
        exact .inr (.inl ⟨min k a, by omega, rfl⟩)
      · exact (cap_smaller le_rfl _).symm
    | coe b =>
      refine ⟨(↑a, ↑b), ?_, rfl, rfl⟩
      rw [← ENat.natCast_add]
      simp only [choices, ENat.recTopCoe_natCast, Finset.mem_image, Finset.mem_range]
      exact ⟨a, by omega, by rw [Nat.add_sub_cancel_left]⟩

variable [Fintype Key] [DecidableEq Key]

/-- All assignments of a retained split to each distinct component. -/
def partitions (bound : ℕ) (x : Bag Key) : Finset (Key → ℕ∞ × ℕ∞) :=
  Fintype.piFinset fun i => choices bound (x i)

def left (pair : Key → ℕ∞ × ℕ∞) : Bag Key := fun i => (pair i).1
def right (pair : Key → ℕ∞ × ℕ∞) : Bag Key := fun i => (pair i).2

theorem parts_add {x : Bag Key} {pair : Key → ℕ∞ × ℕ∞} (member : pair ∈ partitions k x) :
    left pair + right pair = x :=
  funext fun i => choices_sound (Fintype.mem_piFinset.mp member i)

/-- **Finite exact search** for the existential split. The thresholds
of both sides are respected simultaneously at all component names. -/
theorem split_iff (hp : Stable k p) (hq : Stable l q) (x : Bag Key) :
    Split p q x ↔ ∃ pair ∈ partitions (max k l) x, p (left pair) ∧ q (right pair) := by
  constructor
  · rintro ⟨a,b,rfl,ha,hb⟩
    choose pair member agree using fun i => choices_complete (a i) (b i) (max k l)
    refine ⟨pair, Fintype.mem_piFinset.mpr member, ?_, ?_⟩
    · exact (hp.mono (le_max_left k l) (fun i => (agree i).1)).mp ha
    · exact (hq.mono (le_max_right k l) (fun i => (agree i).2)).mp hb
  · rintro ⟨pair, member, h, h'⟩
    exact ⟨_, _, parts_add member, h, h'⟩

/-- Only the algebra of the observed split is required of the model.
The steps and other type formers can be chosen independently. -/
def additive (S : NativeStructure (Bag Key)) : Prop :=
  ∀ x a b, S.split x .hashBag a b ↔ a+b = x

variable (S : NativeStructure (Bag Key))

theorem sat_split (model : additive S) (φ ψ : Formula 0)
    (first : Stable k (S.sat Env.closed φ)) (second : Stable l (S.sat Env.closed ψ))
    (x : Bag Key) :
    S.sat Env.closed (.split .hashBag φ ψ) x ↔
      ∃ pair ∈ partitions (max k l) x,
        S.sat Env.closed φ (left pair) ∧ S.sat Env.closed ψ (right pair) := by
  rw [← split_iff first second]
  unfold additive at model
  simp only [NativeStructure.sat, model, Split]

theorem sat_everySplit (model : additive S) (φ ψ : Formula 0)
    (first : Stable k (S.sat Env.closed φ)) (second : Stable l (S.sat Env.closed ψ))
    (x : Bag Key) :
    S.sat Env.closed (.everySplit .hashBag φ ψ) x ↔
      ∀ pair ∈ partitions (max k l) x,
        S.sat Env.closed φ (left pair) ∨ S.sat Env.closed ψ (right pair) := by
  constructor
  · intro every pair member
    rw [NativeStructure.sat] at every
    exact every _ _ ((model _ _ _).mpr (parts_add member))
  · intro every
    rw [NativeStructure.sat]
    intro a b parts
    by_contra denial
    have counter : Split (fun t => ¬ S.sat Env.closed φ t) (fun t => ¬ S.sat Env.closed ψ t) x :=
      ⟨a, b, (model _ _ _).mp parts, not_or.mp denial⟩
    obtain ⟨pair, member, hl, hr⟩ := (split_iff first.neg second.neg x).mp counter
    exact (every pair member).elim hl hr

omit [Fintype Key] [DecidableEq Key] in
theorem stable_split (model : additive S) (φ ψ : Formula 0)
    (first : Stable k (S.sat Env.closed φ)) (second : Stable l (S.sat Env.closed ψ)) :
    Stable (k+l) (S.sat Env.closed (.split .hashBag φ ψ)) := by
  unfold additive at model
  intro x y eq
  simp only [NativeStructure.sat, model]
  exact first.split second eq

omit [Fintype Key] [DecidableEq Key] in
theorem stable_single (singleton : ∀ x y, S.single x .hashBag y ↔ y = x) (φ : Formula 0)
    (test : Stable k (S.sat Env.closed φ)) :
    Stable k (S.sat Env.closed (.single .hashBag φ)) := by
  intro x y eq
  simpa only [NativeStructure.sat, singleton, exists_eq_left] using test eq

omit [Fintype Key] [DecidableEq Key] in
theorem stable_dual (φ : Formula 0) (test : Stable k (S.sat Env.closed φ)) :
    Stable k (S.sat Env.closed φ.dual) := by
  intro x y eq
  rw [NativeStructure.sat_dual_closed, NativeStructure.sat_dual_closed]
  exact not_congr (test eq)

/-- Neither the two persistent sides nor the linear copies can be
discarded, even for one component. -/
theorem persistent_both : ((⊤, ⊤) : ℕ∞ × ℕ∞) ∈ choices k ⊤ :=
  Finset.mem_insert_self ..

theorem persistent_linear (i : ℕ) (h : i ≤ k) :
    ((↑i, ⊤) : ℕ∞ × ℕ∞) ∈ choices k ⊤ := by
  simp only [choices, ENat.recTopCoe_top, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact .inr (.inl ⟨i, by omega, rfl⟩)

theorem never_two_finite (i j : ℕ) :
    ((↑i, ↑j) : ℕ∞ × ℕ∞) ∉ choices k ⊤ := by
  intro member
  exact ENat.natCast_ne_top (i+j) ((ENat.natCast_add i j).trans (choices_sound member))

/-- The spatial bound is a real restriction. Parity observes arbitrarily
large adjacent finite multiplicities. -/
theorem no_parity_threshold :
    ¬ ∃ n, Stable n (fun v : Bag Bool => (v true).toNat % 2 = 0) := by
  rintro ⟨n, test⟩
  let a : Bag Bool := fun i => if i then ↑(2*n) else 0
  let b : Bag Bool := fun i => if i then ↑(2*n+1) else 0
  have eq : Agrees n a b := by
    intro i
    cases i
    · rfl
    · change cap n (↑(2*n : ℕ)) = cap n (↑(2*n+1 : ℕ))
      rw [cap_nat, cap_nat, ENat.natCast_inj]
      omega
  have same := test eq
  change (↑(2*n : ℕ) : ℕ∞).toNat % 2 = 0 ↔ (↑(2*n+1 : ℕ) : ℕ∞).toNat % 2 = 0 at same
  rw [ENat.toNat_natCast, ENat.toNat_natCast] at same
  omega

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ReplicationThreshold
