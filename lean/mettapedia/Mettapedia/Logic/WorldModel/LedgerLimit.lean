module

public import Mettapedia.Logic.WorldModel.SaturatedLedger
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.ENat.Basic

/-!
# Completion of finite stocks under bounded withdrawals

A coordinate can stabilize at a natural number or remain above
every tested bound. If every budget already observes all labels,
budget zero forces finite support. With finite lists of observable
labels, that uniform support conclusion fails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.LedgerLimit

open QuestionLedger
variable {S : Type*}

def shadow (b : ℕ) (n : ℕ∞) := min (n.untopD (b+1)) (b+1)

@[simp] theorem shadow_coe (b n : ℕ) : shadow b n = min n (b+1) := rfl
@[simp] theorem shadow_inf (b : ℕ) : shadow b ⊤ = b+1 := Nat.min_self _

theorem bounded (b : ℕ) (n : ℕ∞) : shadow b n ≤ b+1 := Nat.min_le_right ..

theorem smaller {b c : ℕ} (le : b ≤ c) (n : ℕ∞) :
    shadow b n = min (shadow c n) (b+1) := by
  induction n using ENat.recTopCoe <;> simp only [shadow_inf,shadow_coe] <;> omega

theorem ext {m n : ℕ∞} (eq : ∀ b, shadow b m = shadow b n) : m = n := by
  induction m using ENat.recTopCoe with
  | top =>
    induction n using ENat.recTopCoe with
    | top => rfl
    | coe j =>
      have bad := eq j
      simp only [shadow_inf,shadow_coe] at bad
      omega
  | coe i =>
    induction n using ENat.recTopCoe with
    | top =>
      have bad := eq i
      simp only [shadow_inf,shadow_coe] at bad
      omega
    | coe j =>
      have same := eq (i+j)
      simp only [shadow_coe] at same
      exact congrArg Nat.cast (by omega : i = j)

def Coherent (r : ℕ → ℕ) :=
  ∀ i j, i ≤ j → r i = min (r j) (i+1)

theorem complete {r : ℕ → ℕ} (h : Coherent r) :
    ∃! n : ℕ∞, ∀ b, shadow b n = r b := by
  suffices forSome : ∃ n : ℕ∞, ∀ b, shadow b n = r b by
    obtain ⟨n,ok⟩ := forSome
    exact ⟨n,ok,fun y eq => ext fun b => (eq b).trans (ok b).symm⟩
  by_cases drops : ∃ i, r i < i+1
  · obtain ⟨i,strict⟩ := drops
    refine ⟨↑(r i),?_⟩
    intro b
    rw [shadow_coe]
    rcases le_total b i with le|le
    · exact (h b i le).symm
    have := h i b le
    omega
  push Not at drops
  refine ⟨⊤,?_⟩
  intro b
  rw [shadow_inf]
  have low := drops b
  have high := h b b le_rfl
  omega

def projects (z : S → ℕ∞) (r : ℕ → S → ℕ) :=
  ∀ b i, shadow b (z i) = r b i

def compatible (r : ℕ → S → ℕ) := ∀ i, Coherent fun b => r b i

theorem reconstruction {r : ℕ → S → ℕ} :
    compatible r ↔ ∃! z, projects z r := by
  constructor
  · intro h
    choose z hz using fun i => (complete (h i)).exists
    exact ⟨z,fun b i => hz i b,fun y eq =>
      funext fun i => ext fun b => (eq b i).trans (hz i b).symm⟩
  rintro ⟨z,h,_⟩ i a b le
  exact (h a i).symm.trans ((smaller le _).trans (congrArg (fun n => min n (a+1)) (h b i)))

theorem nonzero (b : ℕ) (n : ℕ∞) : shadow b n ≠ 0 ↔ n ≠ 0 := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe k =>
    rw [shadow_coe]
    change min k (b+1) ≠ 0 ↔ (k : ℕ∞) ≠ (↑(0:ℕ) : ℕ∞)
    rw [Ne,Ne,ENat.natCast_inj]
    omega

variable [DecidableEq S]

def realizedOn (A : Set S) (r : ℕ → S → ℕ) :=
  ∀ b, ∃ L : Multiset S, ∀ i ∈ A, capped b L i = r b i

def sequenceOf (z : S → ℕ∞) (b : ℕ) (i : S) := shadow b (z i)

omit [DecidableEq S] in
theorem coherent_sequence (z : S → ℕ∞) : compatible (sequenceOf z) :=
  fun i _ _ le => smaller le (z i)

theorem realized_iff (z : S → ℕ∞) (A : Set S) :
    realizedOn A (sequenceOf z) ↔ (A ∩ Function.support z).Finite := by
  constructor
  · intro ok
    obtain ⟨L,counts⟩ := ok 0
    apply L.toFinset.finite_toSet.subset
    rintro i ⟨inside,nz⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,← Multiset.count_pos]
    have positive := (nonzero 0 (z i)).mpr nz
    change sequenceOf z 0 i ≠ 0 at positive
    rw [← counts i inside,capped] at positive
    omega
  intro small b
  classical
  let f := fun i => if i ∈ A then shadow b (z i) else 0
  have finite : (Function.support f).Finite := by
    refine small.subset fun i yes => ?_
    change f i ≠ 0 at yes
    by_cases h : i ∈ A
    · exact ⟨h,(nonzero _ _).mp (by simpa [f,h] using yes)⟩
    exact (yes (by simp [f,h])).elim
  refine ⟨Finsupp.toMultiset (Finsupp.ofSupportFinite f finite),?_⟩
  intro i hi
  rw [capped,Finsupp.count_toMultiset]
  change min (f i) (b+1) = shadow b (z i)
  rw [show f i = shadow b (z i) from ite_eq_left hi,min_eq_left (bounded ..)]

def atEachBudget (r : ℕ → S → ℕ) :=
  ∀ b, ∃ L : Multiset S, capped b L = r b

theorem all_labels (z : S → ℕ∞) :
    atEachBudget (sequenceOf z) ↔ (Function.support z).Finite := by
  have reduced : atEachBudget (sequenceOf z) ↔ realizedOn Set.univ (sequenceOf z) := by
    constructor
    · intro h b
      obtain ⟨L,eq⟩ := h b
      exact ⟨L,fun i _ => congrFun eq i⟩
    intro h b
    obtain ⟨L,eq⟩ := h b
    exact ⟨L,funext fun i => eq i (Set.mem_univ _)⟩
  rw [reduced,realized_iff,Set.univ_inter]

theorem local_labels (z : S → ℕ∞) {K : Set S} (finite : K.Finite) :
    realizedOn K (sequenceOf z) :=
  (realized_iff z K).mpr (finite.subset Set.inter_subset_left)

def oneStock (r : ℕ → S → ℕ) :=
  ∃ L : Multiset S, ∀ b, capped b L = r b

theorem finite_exact (z : S → ℕ∞) :
    oneStock (sequenceOf z) ↔ (Function.support z).Finite ∧ ∀ i, z i ≠ ⊤ := by
  constructor
  · rintro ⟨L,ok⟩
    refine ⟨(all_labels z).mp (fun b => ⟨L,ok b⟩),?_⟩
    intro i
    have eq : z i = (↑(L.count i) : ℕ∞) := ext fun b => (congrFun (ok b) i).symm
    rw [eq]
    exact ENat.natCast_ne_top _
  rintro ⟨support,finite⟩
  let f (i : S) := (z i).untopD 0
  have eq (i : S) : (↑(f i) : ℕ∞) = z i := by
    unfold f
    generalize h : z i = a
    induction a using ENat.recTopCoe with
    | top => exact (finite i h).elim
    | coe => rfl
  have real : (Function.support f).Finite :=
    support.subset fun i yes => by
      change z i ≠ 0
      rw [← eq,Ne]
      exact fun cast => yes (ENat.natCast_inj.mp cast)
  refine ⟨Finsupp.toMultiset (Finsupp.ofSupportFinite f real),fun b => ?_⟩
  funext i
  rw [capped,Finsupp.count_toMultiset,sequenceOf,← eq]
  rfl

theorem separate (L K : Multiset S)
    (same : ∀ b, capped b L = capped b K) : L = K := by
  ext i
  have counts := congrFun (same (L.count i + K.count i)) i
  simp only [capped] at counts
  omega

/-- Finitely many active names, but no finite stock can realize all
    of the requested depths at once. -/
theorem inexhaustible :
    let r := sequenceOf (fun _ : Bool => (⊤ : ℕ∞))
    compatible r ∧ atEachBudget r ∧ ¬ oneStock r := by
  refine ⟨coherent_sequence _,(all_labels _).mpr (Set.toFinite _),?_⟩
  exact fun h => ((finite_exact _).mp h).2 true rfl

/-- Only one copy of each name, but no finite support can answer
    all the names even at the first budget. -/
theorem unbounded_names :
    let r := sequenceOf (fun _ : ℕ => (1 : ℕ∞))
    compatible r ∧ (∀ K : Set ℕ, K.Finite → realizedOn K r) ∧ ¬ atEachBudget r := by
  refine ⟨coherent_sequence _,fun _ => local_labels _,?_⟩
  intro h
  have fin := (all_labels _).mp h
  exact Set.infinite_univ (Set.Finite.subset fin (by simp [Set.subset_def,Function.mem_support]))

theorem finite_instance :
    oneStock (sequenceOf fun i : Bool => (if i then 2 else 4 : ℕ∞)) := by
  refine (finite_exact _).mpr ⟨Set.toFinite _,?_⟩
  rintro (_|_) <;> decide

end Mettapedia.Logic.WorldModel.LedgerLimit
