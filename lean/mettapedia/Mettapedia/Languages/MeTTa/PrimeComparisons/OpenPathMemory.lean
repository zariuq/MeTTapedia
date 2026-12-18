module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicySieve
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ContextualCoordinates

/-!
# Memory for independent open paths

Hold the parameters and both endpoints fixed. Each added coordinate
is another loop with those endpoints. A substitution can resolve any
subset at once. The lower bound concerns future policy comparisons;
neither the returned terms nor their occurrence identifiers are requested.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathMemory

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open FormationSensitiveContextual
open QuotientIdentityInputCoherence.Controls (parameterContext)
open DependentMotiveDemand (openMotive loopContext openLoop loopType forgetLoop)
open ReviewPolicySieve
open ScopedMotiveReview (good bad revised)
open ReviewImplementation (authority)
open MaterialReviewSubstitution.Controls (base)

abbrev Loop := loopContext openMotive
abbrev π := forgetLoop openMotive
abbrev A := loopType openMotive

def request : Loop ⟶ base := openLoop openMotive ≫ openMotive.basedMap π

def resolve : Loop ⟶ Loop :=
  pair (type := A) π
    ⟨.refl (subst π.substitution openMotive.left),.reflIntro (openMotive.leftTerm.reindex π).typed⟩

theorem resolve_over : resolve ≫ π = π := pair_projection ..

theorem still_open : bit openMotive request = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have cmp := (DependentMotiveDemand.support_iff ..).mpr ((bit_iff ..).mp hit)
  rcases (DependentMotiveDemand.the_two_cases ..).mp cmp with short|refl
  · have old := short.substitute (subst0 openMotive.left)
    exact DependentMotiveDemand.open_separates
      ((DependentMotiveDemand.at_generic_support _).mpr old)
  · exact NativeIdentitySpecialization.no_variable_path (i := (0 : Fin 5)) refl

theorem resolved : bit openMotive (resolve ≫ request) = true := by
  apply (bit_iff ..).mpr
  apply (DependentMotiveDemand.support_iff ..).mp
  apply (DependentMotiveDemand.the_two_cases ..).mpr
  exact .inr ⟨.refl _,.refl _⟩

def testAt (b : Bool) : Loop ⟶ Loop := if b then resolve else 𝟙 _

theorem fixed_parameters (b : Bool) : testAt b ≫ π = π := by
  cases b
  · exact Category.id_comp π
  · exact resolve_over

theorem test_result (b : Bool) : bit openMotive (testAt b ≫ request) = b := by
  cases b
  · rw [testAt,ite_eq_right (by decide),Category.id_comp]
    exact still_open
  exact resolved

abbrev space (n : ℕ) := (Coordinates.powers A n).context

variable {n : ℕ}

def task (j : Fin n) : space n ⟶ base :=
  (Coordinates.powers A n).read j ≫ request

theorem realize (flags : Fin n → Bool) :
    ∃ visit : Loop ⟶ space n, visit ≫ (Coordinates.powers A n).base = π ∧
      ∀ j, visit ≫ task j = testAt (flags j) ≫ request := by
  obtain ⟨visit,⟨preserves,all⟩,_⟩ := Coordinates.universal π (A := A)
    (fun j => testAt (flags j)) (fun j => fixed_parameters _)
  refine ⟨visit,preserves,fun j => ?_⟩
  rw [task,← Category.assoc,all]

variable {X : DependentMotiveDemand.Context}

theorem realizes_bits (flags : Fin n → Bool) :
    ∃ visit : Loop ⟶ space n, ∀ j, bit openMotive (visit ≫ task j) = flags j := by
  obtain ⟨visit,_,all⟩ := realize flags
  exact ⟨visit,fun j => by rw [all,test_result]⟩

theorem not_yet (j : Fin n) : bit openMotive (task j) = false := by
  obtain ⟨τ,h⟩ := realizes_bits (n := n) (fun _ => false)
  apply Bool.eq_false_iff.mpr
  intro effective
  have holds : (sieve openMotive).arrows (task j) := (bit_iff ..).mp effective
  have later := (sieve openMotive).downward_closed holds τ
  have positive := (bit_iff openMotive (τ ≫ task j)).mpr later
  rw [h] at positive
  cases positive

theorem distinct :
    Function.Injective (fun j : Fin n => future openMotive (task j)) := by
  intro i j same
  obtain ⟨τ,h⟩ := realizes_bits fun z => decide (i = z)
  have eq := (bit_exact ..).mp ((contextual ..).mp same τ)
  rw [h,h,decide_eq_true rfl] at eq
  exact of_decide_eq_true eq.symm

open MotiveReviewObservers (reports observed_eq at_left at_right chart)
open DependentMotiveDemand (left right classes_iff)
open ScopedMotiveReview (decision Policy)

abbrev Signal (X : DependentMotiveDemand.Context) := Option (QTerm X × Tower.Tm X.arity)

noncomputable def sample (w : X ⟶ base) :=
  reports openMotive good bad w authority revised

def diagonal (z : Signal X × Signal X) :=
  z.1.map Prod.fst = z.2.map Prod.fst

theorem revisited (w : X ⟶ base) (z : Signal X × Signal X)
    (mem : z ∈ sample w .revisit) : diagonal z := by
  unfold sample reports at mem
  erw [observed_eq,at_left,at_left,at_right,at_right] at mem
  obtain ⟨i,rfl⟩ := mem
  cases i <;> rfl

theorem renewed (w : X ⟶ base)
    (all : ∀ z ∈ sample w .renew, diagonal z) : bit openMotive w = true := by
  apply (bit_iff ..).mpr
  apply (classes_iff ..).mp
  have crossed :
      (some (QTerm.mk (left openMotive w),decision (ScopedMotiveReview.valid authority good)),
       some (QTerm.mk (right openMotive w),decision (ScopedMotiveReview.valid revised bad))) ∈
        sample w .renew := by
    unfold sample reports
    erw [observed_eq,at_left,at_left,at_right,at_right]
    exact ⟨false,true,rfl,rfl⟩
  exact Option.some.inj (all _ crossed)

theorem interchangeable (w : X ⟶ base) (ok : bit openMotive w = true) :
    sample w .revisit = sample w .renew :=
  (MotiveReviewObservers.may_renew_after openMotive _).mpr
    ((DependentMotiveDemand.support_iff ..).mpr ((bit_iff ..).mp ok))

/-- The caller sees the untagged union. There is no branch number in
the answer and no test of multiplicity, work or order. -/
def pool (S : Finset (Fin n)) (τ : X ⟶ space n) (p : Policy) :
    Set (Signal X × Signal X) :=
  {z | ∃ j ∈ S, z ∈ sample (τ ≫ task j) p}

theorem exact_pool (S : Finset (Fin n)) (τ : X ⟶ space n) :
    pool S τ .revisit = pool S τ .renew ↔ ∀ j ∈ S, bit openMotive (τ ≫ task j) = true := by
  constructor
  · intro same j hj
    apply renewed
    intro z hz
    have mem : z ∈ pool S τ .renew := ⟨j,hj,hz⟩
    rw [← same] at mem
    obtain ⟨i,_,inside⟩ := mem
    exact revisited _ _ inside
  intro ok
  ext z
  exact exists_congr fun j => and_congr_right fun hj => by rw [interchangeable _ (ok j hj)]

theorem probe (T : Finset (Fin n)) :
    ∃ τ : Loop ⟶ space n, ∀ S : Finset (Fin n),
      pool S τ .revisit = pool S τ .renew ↔ S ⊆ T := by
  obtain ⟨τ,test⟩ := realizes_bits fun j => decide (j ∈ T)
  refine ⟨τ,fun S => ?_⟩
  rw [exact_pool]
  simp only [test,decide_eq_true_eq]
  exact ⟨fun h _ mem => h _ mem,fun h _ mem => h mem⟩

/-- Only one bit is observed at a time, and only substitutions from
one fixed target context are needed for the lower bound. -/
def Suffices {K : Type*} (save : Finset (Fin n) → K) :=
  ∀ S T, save S = save T → ∀ τ : Loop ⟶ space n,
    (pool S τ .revisit = pool S τ .renew ↔ pool T τ .revisit = pool T τ .renew)

theorem iff_injective {K : Type*} (save : Finset (Fin n) → K) :
    Suffices save ↔ Function.Injective save := by
  constructor
  · intro ok S T eq
    have le (U V : Finset (Fin n)) (e : save U = save V) : U ⊆ V := by
      obtain ⟨τ,test⟩ := probe V
      exact (test U).mp ((ok U V e τ).mpr ((test V).mpr (Finset.Subset.refl _)))
    exact Finset.Subset.antisymm (le S T eq) (le T S eq.symm)
  exact fun inj S T eq _ => by rw [inj eq]

theorem minimum {K : Type*} [Fintype K] {save : Finset (Fin n) → K}
    (ok : Suffices save) : 2^n ≤ Fintype.card K := by
  simpa using Fintype.card_le_of_injective save ((iff_injective _).mp ok)

theorem sharp : ∃ save : Finset (Fin n) → (Fin n → Bool), Suffices save := by
  let save := fun (S : Finset (Fin n)) j => decide (j ∈ S)
  refine ⟨save, (iff_injective _).mpr ?_⟩
  intro S T eq
  ext j
  exact decide_eq_decide.mp (congrFun eq j)

theorem initially (S : Finset (Fin n)) :
    pool S (𝟙 _) .revisit = pool S (𝟙 _) .renew ↔ S = ∅ := by
  rw [exact_pool]
  constructor
  · intro all
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j h
    have same := all j h
    rw [Category.id_comp,not_yet] at same
    cases same
  · rintro rfl
    simp

theorem two_hidden :
    let S : Finset (Fin 2) := {0}
    let T : Finset (Fin 2) := {1}
    (pool S (𝟙 _) .revisit ≠ pool S (𝟙 _) .renew ∧
      pool T (𝟙 _) .revisit ≠ pool T (𝟙 _) .renew) ∧
    ∃ τ : Loop ⟶ space 2, pool S τ .revisit = pool S τ .renew ∧
      pool T τ .revisit ≠ pool T τ .renew := by
  intro S T
  obtain ⟨τ,test⟩ := probe S
  exact ⟨⟨mt (initially S).mp (by decide),mt (initially T).mp (by decide)⟩,
    τ,(test S).mpr (Finset.Subset.refl _),mt (test T).mp (by decide)⟩

theorem no_bound (K : Type*) [Fintype K] :
    ¬ ∀ n : ℕ, ∃ save : Finset (Fin n) → K, Suffices save := by
  intro all
  obtain ⟨_,ok⟩ := all (Fintype.card K)
  exact (Nat.not_lt_of_ge (minimum ok)) (Nat.lt_two_pow_self)

end Mettapedia.Languages.MeTTa.PrimeComparisons.OpenPathMemory
