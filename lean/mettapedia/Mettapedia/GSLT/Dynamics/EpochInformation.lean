module

public import Mettapedia.GSLT.Dynamics.RegionInformationCoding

/-!
# Exact memory for equality tests in changing environments

Each occurrence asks whether the value held in its epoch is a particular
label. Repeated occurrences are retained. The labels asked about are fixed
before the measurements. The environment may use a different value in
each epoch; there is no assumption of independence of random variables.

A code records one named label per epoch, or a miss when a miss is
realizable. This is the exact number of observations for a summary alone,
not a space lower bound on an implementation with an external store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochInformation
open RegionObservations Mettapedia.InformationTheory.FiniteInterfaceCoding

variable {I E S : Type*} [Fintype I] [DecidableEq E] [DecidableEq S]

def labels (epoch : I → E) (target : I → S) (e : E) : Finset S :=
  (Finset.univ.filter fun i => epoch i = e).image target

abbrev Letter (d : Finset S) := (↥d) ⊕ PLift (∃ x : S, x ∉ d)

def letter (d : Finset S) (x : S) : Letter d :=
  if h : x ∈ d then .inl ⟨x, h⟩ else .inr ⟨x, h⟩

theorem letter_eq_iff (d : Finset S) (x y : S) :
    letter d x = letter d y ↔ ∀ z ∈ d, (z = x ↔ z = y) := by
  constructor
  · intro same z hz
    have test (u : S) : letter d z = letter d u ↔ z = u := by
      by_cases hu : u ∈ d
      · simp [letter, hz, hu]
      · simp [letter, hz, hu, show z ≠ u from fun eq => hu (eq ▸ hz)]
    rw [← test, ← test, same]
  · intro agree
    by_cases hx : x ∈ d
    · rw [(agree x hx).mp rfl]
    by_cases hy : y ∈ d
    · rw [(agree y hy).mpr rfl]
    simp [letter, hx, hy]

theorem letter_onto (d : Finset S) : Function.Surjective (letter d) := by
  rintro (⟨x, hx⟩ | ⟨⟨x, hx⟩⟩)
  · exact ⟨x, by simp [letter, hx]⟩
  · exact ⟨x, by simp [letter, hx]⟩

variable (epoch : I → E) (target : I → S)

abbrev Code := (e : E) → Letter (labels epoch target e)

def encode (actual : E → S) : Code epoch target :=
  fun e => letter (labels epoch target e) (actual e)

theorem onto : Function.Surjective (encode epoch target) := by
  intro xs
  choose value hv using fun e => letter_onto (labels epoch target e) (xs e)
  exact ⟨value, funext hv⟩

theorem encode_eq_iff (x y : E → S) :
    encode epoch target x = encode epoch target y ↔
      ∀ i, (target i = x (epoch i) ↔ target i = y (epoch i)) := by
  simp only [funext_iff, encode, letter_eq_iff]
  constructor
  · exact fun h i => h (epoch i) (target i) (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
  · intro h e z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [← (Finset.mem_filter.mp hi).2]
    exact h i

section Classification

/- Reuse the observational quotient for any family whose questions
distinguish exactly these matches, including structured reply formats. -/
variable (F : Family (E → S))
  (test : ∀ x y, F.Equivalent x y ↔
    ∀ i, (target i = x (epoch i) ↔ target i = y (epoch i)))

include test

theorem exact_code : F.Exact (encode epoch target) := by
  intro x y
  rw [encode_eq_iff, test]

noncomputable def classes : F.Classes ≃ Code epoch target :=
  let e := (F.exactEquiv _ (exact_code epoch target F test)).symm
  e.trans (Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun z => ⟨⟨z, onto epoch target z⟩, rfl⟩⟩)

theorem count [Fintype E] :
    Nat.card F.Classes =
      ∏ e, ((labels epoch target e).card +
        Nat.card (PLift (∃ x : S, x ∉ labels epoch target e))) := by
  rw [Nat.card_congr (classes epoch target F test), Nat.card_pi]
  simp [Letter, Nat.card_sum]

theorem count_open [Fintype E] [Infinite S] :
    Nat.card F.Classes = ∏ e, ((labels epoch target e).card + 1) := by
  rw [count epoch target F test]
  apply Finset.prod_congr rfl
  intro e _
  congr 1
  let _ : Nonempty (PLift (∃ x : S, x ∉ labels epoch target e)) :=
    ⟨⟨Infinite.exists_notMem_finset _⟩⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

theorem word_iff [Fintype E] [Infinite S] (bits : ℕ) :
    (∃ summary : (E → S) → Word bits, F.Sufficient summary) ↔
      Nat.clog 2 (∏ e, ((labels epoch target e).card + 1)) ≤ bits := by
  let _ : Finite F.Classes := Finite.of_equiv _ (classes epoch target F test).symm
  rw [RegionInformationCoding.sufficient_bits_iff,
    RegionInformationCoding.requiredBits, count_open epoch target F test]

end Classification

/-- There are two ways the summary can suffice: the new tests use
only old labels, or at most one label was left out. A negative answer to
all old tests then already identifies the value. -/
theorem refine_criterion {J : Type*} [Fintype J] (period : J → E) (wanted : J → S) :
    (∀ x y, encode epoch target x = encode epoch target y →
      encode period wanted x = encode period wanted y) ↔
      ∀ e, labels period wanted e ⊆ labels epoch target e ∨
        ∀ x y, x ∉ labels epoch target e → y ∉ labels epoch target e → x = y := by
  simp only [funext_iff, encode, letter_eq_iff]
  constructor
  · intro refines e
    by_cases sub : labels period wanted e ⊆ labels epoch target e
    · exact .inl sub
    obtain ⟨z, hz, absent⟩ := Finset.not_subset.mp sub
    have unique (fresh : S) (outside : fresh ∉ labels epoch target e) : fresh = z := by
      let x := fun _ : E => z
      let y := fun k : E => if k = e then fresh else z
      have old : ∀ k, ∀ w ∈ labels epoch target k, (w = x k ↔ w = y k) := by
        intro k w hw
        by_cases eq : k = e
        · subst k
          simp only [x, y, ite_eq_left rfl]
          exact iff_of_false (fun h => absent (h ▸ hw)) (fun h => outside (h ▸ hw))
        · simp [x, y, eq]
      simpa [y] using ((refines x y old e z hz).mp rfl).symm
    exact .inr (fun x y hx hy => (unique x hx).trans (unique y hy).symm)
  · intro covers x y agree e z hz
    rcases covers e with sub | single
    · exact agree e z (sub hz)
    have eq : x e = y e := by
      by_cases hx : x e ∈ labels epoch target e
      · exact (agree e _ hx).mp rfl
      by_cases hy : y e ∈ labels epoch target e
      · exact ((agree e _ hy).mpr rfl).symm
      exact single _ _ hx hy
    rw [eq]

/-- If the pool of names is unbounded, the old summary can answer a
new set of tests exactly when no new label is examined in any epoch.
This is about the summary alone, with no reread of the environment. -/
theorem refine_iff {J : Type*} [Fintype J] [Infinite S]
    (period : J → E) (wanted : J → S) :
    (∀ x y, encode epoch target x = encode epoch target y →
      encode period wanted x = encode period wanted y) ↔
      ∀ e, labels period wanted e ⊆ labels epoch target e := by
  rw [refine_criterion]
  constructor
  · intro criteria e
    rcases criteria e with sub | single
    · exact sub
    obtain ⟨x, missing⟩ := Infinite.exists_notMem_finset (labels epoch target e)
    obtain ⟨y, other⟩ := Infinite.exists_notMem_finset (insert x (labels epoch target e))
    simp only [Finset.mem_insert, not_or] at other
    exact (other.1 (single y x other.2 missing)).elim
  · exact fun sub e => .inl (sub e)

section Controls

/-- Missing one Boolean label loses nothing. -/
theorem one_missing :
    ∀ x y, encode (fun _ : Unit => ()) (fun _ => false) x =
      encode (fun _ : Unit => ()) (fun _ => false) y →
      encode (fun _ : Bool => ()) id x = encode (fun _ : Bool => ()) id y := by
  rw [refine_criterion]
  intro _
  right
  simp [labels]

/-- An unbounded supply makes a new name a real increase in resolution. -/
theorem new_name :
    ¬ ∀ x y, encode (fun _ : Unit => ()) (fun _ => (0 : ℕ)) x =
      encode (fun _ : Unit => ()) (fun _ => (0 : ℕ)) y →
      encode (fun _ : Unit => ()) (fun _ => (1 : ℕ)) x =
      encode (fun _ : Unit => ()) (fun _ => (1 : ℕ)) y := by
  rw [refine_iff]
  simp [labels]

end Controls

end Mettapedia.GSLT.Dynamics.EpochInformation
