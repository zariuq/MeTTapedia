module

public import Mettapedia.TypeTheory.IndexedPolynomialVectorRepresentation
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.NaturalOrdinalModel

/-!
# A material carrier for indexed Boolean observations

Code a length n vector by the set of its true positions and the end
marker n. This realizes membership by two bounded tests without
enumerating all vectors. Omitting the marker loses trailing false bits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.BooleanVectors

open NaturalOrdinalModel IndexedPolynomial.VectorExample IndexedPolynomial.VectorRepresentation

noncomputable section

def carrier (n : ℕ) : HSet.{0} :=
  HSet.sep (fun x => ordinal n ∈ x) (HSet.powerset (ordinal (n+1)))

theorem mem_carrier (x : HSet.{0}) (n : ℕ) :
    x ∈ carrier n ↔ x ⊆ ordinal (n+1) ∧ ordinal n ∈ x := by
  rw [carrier, HSet.mem_sep, HSet.mem_powerset]

variable {n : ℕ}

def code (f : Fin n → Bool) : HSet.{0} :=
  HSet.sep (fun z => z = ordinal n ∨ ∃ i : Fin n, z = ordinal i.val ∧ f i = true)
    (ordinal (n+1))

theorem marker (f : Fin n → Bool) : ordinal n ∈ code f :=
  HSet.mem_sep.mpr ⟨(ordinal_member_ordinal ..).mpr (Nat.lt_succ_self _), Or.inl rfl⟩

theorem bit (f : Fin n → Bool) (i : Fin n) : ordinal i.val ∈ code f ↔ f i = true := by
  constructor
  · intro h
    rcases (HSet.mem_sep.mp h).2 with e | ⟨j,e,hj⟩
    · exact (Nat.ne_of_lt i.isLt (ordinal_injective e)).elim
    · exact (Fin.ext (ordinal_injective e) : i = j).symm ▸ hj
  · intro hi
    exact HSet.mem_sep.mpr ⟨(ordinal_member_ordinal ..).mpr (Nat.lt_succ_of_lt i.isLt),
      Or.inr ⟨i,rfl,hi⟩⟩

theorem at_index (f : Fin n → Bool) (k : ℕ) : code f ∈ carrier k ↔ n = k := by
  rw [mem_carrier]
  constructor
  · rintro ⟨upper,lower⟩
    have le := (ordinal_member_ordinal ..).mp (upper (marker f))
    have ge := (ordinal_member_ordinal ..).mp (HSet.mem_sep.mp lower).1
    omega
  · rintro rfl
    exact ⟨fun _ h => (HSet.mem_sep.mp h).1, marker f⟩

open Classical in
def bits (x : HSet.{0}) (i : Fin n) : Bool := decide (ordinal i.val ∈ x)

theorem bits_code (f : Fin n → Bool) : bits (code f) = f := by
  funext i
  simp [bits, bit]

theorem code_bits (x : HSet.{0}) (h : x ∈ carrier n) :
    code (bits x : Fin n → Bool) = x := by
  obtain ⟨bound,last⟩ := (mem_carrier x n).mp h
  apply HSet.ext
  intro z
  constructor
  · intro h
    rcases (HSet.mem_sep.mp h).2 with rfl | ⟨i,rfl,hi⟩
    · exact last
    · simpa [bits] using hi
  · intro hz
    obtain ⟨k,hk,rfl⟩ := (member_ordinal _ _).mp (bound hz)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
    · exact marker _
    · exact (bit _ ⟨k,lt⟩).mpr (by simpa [bits] using hz)

def model (n : ℕ) : (Fin n → Bool) ≃ {x : HSet.{0} // x ∈ carrier n} where
  toFun f := ⟨code f, (at_index f n).mpr rfl⟩
  invFun x := bits x.val
  left_inv := bits_code
  right_inv x := Subtype.ext (code_bits _ x.property)

def vectorModel (n : ℕ) : VectorP Bool n ≃ {x : HSet.{0} // x ∈ carrier n} :=
  (entries n).trans (model n)

theorem vector_index (xs : VectorP Bool n) (k : ℕ) :
    (vectorModel n xs).val ∈ carrier k ↔ n = k :=
  at_index (tabulate n (encode n xs)) k

/-- A position in the material output answers exactly the predicate
applied to the corresponding entry of the input. -/
theorem mapped_bit {A : Type*} (f : A → Bool) (x : VectorP A n) (i : Fin n) :
    ordinal i.val ∈ (vectorModel n (mapEntries f n x)).val ↔ f (entries n x i) = true := by
  rw [← entry_map f x i]
  exact bit (entries n (mapEntries f n x)) i

/-- Keeping a subset of the input entries is sufficient for all queried
bits precisely when the requested positions are retained or the predicate
has constant value. Necessity includes empty vectors and empty alphabets. -/
theorem retain_iff {A : Type*} (f : A → Bool) (keep want : Set (Fin n)) :
    (∀ x y : VectorP A n, (∀ i ∈ keep, entries n x i = entries n y i) →
      ∀ i ∈ want, (ordinal i.val ∈ (vectorModel n (mapEntries f n x)).val ↔
                    ordinal i.val ∈ (vectorModel n (mapEntries f n y)).val)) ↔
    want ⊆ keep ∨ ∀ a b, f a = f b := by
  have key := read_map_iff (id : A → A) f keep want
  simp only [entry_map, id] at key
  simp only [mapped_bit, Bool.eq_iff_iff.symm]
  rw [key]
  constructor
  · intro h
    by_cases hw : want ⊆ keep
    · exact Or.inl hw
    · right
      intro a b
      by_contra diff
      apply hw
      intro i hi
      by_contra outside
      exact diff (h i hi a b fun inside => (outside inside).elim)
  · rintro (kept | constant) i hi a b e
    · exact congrArg f (e (kept hi))
    · exact constant a b

theorem identity_needs_all (keep want : Set (Fin n)) :
    (∀ x y : VectorP Bool n, (∀ i ∈ keep, entries n x i = entries n y i) →
      ∀ i ∈ want, (ordinal i.val ∈ (vectorModel n (mapEntries id n x)).val ↔
                    ordinal i.val ∈ (vectorModel n (mapEntries id n y)).val)) ↔
    want ⊆ keep := by
  rw [retain_iff]
  exact or_iff_left fun h => Bool.false_ne_true (h false true)

#print axioms Mettapedia.TypeTheory.IndexedPolynomial.VectorRepresentation.length_after_map
#print axioms Mettapedia.TypeTheory.IndexedPolynomial.VectorRepresentation.read_map_iff
#print axioms mapped_bit
#print axioms retain_iff
#print axioms identity_needs_all

end
end Mettapedia.TypeTheory.MaterialSets.Hypersets.BooleanVectors

end
