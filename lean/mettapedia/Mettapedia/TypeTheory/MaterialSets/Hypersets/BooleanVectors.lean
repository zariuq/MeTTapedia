module

public import Mathlib.Data.List.OfFn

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

def tabulate (n : ℕ) : ListVector Bool n ≃ (Fin n → Bool) where
  toFun xs i := xs.val.get (Fin.cast xs.property.symm i)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv := by
    rintro ⟨xs, rfl⟩
    exact Subtype.ext (List.ofFn_get xs)
  right_inv := by
    intro f
    funext i
    simp

def vectorModel (n : ℕ) : VectorP Bool n ≃ {x : HSet.{0} // x ∈ carrier n} :=
  ((listRepresentation Bool).toEquiv .star n).trans ((tabulate n).trans (model n))

theorem vector_index (xs : VectorP Bool n) (k : ℕ) :
    (vectorModel n xs).val ∈ carrier k ↔ n = k :=
  at_index (tabulate n (encode n xs)) k

end
end Mettapedia.TypeTheory.MaterialSets.Hypersets.BooleanVectors

end
