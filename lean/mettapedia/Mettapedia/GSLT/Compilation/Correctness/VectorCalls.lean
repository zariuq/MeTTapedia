module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecNames
public import Mettapedia.TypeTheory.IndexedPolynomialVectorRepresentation
public import Mettapedia.TypeTheory.IndexedPolynomialInductionControls

/-!
# Length-indexed vectors by formation and induction calls

The two constructor sites are sufficient at every length. A returned
formation tree corresponds to exactly one vector and therefore to
exactly one ordinary list of the requested length. Two different
dependent eliminations read the same trees. One computes a bounded
length. The other returns an append function with output index n + m.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VectorCalls

open Mettapedia.TypeTheory.IndexedPolynomial.VectorExample
open Mettapedia.TypeTheory.IndexedPolynomial.InductionControls.Vectors
open Mettapedia.TypeTheory.IndexedPolynomial.VectorRepresentation
open InductionCalls hiding compile

inductive Site where
  | nil
  | cons

def site {A : Type} : {n : ℕ} → Shape A n → Site
  | _, .nil => .nil
  | _, .cons _ _ => .cons

def fields {A : Type} : {n : ℕ} → Shape A n → ℕ
  | _, .nil => 0
  | _, .cons _ _ => 1

def layout (A : Type) : JudgmentCalls.Layout (signature (polynomial A)) where
  Site := Site
  site r := site r
  count r := fields r
  port := by
    rintro ⟨b,n⟩ s
    cases b
    cases s with
    | nil =>
      change Fin 0 ≃ Void
      exact ⟨Fin.elim0, (fun p => nomatch p), (fun i => Fin.elim0 i), (fun p => nomatch p)⟩
    | cons n a =>
      change Fin 1 ≃ One
      exact ⟨fun _ => One.star, fun _ => 0, fun i => (Fin.eq_zero i).symm, by rintro ⟨⟩; rfl⟩

noncomputable section

variable {A : Type} {n m : ℕ}

abbrev Tree (A : Type) := JudgmentCalls.Tree (signature (polynomial A))

def emit (xs : VectorP A n) : Tree A :=
  JudgmentCalls.emit (layout A) (derive (polynomial A) xs)

def Reads (n : ℕ) (xs : List A) (t : Tree A) : Prop :=
  JudgmentCalls.returns (layout A) ⟨.star,n⟩ t ∧
  ∃ v : VectorP A n, emit v = t ∧ (encode n v).val = xs

theorem returns_vector (n : ℕ) (t : Tree A) :
    JudgmentCalls.returns (layout A) ⟨.star,n⟩ t ↔
      ∃! xs : ListVector A n, emit (decode xs) = t := by
  rw [formation]
  constructor
  · rintro ⟨v,rfl,unique⟩
    refine ⟨encode n v, ?_, ?_⟩
    · exact congrArg emit (decode_encode n v)
    · intro xs same
      exact (encode_decode xs).symm.trans (congrArg (encode n) (unique (decode xs) same))
  · rintro ⟨xs,rfl,unique⟩
    refine ⟨decode xs, rfl, fun v same => ?_⟩
    have eq := unique (encode n v) ((congrArg emit (decode_encode n v)).trans same)
    exact (decode_encode _ v).symm.trans (congrArg decode eq)

theorem index_iff (n : ℕ) (xs : List A) : (∃ t, Reads n xs t) ↔ xs.length = n := by
  constructor
  · rintro ⟨_,_,v,_,rfl⟩
    exact (encode n v).property
  · intro length
    let ys : ListVector A n := ⟨xs,length⟩
    refine ⟨emit (decode ys), (returns_vector _ _).mpr ⟨ys,rfl,?_⟩,decode ys,rfl,?_⟩
    · intro zs same
      have h := JudgmentCalls.emit_injective (layout A) same
      have eq : decode zs = decode ys := by
        have r := congrArg (recover (polynomial A)) h
        rw [recover_derive, recover_derive] at r
        exact r
      exact (encode_decode zs).symm.trans ((congrArg (encode n) eq).trans (encode_decode ys))
    · rw [encode_decode]

/-- Equality of calls here is ordinary list equality. The index and
all recursive subterms are recovered from the same list. -/
def asList (q : Query (polynomial A)) : List A :=
  (encode q.2.1 q.2.2).val

theorem asList_injective : Function.Injective (asList (A := A)) := by
  rintro ⟨⟨⟩,n,v⟩ ⟨⟨⟩,m,w⟩ same
  have length : n = m := (encode n v).property.symm.trans
    ((congrArg List.length same).trans (encode m w).property)
  subst m
  have h : encode n v = encode n w := Subtype.ext same
  have vw : v = w := by simpa only [decode_encode] using congrArg decode h
  subst w
  rfl

variable [DecidableEq A]

local instance queryEq : DecidableEq (Query (polynomial A)) := asList_injective.decidableEq

theorem bounded (v : VectorP A n) (out : Fin (n+1)) :
    returns (layout A) boundedLength ⟨.star,n,v⟩ ⟨⟨.star,n,v⟩,out⟩ ↔ out.val = n := by
  rw [output_iff, Fin.ext_iff, boundedLength_value, eq_comm]

/-- The append method receives a typed induction hypothesis for the
tail. The result retains every element in its original order. -/
theorem append_result (v : VectorP A n) (w : VectorP A m) :
    ∃! z : VectorP A (n+m),
      (∃ f : ∀ m, VectorP A m → VectorP A (n+m),
        returns (layout A) (appendMethods A) ⟨.star,n,v⟩ ⟨⟨.star,n,v⟩,f⟩ ∧ f m w = z) ∧
      (encode _ z).val = (encode _ v).val ++ (encode _ w).val := by
  refine ⟨append v w,⟨⟨_,(output_iff _ _ _ _ _ _).mpr rfl,rfl⟩,append_payload v w⟩,?_⟩
  rintro z ⟨⟨f,returned,rfl⟩,_⟩
  rw [← (output_iff _ _ _ _ _ _).mp returned]
  rfl

theorem two :
    let v := cons 5 (cons 5 nil)
    (∃ t, Reads 2 [5,5] t) ∧
    returns (layout ℕ) boundedLength ⟨.star,2,v⟩ ⟨⟨.star,2,v⟩,⟨2,by decide⟩⟩ ∧
    ¬ returns (layout ℕ) boundedLength ⟨.star,2,v⟩ ⟨⟨.star,2,v⟩,⟨1,by decide⟩⟩ ∧
    ¬ ∃ t, Reads 1 [5,5] t := by
  intro v
  exact ⟨(index_iff _ _).mpr rfl, (bounded v _).mpr rfl,
    fun h => (by decide : (1 : ℕ) ≠ 2) ((bounded v _).mp h),
    fun h => (by decide : (2 : ℕ) ≠ 1) ((index_iff _ _).mp h)⟩

end

namespace Authored

attribute [local instance] queryEq

open LanguageDef.IndexedInductiveNatVec
open LanguageDef.ModuleSource.IndexedNatVecNames
open IndexedDeclarations (compile)

noncomputable section

/-- Renaming parameters in the authoring syntax keeps the checked
program. Shadowing the required length by the payload prevents admission. -/
theorem names (A : Type) :
    (admit? A (vectorSource "n" "a" "xs")).map compile = some (compile (Vectors.admitted A)) ∧
    (admit? A (vectorSource "length" "element" "tail")).map compile =
      some (compile (Vectors.admitted A)) ∧
    (admit? A (vectorSource "n" "n" "xs")).map compile = none ∧
    (admit? A (vectorSource "n" "a" "n")).map compile = none := by
  rw [vector_source_admitted,alpha_renamed_source,payload_cannot_be_index,
    recursive_field_cannot_reveal_shadowed_index]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The declarations whose indices use previously admitted naturals
compile directly to the generic constructor layouts. -/
theorem programs (A : Type) :
    IndexedDeclarations.read? Natural.source = some (compile Natural.admitted) ∧
    IndexedDeclarations.read? (Vectors.source A) = some (compile (Vectors.admitted A)) := by
  change (LanguageDef.IndexedInductive.admit? Natural.source).map compile = _ ∧
    (LanguageDef.IndexedInductive.admit? (Vectors.source A)).map compile = _
  rw [Natural.source_admitted, Vectors.source_admitted]
  exact ⟨rfl,rfl⟩

def numeral (q : Query Natural.polynomial) : ℕ := Natural.toNat q.2.2
theorem numeral_injective : Function.Injective numeral := by
  rintro ⟨⟨⟩,⟨⟩,n⟩ ⟨⟨⟩,⟨⟩,m⟩ h
  have eq : n = m := (Natural.fromNat_toNat n).symm.trans
    ((congrArg Natural.fromNat h).trans (Natural.fromNat_toNat m))
  subst m
  rfl

variable {A : Type}

def payload (q : Query (Vectors.polynomial A)) : List A := (Vectors.toList q.2.2).val
theorem payload_injective : Function.Injective (payload (A := A)) := by
  rintro ⟨⟨⟩,n,v⟩ ⟨⟨⟩,m,w⟩ same
  have length : Natural.toNat n = Natural.toNat m := (Vectors.toList v).property.symm.trans
    ((congrArg List.length same).trans (Vectors.toList w).property)
  have eq : n = m := (Natural.fromNat_toNat n).symm.trans
    ((congrArg Natural.fromNat length).trans (Natural.fromNat_toNat m))
  subst m
  have vw : v = w := (Vectors.listEquiv A n).injective (Subtype.ext same)
  subst w
  rfl

local instance : DecidableEq (Query Natural.polynomial) := numeral_injective.decidableEq
variable [DecidableEq A]
local instance : DecidableEq (Query (Vectors.polynomial A)) := payload_injective.decidableEq

/-- The source vector's supplied index and all its data can be read by
one formation program and one dependent induction program. -/
def Observed (n : Natural.Carrier) (xs : List A) : Prop :=
  ∃ (v : Vectors.Vector A n) (w : Vectors.ListVector A n),
    let L := IndexedDeclarations.layout (Vectors.admitted A)
    let q : Query (Vectors.polynomial A) := ⟨PUnit.unit,n,v⟩
    JudgmentCalls.returns L ⟨PUnit.unit,n⟩ (JudgmentCalls.emit L (derive (Vectors.polynomial A) v)) ∧
      returns L (Vectors.listMethods A) q ⟨q,w⟩ ∧ w.val = xs

theorem observed_iff (n : Natural.Carrier) (xs : List A) :
    Observed n xs ↔ xs.length = Natural.toNat n := by
  constructor
  · rintro ⟨_,w,_,_,rfl⟩
    exact w.property
  · intro length
    let l : Vectors.ListVector A n := ⟨xs,length⟩
    let v := Vectors.fromListVector l
    exact ⟨v,Vectors.toList v,
      (JudgmentCalls.returns_iff _ _ _).mpr ⟨_,rfl,fun _ e => JudgmentCalls.emit_injective _ e⟩,
      (output_iff _ _ _ _ _ _).mpr rfl,congrArg Subtype.val (Vectors.toList_fromListVector l)⟩

/-- The length addition and payload concatenation are computed by
separate constructor methods. Their observations coincide with the
source's append at every dependent output index. -/
theorem append_through_calls {n m : Natural.Carrier} (v : Vectors.Vector A n) (w : Vectors.Vector A m) :
    let a := Vectors.representation A n v
    let b := Vectors.representation A m w
    let q : Query Natural.polynomial := ⟨PUnit.unit,(),n⟩
    ∃ (plus : Natural.Carrier → Natural.Carrier) (z : VectorP A (Natural.toNat n + Natural.toNat m)),
      returns (IndexedDeclarations.layout Natural.admitted) Natural.addMethods q ⟨q,plus⟩ ∧
      (∃ f : ∀ i, VectorP A i → VectorP A (Natural.toNat n + i),
        returns (layout A) (appendMethods A) ⟨.star,Natural.toNat n,a⟩
          ⟨⟨.star,Natural.toNat n,a⟩,f⟩ ∧ f _ b = z) ∧
      plus m = Natural.add n m ∧
      (encode _ z).val = (Vectors.toList (Vectors.append v w)).val ∧
      Observed (plus m) (encode _ z).val := by
  intro a b q
  obtain ⟨z,⟨returned,payload⟩,_⟩ := append_result a b
  refine ⟨Natural.add n,z,(output_iff _ _ _ _ _ _).mpr rfl,returned,rfl,?_,?_⟩
  · rw [payload,Vectors.append_payload]
    dsimp only [a,b]
    rw [Vectors.storage_representation, Vectors.storage_representation]
  · exact (observed_iff _ _).mpr ((encode _ z).property.trans (Natural.toNat_add n m).symm)

theorem index_controls :
    Observed (Natural.succ Natural.zero) [true] ∧
    ¬ Observed Natural.zero [true] ∧
    ¬ Observed (Natural.succ Natural.zero) ([] : List Bool) :=
  ⟨(observed_iff _ _).mpr rfl,
    fun h => Nat.succ_ne_zero 0 ((observed_iff _ _).mp h),
    fun h => Nat.zero_ne_one ((observed_iff _ _).mp h)⟩

end
end Authored

end Mettapedia.GSLT.Compilation.Correctness.VectorCalls
