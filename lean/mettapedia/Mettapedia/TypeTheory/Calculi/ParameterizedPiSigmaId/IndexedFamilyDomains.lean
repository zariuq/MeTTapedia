module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyParameters
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedLists
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.UniverseLiftCoherence

/-!
# Parameter domains and stored type codes

A domain assignment interprets type names, unary family names and
the sort of stored codes. The latter is not a universe of all types
at its own graph bound. At the successor bound we exhibit an actual
code domain for all hypersets at the preceding bound, in which
decoding preserves precisely their membership.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Mettapedia.TypeTheory.MaterialSets.Hypersets

universe u

structure Parameter where
  carrier : Type u
  material : PresentedType carrier

structure Catalogue where
  codes : Parameter.{u}
  decode : codes.carrier → Parameter.{u}

namespace Catalogue

def asMember (x : HSet.{u}) :
    {y : HSet.{u+1} // y ∈ HSet.smallerCarrier.{u}} :=
  ⟨HSet.lift x, HSet.lift_mem_smallerCarrier x⟩

theorem covers : Function.Bijective asMember.{u} := by
  constructor
  · intro x y e
    exact HSet.lift_injective (congrArg Subtype.val e)
  · intro y
    obtain ⟨x,h⟩ := HSet.mem_smallerCarrier_iff.mp y.property
    exact ⟨x,Subtype.ext h⟩

noncomputable def collection : PresentedType (HSet.{u}) where
  graph := HSet.imageUpGraph id
  decode := (Equiv.ofBijective asMember covers).symm

def members (x : HSet.{u}) : PresentedType {y : HSet.{u} // y ∈ x} where
  graph := HSet.presentationUp x
  decode := by rw [HSet.mk_presentationUp]; exact (HSet.liftedMembersEquiv x).symm

noncomputable def successor : Catalogue.{u+1} :=
  ⟨⟨HSet.{u},collection⟩,fun x => ⟨{y : HSet.{u} // y ∈ x},members x⟩⟩

theorem decoded (x y : HSet.{u}) :
    HSet.lift y ∈ (successor.decode x).material.carrier ↔ y ∈ x := by
  change _ ∈ HSet.mk (HSet.presentationUp x) ↔ _
  rw [HSet.mk_presentationUp,HSet.lift_mem_lift_iff]

theorem not_small : ¬ ∃ x : HSet.{u}, (successor.decode x).material.carrier =
    successor.codes.material.carrier := by
  rintro ⟨x,h⟩
  change HSet.mk (HSet.presentationUp x) = HSet.smallerCarrier.{u} at h
  rw [HSet.mk_presentationUp] at h
  exact HSet.smallerCarrier_not_lifted ⟨x,h⟩

/-- Codes for finite ordinals, also usable at the ground bound. -/
noncomputable def finite : Catalogue.{u} :=
  ⟨⟨ULift ℕ,PresentedType.ordinals⟩,fun i =>
    ⟨ULift (Fin i.down),PresentedType.tags i.down⟩⟩

end Catalogue

/-- An ambient interpretation of the names. A typed header selects
which slots are read as individual types and which as families. -/
structure Base (p : ℕ) where
  basic : Fin p → Parameter.{u}
  family : (f q : Fin p) → (basic q).carrier → Parameter.{u}
  catalogue : Catalogue.{u}

variable {p n : ℕ} {Γ : Context p n}

/-- The constant-family interpretation for first-order signatures.
The catalogue has no effect on a row not mentioning type codes. -/
def Base.plain (types : Fin p → Parameter.{u}) (U : Catalogue.{u}) : Base.{u} p :=
  ⟨types,fun f _ _ => types f,U⟩

def Slot.Value (b : Base.{u} p) : Slot p → Type u
  | .number => ULift ℕ
  | .element j => (b.basic j).carrier
  | .sequence j => List (b.basic j).carrier
  | .small => b.catalogue.codes.carrier
  | .pair a c => a.Value b × c.Value b
  | _ => PUnit

def Slot.numbers (b : Base.{u} p) : (s : Slot p) → s.Value b → s.Info
  | .number, x => x.down
  | .pair a c, x => (a.numbers b x.1,c.numbers b x.2)
  | .small, _ | .element _, _ | .sequence _, _ | .parameter _, _ | .family _ _, _ | .other, _ => PUnit.unit

abbrev Values (b : Base.{u} p) (Γ : Context p n) := ∀ i, (Γ i).Value b

variable {b : Base.{u} p}

def numbers (e : Values b Γ) : Env Γ := fun i => (Γ i).numbers b (e i)

def available (r : Roles p) (b : Base.{u} p) : Values b r.context := by
  intro i
  unfold Roles.context
  split <;> exact PUnit.unit

def extendValues (e : Values b Γ) {k : Slot p} (x : k.Value b) :
    Values b (push Γ k) :=
  fun i => Fin.cases (motive := fun j => (push Γ k j).Value b) x (fun j => e j) i

theorem numbers_extend (e : Values b Γ) {k : Slot p} (x : k.Value b) :
    numbers (extendValues e x) = extend (numbers e) (k.numbers b x) := by
  funext i
  cases i using Fin.cases <;> rfl

def get (e : Values b Γ) {s : Slot p} (i : Fin n) (h : Γ i = s) : s.Value b :=
  h ▸ e i

noncomputable def Domain.atEnv (e : Values b Γ) : Domain Γ → Parameter.{u}
  | .nat => ⟨ULift ℕ,PresentedType.ordinals⟩
  | .bit => ⟨ULift Bool,PresentedType.bits⟩
  | .parameter _ j _ => b.basic j
  | .sequence _ j _ => ⟨List (b.basic j).carrier,(b.basic j).material.lists⟩
  | .codes => b.catalogue.codes
  | .decoded i h => b.catalogue.decode (get e i h)
  | .fibre _ x j arg _ h => b.family j arg (get e x h)

noncomputable def Domain.expose (e : Values b Γ) : (d : Domain Γ) →
    (d.atEnv e).carrier → d.slot.Value b
  | .nat, x => x
  | .parameter _ _ _, x => x
  | .sequence _ _ _, x => x
  | .codes, x => x
  | .bit, _ | .decoded _ _, _ | .fibre _ _ _ _ _ _, _ => PUnit.unit

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
