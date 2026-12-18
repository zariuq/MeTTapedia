module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofDetection

/-!
# The finite fragments of a family of checked proofs

An occurrence is a position in the family, independently of other
positions with the same proof tree. Its free context has a finite
presentation. A stage is any finite set of occurrences. Repeated
proofs retain their original positions when fragments are combined.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

structure Display (A : Family) where
  context : A.Original → Context
  checked : ∀ i, (A.entry i.val).question.free = free (context i)

namespace Display

noncomputable section

open scoped Classical

variable {A B : Family} (D : Display A) (E : Display B)

def row (x : A.Original) : Record A.stage :=
  ⟨D.context x,A.entry x.val,D.checked x,x.property⟩

abbrev Index (A : Family) := Finset A.Original

def order (s : Index A) := Fintype.equivFin {i // i ∈ s}

def table (s : Index A) : Table.Object :=
  ⟨A.stage,Fintype.card {i // i ∈ s},fun p => D.row ((order s).symm p).val⟩

def name (s : Index A) (p : (D.table s).family.Original) : A.Original :=
  ((order s).symm p.val).val

def position (s : Index A) (x : A.Original) (present : x ∈ s) :
    (D.table s).family.Original := (D.table s).position (order s ⟨x,present⟩)

theorem at_name (s : Index A) (x : A.Original) (present : x ∈ s) :
    D.name s (D.position s x present) = x :=
  congrArg Subtype.val ((order s).symm_apply_apply ⟨x,present⟩)

theorem injective (s : Index A) : Function.Injective (D.name s) := by
  intro x y same
  exact Subtype.ext ((order s).symm.injective (Subtype.ext same))

theorem stored (s : Index A) (p : (D.table s).family.Original) :
    D.name s p ∈ s :=
  ((order s).symm p.val).property

/-- A common operation, sort and rule interpretation for the entire selection. -/
def UniformOn (pick : A.Original → B.Original) (s : Index A) :=
  ∃ m : Interpretation, ∀ p ∈ s, m.carries (A.entry p.val) (B.entry (pick p).val)

abbrev Compatible (A B : Family) :=
  {pick : A.Original → B.Original // ∀ s, UniformOn pick s}

def restrict (f : A ⟶ B) : Compatible A B := by
  refine ⟨f.pick,fun s => ?_⟩
  obtain ⟨m,h⟩ := f.valid
  exact ⟨m,fun i _ => h i⟩

def arrow (s : Index A) (t : Index B) (f : Compatible A B) (valid : ∀ x ∈ s, f.val x ∈ t) :
    D.table s ⟶ E.table t :=
  InducedCategory.homMk {
    pick := fun x => E.position t (f.val (D.name s x)) (valid _ (D.stored s x))
    valid := by
      obtain ⟨m,acts⟩ := f.property s
      refine ⟨m,fun x => ?_⟩
      change m.carries (A.entry (D.name s x).val)
        (B.entry (E.name t (E.position t (f.val (D.name s x)) _)).val)
      rw [E.at_name]
      exact acts _ (D.stored s x) }

theorem arrows (s : Index A) (t : Index B) (f : Compatible A B)
    (valid : ∀ x ∈ s, f.val x ∈ t) (x : (D.table s).family.Original) :
    E.name t ((D.arrow E s t f valid).hom.pick x) = f.val (D.name s x) :=
  E.at_name _ _ _

def inclusion {s t : Index A} (p : s ⟶ t) :=
  D.arrow D s t (restrict (𝟙 A)) (fun _ m => leOfHom p m)

theorem included {s t : Index A} (p : s ⟶ t) (x : (D.table s).family.Original) :
    D.name t ((D.inclusion p).hom.pick x) = D.name s x :=
  D.at_name _ _ _

def stages : Index A ⥤ Table.Object where
  obj := D.table
  map p := D.inclusion p
  map_id s := by
    apply InducedCategory.hom_ext
    apply Arrow.ext
    funext x
    exact D.injective s (D.included (𝟙 s) x)
  map_comp {s t u} p q := by
    apply InducedCategory.hom_ext
    apply Arrow.ext
    funext x
    exact D.injective u ((D.included (p ≫ q) x).trans
      ((D.included q _).trans (D.included p x)).symm)

abbrev diagram : IndDiagram Table.Object where
  I := Index A
  F := D.stages

def family (f : Compatible A B) : IndDiagram.Family D.diagram E.diagram where
  stage s := s.image f.val
  leg s := D.arrow E s _ f (fun _ m => Finset.mem_image_of_mem _ m)
  commutes {s t} p := by
    have le : s.image f.val ≤ t.image f.val := Finset.image_mono _ (leOfHom p)
    refine ⟨t.image f.val,𝟙 _,homOfLE le,?_⟩
    erw [E.diagram.F.map_id,Category.comp_id]
    apply InducedCategory.hom_ext
    apply Arrow.ext
    funext x
    exact E.injective _ ((D.arrows E t _ f (fun _ m => Finset.mem_image_of_mem _ m) ((D.inclusion p).hom.pick x)).trans
      ((congrArg f.val (D.included p x)).trans
      ((E.included (homOfLE le) _).trans (D.arrows E s _ f (fun _ m => Finset.mem_image_of_mem _ m) x)).symm))

abbrev legs (f : A ⟶ B) := D.family E (restrict f)

def event (s : Index A) (p : (D.table s).family.Original) :=
  Table.events.atStage D.diagram s ((D.table s).family.issued p)

theorem event_iff {s t : Index A} (p : (D.table s).family.Original)
    (q : (D.table t).family.Original) :
    D.event s p = D.event t q ↔ D.name s p = D.name t q := by
  unfold event
  erw [Table.events.equal_iff D.diagram (i := s) (j := t)]
  constructor
  · rintro ⟨k,u,v,eq⟩
    have same := congrArg (D.name k ∘ (D.table k).family.issued.symm) eq
    exact (D.included u p).symm.trans (same.trans (D.included v q))
  · intro same
    let u : s ⟶ s ∪ t := homOfLE Finset.subset_union_left
    let v : t ⟶ s ∪ t := homOfLE Finset.subset_union_right
    have ok := (D.included u p).trans (same.trans (D.included v q).symm)
    exact ⟨_,u,v,congrArg (D.table _).family.issued (D.injective _ ok)⟩

def issue (p : A.Original) :=
  D.event {p} (D.position {p} p (Finset.mem_singleton_self _))

theorem issue_name {s : Index A} (p : (D.table s).family.Original) :
    D.issue (D.name s p) = D.event s p :=
  (D.event_iff _ _).mpr (D.at_name _ _ _)

theorem issue_bijective : Function.Bijective D.issue := by
  constructor
  · intro x y hit
    have eq := (D.event_iff _ _).mp hit
    exact (D.at_name _ _ _).symm.trans (eq.trans (D.at_name _ _ _))
  · intro y
    obtain ⟨s,p,rfl⟩ := Table.events.representative D.diagram y
    let atSlot := (D.table s).family.issued.symm p
    exact ⟨_,D.issue_name atSlot⟩

def occurrences : A.Original ≃ Table.events.Event D.diagram :=
  Equiv.ofBijective D.issue D.issue_bijective

theorem transfer (f : Compatible A B) (p : A.Original) :
    Table.events.carry (D.family E f).hom (D.issue p) = E.issue (f.val p) := by
  let s : Index A := {p}
  let localP := D.position s p (Finset.mem_singleton_self p)
  let t := s.image f.val
  let localQ := (D.arrow E s t f (fun _ m => Finset.mem_image_of_mem _ m)).hom.pick localP
  have move := Table.events.carry_at ((D.family E f).rep s) ((D.table s).family.issued localP)
  have nameEq : E.name t localQ = f.val p :=
    (D.arrows E s t f (fun _ m => Finset.mem_image_of_mem _ m) localP).trans
      (congrArg f.val (D.at_name _ _ _))
  exact move.trans ((E.issue_name localQ).symm.trans (congrArg E.issue nameEq))

theorem sent (f : A ⟶ B) (p : A.Original) :
    Table.events.carry (D.legs E f).hom (D.issue p) = E.issue (f.pick p) :=
  D.transfer E (restrict f) p

theorem leg_id : (D.legs D (𝟙 A)).hom = 𝟙 D.diagram.value := by
  apply Table.carry_injective
  funext e
  obtain ⟨p,rfl⟩ := D.issue_bijective.surjective e
  exact (D.sent D (𝟙 A) p).trans (Table.events.carry_id _).symm

theorem leg_comp {C : Family} (F : Display C) (f : A ⟶ B) (g : B ⟶ C) :
    (D.legs F (f ≫ g)).hom = (D.legs E f).hom ≫ (E.legs F g).hom := by
  apply Table.carry_injective
  funext e
  obtain ⟨p,rfl⟩ := D.issue_bijective.surjective e
  rw [Table.events.carry_comp,D.sent F,D.sent E,E.sent F]
  rfl

theorem faithful (f g : A ⟶ B) (same : (D.legs E f).hom = (D.legs E g).hom) :
    f = g := by
  apply Arrow.ext
  funext p
  apply E.issue_bijective.injective
  rw [← D.sent E,← D.sent E,same]

#print axioms sent
#print axioms leg_comp
#print axioms faithful

#print axioms occurrences

#print axioms stages
#print axioms legs

end
end Display
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
