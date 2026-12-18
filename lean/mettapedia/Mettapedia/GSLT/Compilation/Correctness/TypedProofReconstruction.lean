module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofFragments

/-!
# Reconstructing the typed boundaries of a proof family

A finite fragment has its own positions. Two positions in different
fragments can denote the same source occurrence or merely share an
endpoint. Bringing the fragments to their union detects both relations.
Every endpoint of the realized system comes from the original family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Display

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open ProofRelevant (ProofRelevantGSLT ExactTranslation)
open IndexedOperational (OperationalTheory OperationalTranslation)
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational.OperationalColimits
  (Term inject inject_eq_iff_eventually_equal term_from_stage transport transport_inject
    equivalent_iff_has_stage_equation)

noncomputable section

open scoped Classical

variable {A B : Family} (D : Display A) (E : Display B)

abbrev carrier := D.diagram.F ⋙ Table.underlying ⋙ emitted

def vertex (s : Index A) (p : (D.table s).family.Original) (b : Bool) :=
  inject D.carrier s (endpoint p b)

theorem vertex_iff {s t : Index A} (p : (D.table s).family.Original)
    (q : (D.table t).family.Original) (b c : Bool) :
    D.vertex s p b = D.vertex t q c ↔ point (D.name s p) b = point (D.name t q) c := by
  have reached {k : Index A} (u : s ⟶ k) (v : t ⟶ k) :
      (D.carrier.map u).mapTerm (endpoint p b) = (D.carrier.map v).mapTerm (endpoint q c) ↔
        point (D.name s p) b = point (D.name t q) c := by
    refine (endpoint_iff ((D.inclusion u).hom.pick p) ((D.inclusion v).hom.pick q) b c).trans ?_
    rw [← D.included u p,← D.included v q]
    exact Iff.rfl
  unfold vertex
  erw [inject_eq_iff_eventually_equal D.carrier (first := s) (second := t)]
  exact ⟨fun ⟨_,u,v,eq⟩ => (reached u v).mp eq,
    fun eq => ⟨s ∪ t,homOfLE Finset.subset_union_left,homOfLE Finset.subset_union_right,
      (reached _ _).mpr eq⟩⟩

def boundary (p : A.Original) (b : Bool) :=
  D.vertex {p} (D.position {p} p (Finset.mem_singleton_self _)) b

theorem boundary_iff (p q : A.Original) (b c : Bool) :
    D.boundary p b = D.boundary q c ↔ point p b = point q c := by
  unfold boundary
  rw [D.vertex_iff,D.at_name,D.at_name]

def send : Endpoint A → Term D.carrier :=
  Quotient.lift (fun entry => D.boundary entry.1 entry.2)
    (fun _ _ same => (D.boundary_iff _ _ _ _).mpr same)

theorem captured (s : Index A) (p : (D.table s).family.Original) (b : Bool) :
    D.send (endpoint (D.name s p) b) = D.vertex s p b := by
  change D.boundary _ _ = _
  rw [boundary,D.vertex_iff,D.at_name]

theorem send_bijective : Function.Bijective D.send := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun ⟨p,b⟩ ⟨q,c⟩ eq => ?_)
    exact (endpoint_iff p q b c).mpr ((D.boundary_iff ..).mp eq)
  · intro x
    obtain ⟨s,v,rfl⟩ := term_from_stage _ x
    change Endpoint (D.table s).family at v
    refine Quotient.inductionOn v (fun ⟨p,b⟩ => ?_)
    exact ⟨_,D.captured s p b⟩

def states : Endpoint A ≃ Term D.carrier := Equiv.ofBijective D.send D.send_bijective

theorem comparison (p : A.Original) :
    Table.events.boundary D.diagram (D.occurrences p) =
      Prod.map D.states D.states (ends p) := by
  exact Table.events.boundary_at D.diagram {p}
    ((D.table {p}).family.issued (D.position {p} p (Finset.mem_singleton_self _)))

theorem moved (f : A ⟶ B) (x : Endpoint A) :
    (transport (Table.underlying ⋙ emitted) (D.legs E f).hom).mapTerm (D.states x) =
      E.states (endpointMap f x) := by
  refine Quotient.inductionOn x (fun ⟨p,b⟩ => ?_)
  let s : Index A := {p}
  let localP := D.position s p (Finset.mem_singleton_self _)
  let t := s.image f.pick
  let localQ := (D.arrow E s t (restrict f) (fun _ m => Finset.mem_image_of_mem _ m)).hom.pick localP
  have nameEq : E.name t localQ = f.pick p :=
    (D.arrows E s t (restrict f) (fun _ m => Finset.mem_image_of_mem _ m) localP).trans
      (congrArg f.pick (D.at_name _ _ _))
  have same := E.captured t localQ b
  rw [nameEq] at same
  exact (transport_inject (Table.underlying ⋙ emitted) ((D.legs E f).rep s)
    (endpoint localP b)).trans same.symm

def authored (A : Family) : ProofRelevantGSLT where
  theory := (visible A).theory
  steps :=
    { Evidence := fun x y => {p : A.Original // ends p = (x,y)}
      erases_iff := fun _ _ => nonempty_subtype }

abbrev realized := Table.events.realized D.diagram

def fibres (x y : Endpoint A) :
    (authored A).steps.Evidence x y ≃ D.realized.steps.Evidence (D.states x) (D.states y) := by
  apply D.occurrences.subtypeEquiv
  intro p
  rw [D.comparison]
  exact ⟨fun h => congrArg (Prod.map D.states D.states) h,
    fun h => Prod.ext (D.states.injective (congrArg Prod.fst h))
      (D.states.injective (congrArg Prod.snd h))⟩

theorem equations (x y : Term D.carrier) :
    D.realized.theory.Equiv x y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨s,a,b,rfl,rfl,eq⟩ := (equivalent_iff_has_stage_equation D.carrier).mp h
    exact congrArg (inject D.carrier s) (show a = b from eq)
  · rintro rfl
    exact D.realized.theory.equations.iseqv.refl _

theorem step_iff (x y : Endpoint A) :
    D.realized.theory.Step (D.states x) (D.states y) ↔ (visible A).theory.Step x y :=
  (D.realized.steps.erases_iff _ _).symm.trans
    ((D.fibres x y).nonempty_congr.symm.trans ((authored A).steps.erases_iff x y))

def systems : visible A ≅ (⟨D.realized.theory⟩ : OperationalTheory) where
  hom :=
    { mapTerm := D.states
      mapEquiv := fun h => (D.equations _ _).mpr (congrArg D.states h)
      mapStep := (D.step_iff _ _).mpr }
  inv :=
    { mapTerm := D.states.symm
      mapEquiv := fun h => congrArg D.states.symm ((D.equations _ _).mp h)
      mapStep := by
        intro x y step
        apply (D.step_iff _ _).mp
        erw [D.states.apply_symm_apply,D.states.apply_symm_apply]
        exact step }
  hom_inv_id := OperationalTranslation.ext (funext D.states.symm_apply_apply)
  inv_hom_id := OperationalTranslation.ext (funext D.states.apply_symm_apply)

def translate : ExactTranslation (authored A) D.realized where
  mapTerm := D.states
  mapEquiv := fun h => (D.equations _ _).mpr (congrArg D.states h)
  mapEvidence := fun {x y} p => D.fibres x y p
  liftEvidence := by
    intro x z e
    let y := D.states.symm z
    have same : D.states y = z := D.states.apply_symm_apply z
    exact ⟨y,(D.fibres x y).symm
      ⟨e.1,e.2.trans (congrArg (fun t => (D.states x,t)) same.symm)⟩,⟨⟨same⟩⟩⟩
  evidenceEquiv := D.fibres
  evidenceEquiv_agrees _ _ _ := rfl

/-- An arbitrary final change in the indexing of proof batches
preserves the occurrence at every pair of translated endpoints. -/
def cofinal {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ D.diagram.I) [p.Final] :
    ExactTranslation (authored A) (Table.events.realized (D.diagram.reindex p)) :=
  D.translate.comp (Table.events.change (D.diagram.reindexIso p).symm)

#print axioms fibres
#print axioms equations
#print axioms systems
#print axioms translate
#print axioms cofinal
#print axioms states
#print axioms comparison
#print axioms moved

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Display
