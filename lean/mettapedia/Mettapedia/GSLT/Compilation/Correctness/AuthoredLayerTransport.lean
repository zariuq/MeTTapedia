module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredLayers
public import Mettapedia.GSLT.Compilation.Correctness.SharedStage

/-!
# Changing the base of an authored firing

A firing exposes its two formed endpoints, the ordered witness,
the selected instruction at every use and the supplied table entries.
The stage map translates all five. Evidence for the admissibility of
a table entry may be derived again in the receiving theory. The table
data record neither the search order nor the choice of that derivation.

A surface application may omit a determined operation. To transport it
we read it at its original declaration, then write the chosen receiving
operation. A later overload cannot change an earlier choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Rules)
open RelationReads (Use)
open ResolvedCollections (Application)
open ModuleGrammar (Reader Files)
open BinderProjection (Independent)

namespace SharedStage

variable {n : Nat} {A B C : SharedStage n}

namespace Hom

def transport (f : A ⟶ B) (ds : List A.program.Description) :
    Option (List B.program.Description) := do
  let vs ← ds.mapM Application.elaborate
  return (vs.map f.select).map Application.write

theorem transport_at (f : A ⟶ B) {ds : List A.program.Description} {vs : List A.program.Visit}
    (found : ds.mapM Application.elaborate = some vs) :
    f.transport ds = some ((vs.map f.select).map Application.write) ∧
    (f.transport ds).bind (List.mapM Application.elaborate) = some (vs.map f.select) := by
  simp only [transport,found,bind,Option.bind_some,pure,Application.read_sequence,
    and_self]

theorem transport_comp (f : A ⟶ B) (g : B ⟶ C) (ds : List A.program.Description) :
    (f ≫ g).transport ds = (f.transport ds).bind g.transport := by
  cases h : ds.mapM Application.elaborate with
  | none => simp [transport,h]
  | some vs =>
    rw [(transport_at (f ≫ g) h).1,(transport_at f h).1,Option.bind_some,
      (transport_at g (Application.read_sequence _)).1]
    simp only [List.map_map]; rfl

theorem transport_id (A : SharedStage n) (ds : List A.program.Description) :
    (transport (𝟙 A) ds).bind (List.mapM Application.elaborate) =
      ds.mapM Application.elaborate := by
  cases h : ds.mapM Application.elaborate with
  | none => simp [transport,h]
  | some vs =>
    rw [(transport_at (𝟙 A) h).2]
    exact congrArg some (List.map_id _)

end Hom

/-- An observation of a firing. The list of answers is the actual
supplied support, so two inquiries at the same address remain visible. -/
@[ext] structure Firing (A : SharedStage n) where
  source : A.State
  target : A.State
  proof : Witness
  visits : List A.program.Visit
  support : List Use
  issued : ∃ v : A.reading.Supply A.caller, v.answers.map (·.use) = support ∧
    TypedFirings.Fires (TypedFirings.compile (v.provider A.env) A.program.sites)
      (DependentJudgments.Objects.typing A.reading.language.entry A.context A.domain A.program.signature)
      A.callerTypes.reverse source.sort target.sort source.term proof target.term visits

namespace Firing

variable (d : Firing A)

theorem event :
    ∃ (v : A.reading.Supply A.caller)
      (z : A.program.Event (A.boundary d.source d.target) A.env A.domain v d.source.term),
      v.answers.map (·.use) = d.support ∧ z.proof = d.proof ∧ z.target = d.target.term ∧
      z.data = d.visits.map ResolvedCollections.Visit.offer := by
  obtain ⟨v,h,ran⟩ := d.issued
  obtain ⟨x⟩ := (DependentJudgments.Objects.formed_iff ..).mpr d.source.formed
  obtain ⟨y⟩ := (DependentJudgments.Objects.formed_iff ..).mpr d.target.formed
  exact ⟨v,⟨x,d.proof,d.target.term,y,_,d.visits,ran,rfl⟩,h,rfl,rfl,rfl⟩

theorem source_iff {x y : A.State} {w : Witness} {data : List A.program.Offer} :
    A.program.Source (A.boundary x y) A.env A.domain x.term w y.term data ↔
      ∃ d : Firing A, d.source = x ∧ d.target = y ∧ d.proof = w ∧
        d.visits.map ResolvedCollections.Visit.offer = data := by
  constructor
  · intro step
    obtain ⟨v,z,p,t,e⟩ := (A.program.event_iff ..).mpr step
    obtain ⟨vs,ran,recorded⟩ := z.checked
    rw [p,t] at ran
    exact ⟨⟨x,y,w,vs,_,v,rfl,ran⟩,rfl,rfl,rfl,recorded.trans e⟩
  · rintro ⟨d,rfl,rfl,rfl,rfl⟩
    obtain ⟨v,z,_,proof,term,atSites⟩ := d.event
    exact (A.program.event_iff ..).mp ⟨v,z,proof,term,atSites⟩

theorem step : A.DirectStep d.source d.target :=
  ⟨_,_,source_iff.mpr ⟨d,rfl,rfl,rfl,rfl⟩⟩

theorem describes (service : Independent A.env) (select : Nat → Bool)
    {ds : List A.program.Description}
    (read : ds.mapM Application.elaborate = some d.visits) :
    A.program.Realized (A.boundary d.source d.target) A.env A.domain select
      d.source.term d.proof d.target.term ds :=
  (A.program.realization _ _ _ _ _ _ _ service ds).mpr
    ⟨_,(Application.elaborate_all ..).mp read,source_iff.mpr ⟨d,rfl,rfl,rfl,rfl⟩⟩

def map (f : A ⟶ B) : Firing B where
  source := f.mapState d.source
  target := f.mapState d.target
  proof := f.carryWitness d.proof
  visits := d.visits.map f.select
  support := d.support.map (mapUse f.symbols)
  issued := by
    obtain ⟨v,z,entries,orig,found,ids⟩ := d.event
    obtain ⟨vs,v',z',fromInput,atTarget,term,proof,selected,_⟩ := f.mapEvent z found
    have same : vs = d.visits := List.map_injective_iff.mpr ResolvedCollections.Visit.offer_injective
      (fromInput.trans ids)
    subst vs
    obtain ⟨moved,ran,kept⟩ := z'.checked
    have ordered : moved = d.visits.map f.select :=
      List.map_injective_iff.mpr ResolvedCollections.Visit.offer_injective (kept.trans selected)
    subst moved
    rw [term,proof,orig] at ran
    exact ⟨v',by rw [atTarget,← entries,List.map_map]; rfl,ran⟩

theorem map_id : d.map (𝟙 A) = d := by
  apply Firing.ext
  · exact Hom.mapState_id _ _
  · exact Hom.mapState_id _ _
  · exact Rules.identity _ _ _
  · exact List.map_id _
  · change d.support.map (mapUse .id) = d.support
    exact (List.map_congr_left fun u _ => mapUse_id u).trans (List.map_id _)

theorem map_comp (f : A ⟶ B) (g : B ⟶ C) :
    d.map (f ≫ g) = (d.map f).map g := by
  apply Firing.ext
  · exact Hom.mapState_comp _ _ _
  · exact Hom.mapState_comp _ _ _
  · exact (Rules.composition f.baseRules g.baseRules _).symm
  · change d.visits.map (g.select ∘ f.select) = (d.visits.map f.select).map g.select
    rw [List.map_map]
  · change d.support.map (mapUse (f.symbols.comp g.symbols)) =
      (d.support.map (mapUse f.symbols)).map (mapUse g.symbols)
    rw [List.map_map]
    exact List.map_congr_left fun u _ => mapUse_comp _ _ _

theorem transport (f : A ⟶ B) (service : Independent B.env) (select : Nat → Bool)
    {ds : List A.program.Description}
    (read : ds.mapM Application.elaborate = some d.visits) :
    ∃ es, f.transport ds = some es ∧
      B.program.Realized (B.boundary (f.mapState d.source) (f.mapState d.target)) B.env B.domain
        select (f.mapState d.source).term (f.carryWitness d.proof) (f.mapState d.target).term es := by
  exact ⟨_,(Hom.transport_at f read).1,(d.map f).describes service select (Application.read_sequence _)⟩

end Firing

def firings (n : Nat) : SharedStage n ⥤ Type where
  obj := Firing
  map f := TypeCat.ofHom fun d => d.map f
  map_id _ := ConcreteCategory.hom_ext _ _ fun d => Firing.map_id d
  map_comp f g := ConcreteCategory.hom_ext _ _ fun d => Firing.map_comp d f g

#print axioms Hom.transport_comp
#print axioms Firing.source_iff
#print axioms Firing.transport
#print axioms firings

end SharedStage

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport
