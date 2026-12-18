module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyVisits
public import Mettapedia.GSLT.Compilation.Correctness.VisitSupport

/-!
# Changes of presentation for occurrence-specific instruction families

An arrow acts on the entire list of formation choices of a proof.
It can use different destination readings at two visits to one rule.
Existence only requires local images of the individual checked uses
and an action on the chosen frames.

An occurrence may lie under a binder or in a collection. The object at
each end retains the typing context, ambient telescope and sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax Engine
open ReferenceStep (Witness)
open Mettapedia.GSLT.LanguageDef (mapTypeExpr mapPattern_id mapTypeExpr_comp mapTypeExpr_id)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (PresentationMap Rules)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Control (FrameRelation Focus SortedSelection)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open ContextualReduction (Judgment)
open AuthoredStages.Typed (State)
open IndexedOperational (OperationalTheory OperationalTranslation EventSpan)

structure Stage where
  family : Family
  provider : RelationEnv
  frames : FrameRelation Judgment

abbrev SyntaxMap (A B : Stage) :=
  PresentationMap A.provider B.provider A.family.signature B.family.signature

structure Arrow (A B : Stage) where
  syntaxMap : SyntaxMap A B
  frames : FrameRelation.Action syntaxMap.symbols (question syntaxMap.symbols) A.frames B.frames
  select : List A.family.Use → List B.family.Use
  legal : ∀ xs, Matches syntaxMap xs (select xs)

variable {A B C : Stage}

namespace Arrow

@[ext] theorem ext {f g : Arrow A B} (same : f.syntaxMap = g.syntaxMap)
    (chosen : f.select = g.select) : f = g := by
  cases f
  cases g
  cases same
  cases chosen
  rfl

theorem exists_iff (f : SyntaxMap A B) :
    (∃ h : Arrow A B, h.syntaxMap = f) ↔
      FrameRelation.Action f.symbols (question f.symbols) A.frames B.frames ∧
      ∀ i : A.family.Use, ∃ n ys, ys ∈ candidates f [i] n := by
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨h.frames,fun i => ?_⟩
    obtain ⟨n,ok⟩ := (candidates_iff ..).mp (h.legal [i])
    exact ⟨n,_,ok n le_rfl⟩
  · rintro ⟨frames,every⟩
    have single (i : A.family.Use) :
        ∃ j : B.family.Use, FormationImages.aligned f A.family.sites B.family.sites i j := by
      obtain ⟨_,ys,yes⟩ := every i
      obtain ⟨j,_,hit,_,_⟩ := List.forall₂_cons_left_iff.mp (found f [i] ys yes)
      exact ⟨j,hit⟩
    choose receive legal using single
    refine ⟨⟨f,frames,List.map receive,?_⟩,rfl⟩
    intro xs
    induction xs with
    | nil => exact .nil
    | cons i _ ih => exact List.Forall₂.cons (legal i) ih

def identity (A : Stage) : Arrow A A where
  syntaxMap := PresentationMap.id A.provider A.family.signature
  frames := by
    change FrameRelation.Action .id (question .id) _ _
    rw [show question .id = id from funext question_id]
    exact .ident _
  select := id
  legal := self A.family A.provider

def comp (f : Arrow A B) (g : Arrow B C) : Arrow A C where
  syntaxMap := f.syntaxMap.comp g.syntaxMap
  frames := by
    let u := f.syntaxMap.symbols
    let v := g.syntaxMap.symbols
    change FrameRelation.Action (u.comp v) (question (u.comp v)) _ _
    rw [show question (u.comp v) = question v ∘ question u from funext (question_comp u v)]
    exact f.frames.comp g.frames
  select := g.select ∘ f.select
  legal xs := Matches.comp _ _ _ _ (f.legal xs) (g.legal (f.select xs))

end Arrow

instance : Category.{0} Stage where
  Hom := Arrow
  id := Arrow.identity
  comp := Arrow.comp
  id_comp _ := Arrow.ext (PresentationMap.ext rfl rfl) rfl
  comp_id _ := Arrow.ext (PresentationMap.ext rfl rfl) rfl
  assoc _ _ _ := Arrow.ext (PresentationMap.ext rfl rfl) rfl

inductive Side where
  | source
  | program

structure Label (A : Stage) where
  ask : Judgment
  proof : Witness
  uses : List A.family.Use

variable (f : A ⟶ B) (g : B ⟶ C)

namespace Label

def act (p : Label A) : Label B :=
  ⟨question f.syntaxMap.symbols p.ask, f.syntaxMap.rules.carry p.proof, f.select p.uses⟩

theorem act_id (p : Label A) : p.act (𝟙 A) = p := by
  change Label.mk (question .id p.ask) ((Rules.id A.provider A.family.signature).carry p.proof)
    p.uses = p
  rw [question_id,Rules.identity]

theorem act_comp (p : Label A) : p.act (f ≫ g) = (p.act f).act g := by
  change Label.mk (question (f.syntaxMap.symbols.comp g.syntaxMap.symbols) p.ask)
    ((f.syntaxMap.rules.comp g.syntaxMap.rules).carry p.proof) (g.select (f.select p.uses)) = _
  rw [question_comp,← f.syntaxMap.rules.composition]
  rfl

def holds (side : Side) (i : Judgment) (s : Pattern) (p : Label A) (t : Pattern) :=
  i = p.ask ∧ match side with
    | .source => A.family.Declared A.provider i s p.proof t p.uses
    | .program => A.family.Issued A.provider i s p.proof t p.uses

theorem holds_iff (i s) (p : Label A) (t) :
    holds .program i s p t ↔ holds .source i s p t :=
  and_congr_right (fun _ => A.family.issued_iff ..)

theorem carry (side : Side) (i s) (p : Label A) (t) (h : holds side i s p t) :
    holds side (question f.syntaxMap.symbols i) (f.syntaxMap.term s) (p.act f) (f.syntaxMap.term t) := by
  refine ⟨congrArg (question f.syntaxMap.symbols) h.1,?_⟩
  cases side with
  | program => exact transfer _ _ _ _ f.syntaxMap _ _ (f.legal p.uses) h.2
  | source =>
    exact (B.family.issued_iff ..).mp
      (transfer _ _ _ _ f.syntaxMap _ _ (f.legal p.uses) ((A.family.issued_iff ..).mpr h.2))

end Label

abbrev Point (A : Stage) := {s : State //
  HasType A.family.signature s.free s.ambient s.term s.sort}

def point (x : Point A) : Point B :=
  let u := f.syntaxMap.symbols
  Subtype.mk (State.mk (x.val.free.map u) (FormationImages.types u x.val.ambient)
    (mapTypeExpr u x.val.sort) (f.syntaxMap.term x.val.term)) (f.syntaxMap.terms.typed x.property)

theorem point_id (x : Point A) : point (𝟙 A) x = x := by
  apply Subtype.ext
  change State.mk (x.val.free.map .id) (FormationImages.types .id x.val.ambient)
    (mapTypeExpr .id x.val.sort) (LanguageDef.mapPattern .id x.val.term) = x.val
  rw [FreeTypeContext.map_id,FormationImages.types_id,mapTypeExpr_id,mapPattern_id]

theorem point_comp (x : Point A) : point (f ≫ g) x = point g (point f x) := by
  apply Subtype.ext
  let u := f.syntaxMap.symbols
  let v := g.syntaxMap.symbols
  change State.mk (x.val.free.map (u.comp v)) (FormationImages.types (u.comp v) x.val.ambient)
    (mapTypeExpr (u.comp v) x.val.sort) ((f.syntaxMap.comp g.syntaxMap).term x.val.term) = _
  rw [FreeTypeContext.map_comp,FormationImages.types_comp,mapTypeExpr_comp,f.syntaxMap.term_comp]
  rfl

structure Event (A : Stage) where
  ask : Judgment
  start : Pattern
  place : Address
  focus : Focus (Label A)
  finish : Pattern

namespace Event

def act (p : Event A) : Event B :=
  ⟨question f.syntaxMap.symbols p.ask,f.syntaxMap.term p.start,p.place,
    p.focus.map f.syntaxMap.symbols (Label.act f),f.syntaxMap.term p.finish⟩

theorem act_id (p : Event A) : p.act (𝟙 A) = p := by
  obtain ⟨i,x,a,⟨names,u,d,v⟩,y⟩ := p
  let send := LanguageDef.mapPattern .id
  change Event.mk (question .id i) (send x) a ⟨names,send u,d.act (𝟙 A),send v⟩ (send y) = _
  unfold send
  rw [question_id,mapPattern_id,mapPattern_id,Label.act_id,mapPattern_id,mapPattern_id]

theorem act_comp (p : Event A) : p.act (f ≫ g) = (p.act f).act g := by
  obtain ⟨i,x,a,⟨names,u,d,v⟩,y⟩ := p
  let m := f.syntaxMap.comp g.syntaxMap
  change Event.mk (question (f.syntaxMap.symbols.comp g.syntaxMap.symbols) i)
    (m.term x) a ⟨names,m.term u,d.act (f ≫ g),m.term v⟩ (m.term y) = _
  unfold m
  rw [question_comp,f.syntaxMap.term_comp,f.syntaxMap.term_comp,Label.act_comp,
    f.syntaxMap.term_comp,f.syntaxMap.term_comp]
  rfl

def valid (side : Side) (e : Event A) :=
  HasType A.family.signature e.ask.free e.ask.ambient e.start e.ask.input ∧
  HasType A.family.signature e.ask.free e.ask.ambient e.finish e.ask.output ∧
  SortedSelection A.frames (Label.holds side) e.ask e.start e.place e.finish e.focus

theorem valid_iff (e : Event A) : e.valid .program ↔ e.valid .source := by
  have eq : Label.holds (A := A) .program = Label.holds .source :=
    funext fun _ => funext fun _ => funext fun p => funext fun _ => propext (p.holds_iff ..)
  rw [valid,eq]
  rfl

theorem carry (side : Side) (e : Event A) (h : e.valid side) : (e.act f).valid side :=
  ⟨f.syntaxMap.terms.typed h.1,f.syntaxMap.terms.typed h.2.1,
    h.2.2.transport f.frames (Label.act f) (Label.carry f side)⟩

end Event

variable (side : Side)

def events : Stage ⥤ Type where
  obj A := {e : Event A // e.valid side}
  map f := TypeCat.ofHom fun e => ⟨e.val.act f,e.val.carry f side e.property⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext e.val.act_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext (e.val.act_comp f g)

def ends (e : (events side).obj A) : Point A × Point A :=
  let j := e.val.ask
  (⟨⟨j.free,j.ambient,j.input,e.val.start⟩,e.property.1⟩,
   ⟨⟨j.free,j.ambient,j.output,e.val.finish⟩,e.property.2.1⟩)

def graph : Stage ⥤ OperationalTheory where
  obj A := ⟨equalityGSLT (Point A) (fun x y => ∃ e : (events side).obj A, ends side e = (x,y))⟩
  map f :=
    { mapTerm := point f
      mapEquiv := fun h => congrArg (point f) h
      mapStep := by
        rintro x y ⟨e,h⟩
        exact ⟨(events side).map f e,congrArg (Prod.map (point f) (point f)) h⟩ }
  map_id A := OperationalTranslation.ext (funext point_id)
  map_comp f g := OperationalTranslation.ext (funext (point_comp f g))

def span : EventSpan (graph side) where
  events := events side
  endpoints _ := ends side
  natural _ _ := rfl
  covers _ _ _ := Iff.rfl

def comparison : events .source ≅ events .program :=
  NatIso.ofComponents (fun _ =>
    { hom := TypeCat.ofHom fun p => ⟨p.val,p.val.valid_iff.mpr p.property⟩
      inv := TypeCat.ofHom fun p => ⟨p.val,p.val.valid_iff.mp p.property⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

def operational : graph .source ≅ graph .program :=
  NatIso.ofComponents (fun A =>
    { hom := ⟨id,id,fun ⟨p,h⟩ => ⟨comparison.hom.app A p,h⟩⟩
      inv := ⟨id,id,fun ⟨p,h⟩ => ⟨comparison.inv.app A p,h⟩⟩
      hom_inv_id := OperationalTranslation.ext rfl
      inv_hom_id := OperationalTranslation.ext rfl }) (fun _ => OperationalTranslation.ext rfl)

noncomputable def compileInd : IndDiagram.lift (graph .source) ≅ IndDiagram.lift (graph .program) :=
  IndDiagram.liftFunctor.mapIso operational

noncomputable def realized (X : IndDiagram Stage) :
    ProofRelevant.ExactTranslation ((span .source).realized X) ((span .program).realized X) :=
  (span .source).comparison (span .program) operational comparison (fun _ _ => rfl) X

#print axioms Arrow.exists_iff
#print axioms Event.carry
#print axioms compileInd
#print axioms realized

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family
