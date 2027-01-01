module

public import Mettapedia.GSLT.Compilation.Correctness.EndpointReader
public import Mettapedia.GSLT.Control.OperationImages
public import Mettapedia.GSLT.Core.RestrictedStates

/-!
# Operational diagrams over declared constructor signatures

Each endpoint belongs to the constructor syntax of its own stage.
An arrow can interpret a source operation by an expression. Inspecting
the image of its generic application suffices for admission and for
equality, even under composition and change of signature.

The restricted observation retains every single step with both
endpoints in that syntax. A path has its intermediate states in
the corresponding syntax as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (Alphabet SyntaxAction)
open IndexedOperational (OperationalTheory OperationalTranslation)
open IndexedOperational.RestrictedStates (theory acts)
open PresentedRoutes (ArrowEquality DiagramReader)


abbrev vocabulary (A : Stage) := Alphabet.declared A.definition
abbrev visible (A : Stage) (x : Pattern) := Alphabet.admits (vocabulary A) x = true

abbrev sourceView (A : Stage) : OperationalTheory :=
  ⟨theory (Endpoint.here A).source (visible A)⟩

abbrev targetView (A : Stage) : OperationalTheory :=
  ⟨theory (Endpoint.here A).execution (visible A)⟩

abbrev Object := InducedCategory OperationalTheory sourceView
abbrev raw (A : Object) : Endpoint.Object := A
abbrev Expression (A : Object) := Alphabet.Expression (vocabulary A)

def agreement (A : Stage) : sourceView A ≅ targetView A where
  hom := IndexedOperational.RestrictedStates.map (Endpoint.here A).comparison.hom (fun _ h => h)
  inv := IndexedOperational.RestrictedStates.map (Endpoint.here A).comparison.inv (fun _ h => h)
  hom_inv_id := OperationalTranslation.ext rfl
  inv_hom_id := OperationalTranslation.ext rfl

abbrev original := inducedFunctor sourceView
abbrev emitted := Comparison.target agreement
def natural : original ≅ emitted := Comparison.natural agreement

noncomputable def lifted : IndDiagram.lift original ≅ IndDiagram.lift emitted :=
  Comparison.lift agreement

noncomputable def fullyFaithful : (IndDiagram.lift emitted).FullyFaithful :=
  Comparison.fullyFaithful agreement

variable {A B C : Object}

open Expansion (expand children)

private theorem familyAction {l : LanguageDef.Source} (F : Expansion.Family l) (env : Engine.RelationEnv) :
    SyntaxAction (F.render env) where
  substituteAt := F.substitute_render env
  variableAt _ := rfl
  indexAt _ := rfl
  lambdaAt _ _ := by
    apply Option.some.inj
    rw [← F.anywhere env [] 0,expand,F.anywhere,Option.map_some]
  groupAt _ _ _ := by
    apply Option.some.inj
    rw [← F.anywhere env [] 0,expand,F.anywhere,Option.map_some]
  explicitAt _ _ := by
    apply Option.some.inj
    rw [← F.anywhere env [] 0,expand,F.anywhere]
    simp only [F.anywhere,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  collectionAt _ xs _ := by
    have parts (i) :
        children env l (Expansion.Definition.choose F.entries) [] 0 i xs =
          some (xs.map (F.render env)) := by
      induction xs generalizing i with
      | nil => rfl
      | cons x xs ih =>
        rw [children,F.anywhere]
        simp only [ih,Option.bind_eq_bind,Option.bind_some,Option.pure_def,List.map_cons]
    apply Option.some.inj
    rw [← F.anywhere env [] 0,expand,parts,Option.map_some]

theorem naturalAction {A B : Stage} {f : Interpretations.Action}
    (generated : Interpretations.Generated A B f) : SyntaxAction f.term := by
  induction generated with
  | identity => exact .identity
  | symbols map => exact .symbolic map.presentation.symbols
  | @definition A B map defs =>
    change SyntaxAction (defs.interpret map).render
    rw [show (defs.interpret map).render = defs.render B.provider ∘ map.term from
      funext (defs.image map)]
    exact (SyntaxAction.symbolic map.presentation.symbols).comp (familyAction defs B.provider)
  | operation | permutation => exact .templates _
  | compose _ _ first last => exact first.comp last

/-- An operation on the source signature needs only its actual
interpretation of proof occurrences. It need not agree with any finite
table at constructors outside this signature. -/
structure Support (f : A ⟶ B) where
  proof : Endpoint.proofMap (raw A) (raw B)
  lands : acts (Endpoint.endpoints proof).hom (visible A) (visible B)
  restricts : f.hom = IndexedOperational.RestrictedStates.map (Endpoint.endpoints proof).hom lands

namespace Support

variable {f g : A ⟶ B} {h : B ⟶ C}

def identity (A : Object) : Support (𝟙 A) :=
  ⟨⟨.identity,.identity _⟩,fun _ h => h,OperationalTranslation.ext rfl⟩

def compose (a : Support f) (b : Support h) : Support (f ≫ h) where
  proof := ⟨a.proof.val.thenDo b.proof.val,.compose a.proof.property b.proof.property⟩
  lands _ ok := b.lands _ (a.lands _ ok)
  restricts := (congrArg₂ OperationalTranslation.comp a.restricts b.restricts).trans
    (OperationalTranslation.ext rfl)

def compare (a : Support f) (b : Support g) :=
  Alphabet.equal (vocabulary A) a.proof.val.term b.proof.val.term

theorem compare_iff (a : Support f) (b : Support g) : a.compare b ↔ f = g := by
  have agrees := @Alphabet.equal_iff (vocabulary A) _ _ (naturalAction a.proof.property)
    (naturalAction b.proof.property)
  refine agrees.trans ?_
  have test := IndexedOperational.RestrictedStates.faithful_on _ _ a.lands b.lands
  refine test.symm.trans ?_
  constructor
  · intro eq
    exact InducedCategory.hom_ext (a.restricts.trans (eq.trans b.restricts.symm))
  · rintro rfl
    exact a.restricts.symm.trans b.restricts

theorem carries (a : Support f) (x y : Expression A) {e : Structural.Event}
    (seen : Structural.Event.program (Endpoint.here A) e) (start : e.start = x.val)
    (last : e.finish = y.val) :
    ∃ p, a.proof.val.event e = some p ∧ Structural.Event.program (Endpoint.here B) p ∧
      p.start = (f.hom.mapTerm x).val ∧ p.finish = (f.hom.mapTerm y).val := by
  obtain ⟨p,h,ok,first,finish⟩ := a.proof.property.program e seen
  exact ⟨p,h,ok,by rw [a.restricts,first,start];rfl,by rw [a.restricts,finish,last];rfl⟩

def table (a : Support f) := (naturalAction a.proof.property).images (vocabulary A)

theorem table_at (a : Support f) (x : Expression A) :
    Control.OperatorTemplates.term a.table x.val = (f.hom.mapTerm x).val := by
  rw [a.restricts]
  exact (naturalAction a.proof.property).realize x.property

def execute (a : Support f) (x : Expression A) : Expression B :=
  ⟨Control.OperatorTemplates.term a.table x.val,by rw [a.table_at]; exact (f.hom.mapTerm x).property⟩

theorem execution (a : Support f) (x : Expression A) :
    a.execute x = f.hom.mapTerm x :=
  Subtype.ext (a.table_at x)

theorem size (a : Support f) : a.table.length ≤ A.definition.terms.length := by
  have bound := (naturalAction a.proof.property).size (vocabulary A)
  simpa only [table,vocabulary,Alphabet.declared,List.length_map] using bound

theorem table_comp (a : Support f) (b : Support h) (x : Expression A) :
    Control.OperatorTemplates.term (a.compose b).table x.val =
      Control.OperatorTemplates.term (Control.OperatorTemplates.compose a.table b.table) x.val := by
  rw [Control.OperatorTemplates.applied,a.table_at,(a.compose b).table_at]
  exact (b.table_at (f.hom.mapTerm x)).symm

end Support

def equality : ArrowEquality Object where
  Support := Support
  ident := Support.identity
  combine a b := a.compose b
  compare := Support.compare
  exact := Support.compare_iff

abbrev Arrow (A B : Object) := equality.Arrow A B

def admit (A B : Object) (p : Endpoint.proofMap (raw A) (raw B)) : Option (Arrow A B) :=
  if ok : Alphabet.accepts (vocabulary A) (vocabulary B) p.val.term then
    let h := (Alphabet.accepts_iff (naturalAction p.property)).mp ok
    some ⟨InducedCategory.homMk (IndexedOperational.RestrictedStates.map (Endpoint.endpoints p).hom h),
      p,h,rfl⟩
  else none

theorem admit_iff (A B : Object) (p : Endpoint.proofMap (raw A) (raw B)) :
    (admit A B p).isSome ↔ acts (Endpoint.endpoints p).hom (visible A) (visible B) := by
  have law := @Alphabet.accepts_iff (vocabulary A) (vocabulary B) _ (naturalAction p.property)
  unfold admit
  split
  · next h => exact ⟨fun _ => law.mp h,fun _ => rfl⟩
  · next h => exact ⟨by intro bad;contradiction,fun yes => (h (law.mpr yes)).elim⟩

def read (A B : Object) (d : Endpoint.Label) (_ : Nat) : Option (Arrow A B) :=
  (Endpoint.read (raw A) (raw B) d).bind fun f => admit A B f.2.proof

def reader {T : Type} (pick : T → Nat → Option Stage) : DiagramReader T Endpoint.Label equality :=
  ⟨pick,read⟩

abbrev files (V : Type) := reader (@RuleObservations.File.pick V)

#print axioms lifted
#print axioms fullyFaithful
#print axioms naturalAction
#print axioms Support.compare_iff
#print axioms Support.table_at
#print axioms Support.table_comp
#print axioms admit_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
