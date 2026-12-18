module

public import Mettapedia.GSLT.Compilation.Correctness.VisitAssembly
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader

/-!
# Typed compatibility, declared positions and erasure

In the compatible reading every formed carrier is considered.
A declared group additionally needs the element context for its
collection kind. The untyped frame interface can supply only one
unit for that kind. A proof whose selected carrier would be lost
on erasure remains valid in the typed language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef (mapPattern mapPattern_id LanguageDefSymbolMap)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)
open Mettapedia.GSLT.Control (FrameSet FrameRelation SortedSelection)
open ContextualReduction (Judgment)
open FormationOptions (permit)
open OpenTypingSearch.Test (exactTest)

variable (A : Stage)

def restricted (F : FrameSet)
    (cuts : CollType → List Pattern → Option String → Option String → Prop) :
    FrameRelation Judgment where
  argument i c xs ys n j :=
    F.argument () c xs n = some () ∧ (frames A).argument i c xs ys n j
  port i c xs ys n o :=
    (∃ h, F.port () c xs n = some h) ∧ (frames A).port i c xs ys n o
  element i k xs ys r n j :=
    F.element () k xs r n = some () ∧ (frames A).element i k xs ys r n j
  group i k xs ys r unit j := cuts k xs r unit ∧ (frames A).group i k xs ys r unit j

def declared :=
  restricted A (FrameSet.declared A.definition)
    (fun k _ _ _ => A.definition.rewrites.any (FrameSet.elementRule · k))

def retained :=
  restricted A A.places (fun k xs r u => A.places.group () k xs r = some (u,()))

def declaredGroups (i : Judgment) (k : CollType) (xs ys : List Pattern) (tail unit : Option String) :
    FormationOptions ((declared A).group i k xs ys tail unit) :=
  permit (exactTest (A.definition.rewrites.any (FrameSet.elementRule · k) = true))
    (groups A i k xs ys tail unit)

def retainedGroups (i : Judgment) (k : CollType) (xs ys : List Pattern) (tail unit : Option String) :
    FormationOptions ((retained A).group i k xs ys tail unit) :=
  permit (exactTest (A.places.group () k xs tail = some (unit,())))
    (groups A i k xs ys tail unit)

theorem projection :
    FrameRelation.Action .id (fun _ => ()) (retained A) (.graph A.places) := by
  have idOnTerms : mapPattern LanguageDefSymbolMap.id = id := funext mapPattern_id
  constructor
  · intro _ _ _ _ _ _ h
    simpa only [FrameRelation.graph,idOnTerms,List.map_id] using! h.1
  · intro i c xs ys k p h
    obtain ⟨o,seen⟩ := h.1
    simp only [FrameRelation.graph,idOnTerms,List.map_id]
    exact seen.trans (congrArg some (Subsingleton.elim _ _))
  · intro _ _ _ _ _ _ _ h
    simpa only [FrameRelation.graph,idOnTerms,List.map_id] using! h.1
  · intro _ _ _ _ _ _ _ h
    simpa only [FrameRelation.graph,idOnTerms,List.map_id,
      show LanguageDefSymbolMap.id.constructor = id from rfl,Option.map_id] using! h.1
  · intro _ _ _ _ _ _ _ _ _ h
    simpa [LanguageDefSymbolMap.id] using h

/-- It suffices that the positions in the chosen derivation are
available. No condition is imposed on the unused carriers. -/
theorem project_at (e : Event (installed A))
    (kept : SortedSelection (retained A) Label.stated e.question e.start e.place e.finish e.focus) :
    Structural.Event.program A e.raw := by
  have data := kept.transport (projection A) Label.proof
    (S := fun _ => Structural.Event.declared A)
    (fun i s d t ok => by simpa only [mapPattern_id] using! Label.actual i s d t ok)
  simp only [mapPattern_id,Control.Focus.map] at data
  exact (Structural.Event.check_iff _ _).mpr ⟨rfl,data.erase,rfl⟩

/-- The receiving signature acknowledges the singleton law of this
carrier. A unit of some other carrier cannot justify the equation. -/
theorem singleton {i : Judgment} {k : CollType} {x : Pattern} {unit : Option String}
    (h : Holes.group A.definition i i.output k [x] unit) :
    HasType A.definition i.free i.ambient x i.output ∧
    DerivedInstance A.definition (.collection k [x] none) x := by
  have formed := Holes.flattened none h
  obtain ⟨r,alg,law,active,_,sort,⟨_,shape⟩,typed⟩ := h
  rw [sort] at formed
  refine ⟨?_,.singleton_bare law ((GrammarRule.bareParams_cons_iff _ _ _).mp shape).1 active ⟨_,_,formed⟩⟩
  cases typed with
  | cons yes _ => exact yes

theorem singleton_of_choice {i : Judgment} {k : CollType} {x : Pattern} {unit : Option String}
    {xs : List Pattern} {n : Nat} {j}
    (h : j ∈ (groups A i k xs [x] none unit).run n) :
    HasType A.definition i.free i.ambient x i.output ∧
    DerivedInstance A.definition (.collection k [x] none) x :=
  singleton A (((groups A i k xs [x] none unit).sound n h).2.1)

/-- A finite sufficient condition, stated only in terms of the map
and the written algebra declarations. Constructor identification
away from the units is unrestricted. -/
def keepsDeclared (d : Structural.Table) : Bool :=
  A.definition.terms.all fun r => r.algebra?.all fun alg =>
    !alg.flatten || alg.unit.all d.constructors.codes.unique

theorem keeps_of_table {B : Stage} {d : Structural.Table}
    {f : SymbolMap (Structural.Table.unrestricted A) (Structural.Table.unrestricted B)}
    (seen : d.interpret A B = some f) (units : keepsDeclared A d) :
    keepsUnits f := by
  unfold Structural.Table.interpret at seen
  split at seen
  · cases seen
    intro i k xs ys tail unit j h c image
    obtain ⟨r,alg,law,active,rfl,_⟩ := h.1
    have lic := List.all_eq_true.mp units r law.authored
    rw [law.declared,Option.all_some,active] at lic
    cases named : alg.unit with
    | none => rw [named] at image; contradiction
    | some name =>
      rw [named,Option.map_some] at image
      have unique : d.constructors.codes.unique name := by simpa [named] using lic
      have ident : c = name := (Structural.Names.unique_iff _ _).mp unique c
        (Option.some.inj image).symm
      exact congrArg some ident.symm
  · contradiction

#print axioms keeps_of_table

#print axioms project_at
#print axioms singleton_of_choice

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed
