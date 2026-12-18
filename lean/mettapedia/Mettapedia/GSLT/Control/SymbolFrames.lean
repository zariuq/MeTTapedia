module

public import Mettapedia.GSLT.Control.AddressedFrames
public import Mettapedia.GSLT.LanguageDef.StructuralPatternBindingNaturality

/-!
# Mapping constructors at addressed frames

An action on symbols acts on the enclosing constructor, the pieces
around its hole and any declared unit. It leaves local names, binding
depth and the selected occurrences alone. The criterion for exact
splicing is local. A constructor distinct from the unit may not become
that unit. Other constructor identifications do not interfere.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL
open Syntax
open CollectionLaws (splice)
open LanguageDef (LanguageDefSymbolMap mapPattern mapPatternList_eq_map mapPattern_openBVar
  mapPattern_comp mapPattern_id)
open LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address partOf_map restOf_map)

universe u v w

def ReflectsUnit (s : LanguageDefSymbolMap) (unit : Option String) :=
  ∀ c, unit.map s.constructor = some (s.constructor c) → unit = some c

theorem ReflectsUnit.comp {s t : LanguageDefSymbolMap} {unit}
    (first : ReflectsUnit s unit) (next : ReflectsUnit t (unit.map s.constructor)) :
    ReflectsUnit (s.comp t) unit := by
  intro c eq
  apply first
  apply next
  rw [Option.map_map]
  exact eq

theorem ReflectsUnit.splice {s : LanguageDefSymbolMap} {unit} (h : ReflectsUnit s unit)
    (k : CollType) (x : Pattern) :
    (splice ⟨k,unit⟩ x).map (mapPattern s) =
      splice ⟨k,unit.map s.constructor⟩ (mapPattern s x) := by
  cases x with
  | apply c args =>
    cases args with
    | nil =>
      have same : unit.map s.constructor = some (s.constructor c) ↔ unit = some c :=
        ⟨h c,fun eq => congrArg (Option.map s.constructor) eq⟩
      by_cases yes : unit = some c <;> simp [CollectionLaws.splice,mapPattern,same,yes]
    | cons => simp [CollectionLaws.splice,mapPattern]
  | collection ct xs tail =>
    cases tail <;> by_cases same : ct = k <;> simp [CollectionLaws.splice,mapPattern,same]
  | _ => simp [CollectionLaws.splice,mapPattern]

theorem splice_iff (s : LanguageDefSymbolMap) (unit : Option String) (k : CollType) :
    (∀ x, (splice ⟨k,unit⟩ x).map (mapPattern s) =
      splice ⟨k,unit.map s.constructor⟩ (mapPattern s x)) ↔ ReflectsUnit s unit := by
  refine ⟨fun all c eq => ?_,fun h => h.splice k⟩
  by_contra clash
  have wrong := all (.apply c [])
  simp [mapPattern,splice,eq,clash] at wrong

/-- Conditions on the frame declarations, with their actual continuation
sorts. A port must accept the same opening names at the new sort. -/
structure FrameAction {I : Type u} {J : Type v} (s : LanguageDefSymbolMap) (φ : I → J)
    (F : SortedFrameSet I) (G : SortedFrameSet J) : Prop where
  argument : ∀ {i c xs n j}, F.argument i c xs n = some j →
    G.argument (φ i) (s.constructor c) (xs.map (mapPattern s)) n = some (φ j)
  port : ∀ {i c xs n openAt}, F.port i c xs n = some openAt →
    G.port (φ i) (s.constructor c) (xs.map (mapPattern s)) n = some (φ ∘ openAt)
  element : ∀ {i k xs tail n j}, F.element i k xs tail n = some j →
    G.element (φ i) k (xs.map (mapPattern s)) tail n = some (φ j)
  group : ∀ {i k xs tail unit j}, F.group i k xs tail = some (unit,j) →
    G.group (φ i) k (xs.map (mapPattern s)) tail = some (unit.map s.constructor,φ j)
  units : ∀ {i k xs tail unit j}, F.group i k xs tail = some (unit,j) → ReflectsUnit s unit

namespace FrameAction

variable {I : Type u} {J : Type v} {K : Type w} {F : SortedFrameSet I} {G : SortedFrameSet J}
  {H : SortedFrameSet K} {s t : LanguageDefSymbolMap} {φ : I → J} {ψ : J → K}

theorem ident (F : SortedFrameSet I) : FrameAction .id id F F := by
  have same : mapPattern LanguageDefSymbolMap.id = id := funext mapPattern_id
  constructor
  · intro i c xs n j h
    simpa only [same,List.map_id] using! h
  · intro i c xs n j h
    simpa only [same,List.map_id,Function.id_comp] using! h
  · intro i k xs tail n j h
    simpa only [same,List.map_id] using! h
  · intro i k xs tail unit j h
    rw [same,List.map_id,show LanguageDefSymbolMap.id.constructor = id from rfl,Option.map_id]
    exact h
  · intro i k xs tail unit j _ c h
    simpa [LanguageDefSymbolMap.id] using h

theorem comp (f : FrameAction s φ F G) (g : FrameAction t ψ G H) :
    FrameAction (s.comp t) (ψ ∘ φ) F H := by
  constructor
  · intro _ _ _ _ _ h
    simpa only [List.map_map,Function.comp_def,← mapPattern_comp] using! g.argument (f.argument h)
  · intro _ _ _ _ _ h
    simpa only [List.map_map,Function.comp_def,← mapPattern_comp] using! g.port (f.port h)
  · intro _ _ _ _ _ _ h
    simpa only [List.map_map,Function.comp_def,← mapPattern_comp] using! g.element (f.element h)
  · intro _ _ _ _ _ _ h
    simpa only [List.map_map,Option.map_map,Function.comp_def,← mapPattern_comp] using! g.group (f.group h)
  · intro _ _ _ _ _ _ h
    exact (f.units h).comp (g.units (f.group h))

theorem openAt (s : LanguageDefSymbolMap) : ∀ (xs : List String) (n) (x),
    mapPattern s (openNames n xs x) = openNames n xs (mapPattern s x)
  | [],_,_ => rfl
  | a::xs,n,x => by
    simp only [openNames,mapPattern_openBVar,openAt s xs,mapPattern]

theorem binder (s : LanguageDefSymbolMap) {x n b} (atBody : binderOf x = some (n,b)) :
    binderOf (mapPattern s x) = some (n,mapPattern s b) := by
  rcases binderOf_eq_some atBody with ⟨_,rfl,rfl⟩ | ⟨_,rfl⟩ <;> rfl

theorem body (s : LanguageDefSymbolMap) {x n b} (atBody : binderOf x = some (n,b)) (v) :
    mapPattern s (withBody x v) = withBody (mapPattern s x) (mapPattern s v) := by
  rcases binderOf_eq_some atBody with ⟨_,rfl,rfl⟩ | ⟨_,rfl⟩ <;> rfl

theorem packed (s : LanguageDefSymbolMap) (k unit) : ∀ xs,
    mapPattern s (packPart k unit xs) = packPart k (unit.map s.constructor) (xs.map (mapPattern s))
  | [] => by cases unit <;> rfl
  | [_] => rfl
  | _::_::_ => by simp only [packPart,mapPattern,mapPatternList_eq_map,List.map_cons]

theorem sorted (m : FrameAction s φ F G)
    {A : I → Pattern → Pattern → Prop} {B : J → Pattern → Pattern → Prop}
    (root : ∀ i x y, A i x y → B (φ i) (mapPattern s x) (mapPattern s y))
    {i x y} (step : SortedFramed F A i x y) :
    SortedFramed G B (φ i) (mapPattern s x) (mapPattern s y) := by
  induction step with
  | root h => exact .root (root _ _ _ h)
  | argument ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .argument (m.argument ok) (by rw [List.getElem?_map,found];rfl) ih
  | port avoid ok found atBody _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set,body s atBody]
    refine .port avoid (m.port ok) (by rw [List.getElem?_map,found];rfl) (binder s atBody) ?_
    intro names length unique fresh
    simpa only [openAt] using! ih names length unique fresh
  | element ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .element (m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | keep ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_cons]
    exact .keep (m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | group ok kind cut h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,← restOf_map,(m.units ok).splice]
    exact .group (m.group ok) kind (by rwa [List.length_map])
      (by simpa only [packed,← partOf_map] using root _ _ _ h)
  | segment ok seg h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,List.map_take,List.map_drop,(m.units ok).splice]
    exact .segment (m.group ok) (by rwa [List.length_map])
      (by simpa only [packed,List.map_take,List.map_drop] using root _ _ _ h)

theorem addressed {F G : FrameSet} (m : FrameAction s id F G)
    {A B : Pattern → Pattern → Prop}
    (root : ∀ x y, A x y → B (mapPattern s x) (mapPattern s y))
    {x y : Pattern} {p : Address} (step : FramedAt F A x p y) :
    FramedAt G B (mapPattern s x) p (mapPattern s y) := by
  induction step with
  | root h => exact .root (root _ _ h)
  | argument ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .argument (m.argument ok) (by rw [List.getElem?_map,found];rfl) ih
  | port avoid ok found atBody _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set,body s atBody]
    refine .port avoid (m.port ok) (by rw [List.getElem?_map,found];rfl) (binder s atBody) ?_
    intro names length unique fresh
    simpa only [openAt] using ih names length unique fresh
  | consume ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .consume (m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | keep ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_cons]
    exact .keep (m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | group ok kind cut h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,← restOf_map,(m.units ok).splice]
    exact .group (m.group ok) kind (by rwa [List.length_map])
      (by simpa only [packed,← partOf_map] using root _ _ h)
  | segment ok seg h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,List.map_take,List.map_drop,(m.units ok).splice]
    exact .segment (m.group ok) (by rwa [List.length_map])
      (by simpa only [packed,List.map_take,List.map_drop] using root _ _ h)

#print axioms sorted
#print axioms addressed
#print axioms splice_iff

end FrameAction
end Mettapedia.GSLT.Control
