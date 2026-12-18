module

public import Mettapedia.GSLT.Control.SymbolFrames

/-!
# Relationally selected frames

Both sides of a step contribute to the choice of declaration at an
enclosing node. A position can have several well-typed readings. Its
index need not determine the index of its hole. At a binder the
assignment is a function of the actual list of opening names.

The graph of a single-valued frame assignment is an instance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef (LanguageDefSymbolMap mapPattern mapPattern_comp mapPattern_id)

universe u v w

structure FrameRelation (I : Type u) where
  argument : I → String → List Pattern → List Pattern → Nat → I → Prop
  port : I → String → List Pattern → List Pattern → Nat → (List String → I) → Prop
  element : I → CollType → List Pattern → List Pattern → Option String → Nat → I → Prop
  group : I → CollType → List Pattern → List Pattern → Option String → Option String → I → Prop

namespace FrameRelation

variable {I : Type u} {J : Type v} {K : Type w}

def graph (F : SortedFrameSet I) : FrameRelation I where
  argument i c xs _ n j := F.argument i c xs n = some j
  port i c xs _ n o := F.port i c xs n = some o
  element i k xs _ tail n j := F.element i k xs tail n = some j
  group i k xs _ tail unit j := F.group i k xs tail = some (unit,j)

structure Action (s : LanguageDefSymbolMap) (φ : I → J)
    (F : FrameRelation I) (G : FrameRelation J) : Prop where
  argument : ∀ {i c xs ys n j}, F.argument i c xs ys n j →
    G.argument (φ i) (s.constructor c) (xs.map (mapPattern s)) (ys.map (mapPattern s)) n (φ j)
  port : ∀ {i c xs ys n openAt}, F.port i c xs ys n openAt →
    G.port (φ i) (s.constructor c) (xs.map (mapPattern s)) (ys.map (mapPattern s)) n (φ ∘ openAt)
  element : ∀ {i k xs ys tail n j}, F.element i k xs ys tail n j →
    G.element (φ i) k (xs.map (mapPattern s)) (ys.map (mapPattern s)) tail n (φ j)
  group : ∀ {i k xs ys tail unit j}, F.group i k xs ys tail unit j →
    G.group (φ i) k (xs.map (mapPattern s)) (ys.map (mapPattern s)) tail (unit.map s.constructor) (φ j)
  units : ∀ {i k xs ys tail unit j}, F.group i k xs ys tail unit j → ReflectsUnit s unit

namespace Action

variable {F : FrameRelation I} {G : FrameRelation J} {H : FrameRelation K}
  {s t : LanguageDefSymbolMap} {φ : I → J} {ψ : J → K}

theorem ident (F : FrameRelation I) : Action .id id F F := by
  have same : mapPattern LanguageDefSymbolMap.id = id := funext mapPattern_id
  constructor
  · intro _ _ _ _ _ _ h
    simpa only [same,List.map_id] using! h
  · intro _ _ _ _ _ _ h
    simpa only [same,List.map_id,Function.id_comp] using! h
  · intro _ _ _ _ _ _ _ h
    simpa only [same,List.map_id] using! h
  · intro _ _ _ _ _ _ _ h
    simpa only [same,List.map_id,show LanguageDefSymbolMap.id.constructor = id from rfl,Option.map_id] using! h
  · intro _ _ _ _ _ _ _ _ _ h
    simpa [LanguageDefSymbolMap.id] using h

theorem comp (f : Action s φ F G) (g : Action t ψ G H) :
    Action (s.comp t) (ψ ∘ φ) F H := by
  constructor
  · intro _ _ _ _ _ _ h
    simpa only [List.map_map,Function.comp_def,← mapPattern_comp] using! g.argument (f.argument h)
  · intro _ _ _ _ _ _ h
    simpa only [List.map_map,Function.comp_def,← mapPattern_comp] using! g.port (f.port h)
  · intro _ _ _ _ _ _ _ h
    simpa only [List.map_map,Function.comp_def,← mapPattern_comp] using! g.element (f.element h)
  · intro _ _ _ _ _ _ _ h
    simpa only [List.map_map,Option.map_map,Function.comp_def,← mapPattern_comp] using! g.group (f.group h)
  · intro _ _ _ _ _ _ _ h
    exact (f.units h).comp (g.units (f.group h))

theorem of_graph {P : SortedFrameSet I} {Q : SortedFrameSet J} (f : FrameAction s φ P Q) :
    Action s φ (graph P) (graph Q) where
  argument h := f.argument h
  port h := f.port h
  element h := f.element h
  group h := f.group h
  units h := f.units h

end Action
end FrameRelation
end Mettapedia.GSLT.Control
