module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedSearch

/-!
# Indexing a diagram by the written generator positions

Every present entry of the listing is one edge. Two entries with
equal endpoints and equal payloads can still be different generators.
The free path category remembers their positions. The equations on
words are the only identifications of its paths.

A checked interpretation at each vertex and generator extends to the
entire path category by composition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Control.ListedStageRoutes (StageArrow)

structure Generator (V E : Type) where
  source : V
  target : V
  label : E

structure NamedGraph (V E : Type) where
  generators : Nat → Option (Generator V E)
  laws : Nat → Option (Equation V)

namespace NamedGraph

variable {V E : Type} (G : NamedGraph V E)

structure Vertex (G : NamedGraph V E) where
  name : V

structure Link (i j : Vertex G) where
  site : Nat
  payload : E
  declared : G.generators site = some ⟨i.name,j.name,payload⟩

instance : Quiver (Vertex G) where
  Hom := G.Link

def decode (n : Nat) : Option (Edge (Vertex G)) :=
  match eq : G.generators n with
  | none => none
  | some ⟨i,j,e⟩ => some ⟨⟨i⟩,⟨j⟩,⟨n,e,eq⟩⟩

instance : Encodable (Edge (Vertex G)) where
  encode e := e.2.2.site
  decode := G.decode
  encodek := by
    rintro ⟨⟨i⟩,⟨j⟩,n,e,h⟩
    change G.decode n = some _
    unfold decode
    split <;> rename_i eq
    · rw [eq] at h; contradiction
    · rw [eq] at h
      cases h
      rfl

abbrev Index := Paths (Vertex G)

instance [DecidableEq V] : DecidableEq G.Index := by
  have mono : Function.Injective (fun i : G.Index => Vertex.name (G := G) i) := by
    rintro ⟨i⟩ ⟨j⟩ h
    exact congrArg (Vertex.mk (G := G)) h
  exact mono.decidableEq

abbrev point (i : V) : G.Index := (Paths.of (Vertex G)).obj ⟨i⟩

abbrev name (i : G.Index) : V := Vertex.name i

def equation (e : Equation V) : Equation G.Index :=
  ⟨G.point e.source,G.point e.target,e.left,e.right⟩

def presentation : Presentation G.Index :=
  ⟨Edge.listing (Vertex G),fun n => (G.laws n).map G.equation⟩

theorem at_generator {n : Nat} {e : Generator V E} (h : G.generators n = some e) :
    G.presentation.arrows n = some
      ⟨G.point e.source,G.point e.target,(Paths.of (Vertex G)).map
        (show G.Link ⟨e.source⟩ ⟨e.target⟩ from ⟨n,e.label,h⟩)⟩ := by
  let d : Edge (Vertex G) := ⟨⟨e.source⟩,⟨e.target⟩,⟨n,e.label,h⟩⟩
  have seen : Encodable.decode₂ (Edge (Vertex G)) n = some d := Encodable.mem_decode₂.mpr rfl
  change (Encodable.decode₂ _ n).map Edge.lift = _
  rw [seen]
  rfl

theorem generator_exists {n : Nat} {d : StageArrow G.Index}
    (seen : G.presentation.arrows n = some d) : ∃ e, G.generators n = some e := by
  change (Encodable.decode₂ _ n).map Edge.lift = _ at seen
  obtain ⟨⟨i,j,l⟩,h,_⟩ := Option.map_eq_some_iff.mp seen
  have pos : l.site = n := Encodable.mem_decode₂.mp h
  exact ⟨_,pos ▸ l.declared⟩

theorem free [DecidableEq V] : G.presentation.Free :=
  Edge.free (fun n => (G.laws n).map G.equation)

universe u

variable {C : Type u} [Category.{0} C]

def interpretation (objects : V → C) (arrows : ∀ {i j}, G.Link i j → (objects i.name ⟶ objects j.name)) :
    Vertex G ⥤q C where
  obj i := objects i.name
  map e := arrows e

def paths (objects : V → C) (arrows : ∀ {i j}, G.Link i j → (objects i.name ⟶ objects j.name)) :
    G.Index ⥤ C :=
  Paths.lift (G.interpretation objects arrows)

theorem at_arrow (objects : V → C)
    (arrows : ∀ {i j}, G.Link i j → (objects i.name ⟶ objects j.name))
    {i j} (e : G.Link i j) :
    (G.paths objects arrows).map ((Paths.of _).map e) = arrows e :=
  Paths.lift_toPath _ _

#print axioms free
#print axioms at_arrow

end NamedGraph
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
