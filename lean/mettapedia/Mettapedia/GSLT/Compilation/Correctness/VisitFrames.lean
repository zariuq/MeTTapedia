module

public import Mettapedia.GSLT.Compilation.Correctness.VisitHoles
public import Mettapedia.GSLT.Compilation.Correctness.VisitEvents

/-!
# The indexed frames of an authored stage

The compatible reading examines all well-typed positions. Each
side may use its own declaration. Under a binder they share the
domain of the freshly opened variables. A group is licensed by a
specific typed algebra, even in a language with other carriers of
the same collection kind.

A map extends to these typed observations precisely when it
reflects the active units and every accepted root formation has
an image in the destination search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef (mapPattern mapPattern_id mapTypeExpr LanguageDefSymbolMap)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.Control (FrameRelation SortedSelection)
open ContextualReduction (Judgment)
open Holes (inner opened)

variable (A : Stage)

def frames : FrameRelation Judgment where
  argument i c xs ys n j :=
    ∃ a b, Holes.argument A.definition i i.input c xs n a ∧
      Holes.argument A.definition i i.output c ys n b ∧ j = inner i a b
  port i c xs ys n openAt :=
    ∃ d a b, Holes.port A.definition i i.input c xs n d a ∧
      Holes.port A.definition i i.output c ys n d b ∧ openAt = opened i d a b
  element i k xs ys _ _ j :=
    ∃ a b, Holes.element A.definition i i.input k xs a ∧
      Holes.element A.definition i i.output k ys b ∧ j = inner i a b
  group i k xs ys _ unit j :=
    Holes.group A.definition i i.input k xs unit ∧
    Holes.group A.definition i i.output k ys unit ∧ j = i

def installed : System where
  stage := A
  frames := frames A

variable {A} {B : Stage} (f : SymbolMap A B)

/-- A different nullary constructor cannot turn into the selected
unit. Otherwise splicing could discard an additional member. -/
def keepsUnits :=
  ∀ {i k xs ys tail unit j}, (frames A).group i k xs ys tail unit j →
    Control.ReflectsUnit f.presentation.symbols unit

theorem action (units : keepsUnits f) :
    FrameRelation.Action f.presentation.symbols f.question (frames A) (frames B) := by
  constructor
  · intro i c xs ys n j h
    obtain ⟨a,b,x,y,rfl⟩ := h
    exact ⟨_,_,Holes.maps_argument f x,Holes.maps_argument f y,rfl⟩
  · intro i c xs ys n openAt h
    obtain ⟨d,a,b,x,y,rfl⟩ := h
    exact ⟨_,_,_,Holes.maps_port f x,Holes.maps_port f y,Holes.opening f i d a b⟩
  · intro i k xs ys tail n j h
    obtain ⟨a,b,x,y,rfl⟩ := h
    exact ⟨_,_,Holes.maps_element f x,Holes.maps_element f y,rfl⟩
  · intro i k xs ys tail unit j h
    obtain ⟨x,y,rfl⟩ := h
    exact ⟨Holes.maps_group f x,Holes.maps_group f y,rfl⟩
  · exact units

theorem lifts_iff : (∃ h : Arrow (installed A) (installed B), h.symbols = f) ↔
    keepsUnits f ∧ f.covered :=
  (Arrow.exists_iff (A := installed A) (B := installed B) f).trans
    (and_congr_left (fun _ => ⟨fun h => h.units,action f⟩))

namespace Holes

variable {l : LanguageDef.Source} {i : Judgment} {t a d : TypeExpr} {c : String}
  {xs : List Pattern} {n : Nat} {k : CollType} {p : TermParam} {unit : Option String}

theorem applied (ok : application l i t c xs n p) :
    HasType l i.free i.ambient (.apply c xs) t := by
  obtain ⟨r,incl,rfl,rfl,ordinary,typed,_⟩ := ok
  exact .constructor incl ordinary typed

theorem collected (tail : Option String) (ok : element l i t k xs a) :
    HasType l i.free i.ambient (.collection k xs tail) t := by
  obtain ⟨typed,rfl | ⟨r,incl,rfl,name,shape⟩⟩ := ok
  · exact .collection typed
  · exact .collectionConstructor incl shape typed

theorem flattened (tail : Option String) (ok : group l i t k xs unit) :
    HasType l i.free i.ambient (.collection k xs tail) t := by
  obtain ⟨r,alg,law,_,_,rfl,⟨name,shape⟩,typed⟩ := ok
  exact .collectionConstructor law.authored shape typed

end Holes

theorem formed {i x a y p}
    (h : SortedSelection (frames A) (Label.stated (A := installed A)) i x a y p) :
    HasType A.definition i.free i.ambient x i.input ∧ HasType A.definition i.free i.ambient y i.output := by
  cases h with
  | @root _ _ _ d ok =>
    obtain ⟨rfl,seen⟩ := ok
    obtain ⟨k,ready⟩ := (d.visit x y).eventually seen
    exact ((d.visit x y).checked (ready k le_rfl)).2.2.2
  | argument ok _ _ =>
    obtain ⟨_,_,⟨_,x⟩,⟨_,y⟩,_⟩ := ok
    exact ⟨Holes.applied x,Holes.applied y⟩
  | port _ _ _ ok =>
    obtain ⟨_,_,_,⟨_,x,_⟩,⟨_,y,_⟩,_⟩ := ok
    exact ⟨Holes.applied x,Holes.applied y⟩
  | consume ok _ _ | keep ok _ _ =>
    obtain ⟨_,_,x,y,_⟩ := ok
    exact ⟨Holes.collected _ x,Holes.collected _ y⟩
  | group ok _ _ _ | segment ok _ _ =>
    exact ⟨Holes.flattened _ ok.1,Holes.flattened _ ok.2.1⟩

theorem replay_iff (e : Event (installed A)) :
    e.program ↔ SortedSelection (frames A) Label.stated e.question e.start e.place e.finish e.focus :=
  e.program_iff.trans ⟨And.right,fun h => ⟨formed h,h⟩⟩

#print axioms lifts_iff
#print axioms replay_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed
