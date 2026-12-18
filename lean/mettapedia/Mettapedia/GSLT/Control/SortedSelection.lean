module

public import Mettapedia.GSLT.Control.SelectedFiring
public import Mettapedia.GSLT.Control.FrameRelation

/-!
# An addressed observation at a declared index

The index can change when entering an argument or opening a binder.
A selected occurrence follows a single address, common to every
fresh opening, and records the evidence at one such opening.
The unit index recovers the ordinary addressed observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL
open Syntax
open CollectionLaws (splice)
open LanguageDef (LanguageDefSymbolMap mapPattern mapPatternList_eq_map mapPattern_id)
open LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Take Cut Segment partOf restOf partOf_map restOf_map)

universe u v w z

variable {I : Type u} {J : Type v} {D : Type w} {E : Type z}

inductive SortedSelection (F : FrameRelation I) (R : I → Pattern → D → Pattern → Prop) :
    I → Pattern → Address → Pattern → Focus D → Prop
  | root {i x y d} : R i x d y → SortedSelection F R i x [] y ⟨[],x,d,y⟩
  | argument {i j c xs k x y a p} :
      F.argument i c xs (xs.set k y) k j → xs[k]? = some x → SortedSelection F R j x a y p →
      SortedSelection F R i (.apply c xs) (.argument k :: a) (.apply c (xs.set k y)) p
  | port {i c args k b n body body' a p} {opened : List String → I} (avoid names : List String)
      (proofs : ∀ xs : List String, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∉ avoid) → Focus D) :
      F.port i c args (args.set k (withBody b body')) k opened → args[k]? = some b → binderOf b = some (n,body) →
      (∀ xs len unique fresh, SortedSelection F R (opened xs) (openNames 0 xs body) a
        (openNames 0 xs body') (proofs xs len unique fresh)) →
      names.length = n → names.Nodup → (∀ x ∈ names, x ∉ avoid) →
      SortedSelection F R (opened names) (openNames 0 names body) a (openNames 0 names body') p →
      SortedSelection F R i (.apply c args) (.port k :: a)
        (.apply c (args.set k (withBody b body'))) (p.under names)
  | consume {i j k xs rest n x y a p} :
      F.element i k xs (xs.set n y) rest n j → xs[n]? = some x → SortedSelection F R j x a y p →
      SortedSelection F R i (.collection k xs rest) (.consume n :: a) (.collection k (xs.set n y) rest) p
  | keep {i j xs rest n x y a p} :
      F.element i .hashSet xs (y::xs) rest n j → xs[n]? = some x → SortedSelection F R j x a y p →
      SortedSelection F R i (.collection .hashSet xs rest) (.keep n :: a)
        (.collection .hashSet (y::xs) rest) p
  | group {i j k xs rest unit y d} {codes : List Take} :
      F.group i k xs (splice ⟨k,unit⟩ y ++ restOf codes xs) rest unit j →
      k ≠ .vec → Cut (k == .hashSet) codes xs.length →
      R j (packPart k unit (partOf codes xs)) d y →
      SortedSelection F R i (.collection k xs rest) [.group codes]
        (.collection k (splice ⟨k,unit⟩ y ++ restOf codes xs) rest)
        ⟨[],packPart k unit (partOf codes xs),d,y⟩
  | segment {i j xs rest unit start len y d} :
      F.group i .vec xs (xs.take start ++ splice ⟨.vec,unit⟩ y ++ xs.drop (start+len)) rest unit j →
      Segment start len xs.length →
      R j (packPart .vec unit ((xs.drop start).take len)) d y →
      SortedSelection F R i (.collection .vec xs rest) [.segment start len]
        (.collection .vec (xs.take start ++ splice ⟨.vec,unit⟩ y ++ xs.drop (start+len)) rest)
        ⟨[],packPart .vec unit ((xs.drop start).take len),d,y⟩

namespace SortedSelection

variable {F : FrameRelation I} {G : FrameRelation J}
  {R : I → Pattern → D → Pattern → Prop} {S : J → Pattern → E → Pattern → Prop}
  {i : I} {x y : Pattern} {a : Address} {p : Focus D}

theorem actual (h : SortedSelection F R i x a y p) : ∃ j, R j p.first p.proof p.last := by
  induction h with
  | root h | group _ _ _ h | segment _ _ h => exact ⟨_,h⟩
  | argument _ _ _ ih | consume _ _ _ ih | keep _ _ _ ih => exact ih
  | port _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem framed {H : SortedFrameSet I} (h : SortedSelection (.graph H) R i x a y p) :
    SortedFramed H (fun j => enabled (R j)) i x y := by
  induction h with
  | root h => exact .root ⟨_,h⟩
  | argument frame seen _ ih => exact .argument frame seen ih
  | port avoid _ _ frame seen binder _ _ _ _ _ all => exact .port avoid frame seen binder all
  | consume frame seen _ ih => exact .element frame seen ih
  | keep frame seen _ ih => exact .keep frame seen ih
  | group frame kind cut hit => exact .group frame kind cut ⟨_,hit⟩
  | segment frame len hit => exact .segment frame len ⟨_,hit⟩

open FrameAction (body binder packed openAt)

theorem transport {s : LanguageDefSymbolMap} {φ : I → J} (m : FrameRelation.Action s φ F G)
    (f : D → E) (root : ∀ j x d y, R j x d y → S (φ j) (mapPattern s x) (f d) (mapPattern s y))
    (h : SortedSelection F R i x a y p) :
    SortedSelection G S (φ i) (mapPattern s x) a (mapPattern s y) (p.map s f) := by
  induction h with
  | root h => exact .root (root _ _ _ _ h)
  | argument ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .argument (by simpa only [List.map_set] using m.argument ok) (by rw [List.getElem?_map,found];rfl) ih
  | @port i c args k b n u v a p opened avoid names proofs ok found atBody all len unique fresh _ many ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set,body s atBody]
    refine .port (p := p.map s f) avoid names (fun z l h e => (proofs z l h e).map s f)
      (by simpa only [List.map_set,body s atBody] using m.port ok)
      (by rw [List.getElem?_map,found];rfl) (binder s atBody) ?_ len unique fresh ?_
    · intro xs hx nodup disjoint
      simpa only [openAt] using! many xs hx nodup disjoint
    · simpa only [openAt] using! ih
  | consume ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .consume (by simpa only [List.map_set] using m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | keep ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_cons]
    exact .keep (m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | group ok kind cut h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,← restOf_map,(m.units ok).splice,
      Focus.map,packed,← partOf_map]
    exact .group (by simpa only [List.map_append,← restOf_map,(m.units ok).splice] using m.group ok)
      kind (by rwa [List.length_map])
      (by simpa only [packed,← partOf_map] using root _ _ _ _ h)
  | segment ok seg h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,List.map_take,List.map_drop,
      (m.units ok).splice,Focus.map,packed]
    exact .segment (by
      simpa only [List.map_append,List.map_take,List.map_drop,(m.units ok).splice] using m.group ok)
      (by rwa [List.length_map])
      (by simpa only [packed,List.map_take,List.map_drop] using root _ _ _ _ h)

section UnitIndex

variable {U : FrameSet} {P : Pattern → D → Pattern → Prop}

theorem erase {j : Unit} (h : SortedSelection (.graph U) (fun _ => P) j x a y p) :
    Selected U P x a y p := by
  induction h with
  | root h => exact .root h
  | argument ok found _ ih => exact .argument ok found ih
  | port avoid names _ ok found atBody _ len unique fresh _ many ih =>
    exact .port avoid names ok found atBody (fun xs n u fr => (many xs n u fr).erasure)
      len unique fresh ih
  | consume ok found _ ih => exact .consume ok found ih
  | keep ok found _ ih => exact .keep ok found ih
  | group ok kind cut h => exact .group ok kind cut h
  | segment ok len h => exact .segment ok len h

private theorem witness (h : FramedAt U (enabled P) x a y) :
    ∃ p, SortedSelection (.graph U) (fun _ => P) () x a y p := by
  induction h with
  | root h => obtain ⟨_,yes⟩ := h;exact ⟨_,.root yes⟩
  | argument ok found _ ih =>
    obtain ⟨_,yes⟩ := ih
    exact ⟨_,.argument ok found yes⟩
  | @port c args i b n u v a opened avoid ok found atBody _ ih =>
    obtain ⟨names,len,unique,fresh⟩ := exists_fresh_names n avoid
    choose proofs accepts using ih
    exact ⟨_,.port avoid names proofs ok found atBody accepts len unique fresh
      (accepts names len unique fresh)⟩
  | consume ok found _ ih => obtain ⟨_,yes⟩ := ih; exact ⟨_,.consume ok found yes⟩
  | keep ok found _ ih => obtain ⟨_,yes⟩ := ih; exact ⟨_,.keep ok found yes⟩
  | group ok kind cut h => obtain ⟨_,yes⟩ := h; exact ⟨_,.group ok kind cut yes⟩
  | segment ok len h => obtain ⟨_,yes⟩ := h; exact ⟨_,.segment ok len yes⟩

theorem unit_iff : SortedSelection (.graph U) (fun _ => P) () x a y p ↔ Selected U P x a y p := by
  refine ⟨erase,?_⟩
  intro h
  induction h with
  | root h => exact .root h
  | argument ok found _ ih => exact .argument ok found ih
  | port avoid names ok found atBody all len unique fresh _ ih =>
    choose proofs accepts using fun xs n u fr => witness (all xs n u fr)
    exact .port avoid names proofs ok found atBody accepts len unique fresh ih
  | consume ok found _ ih => exact .consume ok found ih
  | keep ok found _ ih => exact .keep ok found ih
  | group ok kind cut h => exact .group ok kind cut h
  | segment ok len h => exact .segment ok len h

end UnitIndex

#print axioms transport
#print axioms unit_iff

end SortedSelection
end Mettapedia.GSLT.Control
