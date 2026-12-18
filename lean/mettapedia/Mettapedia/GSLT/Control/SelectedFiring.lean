module

public import Mettapedia.GSLT.Control.SymbolFrames

/-!
# Recording one actual witness through a binder port

At a port the step must work for all openings outside a finite set.
An observation can also retain one particular fresh opening and the
root proof used there. This is relevant when different rules prove
the same transition. The selected opening alone cannot justify a step.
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

universe u v

structure Focus (D : Type u) where
  openings : List (List String)
  first : Pattern
  proof : D
  last : Pattern

variable {D : Type u} {E : Type v}

def Focus.under (xs : List String) (p : Focus D) : Focus D :=
  {p with openings := xs :: p.openings}

def Focus.map (s : LanguageDefSymbolMap) (f : D → E) (p : Focus D) : Focus E :=
  ⟨p.openings,mapPattern s p.first,f p.proof,mapPattern s p.last⟩

abbrev enabled (R : Pattern → D → Pattern → Prop) (x y : Pattern) := ∃ d, R x d y

inductive Selected (F : FrameSet) (R : Pattern → D → Pattern → Prop) :
    Pattern → Address → Pattern → Focus D → Prop
  | root {x y d} : R x d y → Selected F R x [] y ⟨[],x,d,y⟩
  | argument {c xs i x y a p} :
      F.argument () c xs i = some () → xs[i]? = some x → Selected F R x a y p →
      Selected F R (.apply c xs) (.argument i :: a) (.apply c (xs.set i y)) p
  | port {c args i b n body body' a p} {opened : List String → Unit} (avoid names : List String) :
      F.port () c args i = some opened → args[i]? = some b → binderOf b = some (n,body) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ x ∈ xs, x ∉ avoid) →
        FramedAt F (enabled R) (openNames 0 xs body) a (openNames 0 xs body')) →
      names.length = n → names.Nodup → (∀ x ∈ names, x ∉ avoid) →
      Selected F R (openNames 0 names body) a (openNames 0 names body') p →
      Selected F R (.apply c args) (.port i :: a)
        (.apply c (args.set i (withBody b body'))) (p.under names)
  | consume {k xs rest i x y a p} :
      F.element () k xs rest i = some () → xs[i]? = some x → Selected F R x a y p →
      Selected F R (.collection k xs rest) (.consume i :: a) (.collection k (xs.set i y) rest) p
  | keep {xs rest i x y a p} :
      F.element () .hashSet xs rest i = some () → xs[i]? = some x → Selected F R x a y p →
      Selected F R (.collection .hashSet xs rest) (.keep i :: a) (.collection .hashSet (y::xs) rest) p
  | group {k xs rest unit y d} {codes : List Take} :
      F.group () k xs rest = some (unit,()) → k ≠ .vec → Cut (k == .hashSet) codes xs.length →
      R (packPart k unit (partOf codes xs)) d y →
      Selected F R (.collection k xs rest) [.group codes]
        (.collection k (splice ⟨k,unit⟩ y ++ restOf codes xs) rest)
        ⟨[],packPart k unit (partOf codes xs),d,y⟩
  | segment {xs rest unit start len y d} :
      F.group () .vec xs rest = some (unit,()) → Segment start len xs.length →
      R (packPart .vec unit ((xs.drop start).take len)) d y →
      Selected F R (.collection .vec xs rest) [.segment start len]
        (.collection .vec (xs.take start ++ splice ⟨.vec,unit⟩ y ++ xs.drop (start+len)) rest)
        ⟨[],packPart .vec unit ((xs.drop start).take len),d,y⟩

namespace Selected

variable {F G : FrameSet} {R : Pattern → D → Pattern → Prop} {S : Pattern → E → Pattern → Prop}
  {x y : Pattern} {a : Address} {p : Focus D}

theorem erasure (h : Selected F R x a y p) : FramedAt F (enabled R) x a y := by
  induction h with
  | root h => exact .root ⟨_,h⟩
  | argument frame seen _ ih => exact .argument frame seen ih
  | port avoid _ frame seen binder all => exact .port avoid frame seen binder all
  | consume frame seen _ ih => exact .consume frame seen ih
  | keep frame seen _ ih => exact .keep frame seen ih
  | group frame kind cut hit => exact .group frame kind cut ⟨_,hit⟩
  | segment frame len hit => exact .segment frame len ⟨_,hit⟩

theorem actual (h : Selected F R x a y p) : R p.first p.proof p.last := by
  induction h with
  | root h | group _ _ _ h | segment _ _ h => exact h
  | argument _ _ _ ih | consume _ _ _ ih | keep _ _ _ ih => exact ih
  | port _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem exists_iff : (∃ p, Selected F R x a y p) ↔ FramedAt F (enabled R) x a y := by
  refine ⟨fun ⟨_,h⟩ => h.erasure,?_⟩
  intro h
  induction h with
  | root r => obtain ⟨d,h⟩ := r; exact ⟨_,.root h⟩
  | argument frame seen _ ih => obtain ⟨_,v⟩ := ih; exact ⟨_,.argument frame seen v⟩
  | @port c args i b n body body' a opened avoid frame seen binder all ih =>
    obtain ⟨names,len,unique,fresh⟩ := exists_fresh_names n avoid
    obtain ⟨_,proof⟩ := ih names len unique fresh
    exact ⟨_,.port avoid names frame seen binder all len unique fresh proof⟩
  | consume frame seen _ ih => obtain ⟨_,v⟩ := ih; exact ⟨_,.consume frame seen v⟩
  | keep frame seen _ ih => obtain ⟨_,v⟩ := ih; exact ⟨_,.keep frame seen v⟩
  | group frame kind cut r => obtain ⟨_,h⟩ := r; exact ⟨_,.group frame kind cut h⟩
  | segment frame len r => obtain ⟨_,h⟩ := r; exact ⟨_,.segment frame len h⟩

open FrameAction (body binder packed openAt)

theorem transport {s : LanguageDefSymbolMap} (m : FrameAction s id F G)
    (f : D → E) (root : ∀ x d y, R x d y → S (mapPattern s x) (f d) (mapPattern s y))
    (h : Selected F R x a y p) :
    Selected G S (mapPattern s x) a (mapPattern s y) (p.map s f) := by
  induction h with
  | root h => exact .root (root _ _ _ h)
  | argument ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .argument (m.argument ok) (by rw [List.getElem?_map,found];rfl) ih
  | @port c args i b n u v a p opened avoid names ok found atBody all len unique fresh _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set,body s atBody]
    refine .port (p := p.map s f) avoid names (m.port ok)
      (by rw [List.getElem?_map,found];rfl) (binder s atBody) ?_ len unique fresh ?_
    · intro xs hx nodup disjoint
      have carried := m.addressed (A := enabled R) (B := enabled S)
        (fun u v ⟨d,h⟩ => ⟨f d,root _ _ _ h⟩) (all xs hx nodup disjoint)
      simpa only [openAt] using carried
    · simpa only [openAt] using ih
  | consume ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_set]
    exact .consume (m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | keep ok found _ ih =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_cons]
    exact .keep (m.element ok) (by rw [List.getElem?_map,found];rfl) ih
  | group ok kind cut h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,← restOf_map,(m.units ok).splice,
      Focus.map,packed,← partOf_map]
    exact .group (m.group ok) kind (by rwa [List.length_map])
      (by simpa only [packed,← partOf_map] using root _ _ _ h)
  | segment ok seg h =>
    simp only [mapPattern,mapPatternList_eq_map,List.map_append,List.map_take,List.map_drop,
      (m.units ok).splice,Focus.map,packed]
    exact .segment (m.group ok) (by rwa [List.length_map])
      (by simpa only [packed,List.map_take,List.map_drop] using root _ _ _ h)

#print axioms exists_iff
#print axioms transport

end Selected
end Mettapedia.GSLT.Control
