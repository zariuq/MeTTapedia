module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedSearch
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-!
# Enumerating equations under arbitrary contexts

The reverse use of a successful equation is available even when matching
the other side fails to recover the substitution. Enumerate *instances*,
then allow replacement at each occurrence of either endpoint. The rank
of a candidate is only a fairness device. A producer can try any more
promising candidates first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.EquationSearch

open Mettapedia.OSLF.MeTTaIL Syntax DerivedContexts
open ScopedEquationExecution (Orientation)
open Control.FairOccurrenceEnumeration (Enumerates)
open PathsModulo (Library)
open PatternEnumeration (initial covered)
open scoped PatternEnumeration

abbrev Stream := Nat → List (Pattern × Pattern)

def Covers (pairs : Stream) (R : Pattern → Pattern → Prop) : Prop :=
  Enumerates pairs (fun p => R p.1 p.2)

variable {size : Nat} (lib : Library size)

/-- Hints improve discovery time. Each pair still comes from firing a law. -/
def authored (hints : List Pattern) (n : Nat) : List (Pattern × Pattern) :=
  lib.laws.flatMap fun law =>
    [Orientation.forward,.reverse].flatMap fun dir =>
      (List.range (n+1)).flatMap fun ambient =>
        (List.range (n+1)).flatMap fun depth =>
          (hints ++ initial Pattern n).flatMap fun x =>
            (EquationFirings.fire lib.image depth ambient x (law.atSide dir)).map (x, ·)

theorem authored_covers (hints : List Pattern) :
    Covers (authored lib hints) (EquationFirings.Instance lib.image lib.laws) := by
  constructor
  · intro n p mem
    simp only [authored,List.mem_flatMap,List.mem_map] at mem
    obtain ⟨law,inLib,dir,_,ambient,_,depth,_,x,_,y,hit,rfl⟩ := mem
    exact ⟨law,inLib,dir,ambient,depth,hit⟩
  · rintro ⟨x,y⟩ ⟨law,inLib,dir,ambient,depth,hit⟩
    refine ⟨max (max ambient depth) (Encodable.encode x),fun n le => ?_⟩
    simp only [authored,List.mem_flatMap,List.mem_map]
    exact ⟨law,inLib,dir,by cases dir <;> simp,ambient,List.mem_range.mpr (by omega),
      depth,List.mem_range.mpr (by omega),x,List.mem_append.mpr (.inr (covered x (by omega))),y,hit,rfl⟩

def replaceAt (x a b : Pattern) := (zippersAt a x).map fun c => c.fill b

theorem mem_replaceAt (x y a b : Pattern) :
    y ∈ replaceAt x a b ↔ ∃ c : OneHoleContext, c.fill a = x ∧ c.fill b = y := by
  rw [replaceAt,List.mem_map]
  apply exists_congr
  intro c
  rw [mem_zippersAt_iff_selects]
  refine and_congr ⟨Selects.fill_eq,?_⟩ Iff.rfl
  rintro rfl
  exact Selects.of_fill _ _

def both (pairs : Stream) (n : Nat) (x : Pattern) : List Pattern :=
  (pairs n).flatMap fun (a,b) => replaceAt x a b ++ replaceAt x b a

def combined (hints : List Pattern) (structural : Stream) (n : Nat) :=
  authored lib hints n ++ structural n

theorem combined_covers (hints : List Pattern) {structural : Stream}
    (laws : Covers structural lib.structural) :
    Covers (combined lib hints structural)
      (fun a b => EquationFirings.Instance lib.image lib.laws a b ∨ lib.structural a b) := by
  constructor
  · intro n p mem
    exact (List.mem_append.mp mem).imp ((authored_covers lib hints).sound n p) (laws.sound n p)
  · rintro p (decl | primitive)
    · obtain ⟨n,h⟩ := (authored_covers lib hints).complete p decl
      exact ⟨n,fun k le => List.mem_append.mpr (.inl (h k le))⟩
    · obtain ⟨n,h⟩ := laws.complete p primitive
      exact ⟨n,fun k le => List.mem_append.mpr (.inr (h k le))⟩

theorem travel_covers (hints : List Pattern) {structural : Stream}
    (laws : Covers structural lib.structural) (x : Pattern) :
    Enumerates (fun n => both (combined lib hints structural) n x) (lib.travel x) := by
  have pairs := combined_covers lib hints laws
  constructor
  · intro n y mem
    obtain ⟨⟨a,b⟩,seen,whereAt⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp whereAt with f | r
    · obtain ⟨c,left,right⟩ := (mem_replaceAt x y a b).mp f
      exact .inl ((lib.contextual x y).mpr ⟨c,a,b,left,right,pairs.sound n _ seen⟩)
    · obtain ⟨c,right,left⟩ := (mem_replaceAt x y b a).mp r
      exact .inr ((lib.contextual y x).mpr ⟨c,a,b,left,right,pairs.sound n _ seen⟩)
  · rintro y (f | r)
    · obtain ⟨c,a,b,left,right,ok⟩ := (lib.contextual x y).mp f
      obtain ⟨n,h⟩ := pairs.complete (a,b) ok
      exact ⟨n,fun k le => List.mem_flatMap.mpr ⟨(a,b),h k le,List.mem_append.mpr
        (.inl ((mem_replaceAt x y a b).mpr ⟨c,left,right⟩))⟩⟩
    · obtain ⟨c,a,b,left,right,ok⟩ := (lib.contextual y x).mp r
      obtain ⟨n,h⟩ := pairs.complete (a,b) ok
      exact ⟨n,fun k le => List.mem_flatMap.mpr ⟨(a,b),h k le,List.mem_append.mpr
        (.inr ((mem_replaceAt x y b a).mpr ⟨c,right,left⟩))⟩⟩

#print axioms authored_covers
#print axioms travel_covers

end Mettapedia.GSLT.Compilation.Correctness.EquationSearch
