module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedSearch
public import Mettapedia.OSLF.MeTTaIL.PatternCountability
public import Mathlib.Logic.Equiv.List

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
open PatternCountability (Code Arguments)

scoped instance : Encodable Char := Encodable.ofLeftInverse Char.toNat Char.ofNat Char.ofNat_toNat
scoped instance : Encodable String := Encodable.ofLeftInverse String.toList String.ofList (fun _ => String.ofList_toList)

scoped instance : Encodable CollType :=
  Encodable.ofLeftInverse (fun k : CollType => match k with
    | .vec => 0 | .hashBag => 1 | .hashSet => 2)
    (fun n : Nat => match n with | 0 => .vec | 1 => .hashBag | _ => .hashSet) (by intro k; cases k <;> rfl)

def readAs (α : Type) [Encodable α] (fallback : α) (n : Nat) :=
  (Encodable.decode n).getD fallback

theorem read_write {α : Type} [Encodable α] (fallback x : α) :
    readAs α fallback (Encodable.encode x) = x := by simp [readAs]

/-! Ranking bounds finite syntax guesses. It is independent of the
matching and reduction operations on the original trees. -/
namespace Rank

open Encodable (encode)

abbrev Node := Nat × Nat × Nat × Nat

def typeDepth : TypeExpr → Nat
  | .base _ => 1
  | .arrow a b => max (typeDepth a) (typeDepth b) + 1
  | .multiBinder a | .collection _ a => typeDepth a + 1

mutual
def depth : Code → Nat
  | .bvar _ | .fvar _ => 1
  | .apply _ args | .collection _ args _ => width args + 1
  | .lambda _ body | .multiLambda _ _ body => depth body + 1
  | .subst body arg => max (depth body) (depth arg) + 1
def width : Arguments → Nat
  | .nil => 1
  | .cons x xs => max (depth x) (width xs) + 1
end

def typeRank : TypeExpr → Nat
  | .base s => encode (0,encode s,0,0)
  | .arrow a b => encode (1,typeRank a,typeRank b,0)
  | .multiBinder a => encode (2,typeRank a,0,0)
  | .collection k a => encode (3,encode k,typeRank a,0)

def typeAt : Nat → Nat → TypeExpr
  | 0, _ => .base ""
  | n+1, k =>
    match readAs Node (0,0,0,0) k with
    | (0,a,_,_) => .base (readAs String "" a)
    | (1,a,b,_) => .arrow (typeAt n a) (typeAt n b)
    | (2,a,_,_) => .multiBinder (typeAt n a)
    | (_,k,a,_) => .collection (readAs CollType .vec k) (typeAt n a)

theorem typeAt_rank (a : TypeExpr) (n : Nat) (h : typeDepth a ≤ n) : typeAt n (typeRank a) = a := by
  induction a generalizing n <;> cases n <;> simp only [typeDepth] at h <;> try omega
  all_goals simp only [typeRank,typeAt,read_write]
  all_goals congr 1 <;> (apply_assumption; omega)

mutual
def term : Code → Nat
  | .bvar n => encode (0,n,0,0)
  | .fvar s => encode (1,encode s,0,0)
  | .apply s args => encode (2,encode s,spine args,0)
  | .lambda s body => encode (3,encode s,term body,0)
  | .multiLambda n ns body => encode (4,n,encode ns,term body)
  | .subst body arg => encode (5,term body,term arg,0)
  | .collection k args rest => encode (6,encode k,spine args,encode rest)
def spine : Arguments → Nat
  | .nil => 0
  | .cons x xs => encode (term x,spine xs) + 1
end

mutual
def termAt : Nat → Nat → Code
  | 0, _ => .bvar 0
  | n+1, i =>
    match readAs Node (0,0,0,0) i with
    | (0,a,_,_) => .bvar a
    | (1,a,_,_) => .fvar (readAs String "" a)
    | (2,a,b,_) => .apply (readAs String "" a) (spineAt n b)
    | (3,a,b,_) => .lambda (readAs (Option String) none a) (termAt n b)
    | (4,a,b,c) => .multiLambda a (readAs (List String) [] b) (termAt n c)
    | (5,a,b,_) => .subst (termAt n a) (termAt n b)
    | (_,a,b,c) => .collection (readAs CollType .vec a) (spineAt n b) (readAs (Option String) none c)
def spineAt : Nat → Nat → Arguments
  | 0, _ | _+1, 0 => .nil
  | n+1, k+1 =>
    let pair := readAs (Nat × Nat) (0,0) k
    .cons (termAt n pair.1) (spineAt n pair.2)
end

mutual
theorem termAt_rank (a : Code) (n : Nat) (h : depth a ≤ n) : termAt n (term a) = a := by
  cases a <;> cases n <;> simp only [depth] at h <;> try omega
  all_goals simp only [term,termAt,read_write]
  all_goals congr 1 <;> first | (apply termAt_rank; omega) | (apply spineAt_rank; omega)
termination_by structural a

theorem spineAt_rank (a : Arguments) (n : Nat) (h : width a ≤ n) : spineAt n (spine a) = a := by
  cases a <;> cases n <;> simp only [width] at h <;> try omega
  all_goals simp only [spine,spineAt,read_write]
  exact congrArg₂ Arguments.cons (termAt_rank _ _ (by omega)) (spineAt_rank _ _ (by omega))
termination_by structural a
end

end Rank

scoped instance : Encodable TypeExpr :=
  Encodable.ofLeftInverse (fun a => (Rank.typeDepth a, Rank.typeRank a))
    (fun k => Rank.typeAt k.1 k.2) (fun a => Rank.typeAt_rank a _ le_rfl)

scoped instance : Encodable Code :=
  Encodable.ofLeftInverse (fun a => (Rank.depth a, Rank.term a))
    (fun k => Rank.termAt k.1 k.2) (fun a => Rank.termAt_rank a _ le_rfl)
scoped instance : Encodable Pattern :=
  Encodable.ofLeftInverse PatternCountability.encode PatternCountability.decode PatternCountability.decode_encode

def initial (α : Type) [Encodable α] (n : Nat) : List α :=
  (List.range (n+1)).filterMap Encodable.decode

theorem covered {α : Type} [Encodable α] (x : α) {n : Nat} (le : Encodable.encode x ≤ n) :
    x ∈ initial α n :=
  List.mem_filterMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le le),Encodable.encodek x⟩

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
