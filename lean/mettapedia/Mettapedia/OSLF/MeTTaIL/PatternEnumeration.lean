module

public import Mettapedia.OSLF.MeTTaIL.PatternCountability
public import Mathlib.Logic.Equiv.List

/-!
# An effective enumeration of patterns and their sorts

A pattern and its finite lists of children can both be recovered from
natural numbers. The bound is used only to schedule proposals. It gives
no evidence for an instance, equation or derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.PatternEnumeration

open Syntax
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

#print axioms covered
#print axioms Rank.termAt_rank

end Mettapedia.OSLF.MeTTaIL.PatternEnumeration
