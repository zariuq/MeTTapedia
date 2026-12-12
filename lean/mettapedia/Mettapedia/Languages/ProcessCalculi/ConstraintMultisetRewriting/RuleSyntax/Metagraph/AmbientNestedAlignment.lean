module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilitySearch
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilitySearch

@[expose] public section

/-!
# Corresponding occurrences in nested ambient presentations

A slot relocation belongs to its containing bag. To cross a boundary
we need the relocated slot in the child as well, not an outer offset
or a lookup by equal value. Named boundaries and capability headers
are the parts this observer reads literally; continuations are values
observed modulo the collection equations.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon canon_collection arrange_perm same_apply_congr same_refl)
open Search (child Key)

abbrev BagSame (xs ys : List Pattern) := (xs.map canon).Perm (ys.map canon)

structure Aligns (e : Equiv.Perm Nat) (xs ys : List Pattern) : Prop where
  permutation : BagSame xs ys
  read : ∀ i, (xs[i]?).map canon = (ys[e i]?).map canon

/-- Equal multisets of canonical values supply a slot pairing at a
bag. The additional name and head observations are checked separately. -/
theorem aligns_of_bag_same {xs ys : List Pattern} (p : BagSame xs ys) :
    ∃ e : Equiv.Perm Nat, Aligns e xs ys := by
  obtain ⟨e,reads,_⟩ := BagOccurrences.relocation p
  exact ⟨e,⟨p,fun i => by simpa only [List.getElem?_map] using (reads i).symm⟩⟩

theorem reads_same {e : Equiv.Perm Nat} {xs ys : List Pattern} (a : Aligns e xs ys) (i : Nat) :
    Option.Rel Same xs[i]? ys[e i]? := by
  have hit := a.read i
  cases l : xs[i]? <;> cases r : ys[e i]? <;> simp [l,r] at hit
  · exact .none
  · exact .some hit

theorem bags_same {xs ys : List Pattern} (p : BagSame xs ys) : Same (bag xs) (bag ys) := by
  unfold Same bag
  rw [canon_collection,canon_collection,arrange_perm (by rfl) p]

theorem ambient_same {n : Pattern} {l r : List Pattern} (p : BagSame l r) :
    Same (ambient n (bag l)) (ambient n (bag r)) :=
  same_apply_congr _ (.cons (same_refl n) (.cons (bags_same p) .nil))

theorem erase_same {xs ys : List Pattern} (perm : BagSame xs ys) {i j : Nat}
    (read : (xs[i]?).map canon = (ys[j]?).map canon) :
    BagSame (xs.eraseIdx i) (ys.eraseIdx j) := by
  unfold BagSame
  rw [← List.eraseIdx_map,← List.eraseIdx_map]
  apply perm.eraseIdx_of_getElem?_eq
  simpa only [List.getElem?_map] using read

theorem set_same {xs ys : List Pattern} (perm : BagSame xs ys) {i j : Nat} {x y u v : Pattern}
    (left : xs[i]? = some x) (right : ys[j]? = some y) (before : Same x y) (after : Same u v) :
    BagSame (xs.set i u) (ys.set j v) := by
  unfold BagSame
  rw [List.map_set,List.map_set]
  change canon x = canon y at before
  change canon u = canon v at after
  rw [after]
  exact BagOccurrencePairs.set_perm (old := canon y) perm (by simp [left,before]) (by simp [right]) _

abbrev Cap := String × Pattern × Pattern
abbrev Body := Pattern × List Pattern

def CapSame (a b : Cap) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Same a.2.2 b.2.2

/-- Every read that interprets syntax has its own observation. A
boundary name and the target of an actual capability are raw reads,
not inferred by inspecting a sorted parent. -/
structure BodySame (e : Equiv.Perm Nat) (a b : Body) : Prop where
  name : a.1 = b.1
  members : Aligns e a.2 b.2
  capability : ∀ i, Option.Rel CapSame
    (a.2[i]?.bind capabilityParts) (b.2[e i]?.bind capabilityParts)

def Views (e : Equiv.Perm Nat) (x y : Option Pattern) : Prop :=
  Option.Rel (BodySame e) (x.bind parts) (y.bind parts)

theorem advance_rel {e : Equiv.Perm Nat} {x y n : Pattern} (p : Views e (some x) (some y))
    (d : Direction) (k : Nat) :
    Option.Rel Same (advance d n k x) (advance d n (e k) y) := by
  unfold Views at p
  simp only [Option.bind_some] at p
  unfold advance
  generalize partsLeft : parts x = oldParts at p ⊢
  generalize partsRight : parts y = newParts at p ⊢
  cases p with
  | none => exact .none
  | @some a b bodies =>
    rcases a with ⟨name,xs⟩
    rcases b with ⟨name',ys⟩
    simp only [Option.bind_some]
    have sameName : name = name' := bodies.name
    subst name'
    have caps := bodies.capability k
    generalize capLeft : (xs[k]?).bind capabilityParts = oldCap at caps ⊢
    generalize capRight : (ys[e k]?).bind capabilityParts = newCap at caps ⊢
    cases caps with
    | none => exact .none
    | @some left right same =>
      rcases left with ⟨op,target,cont⟩
      rcases right with ⟨op',target',cont'⟩
      obtain ⟨opcode,wanted,event⟩ := same
      dsimp only at opcode wanted event
      subst op'
      subst target'
      simp only [Option.bind_some]
      split
      · apply Option.Rel.some
        have residue := erase_same bodies.members.permutation (bodies.members.read k)
        unfold BagSame at residue
        have sameCont : canon cont = canon cont' := event
        exact ambient_same (by simpa only [BagSame,List.map_cons,sameCont] using residue.cons (canon cont'))
      · exact .none

/-- Slot maps are indexed by the original enclosing occurrences. Two
equal compartments need not be reordered in the same way. -/
structure Transport (xs ys : List Pattern) where
  outer : Equiv.Perm Nat
  body : Nat → Equiv.Perm Nat
  deeper : Nat → Nat → Equiv.Perm Nat
  root : Aligns outer xs ys
  box : ∀ i, Views (body i) xs[i]? ys[outer i]?
  member : ∀ i j, Views (deeper i j) (child xs[i]? j) (child ys[outer i]? (body i j))

def triple (e : Equiv.Perm Nat) (f : Nat → Equiv.Perm Nat)
    (g : Nat → Nat → Equiv.Perm Nat) : Key ≃ Key where
  toFun k := (e k.1,f k.1 k.2.1,g k.1 k.2.1 k.2.2)
  invFun k :=
    let i := e.symm k.1
    let j := (f i).symm k.2.1
    (i,j,(g i j).symm k.2.2)
  left_inv k := by rcases k with ⟨i,j,k⟩; simp
  right_inv k := by rcases k with ⟨i,j,k⟩; simp

def Transport.key {xs ys : List Pattern} (t : Transport xs ys) : Direction → Key ≃ Key
  | .inward => triple t.outer (fun _ => t.outer) (fun i _ => t.body i)
  | .outward => triple t.outer t.body t.deeper

theorem Transport.key_in {xs ys : List Pattern} (t : Transport xs ys) (k : Key) :
    t.key .inward k = (t.outer k.1,t.outer k.2.1,t.body k.1 k.2.2) := by rfl

theorem Transport.key_out {xs ys : List Pattern} (t : Transport xs ys) (k : Key) :
    t.key .outward k = (t.outer k.1,t.body k.1 k.2.1,t.deeper k.1 k.2.1 k.2.2) := by rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

end
