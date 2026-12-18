module

public import Mettapedia.GSLT.Control.OperatorTemplates

/-!
# Locating a unique argument in an interpreted operation

An active position has a path through applications to the indicated
argument. The pieces on either side must be independent of that
argument. Independence has a small syntax test. Replace the one
variable by a free name and check that the term is unchanged.
Substitution composition proves this suffices for arbitrary changes
of that variable, including beneath local binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment substitute substitute_comp substituteList_eq_map)

def mask (i : Nat) : Assignment := fun j => if j = i then .fvar "" else .bvar j

def independent (i : Nat) (x : Pattern) := substitute (mask i) x == x

theorem independence {i : Nat} {x : Pattern} (yes : independent i x)
    {σ τ : Assignment} (same : ∀ j, j ≠ i → σ j = τ j) :
    substitute σ x = substitute τ x := by
  rw [← show substitute (mask i) x = x from beq_iff_eq.mp yes,substitute_comp,substitute_comp]
  congr 1
  funext j
  by_cases eq : j = i
  · simp [mask,eq,substitute]
  · simp [mask,eq,substitute,same j eq]

inductive Visit (i : Nat) : Pattern → List Nat → Prop where
  | here : Visit i (.bvar i) []
  | through {c : String} {x : Pattern} {left right : List Pattern} {tail : List Nat} :
      left.all (independent i) → right.all (independent i) → Visit i x tail →
      Visit i (.apply c (left ++ x :: right)) (left.length :: tail)

variable {i : Nat} {x : Pattern} {r : List Nat}

theorem Visit.changes (h : Visit i x r) : independent i x = false := by
  induction h with
  | here => simp [independent,mask,substitute]
  | @through c x left right tail _ _ _ ih =>
    apply Bool.eq_false_iff.mpr
    intro ok
    have eq := beq_iff_eq.mp (show substitute (mask i) _ == _ from ok)
    simp only [substitute,substituteList_eq_map,Pattern.apply.injEq] at eq
    have same := congrArg (fun ys => ys[left.length]?) eq.2
    have mid : substitute (mask i) x = x := by
      simpa only [List.getElem?_map,List.getElem?_append_right le_rfl,Nat.sub_self,
        List.getElem?_cons_zero,Option.map_some,Option.some.injEq] using same
    have : independent i x := beq_iff_eq.mpr mid
    rw [ih] at this
    contradiction

mutual
def find (i : Nat) : Pattern → Option (List Nat)
  | .bvar j => if j = i then some [] else none
  | .apply _ args => (field i args).map fun p => p.1 :: p.2
  | _ => none
termination_by structural x => x

def field (i : Nat) : List Pattern → Option (Nat × List Nat)
  | [] => none
  | x :: xs =>
    if independent i x then (field i xs).map fun p => (p.1+1,p.2)
    else if xs.all (independent i) then (find i x).map fun r => (0,r)
    else none
termination_by structural xs => xs
end

mutual
theorem located (i : Nat) : ∀ x {r}, find i x = some r → Visit i x r
  | .bvar j,_,ok => by
    rw [find] at ok
    split at ok
    · rename_i eq; subst j; cases ok; exact .here
    · contradiction
  | .apply c args,_,ok => by
    obtain ⟨⟨j,ns⟩,atField,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨left,y,right,rfl,rfl,lo,hi,visit⟩ := fieldLocated i args atField
    exact .through lo hi visit
  | .fvar _,_,h | .lambda ..,_,h | .multiLambda ..,_,h | .subst ..,_,h | .collection ..,_,h =>
    by contradiction
termination_by structural x _ _ => x

theorem fieldLocated (i : Nat) : ∀ args {j ns}, field i args = some (j,ns) →
    ∃ left y right, args = left ++ y :: right ∧ j = left.length ∧
      left.all (independent i) ∧ right.all (independent i) ∧ Visit i y ns
  | [],_,_,h => by contradiction
  | x::xs,j,ns,h => by
    rw [field] at h
    split at h
    · rename_i ok
      obtain ⟨⟨k,tail⟩,there,same⟩ := Option.map_eq_some_iff.mp h
      cases same
      obtain ⟨left,y,right,rfl,rfl,lo,hi,visit⟩ := fieldLocated i xs there
      exact ⟨x::left,y,right,rfl,rfl,by simp [ok,lo],hi,visit⟩
    · split at h
      · rename_i ok
        obtain ⟨tail,below,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        exact ⟨[],x,xs,rfl,rfl,rfl,ok,located i x below⟩
      · contradiction
termination_by structural args _ _ _ => args
end

theorem found (ok : Visit i x r) : find i x = some r := by
  induction ok with
  | here => simp [find]
  | @through c x left right ns lo hi visit ih =>
    have main : field i (left ++ x :: right) = some (left.length,ns) := by
      induction left with
      | nil => simp [field,visit.changes,hi,ih]
      | cons a xs step =>
        obtain ⟨fixed,rest⟩ := Bool.and_eq_true_iff.mp lo
        simp only [List.cons_append,field,fixed,ite_true,step rest,Option.map_some,List.length_cons]
    simp only [find,main,Option.map_some]

theorem find_iff : find i x = some r ↔ Visit i x r := ⟨located i x,found⟩

/-- Only the last place may be a binder port. Every intermediate
place selects the corresponding application argument. -/
def path {α} (arg last : Nat → α) : List Nat → List α
  | [] => []
  | [j] => [last j]
  | j :: k :: rest => arg j :: path arg last (k :: rest)

def linear (a : Rule) :=
  (List.range a.arity).all fun j => (find j a.image).any (fun r => !r.isEmpty)

theorem linear_iff (a : Rule) : linear a ↔
    ∀ j < a.arity, ∃ p, Visit j a.image p ∧ p ≠ [] := by
  simp only [linear,List.all_eq_true,List.mem_range]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  simp only [← find_iff]
  cases find j a.image with
  | none => simp
  | some p => cases p <;> simp

#print axioms independence
#print axioms find_iff
#print axioms linear_iff

end Mettapedia.GSLT.Control.OperatorTemplates
