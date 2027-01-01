module

public import Mettapedia.OSLF.MeTTaIL.PremiseQueries
public import Mettapedia.OSLF.MeTTaIL.CanonicalRenaming

/-!
# Apartness by removing a binder

A bound operand already names its slot. A free operand gets a new
slot. Shift all ambient references first, then abstract the selected
free atom at that slot. Deleting the slot succeeds precisely when it
was unused. The surface name is unchanged.

This is a test on two values at one observation, not an assertion
that all later instantiations preserve a free atom's absence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.NameApartness

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (closeFVar freeVars isFresh)
open CanonicalBags (FreeIn)
open ReferenceStep (Guard.independent)

open Substitution (lowerBVars? lowerBVarsList? liftBVars)
open CanonicalBags (freeIn_apply freeIn_bvar freeIn_lambda freeIn_multiLambda freeIn_subst
  freeIn_collection)

mutual

/-- The runtime weakening test reads precisely the indicated local
index. Further binders shift this index instead of hiding it. -/
theorem lower_iff : ∀ (k : Nat) (t : Pattern),
    (lowerBVars? k 1 t).isSome ↔ ¬ FreeIn k t
  | k, .bvar i => by
    simp only [lowerBVars?, freeIn_bvar]
    split_ifs <;> simp <;> omega
  | _, .fvar _ => ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  | k, .apply op args => by
    simp [lowerBVars?, lower_list_iff, freeIn_apply]
  | k, .lambda label body => by
    simp [lowerBVars?, lower_iff, freeIn_lambda]
  | k, .multiLambda arity labels body => by
    simp [lowerBVars?, lower_iff, freeIn_multiLambda]
  | k, .subst body term => by
    rw [lowerBVars?, freeIn_subst, not_or, ← lower_iff (k + 1) body, ← lower_iff k term]
    cases lowerBVars? (k + 1) 1 body <;> simp
  | k, .collection kind items rest => by
    simp [lowerBVars?, lower_list_iff, freeIn_collection]
termination_by structural _ t => t

theorem lower_list_iff : ∀ (k : Nat) (xs : List Pattern),
    (lowerBVarsList? k 1 xs).isSome ↔ ∀ x ∈ xs, ¬ FreeIn k x
  | _, [] => by simp [lowerBVarsList?]
  | k, t :: ts => by
    rw [lowerBVarsList?, List.forall_mem_cons, ← lower_iff, ← lower_list_iff]
    cases lowerBVars? k 1 t <;> simp
termination_by structural _ xs => xs

end

theorem weakening_iff (k : Nat) (p : Pattern) :
    (∃ q, liftBVars k 1 q = p) ↔ ¬ FreeIn k p := by
  rw [← lower_iff, Option.isSome_iff_exists]
  exact exists_congr fun _ => Substitution.lowerBVars?_eq_some_iff.symm


/-- The fresh slot is inserted *before* abstracting x. A pre-existing
ambient variable at the same index remains distinct. -/
def abstractAt (k : Nat) (x : String) (p : Pattern) : Pattern :=
  closeFVar k x (liftBVars k 1 p)

theorem abstract_iff (k : Nat) (x : String) (p : Pattern) :
    FreeIn k (abstractAt k x p) ↔ x ∈ freeVars p := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar i =>
    simp only [abstractAt, liftBVars]
    split <;> simp [closeFVar, freeIn_bvar, freeVars] <;> omega
  | hfvar y =>
    simp only [abstractAt, liftBVars, closeFVar, freeVars, List.mem_singleton]
    split
    · next eq => simp [freeIn_bvar, beq_iff_eq.mp eq]
    · next ne =>
      constructor
      · intro h
        cases h
      · intro eq
        exact (ne (beq_iff_eq.mpr eq.symm)).elim
  | hlambda _ _ ih =>
    simp only [abstractAt, liftBVars, closeFVar, freeIn_lambda, freeVars]
    exact ih _
  | hmultiLambda _ _ _ ih =>
    simp only [abstractAt, liftBVars, closeFVar, freeIn_multiLambda, freeVars]
    exact ih _
  | hsubst _ _ first second =>
    simp only [abstractAt, liftBVars, closeFVar, freeIn_subst, freeVars, List.mem_append]
    exact or_congr (first _) (second _)
  | happly _ ps ih | hcollection _ ps _ ih =>
    simp only [abstractAt, liftBVars, Substitution.liftBVarsList_eq_map, closeFVar,
      List.map_map, freeVars, freeIn_apply, freeIn_collection, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, hit, rfl⟩, used⟩
      exact ⟨t, hit, (ih t hit k).mp used⟩
    · rintro ⟨t, hit, used⟩
      exact ⟨_, ⟨_,hit,rfl⟩, (ih t hit k).mpr used⟩

theorem abstract_fresh (k : Nat) (x : String) (p : Pattern) :
    (lowerBVars? k 1 (abstractAt k x p)).isSome = isFresh x p := by
  apply Bool.eq_iff_iff.mpr
  rw [lower_iff, abstract_iff]
  simp [isFresh]

/-- The witness, when present, is a term from the smaller context.
A compound operand has no variable slot to discharge. -/
def remove? (t : Pattern) : Pattern → Option Pattern
  | .bvar i => lowerBVars? i 1 t
  | .fvar x => lowerBVars? 0 1 (abstractAt 0 x t)
  | _ => none

def permits (t operand : Pattern) : Bool := (remove? t operand).isSome

theorem permits_eq (t operand : Pattern) :
    permits t operand = ReferenceStep.Guard.independent t operand := by
  cases operand with
  | fvar x => exact abstract_fresh 0 x t
  | _ => rfl

/-- Both the raw engine and the scoped reader preserve their original
name resolution and subject formation. The final test uses weakening. -/
theorem observe (scope : Option ReferenceStep.Frame) (env : Engine.RelationEnv)
    (l : LanguageDef.Source) (bs : Match.Bindings) (c : FreshnessCondition) :
    ReferenceStep.Guard.observe scope env l bs (.freshness c) =
      match ReferenceStep.Guard.subject scope bs c.term, ReferenceStep.Guard.nameAt scope bs c.varName with
      | some t, some x => if permits t x then [bs] else []
      | _, _ => [] := by
  rw [ReferenceStep.Guard.read_fresh, ReferenceStep.Guard.fresh]
  cases ReferenceStep.Guard.subject scope bs c.term <;>
    cases ReferenceStep.Guard.nameAt scope bs c.varName <;> simp [permits_eq]

#print axioms lower_iff
#print axioms abstract_iff
#print axioms permits_eq
#print axioms observe

end Mettapedia.GSLT.Compilation.Correctness.NameApartness
