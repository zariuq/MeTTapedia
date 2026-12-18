module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax

/-!
# Constructor occurrences before replacement

The original argument count is observable even when a replacement
would discard an extra argument or fill a missing one. Inspect the
actual uses, including uses in conditions, under binders and inside
explicit occurrence substitutions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorOccurrences

open Mettapedia.OSLF.MeTTaIL.Syntax

abbrev Uses := List (String × Nat)

def premise : Premise → Uses
  | .freshness c => c.term.constructorRefs
  | .congruence a b => a.constructorRefs ++ b.constructorRefs
  | .scopedStep p => p.source.constructorRefs ++ p.target.constructorRefs
  | .relationQuery _ xs => Pattern.constructorRefsList xs
  | .forAll _ _ p => premise p

def explicit : Option RuleBindingSpec → Uses
  | none => []
  | some spec => spec.occurrences.flatMap fun p => Pattern.constructorRefsList p.arguments

def clause (ps : List Premise) (a b : Pattern) (binding : Option RuleBindingSpec) : Uses :=
  a.constructorRefs ++ ps.flatMap premise ++ b.constructorRefs ++ explicit binding

def mismatch (name : String) (arity : Nat) (xs : Uses) : Option Nat :=
  (xs.find? fun p => p.1 == name && p.2 != arity).map Prod.snd

theorem mismatch_iff (name : String) (arity : Nat) (xs : Uses) :
    mismatch name arity xs = none ↔ ∀ k, (name,k) ∈ xs → k = arity := by
  rw [mismatch,Option.map_eq_none_iff,List.find?_eq_none]
  constructor
  · intro no k here
    simpa using no (name,k) here
  · rintro ok ⟨x,n⟩ found
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    rintro ⟨rfl,different⟩
    exact different (ok _ found)

theorem occurs {name : String} {arity : Nat} {ps : List Premise} {a b : Pattern}
    {binding : Option RuleBindingSpec} (ok : mismatch name arity (clause ps a b binding) = none)
    {k : Nat} (whereAt : (name,k) ∈ a.constructorRefs ∨
      (∃ p ∈ ps, (name,k) ∈ premise p) ∨ (name,k) ∈ b.constructorRefs ∨
      (name,k) ∈ explicit binding) : k = arity := by
  apply (mismatch_iff ..).mp ok k
  simpa only [clause,List.mem_append,List.mem_flatMap,or_assoc] using whereAt

end Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorOccurrences

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorOccurrences.occurs
