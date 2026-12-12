module

public import Mettapedia.GSLT.Parsing.HornGroundMatching
public import Mettapedia.Languages.ProcessCalculi.MORK.MatchSpec
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic.Terms
public import Std.Data.String.ToInt

/-! # Fact syntax for finite Horn exchange

The relation name and its arguments are data. Separate tags distinguish the
facts in a snapshot from the facts published by the current round.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.HornFactEncoding

open Mettapedia.GSLT.Parsing
open HornCertificate HornGroundMatching HornSideAdmission
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst matchAtom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic
  (unknownName unknownName_injective)
abbrev Syntax := Mettapedia.Languages.MeTTa.OSLFCore.Atom

def integer (value : Int) : Syntax := .expression [.symbol "integer", .grounded (.string (toString value))]

mutual
  def term : Term → Syntax
    | .var index => .var (unknownName index)
    | .atom name => .grounded (.string name)
    | .integer value => integer value
    | .app head args => .expression (.symbol "term" :: .grounded (.string head) :: terms args)

  def terms : Terms → List Syntax
    | .nil => []
    | .cons first rest => term first :: terms rest
end

mutual
  def groundTerm : GroundTerm → Syntax
    | .atom name => .grounded (.string name)
    | .integer value => integer value
    | .app head args => .expression (.symbol "term" :: .grounded (.string head) :: groundTerms args)

  def groundTerms : GroundTerms → List Syntax
    | .nil => []
    | .cons first rest => groundTerm first :: groundTerms rest
end

def atom (tag : String) (pattern : Atom) : Syntax :=
  .expression (.symbol tag :: .grounded (.string pattern.relation) :: terms pattern.arguments)

def fact (tag : String) (value : GroundAtom) : Syntax :=
  .expression (.symbol tag :: .grounded (.string value.relation) :: groundTerms value.arguments)

def bindings (snapshot : Substitution) : Subst :=
  snapshot.map fun (index, value) => (unknownName index, groundTerm value)

mutual
  def readTerm : Syntax → Option GroundTerm
    | .grounded (.string name) => some (.atom name)
    | .expression [.symbol "integer", .grounded (.string digits)] => do
        let value ← digits.toInt?
        if digits = toString value then some (.integer value) else none
    | .expression (.symbol "term" :: .grounded (.string head) :: args) =>
        (readTerms args).map (.app head)
    | _ => none
  termination_by input => sizeOf input

  def readTerms : List Syntax → Option GroundTerms
    | [] => some .nil
    | first :: rest => do
        pure (.cons (← readTerm first) (← readTerms rest))
  termination_by input => sizeOf input
end

mutual
  @[simp] theorem readTerm_groundTerm (value : GroundTerm) : readTerm (groundTerm value) = some value := by
    cases value with
    | atom name => simp [groundTerm, readTerm]
    | integer value => simp [groundTerm, integer, readTerm, Int.toInt?_repr]
    | app head args => simp [groundTerm, readTerm, readTerms_groundTerms args]
  termination_by sizeOf value

  @[simp] theorem readTerms_groundTerms (args : GroundTerms) : readTerms (groundTerms args) = some args := by
    cases args with
    | nil => simp [groundTerms, readTerms]
    | cons first rest => simp [groundTerms, readTerms, readTerm_groundTerm first, readTerms_groundTerms rest]
  termination_by sizeOf args
end

theorem groundTerm_injective : Function.Injective groundTerm :=
  fun _ _ equal => Option.some.inj (by simpa only [readTerm_groundTerm] using congrArg readTerm equal)

def readFact (tag : String) : Syntax → Option GroundAtom
  | .expression (.symbol found :: .grounded (.string relation) :: args) =>
      if found = tag then (readTerms args).map (GroundAtom.mk relation) else none
  | _ => none

@[simp] theorem readFact_fact (tag : String) (value : GroundAtom) : readFact tag (fact tag value) = some value := by
  cases value
  simp [fact, readFact]

theorem readFact_other {readTag storedTag : String} (different : storedTag ≠ readTag) (value : GroundAtom) :
    readFact readTag (fact storedTag value) = none := by
  simp [readFact, fact, different]

theorem lookup_bindings (snapshot : Substitution) (index : Nat) :
    (bindings snapshot).lookup (unknownName index) = (lookupGround index snapshot).map groundTerm := by
  induction snapshot with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨variableIndex, value⟩ := entry
    by_cases same : index = variableIndex
    · subst variableIndex
      simp [bindings, Subst.lookup, lookupGround]
    · have different : unknownName variableIndex ≠ unknownName index :=
        fun equal => same (unknownName_injective equal.symm)
      simpa [bindings, Subst.lookup, lookupGround, same, different] using ih

theorem match_variable (snapshot : Substitution) (index : Nat) (value : GroundTerm) :
    matchAtom (bindings snapshot) (.var (unknownName index)) (groundTerm value) =
      (bindGround index value snapshot).map bindings := by
  simp only [matchAtom, lookup_bindings, bindGround]
  cases found : lookupGround index snapshot with
  | none => rfl
  | some previous =>
    by_cases same : previous = value
    · subst previous
      simp
    · have different : groundTerm value ≠ groundTerm previous :=
        fun equal => same (groundTerm_injective equal.symm)
      simp [same, different]

mutual
  theorem apply_term_of_instance (snapshot : Substitution) (pattern : Term) (value : GroundTerm)
      (instantiated : instantiateTerm snapshot pattern = some value) :
      applySubst (bindings snapshot) (term pattern) = groundTerm value := by
    cases pattern with
    | var index =>
      rw [← lookupGround_eq_instantiate] at instantiated
      simp [term, applySubst, lookup_bindings, instantiated]
    | atom name =>
      have same : GroundTerm.atom name = value := by simpa [instantiateTerm] using instantiated
      subst value
      rfl
    | integer number =>
      have same : GroundTerm.integer number = value := by simpa [instantiateTerm] using instantiated
      subst value
      rfl
    | app name args =>
      cases received : instantiateTerms snapshot args with
      | none => simp [instantiateTerm, received] at instantiated
      | some values =>
        have same : GroundTerm.app name values = value := by simpa [instantiateTerm, received] using instantiated
        subst value
        simp [term, groundTerm, applySubst, applySubst.applySubstList,
          apply_terms_of_instance snapshot args values received]
  termination_by sizeOf pattern

  theorem apply_terms_of_instance (snapshot : Substitution) (patterns : Terms) (values : GroundTerms)
      (instantiated : instantiateTerms snapshot patterns = some values) :
      applySubst.applySubstList (bindings snapshot) (terms patterns) = groundTerms values := by
    cases patterns with
    | nil =>
      have same : GroundTerms.nil = values := Option.some.inj instantiated
      subst values
      rfl
    | cons first rest =>
      cases front : instantiateTerm snapshot first with
      | none => simp [instantiateTerms, front] at instantiated
      | some value =>
        cases tail : instantiateTerms snapshot rest with
        | none => simp [instantiateTerms, front, tail] at instantiated
        | some remaining =>
          have same : GroundTerms.cons value remaining = values := by
            simpa [instantiateTerms, front, tail] using instantiated
          subst values
          simp [terms, groundTerms, applySubst.applySubstList,
            apply_term_of_instance snapshot first value front, apply_terms_of_instance snapshot rest remaining tail]
  termination_by sizeOf patterns
end

theorem apply_atom_of_instance (tag : String) (snapshot : Substitution) (pattern : Atom) (value : GroundAtom)
    (instantiated : instantiateAtom snapshot pattern = some value) :
    applySubst (bindings snapshot) (atom tag pattern) = fact tag value := by
  cases received : instantiateTerms snapshot pattern.arguments with
  | none => simp [instantiateAtom, received] at instantiated
  | some args =>
    have same : (⟨pattern.relation, args⟩ : GroundAtom) = value := by
      simpa [instantiateAtom, received] using instantiated
    subst value
    simp [atom, fact, applySubst, applySubst.applySubstList, apply_terms_of_instance snapshot _ args received]

mutual
  theorem matchTerm (snapshot : Substitution) (pattern : Term) (value : GroundTerm) :
      matchAtom (bindings snapshot) (term pattern) (groundTerm value) =
        (matchGroundTerm pattern value snapshot).map bindings := by
    cases pattern with
    | var index => exact match_variable snapshot index value
    | atom name => cases value <;> simp [term, groundTerm, integer, matchAtom, matchGroundTerm]
    | integer number =>
      cases value with
      | integer other =>
        by_cases same : number = other <;>
          simp [term, groundTerm, integer, matchAtom, matchAtom.matchAtomList, matchGroundTerm, same]
      | atom _ | app _ _ => simp [term, groundTerm, integer, matchAtom, matchAtom.matchAtomList, matchGroundTerm]
    | app name args =>
      cases value with
      | atom _ | integer _ => simp [term, groundTerm, integer, matchAtom, matchAtom.matchAtomList, matchGroundTerm]
      | app relation values =>
        by_cases same : name = relation
        · subst relation
          simpa [term, groundTerm, matchAtom, matchAtom.matchAtomList, matchGroundTerm] using
            matchTerms snapshot args values
        · simp [term, groundTerm, matchAtom, matchAtom.matchAtomList, matchGroundTerm, same]
  termination_by sizeOf pattern

  theorem matchTerms (snapshot : Substitution) (patterns : Terms) (values : GroundTerms) :
      matchAtom.matchAtomList (bindings snapshot) (terms patterns) (groundTerms values) =
        (matchGroundTerms patterns values snapshot).map bindings := by
    cases patterns with
    | nil => cases values <;> rfl
    | cons first rest =>
      cases values with
      | nil => rfl
      | cons value tail =>
        simp only [terms, groundTerms, matchAtom.matchAtomList, matchGroundTerms, matchTerm snapshot first value]
        cases matched : matchGroundTerm first value snapshot with
        | none => rfl
        | some next => simpa using matchTerms next rest tail
  termination_by sizeOf patterns
end

end Mettapedia.GSLT.Compilation.HornFactEncoding
