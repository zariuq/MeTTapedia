module

public import Mettapedia.Algorithms.Compression.CompactDag
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredDialectComparison

/-!
# A stored fact can supply only the fields its matcher reads

An eager reader assembles the record, then matches it. A positioned
reader checks arity and asks for individual ports in the matching order.
The licence is a valid record, not a way to make malformed references valid.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentFactDemand

open Mettapedia.Algorithms.Compression.CompactDag (gather gather_length)

universe u
variable {Value : Type u}

inductive Field (Value : Type u) where
  | ignore
  | test (accept : Value → Bool)
  | bind (slot : Nat)

abbrev Bindings (Value : Type u) := Nat → Option Value

def step (compare : Value → Value → Bool) (field : Field Value)
    (value : Value) (bindings : Bindings Value) : Option (Bindings Value) :=
  match field with
  | .ignore => some bindings
  | .test accepts => if accepts value then some bindings else none
  | .bind slot =>
    match bindings slot with
    | none => some (fun i => if i = slot then some value else bindings i)
    | some old => if compare old value then some bindings else none

/-- Reference consumes ordinary materialized values. -/
def matchValues (compare : Value → Value → Bool) :
    List (Field Value) → List Value → Bindings Value → Option (Bindings Value)
  | [], [], bindings => some bindings
  | field :: fields, value :: rest, bindings =>
      (step compare field value bindings).bind (matchValues compare fields rest)
  | _, _, _ => none

/-- Positioned reader neither builds the record nor reads a wildcard port. -/
def matchPorts (compare : Value → Value → Bool) (pool : List Value) :
    List (Field Value) → List Nat → Bindings Value → Option (Bindings Value)
  | [], [], bindings => some bindings
  | .ignore :: fields, _ :: ports, bindings =>
      matchPorts compare pool fields ports bindings
  | .test accepts :: fields, port :: ports, bindings =>
      pool[port]?.bind fun value =>
        (step compare (.test accepts) value bindings).bind (matchPorts compare pool fields ports)
  | .bind slot :: fields, port :: ports, bindings =>
      pool[port]?.bind fun value =>
        (step compare (.bind slot) value bindings).bind (matchPorts compare pool fields ports)
  | _, _, _ => none

/-- Compare at the exact same binding state after each field. No
reflexivity, symmetry or quotient assumption on `compare` is used. -/
theorem matchPorts_exact (compare : Value → Value → Bool)
    {pool : List Value} {ports : List Nat} {values : List Value}
    (held : gather pool ports = some values) (fields : List (Field Value))
    (bindings : Bindings Value) :
    matchPorts compare pool fields ports bindings =
      matchValues compare fields values bindings := by
  induction ports generalizing values fields bindings with
  | nil =>
    simp [gather] at held
    subst values
    cases fields with
    | nil => rfl
    | cons field fields => cases field <;> rfl
  | cons port ports ih =>
    cases found : pool[port]? with
    | none => simp [gather, found] at held
    | some value =>
      cases more : gather pool ports with
      | none => simp [gather, found, more] at held
      | some rest =>
        simp [gather, found, more] at held
        subst values
        cases fields with
        | nil => rfl
        | cons field fields =>
          cases field with
          | ignore =>
            simpa [matchPorts, matchValues, step] using ih more fields bindings
          | test allows =>
            cases branch : step compare (.test allows) value bindings <;>
              simp [matchPorts, matchValues, found, branch, ih more]
          | bind slot =>
            cases branch : step compare (.bind slot) value bindings <;>
              simp [matchPorts, matchValues, found, branch, ih more]

/-- No admission of a different arity, even if the remaining fields
would all have been ignored. -/
theorem arity_exact {pool : List Value} {ports : List Nat} {values : List Value}
    (held : gather pool ports = some values) (asked : Nat) :
    (ports.length == asked) = (values.length == asked) := by
  rw [gather_length pool values ports held]

def reference (compare : Value → Value → Bool) (pool : List Value)
    (fields : List (Field Value)) (ports : List Nat)
    (bindings : Bindings Value) : Option (Bindings Value) :=
  (gather pool ports).bind fun values => matchValues compare fields values bindings

/-- A word of occurrences may repeat the same record or have no entries.
Answer order and repeats are preserved, not compared as sets. -/
theorem occurrence_word_exact (compare : Value → Value → Bool) (pool : List Value)
    (fields : List (Field Value)) (bindings : Bindings Value)
    (word : List (List Nat)) (held : ∀ ports ∈ word, ∃ values, gather pool ports = some values) :
    word.map (fun ports => matchPorts compare pool fields ports bindings) =
      word.map (fun ports => reference compare pool fields ports bindings) := by
  apply List.map_congr_left
  intro ports occurs
  obtain ⟨values, exactPorts⟩ := held ports occurs
  simpa [reference, exactPorts] using matchPorts_exact compare exactPorts fields bindings

/-- Materializing a densely read relation is safe even if a caller has
already consumed a prefix of its occurrence word. The boundary and the
remaining bindings still belong to that same ordered observation. -/
theorem switch_after_prefix_exact (compare : Value → Value → Bool) (pool : List Value)
    (fields : List (Field Value)) (bindings : Bindings Value)
    (word : List (List Nat)) (cut : Nat)
    (held : ∀ ports ∈ word, ∃ values, gather pool ports = some values) :
    (word.take cut).map (fun ports => matchPorts compare pool fields ports bindings) ++
      (word.drop cut).map (fun ports => reference compare pool fields ports bindings) =
      word.map (fun ports => reference compare pool fields ports bindings) := by
  have onPrefix := occurrence_word_exact compare pool fields bindings (word.take cut)
    (fun ports mem => held ports (List.mem_of_mem_take mem))
  rw [onPrefix, ← List.map_append, List.take_append_drop]

def emptyBindings : Bindings Nat := fun _ => none

theorem repeated_field_checks_the_first_binding :
    let fields := [Field.bind 7, Field.bind 7]
    let read := fun ports =>
      (matchPorts (fun x y : Nat => x == y) [10, 11] fields ports emptyBindings).bind (· 7)
    [read [1, 1], read [0, 1], read [1, 1]] = [some 11, none, some 11] := by decide

/-- A wildcard is not an entitlement to smuggle in a broken record. -/
theorem malformed_ignored_port_needs_admission :
    (matchPorts (fun x y : Nat => x == y) [10] [.ignore] [9] emptyBindings).isSome = true ∧
    (reference (fun x y : Nat => x == y) [10] [.ignore] [9] emptyBindings).isSome = false := by
  decide

def numericWord (floating : Bool) : StoredDialectComparison.T :=
  StoredDialectComparison.expr [
    .const (.symbol "Key"),
    .const (if floating then
      .floatBits Mettapedia.Machines.AdmissionRewriting.Binary64Order.negZeroBits
      else .small 0)]

/-- Structural handles for two representations of zero cannot provide
definitive misses for an HE compound, including repeated occurrences.
PeTTa's stored comparison is a separate observer. -/
theorem exact_representation_key_loses_HE_compound_occurrences :
    let rows := [true, false, true]
    let comparison := fun (_ : Unit) floating =>
      StoredDialectComparison.test .heCompat (fun _ => 0)
        (numericWord false) (numericWord floating)
    OccurrenceComparison.scan comparison () id rows = rows ∧
      OccurrenceComparison.indexed comparison (fun _ => some false) some () id rows = [false] ∧
      StoredDialectComparison.test .pettaStored (fun _ => 0)
        (numericWord false) (numericWord true) = false := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentFactDemand
