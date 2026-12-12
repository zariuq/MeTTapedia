module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicability

/-!
# HE consumers of a symbolic subtype search

An operator requests a complete type family. A symbolic argument iterator
has already offered its prefix when a depth-limit diagnostic arrives.
A cast can stop at the first compatible offered type before either of
those exhaustive outcomes. An unfinished proof observation is not an HE
diagnostic or a completed negative type query.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HESubtypeDemands

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open TypeReadSupply (Supply)
open ScopedSubtypeSearch (Key Reply Cursor Result Stop sourceRead drive start)
open HEOrderedApplicability (Inferred)

def depthError (subject : Atom) (depth : Nat) : Atom :=
  Atom.error subject (.expression [.symbol "TypeSearchLimit", .grounded (.int (Int.ofNat (min depth 9223372036854775807)))])

def depthFailure (subject : Atom) (depth : Nat) : Inferred :=
  .failure Atom.undefinedType (depthError subject depth)

inductive FamilyDemand where
  | operator
  | iterator
  deriving DecidableEq

/-- Internal families preserve the distinction between no type and
an explicit undefined type. Public entry supplies the latter only for a
completed empty family, not for a type error or suspension. -/
def internalFamily (subject : Atom) (demand : FamilyDemand) (observed : Result Unit) : Option (List Inferred) :=
  match observed.stop with
  | .complete => some (observed.cursor.types.map .type)
  | .limit depth =>
    some ((match demand with
      | .operator => []
      | .iterator => observed.cursor.types.map .type) ++ [depthFailure subject depth])
  | .paused | .selected _ => none

def publicFamily : List Inferred → List Inferred
  | [] => [.type Atom.undefinedType]
  | first :: rest => first :: rest

def family (alpha : Atom → Atom → Bool) (limit probes : Nat) (subject : Atom)
    (demand : FamilyDemand) (seeds : List Atom) (supply : Supply) :
    Program Key Reply (Option (List Inferred)) :=
  map ((Option.map publicFamily) ∘ internalFamily subject demand)
    (drive (.structural alpha) limit (fun _ => (none : Option Unit)) probes (start seeds supply))

def castChoice {Bindings : Type} (matchType : Atom → List Bindings) (type_ : Atom) : Option (List Bindings) :=
  match matchType type_ with
  | [] => none
  | first :: remaining => some (first :: remaining)

def castReport {Bindings : Type} (subject expected : Atom) (observed : Result (List Bindings)) :
    Option (List (Atom ⊕ Bindings)) :=
  match observed.stop with
  | .selected bindings => some (bindings.map .inr)
  | .complete => some (observed.cursor.types.map fun actual => .inl (mkError subject (.badType expected actual)))
  | .limit depth => some [.inl (depthError subject depth)]
  | .paused => none

/-- Each compatible occurrence at the chosen type contributes a binding.
Rejecting a type is not an invitation to consume a later type after success. -/
def cast {Bindings : Type} (alpha : Atom → Atom → Bool) (limit probes : Nat) (subject expected : Atom)
    (matchType : Atom → List Bindings) (seeds : List Atom) (supply : Supply) :
    Program Key Reply (Option (List (Atom ⊕ Bindings))) :=
  match seeds with
  | [] =>
    .pure (some (match matchType Atom.undefinedType with
      | [] => [.inl (mkError subject (.badType expected Atom.undefinedType))]
      | first :: rest => (first :: rest).map .inr))
  | first :: rest =>
    map (castReport subject expected)
      (drive (.structural alpha) limit (castChoice matchType) probes (start (first :: rest) supply))

theorem cast_reads_only_through_its_witness {Bindings : Type} (store : Key → Reply)
    (alpha : Atom → Atom → Bool) (limit probes : Nat) (subject expected : Atom)
    (matchType : Atom → List Bindings) (first : Atom) (later : List Atom) (supply : Supply)
    (bindings : Bindings) (others : List Bindings)
    (accepted : matchType first = bindings :: others) :
    run store (cast alpha limit probes subject expected matchType (first :: later) supply) =
      ⟨some ((bindings :: others).map Sum.inr), []⟩ := by
  have found : (start (first :: later) supply).pending.findSome? (castChoice matchType) =
      some (bindings :: others) := by
    simp [start, castChoice, accepted]
  simp only [cast, run_map]
  rw [ScopedSubtypeSearch.selected_in_batch_reads_nothing store (.structural alpha) limit probes
    (castChoice matchType) _ _ found]
  rfl

theorem semantic_depth_failure_differs_from_suspension (subject : Atom) (cursor : Cursor) (depth : Nat) :
    internalFamily subject .operator ⟨.paused, cursor⟩ = none ∧
    internalFamily subject .operator ⟨.limit depth, cursor⟩ = some [depthFailure subject depth] := by
  exact ⟨rfl, rfl⟩

namespace Examples

def a : Atom := .symbol "A"
def b : Atom := .symbol "B"
def c : Atom := .symbol "C"
def x : Atom := .symbol "x"
def subtype (lower upper : Atom) : Atom := .expression [.symbol ":<", lower, upper]
def world : RetainedTypePayloads.ExternalView := fun kind key => .grounded (.custom kind key)
def supply : Supply := ⟨["caller"], 0⟩
def chain : List Atom := [subtype a b, subtype b c]
def store := sourceRead world chain "out"

def chooseB (actual : Atom) : List Nat := if actual == b then [3, 3, 7] else []

theorem cast_commits_before_the_round_that_reports_the_limit :
    let early := run store (cast (· == ·) 1 2 x b chooseB [a] supply)
    let eager := run store (family (· == ·) 1 2 x .operator [a] supply)
    early.answer = some [.inr 3, .inr 3, .inr 7] ∧
      early.reads.map (Prod.snd ∘ Prod.fst) = [a] ∧
      eager.answer = some [depthFailure x 1] ∧
      eager.reads.map (Prod.snd ∘ Prod.fst) = [a, b] := by
  cbv

theorem symbolic_iterator_keeps_the_prefix_before_the_limit :
    (run store (family (· == ·) 1 2 x .iterator [a] supply)).answer =
      some [.type a, .type b, depthFailure x 1] := by
  cbv

theorem stable_at_the_limit_is_complete :
    let stable := run (sourceRead world [subtype a b] "out") (family (· == ·) 1 2 x .operator [a] supply)
    stable.answer = some [.type a, .type b] ∧ stable.reads.map (Prod.snd ∘ Prod.fst) = [a, b] := by
  cbv

theorem zero_semantic_limit_is_not_zero_fuel :
    (run store (family (· == ·) 0 1 x .operator [a] supply)).answer = none ∧
      (run store (family (· == ·) 0 3 x .operator [a] supply)).answer =
        some [.type a, .type b, .type c] := by
  cbv

end Examples

#print axioms cast_reads_only_through_its_witness
#print axioms Examples.cast_commits_before_the_round_that_reports_the_limit
#print axioms Examples.symbolic_iterator_keeps_the_prefix_before_the_limit
#print axioms Examples.stable_at_the_limit_is_complete
#print axioms Examples.zero_semantic_limit_is_not_zero_fuel

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HESubtypeDemands
