module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastTrace
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparison

@[expose] public section

/-!
# The HE cast cursor on raw binding presentations

The same cast search accepts raw bindings without attempting finite renewal.
The existing raw comparison provides the occurrences and their independent
source checks. It distinguishes proved absence from an unfinished comparison.
Only a scope exit may change the reached presentation.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Entry (Value)
open Spec.Type (TypeMatchRel)
open HEImportedPullApplicability (TypeSource Cursor Comparison portsInScope)
open TypeReadSupply (Supply)

abbrev Key := HEImportedSymbolTypes.Key
abbrev Reply := HEImportedSymbolTypes.Value
abbrev Decision := HEPullCast.Decision Bindings
abbrev Result := Value × Bindings

structure Limits where
  orderedDepth : Nat
  sourceDepth : Nat

def comparison (limits : Limits) : Comparison (List Bindings) Bindings :=
  Comparison.ofFamily fun names before expected actual =>
    .pure ((HEPullRawComparison.compare before expected actual limits.orderedDepth limits.sourceDepth).map
      HEPullRawComparison.Word.records, names)

structure Request where
  scope : List String
  live : List Atom
  original : Value
  expected : Atom
  before : Bindings

def Request.typeScope (request : Request) : List String :=
  invocationTypeScope request.scope request.live request.original.erase request.expected request.before

def ports {Inference : Type} (source : TypeSource Inference) (limits : Limits) (request : Request) :=
  portsInScope source request.typeScope (comparison limits)

theorem comparison_exact {Inference : Type} (store : Key → Reply) (source : TypeSource Inference)
    (limits : Limits) (request : Request) (actual : Atom) (names final : Supply) (records : List Bindings) :
    HEPullCast.Comparison store (ports source limits request) request.before request.expected actual names records final ↔
      final = names ∧
      ∃ checked, HEPullRawComparison.compare request.before request.expected actual limits.orderedDepth
        limits.sourceDepth = some checked ∧ checked.records = records := by
  let queried := HEPullRawComparison.compare request.before request.expected actual limits.orderedDepth limits.sourceDepth
  have begins : (run store ((ports source limits request).beginMatches names request.before request.expected actual)).answer =
      (queried.map HEPullRawComparison.Word.records, names) := rfl
  have pull : (ports source limits request).pullMatch = HEPullApplicability.pullList := rfl
  constructor
  · rintro ⟨cursor, reached, began, drained⟩
    rw [begins] at began
    obtain ⟨rfl, rfl⟩ := (HEPullCast.drain_list_iff pull _ _ _ _).mp drained
    have found := Prod.mk.inj began
    obtain ⟨checked, returned, word⟩ := Option.map_eq_some_iff.mp found.1
    exact ⟨found.2.symm, checked, returned, word⟩
  · rintro ⟨same, checked, returned, word⟩
    subst final
    refine ⟨checked.records, names, ?_, (HEPullCast.drain_list_iff pull _ _ _ _).mpr ⟨word.symm, rfl⟩⟩
    rw [begins, show queried = some checked from returned]
    rfl

/-- No read of a stored binding or change to an evaluated mark takes place
until the continuation selects an actual scope exit. -/
def reports (request : Request) : Decision → List Result
  | .selected (.matched _ first remaining) => (first :: remaining).map (request.original, ·)
  | .selected (.limit diagnostic) => [(.ofAtom diagnostic, request.before)]
  | .exhausted types => types.map fun actual =>
    (.ofAtom (mkError request.original.erase (.badType request.expected actual)), request.before)

def plan {Inference : Type} (source : TypeSource Inference) (limits : Limits) (request : Request)
    (allowance : Nat) (names : Supply) : Program Key Reply (HEPullCast.PlanResult Bindings × Supply) :=
  HEPullCast.plan (ports source limits request) request.before request.original.erase request.expected allowance names

def Read {Inference : Type} (store : Key → Reply) (source : TypeSource Inference) (limits : Limits)
    (request : Request) (names final : Supply) (word : List Result) : Prop :=
  ∃ decision, HEPullCast.CastTrace store (ports source limits request) request.before request.original.erase
    request.expected names decision final ∧ word = reports request decision

def Accounted (limits : Limits) (request : Request) : Decision → Prop :=
  HEPullCast.Accounted
    (fun actual word => HEPullRawComparison.Evidence request.before request.expected actual word ∧
      ∀ extra, word = matchTypes request.expected actual request.before (limits.orderedDepth + extra))
    (fun actual => ∀ record, ¬TypeMatchRel request.expected actual request.before record)

theorem trace_accounted {Inference : Type} {store : Key → Reply} {source : TypeSource Inference} {limits : Limits}
    {request : Request} {names final : Supply} {decision : Decision}
    (trace : HEPullCast.CastTrace store (ports source limits request) request.before request.original.erase
      request.expected names decision final) : Accounted limits request decision := by
  obtain ⟨_, _, _, walked⟩ := trace
  apply walked.accounted
  · intro actual started first rest reached compared
    obtain ⟨_, checked, ran, word⟩ := (comparison_exact store source limits request actual started reached _).mp compared
    rw [← word]
    exact ⟨checked.source, HEPullRawComparison.ordered ran⟩
  · intro actual started reached compared
    obtain ⟨_, checked, _, empty⟩ := (comparison_exact store source limits request actual started reached _).mp compared
    exact checked.source.absent empty

/-- The specification is an observed source iterator trace. It records
exactly the visited queries even when the suffix is uninspected. -/
theorem read_exact {Inference : Type} (store : Key → Reply) (source : TypeSource Inference) (limits : Limits)
    (request : Request) (names final : Supply) (word : List Result) :
    Read store source limits request names final word ↔
      ∃ allowance decision, (run store (plan source limits request allowance names)).answer = (.decided decision, final) ∧
        word = reports request decision := by
  constructor
  · rintro ⟨decision, trace, rfl⟩
    obtain ⟨allowance, ran⟩ := (HEPullCast.plan_exact store _ _ _ _ names final decision).mpr trace.selection
    exact ⟨allowance, decision, ran, rfl⟩
  · rintro ⟨allowance, decision, ran, rfl⟩
    exact ⟨decision, HEPullCast.selection_iff_trace.mp ((HEPullCast.plan_exact store _ _ _ _ names final decision).mp
      ⟨allowance, ran⟩), rfl⟩

theorem read_unique {Inference : Type} {store : Key → Reply} {source : TypeSource Inference} {limits : Limits}
    {request : Request} {names first later : Supply} {word other : List Result}
    (left : Read store source limits request names first word) (right : Read store source limits request names later other) :
    word = other ∧ first = later := by
  obtain ⟨one, traced, rfl⟩ := left
  obtain ⟨two, walked, rfl⟩ := right
  obtain ⟨rfl, rfl⟩ := traced.selection.unique walked.selection
  exact ⟨rfl, rfl⟩

#print axioms comparison_exact
#print axioms trace_accounted
#print axioms read_exact
#print axioms read_unique

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

end
