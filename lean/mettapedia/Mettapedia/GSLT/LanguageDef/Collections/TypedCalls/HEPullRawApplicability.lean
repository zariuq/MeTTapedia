module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast
public import Mettapedia.Languages.MeTTa.HE.RawBindingReadout

@[expose] public section

/-!
# First applicable HE declaration on a raw binding record

An entered application uses completed operator inference and the same
depth-first operand cursor as a finite frame. Each operand inference
protects the names of the record it has actually reached. Matching offers
raw binding occurrences, including those with no finite valuation.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicability

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (CallOffer)
open Spec.Type (TypeMatchRel)
open HEImportedPullApplicability (TypeSource portsWithScope)
open TypeReadSupply (Supply)

abbrev Offer := CallOffer Bindings

structure Request where
  scope : List String
  live : List Atom
  operator : Value
  arguments : List Value
  expected : Atom
  caller : Bindings

def Request.input (request : Request) : HEPullApplicability.Input Bindings :=
  ⟨.expression (request.operator.erase :: request.arguments.map Value.erase),
    request.operator.erase, request.arguments.map Value.erase, request.expected, request.caller⟩

def Request.typeScope (request : Request) : List String :=
  invocationTypeScope request.scope request.live request.input.expression request.expected request.caller

def Request.protect (request : Request) (record : Bindings) (subject formal : Atom) (names : Supply) : Supply :=
  ⟨invocationTypeScope request.typeScope [] subject formal record ++ names.used, names.next⟩

theorem Request.protects_reached_bindings (request : Request) (record : Bindings) (subject formal : Atom)
    (names : Supply) :
    Spec.Bindings.ScopeObservation.specBindingVars record ⊆
      (request.protect record subject formal names).used := by
  intro name found
  unfold protect invocationTypeScope
  exact List.mem_append_left _ (List.mem_append_right _ found)

def argumentFailure : HEPullApplicability.ArgumentFailure Bindings := fun expression formal actual atPosition record =>
  let shown := RawBindingReadout.materialize (RawBindingReadout.ofRecord record) (.ofAtom formal)
  (mkError expression (.badArgType atPosition shown.erase actual), record)

def ports {Inference : Type} (source : TypeSource Inference) (limits : HEPullRawCast.Limits) (request : Request) :=
  portsWithScope source request.protect (HEPullRawCast.comparison limits)

def plan {Inference : Type} (source : TypeSource Inference) (limits : HEPullRawCast.Limits) (request : Request)
    (allowance : Nat) (names : Supply) :=
  HEPullApplicability.planOn argumentFailure request.input (ports source limits request) allowance names

abbrev Reads {Inference : Type} (store : HEPullRawCast.Key → HEPullRawCast.Reply) (source : TypeSource Inference)
    (limits : HEPullRawCast.Limits) (request : Request) :=
  HEPullApplicability.Search store argumentFailure request.input (ports source limits request)

theorem read_exact {Inference : Type} (store : HEPullRawCast.Key → HEPullRawCast.Reply) (source : TypeSource Inference)
    (limits : HEPullRawCast.Limits) (request : Request) (names reached : Supply) (word : List Offer) :
    Reads store source limits request names word reached ↔
      ∃ allowance, (run store (plan source limits request allowance names)).answer =
        (.decided word, reached) :=
  (HEPullApplicability.planOn_exact _ _ _ _ _ _ _).symm

theorem comparison_starts_checked {Inference : Type} (snapshot : HEImportedSymbolTypes.Snapshot)
    (source : TypeSource Inference) (limits : HEPullRawCast.Limits) (request : Request) (before : Bindings)
    (left right : Atom) (names reached : Supply) (records : List Bindings) :
    (run snapshot.read ((ports source limits request).beginMatches names before left right)).answer =
      (some records, reached) ↔
      reached = names ∧ ∃ checked,
        HEPullRawComparison.compare before left right limits.orderedDepth limits.sourceDepth = some checked ∧
        checked.records = records := by
  change
    ((HEPullRawComparison.compare before left right limits.orderedDepth limits.sourceDepth).map
      HEPullRawComparison.Word.records, names) = (some records, reached) ↔ _
  rw [Prod.mk.injEq, Option.map_eq_some_iff]
  exact ⟨fun ⟨h, same⟩ => ⟨same.symm, h⟩, fun ⟨same, h⟩ => ⟨h, same.symm⟩⟩

/-- An empty completed comparison is a source-level absence proof, not
evidence that a finite frame could not be made. -/
theorem empty_comparison_rules_out_raw_matches {Inference : Type} (snapshot : HEImportedSymbolTypes.Snapshot)
    (source : TypeSource Inference) (limits : HEPullRawCast.Limits) (request : Request) (before : Bindings)
    (left right : Atom) (names reached : Supply)
    (complete : (run snapshot.read ((ports source limits request).beginMatches names before left right)).answer =
      (some [], reached)) (after : Bindings) : ¬ TypeMatchRel left right before after := by
  obtain ⟨_, checked, _, empty⟩ := (comparison_starts_checked snapshot source limits request before left right names
    reached []).mp complete
  exact checked.source.absent empty after

#print axioms Request.protects_reached_bindings
#print axioms read_exact
#print axioms comparison_starts_checked
#print axioms empty_comparison_rules_out_raw_matches

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicability

end
