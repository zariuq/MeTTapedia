module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastTrace

/-!
# Pull casts on a complete family of valid types

When the type cursor is a complete list of valid types, the reached cast
observation identifies its literal first compatible occurrence or the whole
ordered list of failed occurrences. The old single-presentation batch
judgment is recovered in its domain; it does not account for a genuine
multi-frame match family or a semantic limit.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval Spec.Eval.Completed Spec.Type
open HEOrderedApplicability (Inferred)
open HEPullApplicability (Ports Pull pullList)
open TypeReadSupply (Supply)

def NoMatch (policy : Policy) (before : Frame) (expected actual : Atom) : Prop :=
  ∀ output, ¬policy.matching.Rel expected actual before.bindings output

def FiniteDecision (policy : Policy) (before : Frame) (expected : Atom) (types : List Atom) : Decision → Prop
  | .exhausted actuals => types = actuals ∧ ∀ actual ∈ types, NoMatch policy before expected actual
  | .selected (.limit _) => False
  | .selected (.matched actual first remaining) =>
    (∃ earlier later, types = earlier ++ actual :: later ∧ ∀ prior ∈ earlier, NoMatch policy before expected prior) ∧
      ∀ frame ∈ first :: remaining, Frame.TypeRenewRel policy expected actual before frame

variable {MatchCursor Key Reply : Type}

private def validPull : List Atom → Pull Inferred (List Inferred)
  | [] => .endOfStream
  | actual :: later => .item (.type actual) (later.map .type)

private theorem read_valid (store : Key → Reply) (ports : Ports (List Inferred) MatchCursor Key Reply)
    (provider : ports.pullType = pullList) (names : Supply) (types : List Atom) :
    (run store (ports.pullType names (types.map .type))).answer = (validPull types, names) := by
  rw [provider]
  cases types <;> rfl

private theorem valid_type_of_read {store : Key → Reply} {ports : Ports (List Inferred) MatchCursor Key Reply}
    {names reached types actual cursor rest} (provider : ports.pullType = pullList)
    (encoded : cursor = types.map .type)
    (read : (run store (ports.pullType names cursor)).answer = (.item (.type actual) rest, reached)) :
    ∃ later, types = actual :: later ∧ rest = later.map .type := by
  rw [encoded, read_valid store ports provider] at read
  cases types with
  | nil => cases read
  | cons head tail =>
    cases read
    exact ⟨tail, rfl, rfl⟩

theorem Walk.finite_sound {store : Key → Reply} {ports : Ports (List Inferred) MatchCursor Key Reply}
    {policy before expected names cursor decision final} (provider : ports.pullType = pullList)
    (contract : Licensed store ports policy before expected)
    (walked : Walk store ports before expected names cursor decision final)
    (types : List Atom) (encoded : cursor = types.map .type) : FiniteDecision policy before expected types decision := by
  induction walked generalizing types with
  | exhausted ended =>
    rw [encoded, read_valid store ports provider] at ended
    cases types with
    | nil => simp [FiniteDecision]
    | cons head tail => cases ended
  | invalid read _ _ _ =>
    rw [encoded, read_valid store ports provider] at read
    cases types <;> cases read
  | limit read _ =>
    rw [encoded, read_valid store ports provider] at read
    cases types <;> cases read
  | @selects names cursor reached actual later first remaining final read compared =>
    obtain ⟨tail, rfl, _⟩ := valid_type_of_read provider encoded read
    exact ⟨⟨[], tail, rfl, by simp⟩, contract.frames _ _ _ _ compared⟩
  | @rejects names cursor reached actual later compared decision final read comparison _ ih =>
    obtain ⟨tail, rfl, encodedTail⟩ := valid_type_of_read provider encoded read
    have repaired := ih tail encodedTail
    have notMatched : NoMatch policy before expected actual := contract.empty _ _ _ comparison
    cases decision with
    | exhausted failed =>
      obtain ⟨rfl, all⟩ := repaired
      refine ⟨rfl, ?_⟩
      intro candidate member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact notMatched
      · exact all candidate inTail
    | selected verdict =>
      cases verdict with
      | limit _ => exact repaired
      | matched chosen first remaining =>
        obtain ⟨⟨earlier, suffix, preceded, rejected⟩, accepted⟩ := repaired
        refine ⟨⟨actual :: earlier, suffix, by simp only [List.cons_append, preceded], ?_⟩, accepted⟩
        intro candidate member
        rcases List.mem_cons.mp member with rfl | inEarlier
        · exact notMatched
        · exact rejected candidate inEarlier

theorem Walk.source_batch_failure {store : Key → Reply} {ports : Ports (List Inferred) MatchCursor Key Reply}
    {policy before expected names cursor final actuals} (provider : ports.pullType = pullList)
    (contract : Licensed store ports policy before expected)
    (walked : Walk store ports before expected names cursor (.exhausted actuals) final)
    {space : Space} {lookup : TypeLookupRel} (value : Entry.Value) (types : List Atom)
    (encoded : cursor = types.map .type) (queried : lookup before.bindings value.erase expected types) :
    TypeCastBatchRel space value.erase expected before.bindings
      ((reports value expected before (.exhausted actuals)).map rawResult)
      (lookup := lookup) (matching := policy.matching.Rel) := by
  obtain ⟨rfl, rejected⟩ := walked.finite_sound provider contract types encoded
  simpa [reports, List.map_map, Function.comp_def] using
    (TypeCastBatchRel.failure (space := space) (matching := policy.matching.Rel) queried rejected)

theorem Walk.source_batch_match {store : Key → Reply} {ports : Ports (List Inferred) MatchCursor Key Reply}
    {policy before expected names cursor final actual frame} (provider : ports.pullType = pullList)
    (contract : Licensed store ports policy before expected)
    (walked : Walk store ports before expected names cursor (.selected (.matched actual frame [])) final)
    {space : Space} {lookup : TypeLookupRel} (value : Entry.Value) (types : List Atom)
    (encoded : cursor = types.map .type) (queried : lookup before.bindings value.erase expected types) :
    TypeCastBatchRel space value.erase expected before.bindings
      ((reports value expected before (.selected (.matched actual frame []))).map rawResult)
      (lookup := lookup) (matching := policy.matching.Rel) := by
  obtain ⟨⟨earlier, later, selected, rejected⟩, accepted⟩ := walked.finite_sound provider contract types encoded
  have matched : policy.matching.Rel expected actual before.bindings frame.bindings := by
    cases accepted frame List.mem_cons_self with
    | unchanged holds => exact holds
    | unified holds _ => exact holds
  simpa only [reports, List.map_cons, List.map_nil, rawResult] using
    (TypeCastBatchRel.success (space := space) queried selected rejected matched)

#print axioms Walk.finite_sound
#print axioms Walk.source_batch_failure
#print axioms Walk.source_batch_match

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCast
