module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChains
public import Mettapedia.Languages.MeTTa.PeTTa.PartialApplicationExpansion

/-!
# Type evidence at a reached PeTTa partial application

A partial value stores its head and already produced operands. Type
evidence is available separately when the producing context passes it to
the next application. Evidence is eligible only for the identical reached
partial value. An eligible but empty arity selection refuses the branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineCaptureEvidence

open IntrinsicTypeFacts (TypeTerm)
open PartialApplicationExpansion (Partial expand)
open MainlineOpenTypeGuard (Chain)
open MainlineOpenChains (Ready)

abbrev Carrier := Partial TypeTerm

structure Evidence where
  carrier : Carrier
  seen : List TypeTerm
  chains : List Chain
  restartSeen : Bool

/-- One reached substitution acts on the carrier, its seen terms, and its
entire set of residual contracts. -/
def Evidence.map (f : TypeTerm → TypeTerm) (evidence : Evidence) : Evidence :=
  ⟨evidence.carrier.map f, evidence.seen.map f, evidence.chains.map (Chain.map f), evidence.restartSeen⟩

def tailAt (captured : Nat) (entry : List Chain) : List Chain :=
  entry.map fun chain => {chain with parameters := chain.parameters.drop captured}

def permittedArities (remaining : List Chain) : List Nat := remaining.map fun chain => chain.parameters.length

/-- Only the arities are consulted in the new declaration family. The
selected chains are the existing evidence, with its reached bindings. -/
def selectChains (remaining evidence : List Chain) : List Chain :=
  evidence.filter fun chain => (permittedArities remaining).contains chain.parameters.length

theorem selected_iff (remaining evidence : List Chain) (chain : Chain) :
    chain ∈ selectChains remaining evidence ↔
      chain ∈ evidence ∧ ∃ current ∈ remaining, current.parameters.length = chain.parameters.length := by
  simp [selectChains, permittedArities, List.mem_map]

theorem selection_preserves_order (remaining evidence : List Chain) :
    List.Sublist (selectChains remaining evidence) evidence := List.filter_sublist

theorem select_transports (remaining evidence : List Chain) (f : TypeTerm → TypeTerm) :
    selectChains (remaining.map (Chain.map f)) (evidence.map (Chain.map f)) =
      (selectChains remaining evidence).map (Chain.map f) := by
  simp [selectChains, permittedArities, Chain.map, List.filter_map, List.map_map, Function.comp_def]

inductive Route where
  | reuse (prepared : Ready) (restartSeen : Bool)
  | recheck (capturedValues : List TypeTerm)
  | refuse

def choose (reached : Carrier) (remaining : List Chain) : Option Evidence → Route
  | none => .recheck reached.bound
  | some evidence =>
    if evidence.carrier = reached then
      let chains := selectChains remaining evidence.chains
      if chains.isEmpty then .refuse else .reuse ⟨evidence.seen, chains⟩ evidence.restartSeen
    else .recheck reached.bound

theorem eligible_reuses_original_refinements {reached : Carrier} {remaining : List Chain} {evidence : Evidence}
    (same : evidence.carrier = reached) (nonempty : selectChains remaining evidence.chains ≠ []) :
    choose reached remaining (some evidence) = .reuse ⟨evidence.seen, selectChains remaining evidence.chains⟩ evidence.restartSeen := by
  simp [choose, same, nonempty]

theorem empty_eligible_evidence_refuses {reached : Carrier} {remaining : List Chain} {evidence : Evidence}
    (same : evidence.carrier = reached) (empty : selectChains remaining evidence.chains = []) :
    choose reached remaining (some evidence) = .refuse := by simp [choose, same, empty]

theorem mismatched_evidence_rechecks_values {reached : Carrier} {remaining : List Chain} {evidence : Evidence}
    (different : evidence.carrier ≠ reached) : choose reached remaining (some evidence) = .recheck reached.bound := by
  simp [choose, different]

theorem recheck_uses_the_carriers_values {reached : Carrier} {remaining : List Chain} {evidence : Option Evidence}
    {values : List TypeTerm} (selected : choose reached remaining evidence = .recheck values) : values = reached.bound := by
  cases evidence with
  | none => exact (Route.recheck.inj selected).symm
  | some available =>
    by_cases same : available.carrier = reached
    · simp only [choose, ite_eq_left same] at selected
      split at selected <;> cases selected
    · exact (Route.recheck.inj (by simpa only [choose, ite_eq_right same] using selected)).symm

theorem equal_carrier_transport (reached : Carrier) (remaining : List Chain) (evidence : Evidence)
    (same : evidence.carrier = reached) (f : TypeTerm → TypeTerm) :
    choose (reached.map f) (remaining.map (Chain.map f)) (some (evidence.map f)) =
      if (selectChains remaining evidence.chains).isEmpty then .refuse else
        .reuse ⟨evidence.seen.map f, (selectChains remaining evidence.chains).map (Chain.map f)⟩ evidence.restartSeen := by
  simp [choose, Evidence.map, same, select_transports]

/-- Chaining two partial extensions appends actual operands in their
original order. It does not put captured syntax back into an evaluator. -/
theorem completion_operands (reached : Carrier) (first second : List TypeTerm) :
    expand ⟨reached.base, reached.bound ++ first⟩ second = expand reached (first ++ second) :=
  PartialApplicationExpansion.expand_associative reached first second

end Mettapedia.Languages.MeTTa.PeTTa.MainlineCaptureEvidence
