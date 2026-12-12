module

public import Mettapedia.Machines.TIsa.StoreInstructions.FiringPremiseTape
public import Mettapedia.Machines.TIsa.Derivation.FirstOrderTerms

/-!
# Recover the ground matcher from the symbolic resolver

The ground path collects bindings incrementally. The
symbolic path collects equations and resolves them once.
For a given sequence of occurrence choices the two have
the same success criterion; their produced ground terms
agree whenever the ground path can instantiate them.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.GroundSpecialization

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Derivation.FirstOrderTerms (Bindings Denotes extend instantiate)
open FiringPremiseTape (Entry)

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

abbrev Offer (σ : LPSignature) := Term σ × GroundTerm σ

def equations (ports : List (Offer σ)) : List (Term σ × Term σ) :=
  ports.map fun (pattern, label) => (pattern, label.toTerm)

def matchPorts (θ : Bindings σ) : List (Offer σ) → Option (Bindings σ)
  | [] => some θ
  | (pattern, label) :: rest => (extend θ pattern label).bind fun next => matchPorts next rest

theorem port_models (θ : Bindings σ) (assignment : Subst σ) (ports : List (Offer σ)) :
    (∃ picked, matchPorts θ ports = some picked ∧ Denotes picked assignment) ↔
      Denotes θ assignment ∧ Unifies assignment (equations ports) := by
  induction ports generalizing θ with
  | nil =>
    constructor
    · rintro ⟨picked, read, represents⟩
      obtain rfl := Option.some.inj read
      exact ⟨represents, fun _ impossible => (List.not_mem_nil impossible).elim⟩
    · rintro ⟨represents, _⟩
      exact ⟨θ, rfl, represents⟩
  | cons offer rest ih =>
    obtain ⟨pattern, label⟩ := offer
    have extended :
        (∃ next, extend θ pattern label = some next ∧ Denotes next assignment) ↔
          Denotes θ assignment ∧ assignment.applyTerm pattern = label.toTerm :=
      (Derivation.FirstOrderTerms.semantics (σ := σ)).extend_iff θ pattern label assignment
    have fixed := FirstOrder.ground_fixed assignment label.toTerm (GroundTerm.toTerm_isGround label)
    constructor
    · rintro ⟨picked, matched, denotesPicked⟩
      obtain ⟨next, hit, continued⟩ := Option.bind_eq_some_iff.mp matched
      obtain ⟨denotesNext, solvesTail⟩ := (ih next).mp ⟨picked, continued, denotesPicked⟩
      obtain ⟨represents, solved⟩ := extended.mp ⟨next, hit, denotesNext⟩
      refine ⟨represents, fun pair inside => ?_⟩
      change pair ∈ (pattern, label.toTerm) :: equations rest at inside
      rcases List.mem_cons.mp inside with rfl | later
      · exact solved.trans fixed.symm
      · exact solvesTail pair later
    · rintro ⟨represents, solved⟩
      have first := solved (pattern, label.toTerm) List.mem_cons_self
      obtain ⟨next, hit, denotesNext⟩ := extended.mpr ⟨represents, first.trans fixed⟩
      obtain ⟨picked, continued, denotesPicked⟩ := (ih next).mpr ⟨denotesNext,
        fun pair inside => solved pair (List.mem_cons_of_mem _ inside)⟩
      exact ⟨picked, Option.bind_eq_some_iff.mpr ⟨next, hit, continued⟩, denotesPicked⟩

theorem accepted_binding_has_model (θ : Bindings σ) (ports : List (Offer σ)) {picked : Bindings σ}
    (startValid : ∃ assignment, Denotes θ assignment) (matched : matchPorts θ ports = some picked) :
    ∃ assignment, Denotes picked assignment := by
  induction ports generalizing θ with
  | nil =>
    exact (Option.some.inj matched) ▸ startValid
  | cons offer rest ih =>
    obtain ⟨next, hit, continued⟩ := Option.bind_eq_some_iff.mp matched
    have denoted : ∃ assignment, Denotes next assignment :=
      (Derivation.FirstOrderTerms.semantics (σ := σ)).extend_inhabited
        θ offer.1 offer.2 next hit
    exact ih next denoted continued

theorem same_decision (ports : List (Offer σ)) :
    (matchPorts [] ports).isSome = (unifyTotal (equations ports)).isSome := by
  cases matched : matchPorts [] ports with
  | none =>
    cases solved : unifyTotal (equations ports) with
    | none => rfl
    | some assignment =>
      obtain ⟨picked, found, _⟩ := (port_models [] assignment ports).mpr
        ⟨fun _ _ absent => (List.not_mem_nil absent).elim, unifyTotal_sound _ _ solved⟩
      rw [matched] at found
      cases found
  | some picked =>
    obtain ⟨assignment, represents⟩ :=
      accepted_binding_has_model [] ports ⟨Subst.id σ, fun _ _ absent => (List.not_mem_nil absent).elim⟩ matched
    have solves := ((port_models [] assignment ports).mp ⟨picked, matched, represents⟩).2
    obtain ⟨principal, read⟩ := unifyTotal_complete ⟨assignment, solves⟩
    rw [read]
    rfl

/-- The decoded successful symbolic leaf agrees with the old
    ground publication, not just with its admission bit. -/
theorem output_agrees (ports : List (Offer σ)) {picked : Bindings σ} {answer : Subst σ}
    (matched : matchPorts [] ports = some picked) (resolved : unifyTotal (equations ports) = some answer)
    (template : Term σ) (made : GroundTerm σ) (materialized : instantiate picked template = some made) :
    answer.applyTerm template = made.toTerm := by
  obtain ⟨other, matching, represents⟩ := (port_models [] answer ports).mpr
    ⟨fun _ _ absent => (List.not_mem_nil absent).elim, unifyTotal_sound _ _ resolved⟩
  have same : other = picked := Option.some.inj (matching.symm.trans matched)
  exact Derivation.FirstOrderTerms.instantiate_sound picked answer (same ▸ represents) template made materialized

theorem symbolic_test_recovers_ground (ports : List (Offer σ)) (facts : SymbolicExecution.Equations σ)
    (entry : Entry σ) (ordered : entry.bindings.problem facts = equations ports) :
    (SymbolicExecution.resolve facts entry).isSome = (matchPorts [] ports).isSome := by
  rw [SymbolicExecution.resolve_exact, ordered, Option.isSome_map, same_decision]

namespace Examples

abbrev signature : LPSignature where
  vars := ℕ
  constants := Bool
  relationSymbols := Empty
  relationArity := nofun
  functionSymbols := Empty
  functionArity := nofun

def two (other : Bool) : List (Offer signature) :=
  [(.var 1, .const false), (.var 1, .const other)]

theorem a_repeated_ground_value_resolves :
    (unifyTotal (equations (two false))).isSome = true := by
  rw [← same_decision (σ := signature) (two false)]
  decide +kernel

theorem conflicting_ground_values_fail_the_same_match :
    (unifyTotal (equations (two true))).isSome = false := by
  rw [← same_decision (σ := signature) (two true)]
  decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.GroundSpecialization
