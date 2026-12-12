module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveCollectionBoundaries
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressedBirths

/-!
# Whole schedules crossing the root boundary

The third action can export its member only after the first enters.
The other export is independent under an untouched live permit, but
not when its writer asks for the disappearing root. Competing exports
may also agree on a currently free address without being independent.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveCollectionBoundaryControls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication RuleDomains.Interchange RuleDomains.ClosedValues
open OuterCollectionMovement LiveCollectionBoundaries LiveAddressed StrategyReads

def copper := Pattern.apply "c" []
def silver := Pattern.apply "s" []
def license := Pattern.apply "p" []
def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def chest (xs : List Pattern) : Pattern := .apply "" [bag xs]
def carry (p : Pattern) := some p
def grant (_ _ _ : Pattern) := true

def accept := receivingRules copper carry grant .member
def exportCopper := departingRules carry grant (.member copper)
def exportSilver := departingRules carry grant (.member silver)
def rules : Rules Unit := {clauses := accept.clauses ∪ (exportCopper.clauses ∪ exportSilver.clauses)}

def inCopper : Arrival := ⟨copper,bag [copper]⟩
def fromBag (value : Pattern) : Departure := ⟨⟨.slot 0,value,bag []⟩,value⟩
def shelf := (CollectionWire.resolve (chest []) [0]).getD []

def leftPort : Address Nat := (2,shelf)
def rightPort : Address Nat := (3,shelf)

def entry : Store Nat := ⟨{0,2,3,6},fun id => wire (match id with
  | 0 => copper
  | 2 => chest []
  | 3 => chest [silver]
  | _ => license)⟩

abbrev Action := Fin 3
def start : Checked.World Action := ⟨[],entry,[]⟩

inductive Profile where | independent | livePermit | sameOutput | reusedRoot
  deriving DecidableEq

def policy : TracedFiringPolicy.Strategy Nat Unit where
  config := .pure ()
  descend := fun _ _ _ _ => .pure true
  contracts := fun _ _ _ => .pure true

def checkRoot (root : Nat) (_ : Write Nat) : Q Nat Bool :=
  map (·.isSome) (TracedFiringPolicy.full (root,[]))

def enter : Checked.Item rules Unit :=
  receiveItem 0 leftPort (by decide +kernel) copper carry grant .member (arr:=inCopper)
    (value:=copper) (before:=bag []) (by decide_cbv) (fun _ h => Or.inl h) policy (fun _ => .pure true)

def leaveA (kind : Profile) : Checked.Item rules Unit :=
  departItem leftPort (if kind = .reusedRoot then 0 else 5) (by cases kind <;> decide +kernel)
    carry grant (.member copper) (before:=bag [copper])
    (out:=fromBag copper) (by decide_cbv) (fun _ h => Or.inr (Or.inl h)) policy (fun _ => .pure true)

def leaveB (kind : Profile) : Checked.Item rules Unit :=
  departItem rightPort (if kind = .sameOutput then 5 else 4) (by cases kind <;> decide +kernel)
    carry grant (.member silver) (before:=bag [silver])
    (out:=fromBag silver) (by decide_cbv) (fun _ h => Or.inr (Or.inr h)) policy
    (checkRoot (if kind = .livePermit then 0 else 6))

def choices (kind : Profile) (i : Action) : Checked.Item rules Unit :=
  match i.1 with
  | 0 => enter
  | 1 => leaveB kind
  | _ => leaveA kind

def run (kind : Profile) := JointRound.run (Checked.perform (choices kind)) start

def base : List Action := [0,1,2]
def leftOrder : List Action := [1,0,2]
def rightOrder : List Action := [0,2,1]
def impossible : List Action := [2,0,1]

private theorem first_exchange :
    Checked.prefixOracle (choices .independent) start [] 0 1 = true := by decide +kernel

private theorem not_yet_exchange :
    Checked.prefixOracle (choices .independent) start [] 1 2 = false := by decide +kernel

private theorem later_exchange :
    Checked.prefixOracle (choices .independent) start [0] 1 2 = true := by decide +kernel

theorem check_depends_on_actual_prefix :
    Checked.prefixOracle (choices .independent) start [] 0 1 = true ∧
    Checked.prefixOracle (choices .independent) start [] 1 2 = false ∧
    Checked.prefixOracle (choices .independent) start [0] 1 2 = true :=
  ⟨first_exchange,not_yet_exchange,later_exchange⟩

private theorem adjacent_at_entry : PrefixExchange.Edge
    (Checked.prefixOracle (choices .independent) start) [] base leftOrder :=
  .here [] 0 1 [2] check_depends_on_actual_prefix.1

private theorem adjacent_after_enter : PrefixExchange.Edge
    (Checked.prefixOracle (choices .independent) start) [] base rightOrder :=
  .next [] 0 (.here [0] 1 2 [] check_depends_on_actual_prefix.2.2)

local instance : DecidableEq Tree := Ground.structuralEq

def closedResult (world : Checked.World Action) :=
  (world.storage.read (0,[])).isNone &&
    decide (world.storage.read (4,[]) = some (wire silver)) &&
    decide (world.storage.read (5,[]) = some (wire copper)) &&
    decide (world.storage.read leftPort = some (wire (bag []))) &&
    decide (world.storage.read rightPort = some (wire (bag [])))

def readout (world : Checked.World Action) : Bool × List Action :=
  (closedResult world,world.log.map Prod.fst)

private theorem base_observation :
    (run .independent base).map readout = some (true,[2,1,0]) := by decide +kernel

private theorem left_observation :
    (run .independent leftOrder).map readout = some (true,[2,0,1]) := by decide +kernel

private theorem impossible_refuses : (run .independent impossible).isNone = true := by decide +kernel

theorem completed_orders_and_ordered_log :
    (run .independent base).map readout = some (true,[2,1,0]) ∧
    (run .independent leftOrder).map readout = some (true,[2,0,1]) ∧
    (run .independent impossible).isNone :=
  ⟨base_observation,left_observation,impossible_refuses⟩

theorem three_successful_words_have_one_class :
    (Checked.classFrontier (choices .independent) start ({base,leftOrder,rightOrder} : Finset _)).card = 1 := by
  have left := (Checked.representative_exact (choices .independent) start base leftOrder).mpr (.single adjacent_at_entry)
  have right := (Checked.representative_exact (choices .independent) start base rightOrder).mpr (.single adjacent_after_enter)
  simp [Checked.classFrontier,← left,← right]

theorem impossible_word_cannot_share_the_class :
    Checked.representative (choices .independent) start base ≠
      Checked.representative (choices .independent) start impossible := by
  intro same
  have first := Checked.representative_observation (choices .independent) start base
  have other := Checked.representative_observation (choices .independent) start impossible
  rw [← same] at other
  have joined := first.symm.trans other
  have refuses : run .independent impossible = none := Option.isNone_iff_eq_none.mp impossible_refuses
  have success := completed_orders_and_ordered_log.1
  cases h : run .independent base
  · rw [h] at success; cases success
  · change ((run .independent base).map Checked.observation) =
      (run .independent impossible).map Checked.observation at joined
    rw [h,refuses] at joined
    cases joined

theorem disjoint_but_permission_changes :
    enter.plan.edits.all (fun e => (leaveB .livePermit).plan.edits.all
      (fun f => separated e.address f.address)) = true ∧
    Checked.prefixOracle (choices .livePermit) start [] 0 1 = false ∧
    (run .livePermit base).isNone ∧
    (run .livePermit leftOrder).isSome := by decide +kernel

theorem same_output_slot_is_not_independent :
    (run .sameOutput [0,1]).isSome ∧ (run .sameOutput [0,2]).isSome ∧
    Checked.prefixOracle (choices .sameOutput) start [0] 1 2 = false ∧
    (run .sameOutput base).isNone ∧ (run .sameOutput rightOrder).isNone := by decide +kernel

theorem birth_admission_is_stricter_than_slot_freshness :
    Checked.Births.reserve? entry.live (Checked.Births.allocations (choices .independent) base) = true ∧
    (run .reusedRoot base).isSome ∧
    Checked.Births.reserve? entry.live (Checked.Births.allocations (choices .reusedRoot) base) = false := by
  decide +kernel

theorem qualified_class_has_a_real_birth_safe_representative :
    ∃ original chosen,
      Checked.Births.HistoricalRun (choices .independent) entry.live start base original ∧
      Checked.Births.HistoricalRun (choices .independent) entry.live start
        (Checked.representative (choices .independent) start base) chosen ∧
      Checked.observation original = Checked.observation chosen := by
  cases h : run .independent base with
  | none =>
    have accepted := base_observation
    rw [h] at accepted
    cases accepted
  | some original =>
    have issued := (Checked.run_exact ..).mp h
    have history : Checked.Births.HistoricalRun (choices .independent) entry.live start base original :=
      ⟨issued,fun _ member => member,(Checked.Births.reserve_exact ..).mp birth_admission_is_stricter_than_slot_freshness.1⟩
    obtain ⟨chosen,retained,_,observed⟩ := Checked.Births.representative_history (choices .independent) history
    exact ⟨original,chosen,history,retained,observed⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveCollectionBoundaryControls
