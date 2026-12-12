module

public import Mettapedia.Machines.CellHeapPackedCheckpoints
public import Mettapedia.Machines.CellHeapReportedExecution

/-!
# Executing after collection, including saved-only aliases

The ordinary control trace uses exactly the same relation after a minor or
major collection. The reference state is restricted to the kept domain and
relocated, including its saved environments. The example makes the old
middle alias disappear from the current graph by compression; its saved
payload is the only reason that its address must be kept.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapCollectedExecution

open OrderedCellHeap CellHeapTrail CellHeapControlState CellHeapEnvironment CellHeapEnvSteps
open FiniteBindingEnvironment (EnvironmentMachine FiniteEnv)
open CellHeapPacking CellHeapCollection CellHeapReachability CellHeapPackedCheckpoints
open CellHeapReportedExecution RememberedSetTrace
open Mettapedia.GSLT.Contracts

variable {Label : Type}

theorem collect_then_execute (mode : Mode) (state : Generations (TermNode Label))
    (roots : Roots) (env : EnvironmentMachine (TermNode Label)) (related : Matches state.machine env)
    (barrier : state.valid TermNode.children) (live : ReferencesLive state.machine.heap)
    (rootLive : ∀ cell, roots.all TermNode.children state.machine cell → cell < state.machine.heap.top)
    (commands : List (Command (TermNode Label))) (demand : OccurrenceObservers.Demand) :
    let next := collect mode state roots
    let reference := restrict_machine env next.retained TermNode.relocate
    (run heapStep next.state.machine commands).map (fun output => OccurrenceObservers.observe demand output.2) =
      (run mapStep reference commands).map (fun output => OccurrenceObservers.observe demand output.2) :=
  at_every_demand (collection_preserves_matches mode state roots env related barrier live rootLive) commands demand

namespace Examples

abbrev Node := TermNode Nat

def emptyHeapMachine : Machine Node := ⟨Heap.empty, []⟩
def emptyMapMachine : EnvironmentMachine Node := ⟨[], []⟩

theorem initial_exact : Matches emptyHeapMachine emptyMapMachine := by
  have ordered : Backwards emptyHeapMachine.heap := by intro source target edge; cases edge
  refine ⟨⟨ordered, snapshot_represents ordered⟩, rfl, .nil, ?_, ?_⟩
  · intro _ present; cases present
  · intro _; exact .none

def operations : List (Command Node) :=
  [.edit .allocate, .edit .allocate, .edit .allocate, .edit .allocate,
    .edit (.identify 1 2), .edit (.identify 0 1), .enter, .edit (.compress 2)]

def heapBeforeChoice : Heap Node :=
  Heap.empty.allocate.allocate.allocate.allocate |>.write 2 (.alias 1) |>.write 1 (.alias 0)

def compressed : Machine Node := (Machine.mk heapBeforeChoice []).push.compress 2
def substitution : FiniteEnv Node := [.openClass 0, .openClass 0, .openClass 0, .openClass 3]
def mapWithChoice : EnvironmentMachine Node := ⟨substitution, [substitution]⟩

theorem compared : Matches compressed mapWithChoice := by
  have paired := run_simulates initial_exact operations
  change Option.Rel RunRelated (some (compressed, List.replicate 8 []))
    (some (mapWithChoice, List.replicate 8 [])) at paired
  cases paired with
  | some reached => exact reached.1

def collecting : Generations Node := ⟨compressed, 0, ∅⟩
def roots : Roots := ⟨[], [], [2]⟩

private theorem all_allocated : ∀ slot, roots.all TermNode.children compressed slot → slot < compressed.heap.top := by
  intro slot root
  change slot ∈ [2] ∨ slot ∈ [2, 1] at root
  change slot < 4
  simp at root
  omega

private theorem aliases_live : ReferencesLive compressed.heap := by
  intro source child edge
  obtain ⟨cell, found, member⟩ := edge
  cases cell with
  | free => cases member
  | «alias» target =>
    have same : child = target := List.mem_singleton.mp member
    subst child
    exact backwards_live compared.current.1 source target found
  | value term =>
    have within := compressed.heap.read_bound found
    change source < 4 at within
    have positions : source = 0 ∨ source = 1 ∨ source = 2 ∨ source = 3 := by omega
    rcases positions with rfl | rfl | rfl | rfl <;> cases found

private theorem initially_young : collecting.valid TermNode.children :=
  fun source _ _ old => (Nat.not_lt_zero source old).elim

/-- The middle alias is absent from the current rooted component, but undo
still needs it. The provenance is an actual compression trail entry. -/
theorem old_alias_target_is_kept_only_by_rollback :
    1 ∈ Mode.major.retained collecting roots ∧
      ¬fullSurvivor (graph TermNode.children compressed.heap) roots.current 1 := by
  constructor
  · have inTrail : ((2, .alias 1) : Nat × Cell Node) ∈ trail compressed.choices := by
      change ((2, .alias 1) : Nat × Cell Node) ∈ [(2, .alias 1)]
      exact List.mem_cons_self
    have root := saved_payload_reference_is_a_root roots TermNode.children compressed inTrail List.mem_cons_self
    exact Mode.major.reachable_kept collecting roots initially_young (all_allocated 1 root) ⟨1, root, .refl _⟩
  · rintro ⟨source, fromRoot, reached⟩
    change source ∈ [2] at fromRoot
    obtain rfl := List.mem_singleton.mp fromRoot
    cases reached with
    | step edge tail =>
      obtain ⟨cell, stored, follows⟩ := edge
      have now : compressed.heap.read 2 = some (.alias 0) := rfl
      rw [now] at stored
      obtain rfl := (Option.some.inj stored).symm
      obtain rfl := List.mem_singleton.mp follows
      cases tail with
      | step invalid _ =>
        obtain ⟨cell, stored, follows⟩ := invalid
        have vacant : compressed.heap.read 0 = some .free := rfl
        rw [vacant] at stored
        obtain rfl := (Option.some.inj stored).symm
        exact List.not_mem_nil follows

theorem major_then_rollback_and_read :
    let next := collect .major collecting roots
    let reference := restrict_machine mapWithChoice next.retained TermNode.relocate
    let program := [.backtrack 0, .read [rank next.retained 2, rank next.retained 2]]
    (run heapStep next.state.machine program).map Prod.snd = (run mapStep reference program).map Prod.snd :=
  traces_identical (collection_preserves_matches .major collecting roots mapWithChoice compared initially_young
    aliases_live all_allocated) _

end Examples

#print axioms collect_then_execute
#print axioms Examples.old_alias_target_is_kept_only_by_rollback
#print axioms Examples.major_then_rollback_and_read

end Mettapedia.Machines.CellHeapCollectedExecution
