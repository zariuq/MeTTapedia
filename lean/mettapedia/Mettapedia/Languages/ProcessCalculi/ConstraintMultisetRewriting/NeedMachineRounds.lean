module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachineSelection

/-!
# Settled rounds of the selected Need rules

A round starts with one source instruction. If it begins a heap edit, a
strictly decreasing sequence of ordinary copy and commit rules settles
it before the next round. Internal copy work has no source clock tick.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachine

open NeedControl
open Mettapedia.Machines.BranchLocalNeed
open CallTimeChoice (Program)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)

def Enumerates (atoms : List Row) (world : World) : Prop :=
  (atoms : Multiset Row) = labels label world.present

theorem Enumerates.reads {atoms : List Row} {world : World}
    (enumerates : Enumerates atoms world) : ReadsAtoms atoms world := by
  intro atom
  have same : atom ∈ (atoms : Multiset Row) ↔ atom ∈ labels label world.present := by rw [enumerates]
  simpa [Has, labels, Multiset.mem_map] using same

theorem exists_enumeration (world : World) : ∃ atoms, Enumerates atoms world := by
  exact Quot.exists_rep (labels label world.present)

/-- A selected edge is an actual ordinary firing of the rule generated
from a complete enumeration of this very state's atoms. -/
def SelectedEdge (program : Program) (before after : World) : Prop :=
  ∃ atoms rule, Enumerates atoms before ∧ ruleAt program atoms = some rule ∧
    Catalogue program rule ∧ Step action label rule before after

theorem SelectedEdge.executes {program : Program} {before after : World}
    (edge : SelectedEdge program before after) : Executes program before after := by
  obtain ⟨_, rule, _, _, allowed, fired⟩ := edge
  exact ⟨rule, allowed, fired⟩

theorem Witness.waiting_progress {program : Program} {world : World}
    (w : Witness program world) (pending : w.copyRank ≠ 0) :
    ∃ after, SelectedEdge program world after := by
  cases w with
  | running => exact False.elim (pending rfl)
  | waiting job stores intent source operation resume rank waiting =>
    obtain ⟨atoms, enumerates⟩ := exists_enumeration world
    obtain ⟨rule, after, selected, allowed, fired⟩ := waiting.ruleAt_exists enumerates.reads
    exact ⟨after, atoms, rule, enumerates, selected, allowed, fired⟩

theorem Witness.running_progress {program : Program} {world : World}
    (w : Witness program world) (ready : w.copyRank = 0)
    {target : CallTimeChoiceInstructions.Control}
    (instruction : CallTimeChoiceInstructions.Instruction program w.decode target) :
    ∃ after, SelectedEdge program world after := by
  cases w with
  | waiting => simp [Witness.copyRank] at ready
  | running next stores control running =>
    obtain ⟨atoms, enumerates⟩ := exists_enumeration world
    cases selected : ruleAt program atoms with
    | none =>
      have chosen : selectForModel program stores control = none := by
        simpa [running.ruleAt_eq enumerates.reads] using selected
      have rejected := no_selection_next_none chosen
      have accepted := CallTimeChoiceInstructions.next_complete instruction
      change CallTimeChoiceInstructions.next program (control.decode stores) = some target at accepted
      rw [rejected] at accepted
      cases accepted
    | some rule =>
      obtain ⟨allowed, after, fired⟩ := running.ruleAt_exists enumerates.reads selected
      exact ⟨after, atoms, rule, enumerates, selected, allowed, fired⟩

/-- Only still-pending states may take an administrative edge. -/
def CopyEdge (program : Program) (before after : World) : Prop :=
  ∃ w : Witness program before, w.copyRank ≠ 0 ∧ SelectedEdge program before after

abbrev Settling (program : Program) := Relation.ReflTransGen (CopyEdge program)

structure ReadyState (program : Program) where
  world : World
  witness : Witness program world
  ready : witness.copyRank = 0

def ReadyState.decode {program : Program} (state : ReadyState program) := state.witness.decode

/-- A visible tick spans one selected firing and all of its internal work.
No path ending at an unpublished partial copy is a completed tick. -/
def Round {program : Program} (before after : ReadyState program) : Prop :=
  ∃ middle, SelectedEdge program before.world middle ∧ Settling program middle after.world

theorem Settling.preserves {program : Program} {before after : World}
    (path : Settling program before after) (w : Witness program before) :
    ∃ target : Witness program after, target.decode = w.decode := by
  induction path with
  | refl => exact ⟨w, rfl⟩
  | tail previous edge ih =>
    obtain ⟨middle, decoded⟩ := ih
    obtain ⟨pending, notReady, fired⟩ := edge
    obtain ⟨target, progress⟩ := pending.step fired.executes
    rcases progress with ⟨ready, _⟩ | ⟨same, _⟩
    · exact False.elim (notReady ready)
    · exact ⟨target, same.trans ((pending.unique middle).1.trans decoded)⟩

private theorem settleFromRank (program : Program) (rank : Nat) :
    ∀ {world}, ∀ w : Witness program world, w.copyRank = rank →
      ∃ ready : ReadyState program, Settling program world ready.world ∧ ready.decode = w.decode := by
  induction rank using Nat.strong_induction_on with
  | ind rank ih =>
    intro world w size
    by_cases ready : w.copyRank = 0
    · exact ⟨⟨world, w, ready⟩, .refl, rfl⟩
    · obtain ⟨middle, fired⟩ := w.waiting_progress ready
      obtain ⟨target, progress⟩ := w.step fired.executes
      rcases progress with ⟨impossible, _⟩ | ⟨same, decreases⟩
      · exact False.elim (ready impossible)
      · obtain ⟨finish, path, decoded⟩ := ih target.copyRank (size ▸ decreases) target rfl
        exact ⟨finish, path.head ⟨w, ready, fired⟩, decoded.trans same⟩

theorem Witness.settles {program : Program} {world : World} (w : Witness program world) :
    ∃ ready : ReadyState program, Settling program world ready.world ∧ ready.decode = w.decode :=
  settleFromRank program w.copyRank w rfl

theorem Round.reflect {program : Program} {before after : ReadyState program}
    (round : Round before after) :
    CallTimeChoiceInstructions.Instruction program before.decode after.decode := by
  obtain ⟨middle, fired, path⟩ := round
  obtain ⟨pending, progress⟩ := before.witness.step fired.executes
  rcases progress with ⟨_, instruction⟩ | ⟨_, decreases⟩
  · obtain ⟨target, preserved⟩ := path.preserves pending
    change CallTimeChoiceInstructions.Instruction program before.witness.decode after.witness.decode
    rw [(target.unique after.witness).1.symm, preserved]
    exact instruction
  · rw [before.ready] at decreases
    exact False.elim (Nat.not_lt_zero _ decreases)

theorem ReadyState.realize {program : Program} (before : ReadyState program)
    {after : CallTimeChoiceInstructions.Control}
    (instruction : CallTimeChoiceInstructions.Instruction program before.decode after) :
    ∃ next : ReadyState program, Round before next ∧ next.decode = after := by
  obtain ⟨middle, fired⟩ := before.witness.running_progress before.ready instruction
  obtain ⟨pending, progress⟩ := before.witness.step fired.executes
  rcases progress with ⟨_, actual⟩ | ⟨_, decreases⟩
  · have same := Option.some.inj
      ((CallTimeChoiceInstructions.next_complete actual).symm.trans
        (CallTimeChoiceInstructions.next_complete instruction))
    obtain ⟨next, path, decoded⟩ := pending.settles
    exact ⟨next, ⟨middle, fired, path⟩, decoded.trans same⟩
  · rw [before.ready] at decreases
    exact False.elim (Nat.not_lt_zero _ decreases)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachine
