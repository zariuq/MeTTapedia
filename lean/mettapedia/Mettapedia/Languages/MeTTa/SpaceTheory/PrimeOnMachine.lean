module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransform
public import Mettapedia.Machines.TIsa.Derivation.Conditions.GroundAtomFiring
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

/-!
# Prime's selected rules on the shared conditions machine

The control and its local heap reads select a rule from the current
store. The common search machine matches and publishes that rule.
An open copy is settled by further firings of the same machine.
Nothing in the machine states carries a source derivation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnMachine

open Mettapedia.Languages.ProcessCalculi
open ConstraintMultisetRewriting
open ConstraintMultisetRewriting.NeedMachine
open MeTTaCalculus.OccurrenceCommits (labels)
open Mettapedia.Machines
open BranchLocalNeed.CallTimeChoice (Program Store Comp Val)
open TIsa.Derivation.Conditions (Fires)
open TIsa.Derivation.Conditions.GroundAtomFiring (matcher answers program)
open TIsa.Derivation.Conditions.FiringSequence (selectPublication selectPublication_sound selectPublication_complete)
open TIsa.Derivation.Conditions.FiringSchedule (Publication event)
open Mettapedia.GSLT
open Contracts.OccurrenceExecution
open Contracts.OccurrenceObservers (Demand)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

abbrev State := { s : TIsa.Derivation.Store Row // s.WellFormed }

def State.atoms (state : State) : List Row := state.val.occurrences.map Prod.snd

def Represents (world : World) (state : State) : Prop := Enumerates state.atoms world

def isWaiting : Row → Bool
  | .waiting .. => true
  | _ => false

def waiting (state : State) : Bool := state.atoms.any isWaiting

def Firing (p : Program) (before after : State) : Prop :=
  ∃ rule, ruleAt p before.atoms = some rule ∧
    Fires (matcher Row) (answers Row) (program rule) before.val after.val

/-- Request one publication using the shared search cursor. Fuel exhaustion
returns no publication and is not a completed Prime report. -/
def runFiring? (p : Program) (fuel skip : Nat) (before : TIsa.Derivation.Store Row) :
    Option (TIsa.Derivation.Store Row) :=
  (ruleAt p (before.occurrences.map Prod.snd)).bind fun rule =>
    (selectPublication (matcher Row) (answers Row) (program rule) fuel (fun _ => true) skip before).map
      Publication.after

theorem firing_iff_executable (p : Program) (before after : State) :
    Firing p before after ↔ ∃ fuel skip, runFiring? p fuel skip before.val = some after.val := by
  constructor
  · rintro ⟨rule, selected, fired⟩
    obtain ⟨⟨used, chosen⟩, member, out⟩ := (TIsa.Derivation.Conditions.fires_iff _ _ _ _ _).mp fired
    obtain ⟨skip, fuel, enough⟩ :=
      selectPublication_complete (matcher Row) (answers Row) (program rule) (fun _ => true) member rfl
    refine ⟨fuel, skip, ?_⟩
    change ruleAt p (before.val.occurrences.map Prod.snd) = some rule at selected
    simp only [runFiring?, selected, Option.bind_some, enough fuel (Nat.le_refl _), Option.map_some]
    exact congrArg some out.symm
  · rintro ⟨fuel, skip, ran⟩
    obtain ⟨rule, selected, publication⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨written, wrote, published⟩ := Option.map_eq_some_iff.mp publication
    have firing := (selectPublication_sound (matcher Row) (answers Row) (program rule)
      fuel (fun _ => true) skip wrote).2.1
    exact ⟨rule, selected, published ▸ firing⟩

def Copy (p : Program) (before after : State) : Prop :=
  waiting before = true ∧ Firing p before after

abbrev CopyPath (p : Program) := Relation.ReflTransGen (Copy p)

def Round (p : Program) (before after : State) : Prop :=
  waiting before = false ∧ waiting after = false ∧
    ∃ middle, Firing p before middle ∧ CopyPath p middle after

def theory (p : Program) : GSLT := equalityGSLT State (Round p)

theorem waiting_iff {p : Program} {world : World} {state : State}
    (view : Represents world state) (w : Witness p world) :
    waiting state = true ↔ w.copyRank ≠ 0 := by
  cases w with
  | running next stores control ready =>
    constructor
    · intro pending
      obtain ⟨atom, here, kind⟩ := List.any_eq_true.mp pending
      cases atom with
      | heap | control => cases kind
      | waiting job plan =>
        have impossible := controller_unique ready.single ready.active (view.reads _ |>.mp here) rfl rfl
        cases impossible
    · intro impossible
      exact False.elim (impossible rfl)
  | waiting job stores intent source operation resume rank pending =>
    constructor
    · intro _
      simp [Witness.copyRank]
    · intro _
      exact List.any_eq_true.mpr ⟨_, (view.reads _).mpr pending.waiting, rfl⟩

theorem waiting_false {p : Program} {world : World} {state : State}
    (view : Represents world state) (w : Witness p world) :
    waiting state = false ↔ w.copyRank = 0 := by
  exact Bool.eq_false_iff.trans ((not_congr (waiting_iff view w)).trans not_not)

theorem realize_firing {p : Program} {world next : World} {state : State}
    (w : Witness p world) (view : Represents world state) (fired : SelectedEdge p world next) :
    ∃ after, Firing p state after ∧ Represents next after := by
  obtain ⟨atoms, rule, enumerates, selected, _, picked, valid, rfl⟩ := fired
  have chosen := (w.ruleAt_agrees view.reads enumerates.reads).trans selected
  have reads : state.val.values = labels label world.present := view
  have allowed := ConstraintMultisetRewriting.GroundAtomEffects.admits_of_valid valid
  have published := ConstraintMultisetRewriting.GroundAtomEffects.output_of_valid valid
  obtain ⟨after, fires, wf, out⟩ :=
    (TIsa.Derivation.Conditions.GroundAtomFiring.fires_exact (rule := rule) state.property _).mpr
      ⟨reads.symm ▸ allowed, published.trans (congrArg (ConstraintMultisetRewriting.GroundAtomEffects.output rule) reads.symm)⟩
  exact ⟨⟨after, wf⟩, ⟨rule, chosen, fires⟩, out⟩

theorem reflect_firing {p : Program} {world : World} {state after : State}
    (w : Witness p world) (view : Represents world state) (fired : Firing p state after) :
    ∃ next, SelectedEdge p world next ∧ Represents next after := by
  obtain ⟨rule, selected, fired⟩ := fired
  have reads : state.val.values = labels label world.present := view
  have valid : action.Consistent world.equations := by
    cases w with
    | running _ _ _ ready => exact ready.consistent
    | waiting _ _ _ _ _ _ _ pending => exact pending.consistent
  have allowed : Catalogue p rule := by
    cases w with
    | running _ _ _ ready => exact (ready.ruleAt_exists view.reads selected).1
    | waiting _ _ _ _ _ _ _ pending =>
      obtain ⟨_, _, chosen, member, _⟩ := pending.ruleAt_exists view.reads
      exact Option.some.inj (chosen.symm.trans selected) ▸ member
  obtain ⟨admitted, output⟩ :=
    (TIsa.Derivation.Conditions.GroundAtomFiring.fires_exact (rule := rule) state.property after.val.values).mp
      ⟨after.val, fired, after.property, rfl⟩
  rw [reads] at admitted output
  obtain ⟨next, step, same⟩ :=
    (ConstraintMultisetRewriting.GroundAtomEffects.step_exists_iff label world rule valid
      (fun used atom => ConstraintMultisetRewriting.IndexedOccurrences.supply used atom) after.val.values).mpr
      ⟨admitted, output⟩
  exact ⟨next, ⟨_, rule, view, selected, allowed, step⟩, same.symm⟩

theorem realize_copy {p : Program} {world next : World} {state : State}
    (path : Settling p world next) (view : Represents world state) :
    ∃ after, CopyPath p state after ∧ Represents next after := by
  induction path with
  | refl => exact ⟨state, .refl, view⟩
  | tail previous edge ih =>
    obtain ⟨middle, ran, shows⟩ := ih
    obtain ⟨w, pending, fired⟩ := edge
    obtain ⟨after, step, repr⟩ := realize_firing w shows fired
    exact ⟨after, ran.tail ⟨(waiting_iff shows w).mpr pending, step⟩, repr⟩

theorem reflect_copy {p : Program} {world : World} {state after : State}
    (path : CopyPath p state after) (w : Witness p world) (view : Represents world state) :
    ∃ next, ∃ _target : Witness p next, Settling p world next ∧ Represents next after := by
  induction path with
  | refl => exact ⟨world, w, .refl, view⟩
  | tail previous edge ih =>
    obtain ⟨middle, pending, ran, shows⟩ := ih
    obtain ⟨next, fired, repr⟩ := reflect_firing pending shows edge.2
    obtain ⟨target, _⟩ := pending.step fired.executes
    exact ⟨next, target, ran.tail ⟨pending, (waiting_iff shows pending).mp edge.1, fired⟩, repr⟩

theorem realize_round {p : Program} {world next : ReadyState p} {state : State}
    (round : NeedMachine.Round world next) (view : Represents world.world state) :
    ∃ after, Round p state after ∧ Represents next.world after := by
  obtain ⟨middle, fired, copies⟩ := round
  obtain ⟨mid, step, repr⟩ := realize_firing world.witness view fired
  obtain ⟨after, copied, answer⟩ := realize_copy copies repr
  exact ⟨after, ⟨(waiting_false view world.witness).mpr world.ready,
    (waiting_false answer next.witness).mpr next.ready, mid, step, copied⟩, answer⟩

theorem reflect_round {p : Program} {world : ReadyState p} {state after : State}
    (round : Round p state after) (view : Represents world.world state) :
    ∃ next : ReadyState p, NeedMachine.Round world next ∧ Represents next.world after := by
  obtain ⟨_, settled, mid, fired, copied⟩ := round
  obtain ⟨middle, step, repr⟩ := reflect_firing world.witness view fired
  obtain ⟨pending, _⟩ := world.witness.step step.executes
  obtain ⟨finish, target, copies, shown⟩ := reflect_copy copied pending repr
  exact ⟨⟨finish, target, (waiting_false shown target).mp settled⟩, ⟨middle, step, copies⟩, shown⟩

theorem decode_of_representation {p : Program} {first second : ReadyState p} {state : State}
    (left : Represents first.world state) (right : Represents second.world state) :
    first.decode = second.decode := by
  rcases first with ⟨world, one, firstReady⟩
  rcases second with ⟨other, two, secondReady⟩
  cases one with
  | waiting => simp [Witness.copyRank] at firstReady
  | running next stores control ready =>
    cases two with
    | waiting => simp [Witness.copyRank] at secondReady
    | running next' stores' control' ready' =>
      have shared := (right.reads _).mp ((left.reads _).mpr ready.active)
      obtain ⟨rfl, rfl⟩ := Row.control.inj (controller_unique ready'.single shared ready'.active rfl rfl)
      change control.decode stores = control.decode stores'
      apply ConstraintMultisetRewriting.NeedControl.Control.decode_congr
      intro name used
      have model := ready.published name (ready.bounded name used)
      have model' := ready'.published name (ready'.bounded name used)
      have header := Option.some.inj ((left.reads.metadata model.metadata).symm.trans
        (right.reads.metadata model'.metadata))
      have trace : (stores name).trace = (stores' name).trace := congrArg Prod.snd header
      have cells : (stores name).cells = (stores' name).cells := by
        apply List.ext_getElem?
        intro index
        exact (left.reads.cell model.cells index).symm.trans (right.reads.cell model'.cells index)
      generalize stores name = firstStore at cells trace ⊢
      generalize stores' name = secondStore at cells trace ⊢
      cases firstStore
      cases secondStore
      cases cells
      cases trace
      rfl

def Shows {p : Program} (control : BranchLocalNeed.CallTimeChoiceInstructions.Control) (state : State) : Prop :=
  ∃ world : ReadyState p, Represents world.world state ∧ world.decode = control

theorem matchingSteps (p : Program) :
    MatchingSteps (source := PrimeOnTransform.source p) (target := theory p) (Shows (p := p)) := by
  constructor
  · intro before after state shown step
    obtain ⟨world, represents, same⟩ := shown
    have instruction : BranchLocalNeed.CallTimeChoiceInstructions.Instruction p world.decode after := by
      rw [same]
      exact step
    obtain ⟨next, round, decoded⟩ := world.realize instruction
    obtain ⟨finish, ran, result⟩ := realize_round round represents
    exact ⟨finish, ran, next, result, decoded⟩
  · intro control state after shown round
    obtain ⟨world, represents, same⟩ := shown
    obtain ⟨next, stepped, result⟩ := reflect_round round represents
    have instruction := NeedMachine.Round.reflect stepped
    rw [same] at instruction
    exact ⟨next.decode, instruction, next, result, rfl⟩

theorem shows_determined {p : Program} {state : State}
    {first second : BranchLocalNeed.CallTimeChoiceInstructions.Control}
    (one : Shows (p := p) first state) (two : Shows (p := p) second state) : first = second := by
  obtain ⟨left, showsLeft, rfl⟩ := one
  obtain ⟨right, showsRight, rfl⟩ := two
  exact decode_of_representation showsLeft showsRight

def openingOccurrences (store : Store) (control : NeedControl.Control Nat) : List Occurrence :=
  (store.cells.length + 3, .control 1 control) ::
  (0, .heap (.allocated 0)) ::
  (1, .heap (.ready 0)) ::
  (2, .heap (.metadata 0 store.cells.length store.trace)) ::
  List.ofFn (fun i : Fin store.cells.length => (i.val + 3, .heap (.cell 0 i.val store.cells[i.val])))

theorem opening_wellFormed (store : Store) (control : NeedControl.Control Nat) :
    (⟨openingOccurrences store control, store.cells.length + 4⟩ : TIsa.Derivation.Store Row).WellFormed := by
  constructor
  · have ids : (List.ofFn (fun i : Fin store.cells.length => i.val + 3)) =
        List.range' 3 store.cells.length := by
      apply List.ext_getElem
      · simp
      · intro i first last
        simp [Nat.add_comm]
    change ((openingOccurrences store control).map Prod.fst).Nodup
    simp only [openingOccurrences, List.map_cons, List.map_ofFn]
    change ((store.cells.length + 3) :: 0 :: 1 :: 2 ::
      List.ofFn (fun i : Fin store.cells.length => i.val + 3)).Nodup
    rw [ids]
    simp [List.nodup_cons, List.mem_range'_1, List.nodup_range']
    omega
  · intro occurrence member
    change occurrence ∈ openingOccurrences store control at member
    change occurrence.1 < store.cells.length + 4
    simp only [openingOccurrences, List.mem_cons, List.mem_ofFn] at member
    rcases member with rfl | rfl | rfl | rfl | ⟨i, rfl⟩
    all_goals try have bound := i.isLt
    all_goals omega

private theorem opening_present (store : Store) (control : NeedControl.Control Nat) :
    (openingOccurrences store control).toFinset = (initialWorld store control).present := by
  ext occurrence
  simp only [openingOccurrences, List.mem_toFinset, List.mem_cons, List.mem_ofFn, initialWorld,
    initialData, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, NeedSnapshots.mem_encoded]
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(0,.allocated 0), ⟨by simp, Or.inl rfl⟩, rfl⟩
    · exact Or.inr ⟨(1,.ready 0), ⟨by simp, Or.inr (Or.inl rfl)⟩, rfl⟩
    · exact Or.inr ⟨(2,.metadata 0 store.cells.length store.trace), ⟨by simp, Or.inr (Or.inr (Or.inl rfl))⟩, rfl⟩
    · exact Or.inr ⟨(i.val+3,.cell 0 i.val store.cells[i.val]),
        ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))⟩, rfl⟩
  · rintro (rfl | ⟨heap, ⟨notRequest, encoded⟩, rfl⟩)
    · exact Or.inl rfl
    · rcases encoded with rfl | rfl | rfl | rfl | ⟨i,rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact False.elim (notRequest rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))

/-- Executable entry: allocate one initial snapshot and one controller.
No proof-side interpretation is needed to construct the store. -/
def initial (store : Store) (env : List (Val Nat)) (code : Comp) : State :=
  let control : NeedControl.Control Nat := .task (.eval 0 env code) []
  ⟨⟨openingOccurrences store control, store.cells.length + 4⟩, opening_wellFormed store control⟩

theorem initial_represents (store : Store) (env : List (Val Nat)) (code : Comp) :
    Represents (entry store env code) (initial store env code) := by
  let start := initial store env code
  change start.val.values = labels label (entry store env code).present
  rw [← TIsa.Derivation.Conditions.GroundAtomFiring.store_labels start.val start.property.1]
  change labels label (openingOccurrences store (.task (.eval 0 env code) [])).toFinset = _
  rw [opening_present]
  rfl

theorem prime_machine_reports_iff {Answer : Type} (p : Program) (store : Store)
    (env : List (Val Nat)) (code : Comp) (inspect : BranchLocalNeed.CallTimeChoice.Result → Answer)
    (demand : Demand) (answer : Contracts.OccurrenceObservers.Result Answer demand) :
    reports (completed (sys := PrimeOnTransform.source p) (PrimeOnTransform.view inspect) (fun out => out.isSome)
      settlingBatch (.task (.eval store env code) [])) demand answer ↔
    reports (readCompleted (sys := theory p) (ofTerm (Shows (p := p)) (PrimeOnTransform.view inspect))
      (fun out => out.isSome) settlingBatch (initial store env code)) demand answer := by
  exact reports_shown_iff (PrimeOnTransform.view inspect) (matchingSteps p)
    (fun left right => congrArg (PrimeOnTransform.view inspect) (shows_determined left right))
    ⟨PrimeOnTransform.initial p store env code, initial_represents store env code, rfl⟩
    (fun out => out.isSome) settlingBatch demand answer

end Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnMachine
