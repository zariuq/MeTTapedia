module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution
public import Mettapedia.Machines.OrderedProtocol.PredicateScope

/-!
# Live predicates at the reached graph frontier

The graph frontier stores logical choices, not an answer word. The
ordered protocol passes the session reached by an answer's consumer to the
predicate's retry and, after predicate exhaustion, to the next graph choice.
Only that new choice may consult the live registry again.

An administrative window is a handoff with all of the active
continuations, not failure. Supplying the next window there preserves the
entire producer, even with an effectful consumer.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch

open Mettapedia.Logic.LP (LPSignature)
open Mettapedia.Logic.LP.RuntimeTerm (Addr)
open Mettapedia.Machines.OrderedProtocol.Offers
open IntrinsicTypeFacts (named)
open MainlineClauseExecution (Session)
open MainlineGraphData (Publication)
open MainlineGraphReduce (Encoding Frontier Invocation Move Task move)
open MainlineReachedDispatch (Callable Registry Selects)
open MainlineReachedLength (Names Stop actualException phaseAfterCommit)
open MainlineOpenApplication (Phase allowedArities)

variable {σ : LPSignature} {World Answer Fault Pause Result : Type}

abbrev Producer (A World Fault Pause Result : Type) :=
  Mettapedia.Machines.OrderedProtocol.Offers.Producer A (Session World) (Stop World Fault) Pause Result

abbrev Flow (σ : LPSignature) (World Answer Fault Pause Result : Type) :=
  Producer (Publication σ ⊕ Answer) World Fault Pause Result

structure Services (σ : LPSignature) (World Answer Fault Pause Result : Type) where
  registry : Addr → World → Registry
  freshNames : Nat → Names σ
  predicate : Invocation σ → Producer Answer World Fault Pause Result
  partialResult : Invocation σ → Producer Answer World Fault Pause Result
  languageRaise : Fault → Bool

def invokePhase (services : Services σ World Answer Fault Pause Result) (entered : Invocation σ)
    (entry : Callable) : Phase → Producer Answer World Fault Pause Result
  | .saturated => withinPredicate (MainlineLiveApplication.isRaise (actualException services.languageRaise))
      (services.predicate entered)
  | .undersaturated => services.partialResult entered
  | .overapplied => raise (.overapplication (named entered.head) (allowedArities entry.inputArities) entered.actuals.length)

/-- A completed operand length already belongs to the registered route.
Only the arities and phase-specific facts are consulted again. -/
def invoke (services : Services σ World Answer Fault Pause Result)
    (entered : Invocation σ) : Producer Answer World Fault Pause Result :=
  readWorld fun session =>
    let entry := services.registry entered.destination session.world entered.head
    invokePhase services entered entry (phaseAfterCommit entry entered.actuals.length)

theorem invoke_of_selected_phase (services : Services σ World Answer Fault Pause Result) (entered : Invocation σ)
    (session : Session World) {phase : Phase}
    (selected : Selects (services.registry entered.destination session.world entered.head) entered.actuals.length phase) :
    ∀ success pending saved fault pause,
      invoke services entered success pending saved fault pause session =
        invokePhase services entered (services.registry entered.destination session.world entered.head) phase
          success pending saved fault pause session := by
  intro success pending saved fault pause
  simpa only [invoke, readWorld] using congrArg
    (fun chosen => invokePhase services entered (services.registry entered.destination session.world entered.head) chosen
      success pending saved fault pause session)
    ((MainlineReachedLength.phase_reads_live_arity _ _ _).mpr selected)

theorem invocation_keeps_its_entry_after_registration_withdrawal
    (services : Services σ World Answer Fault Pause Result) (other : Addr → World → Registry)
    (entered : Invocation σ) (session : Session World) (registration : Bool)
    (sameFields : other entered.destination session.world entered.head =
      {services.registry entered.destination session.world entered.head with registered := registration}) :
    ∀ success pending saved fault pause,
      invoke {services with registry := other} entered success pending saved fault pause session =
        invoke services entered success pending saved fault pause session := by
  intro success pending saved fault pause
  dsimp only [invoke, readWorld]
  rw [sameFields]
  simp only [phaseAfterCommit, MainlineReachedDispatch.exact]
  cases phaseAfterCommit (services.registry entered.destination session.world entered.head) entered.actuals.length <;> rfl

abbrev Window (σ : LPSignature) (World Answer Fault Pause Result : Type) :=
  Frontier σ → Flow σ World Answer Fault Pause Result

def pauseAt (label : Frontier σ → Pause) : Window σ World Answer Fault Pause Result := fun frontier =>
  fun _ _ _ _ pause session => pause (label frontier) session

abbrev Scan (σ : LPSignature) (World Fault : Type) :=
  Session World → Frontier σ → Move σ Fault × Session World

/-- An administrative choice can run a source query before returning its
move. The query has its own windows and faults, independent of graph fuel. -/
abbrev ScanQuery (σ : LPSignature) (World Fault Pause Result : Type) :=
  Frontier σ → (Move σ Fault → Session World → Result) →
    (Stop World Fault → Session World → Result) → (Pause → Session World → Result) → Session World → Result

def Scan.asQuery (scan : Scan σ World Fault) : ScanQuery σ World Fault Pause Result :=
  fun frontier resume _ _ current =>
    let (move, reached) := scan current frontier
    resume move reached

/-- One graph scheduler. A reached scan supplies the world to use after the
administrative move. A committed entry owns its own catcher and runs with
that world. The budget counts graph transitions, not callee steps. -/
def driveQuery (scan : ScanQuery σ World Fault Pause Result)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) :
    Nat → Frontier σ → Flow σ World Answer Fault Pause Result
  | 0, frontier => if frontier.tasks.isEmpty then refuse else atWindow frontier
  | fuel + 1, frontier =>
    if frontier.tasks.isEmpty then refuse
    else fun success pending saved fault pause current =>
      let later := fun next => driveQuery scan enterCommitted atWindow fuel next success pending saved fault pause
      scan frontier (fun action reached =>
        match action with
        | .finished => pending reached
        | .advance next => later next reached
        | .publish result next => success (.inl result) (later next) reached
        | .invoke entered next =>
            enterCommitted entered (fun answer retry session => success (.inr answer) retry session)
              (later next) saved fault pause reached
        | .failed reason => fault (.source reason) reached) fault pause current

def driveOn (scan : Scan σ World Fault)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) :
    Nat → Frontier σ → Flow σ World Answer Fault Pause Result :=
  driveQuery scan.asQuery enterCommitted atWindow

def driveUsing [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → World → Registry) (freshNames : Nat → Names σ)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result) :
    Window σ World Answer Fault Pause Result → Nat → Frontier σ → Flow σ World Answer Fault Pause Result :=
  driveOn (fun current frontier => (move encoding (fun dst => registry dst current.world) freshNames frontier, current))
    enterCommitted

def drive [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Pause Result) :
    Window σ World Answer Fault Pause Result → Nat → Frontier σ → Flow σ World Answer Fault Pause Result :=
  driveUsing encoding services.registry services.freshNames (invoke services)

theorem driveOn_empty (scan : Scan σ World Fault)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (fuel scope : Nat) :
    driveOn scan enterCommitted atWindow fuel ⟨[], scope⟩ = refuse := by
  cases fuel <;> rfl

/-- Splitting the administrative budget hands off the exact active
continuations. This is equality of producers, not just of answer bags. -/
theorem driveQuery_window_add (scan : ScanQuery σ World Fault Pause Result)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (first more : Nat) (frontier : Frontier σ) :
    driveQuery scan enterCommitted atWindow (first + more) frontier =
      driveQuery scan enterCommitted (driveQuery scan enterCommitted atWindow more) first frontier := by
  induction first generalizing frontier with
  | zero =>
      obtain ⟨tasks, scope⟩ := frontier
      cases tasks with
      | nil => cases more <;> rfl
      | cons _ _ => simp only [Nat.zero_add, driveQuery, List.isEmpty_cons, Bool.false_eq_true, ite_false]
  | succ first ih =>
      funext success pending saved fault pause session
      cases empty : frontier.tasks.isEmpty with
      | true => simp only [Nat.succ_add, driveQuery, empty, ite_true]
      | false =>
          simp only [Nat.succ_add, driveQuery, empty, Bool.false_eq_true, ite_false]
          congr 1
          funext action reached
          cases action <;> simp only [ih]

theorem driveOn_window_add (scan : Scan σ World Fault)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (first more : Nat) (frontier : Frontier σ) :
    driveOn scan enterCommitted atWindow (first + more) frontier =
      driveOn scan enterCommitted (driveOn scan enterCommitted atWindow more) first frontier :=
  driveQuery_window_add scan.asQuery enterCommitted atWindow first more frontier

theorem driveUsing_empty [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → World → Registry) (freshNames : Nat → Names σ)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (fuel scope : Nat) :
    driveUsing encoding registry freshNames enterCommitted atWindow fuel ⟨[], scope⟩ = refuse :=
  driveOn_empty _ enterCommitted atWindow fuel scope

theorem driveUsing_window_add [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → World → Registry) (freshNames : Nat → Names σ)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (first more : Nat) (frontier : Frontier σ) :
    driveUsing encoding registry freshNames enterCommitted atWindow (first + more) frontier =
      driveUsing encoding registry freshNames enterCommitted
        (driveUsing encoding registry freshNames enterCommitted atWindow more) first frontier :=
  driveOn_window_add _ enterCommitted atWindow first more frontier

theorem drive_empty [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (fuel scope : Nat) :
    drive encoding services atWindow fuel ⟨[], scope⟩ = refuse :=
  driveUsing_empty encoding _ _ _ atWindow fuel scope

theorem drive_window_add [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (first more : Nat) (frontier : Frontier σ) :
    drive encoding services atWindow (first + more) frontier =
      drive encoding services (drive encoding services atWindow more) first frontier :=
  driveUsing_window_add encoding _ _ _ atWindow first more frontier

theorem a_cyclic_append_stays_at_its_window [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (fuel : Nat) (root scope : Nat) (rest : List (Task σ)) :
    drive encoding services atWindow fuel ⟨.cyclicAppend root :: rest, scope⟩ =
      atWindow ⟨.cyclicAppend root :: rest, scope⟩ := by
  induction fuel with
  | zero => rfl
  | succ _ ih => exact ih

/-- At a graph call the pending continuation is the saved graph choice.
It takes the session reached by a predicate's retry, not the session in
which the invocation was entered. -/
theorem driveOn_enters_with_a_live_retry (scan : Scan σ World Fault)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (fuel : Nat) (frontier next : Frontier σ)
    (entered : Invocation σ) (session reached : Session World)
    (nonempty : frontier.tasks.isEmpty = false) (moves : scan session frontier = (.invoke entered next, reached)) :
    ∀ success pending saved fault pause,
      driveOn scan enterCommitted atWindow (fuel + 1) frontier success pending saved fault pause session =
        enterCommitted entered (fun value retry current => success (.inr value) retry current)
          (driveOn scan enterCommitted atWindow fuel next success pending saved fault pause)
          saved fault pause reached := by
  intro success pending saved fault pause
  simp only [driveOn, driveQuery, Scan.asQuery, nonempty, Bool.false_eq_true, ite_false, moves]

theorem driveUsing_enters_with_a_live_retry
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → World → Registry) (freshNames : Nat → Names σ)
    (enterCommitted : Invocation σ → Producer Answer World Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (fuel : Nat) (frontier next : Frontier σ)
    (entered : Invocation σ) (session : Session World)
    (moves : move (Fault := Fault) encoding (fun dst => registry dst session.world) freshNames frontier = .invoke entered next) :
    ∀ success pending saved fault pause,
      driveUsing encoding registry freshNames enterCommitted atWindow (fuel + 1) frontier
        success pending saved fault pause session =
        enterCommitted entered (fun value retry reached => success (.inr value) retry reached)
          (driveUsing encoding registry freshNames enterCommitted atWindow fuel next success pending saved fault pause)
          saved fault pause session := by
  have nonempty : frontier.tasks.isEmpty = false := by
    obtain ⟨tasks, scope⟩ := frontier
    cases tasks with
    | nil => simp [move, MainlineGraphReduce.moveWithMemory, MainlineGraphReduce.nextMove] at moves
    | cons _ _ => rfl
  exact driveOn_enters_with_a_live_retry _ enterCommitted atWindow fuel frontier next entered session session
    nonempty (congrArg (fun action => (action, session)) moves)

theorem drive_enters_the_invocation_with_a_live_retry
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Pause Result)
    (atWindow : Window σ World Answer Fault Pause Result) (fuel : Nat) (frontier next : Frontier σ)
    (entered : Invocation σ) (session : Session World)
    (moves : move (Fault := Fault) encoding (fun dst => services.registry dst session.world)
      services.freshNames frontier = .invoke entered next) :
    ∀ success pending saved fault pause,
      drive encoding services atWindow (fuel + 1) frontier success pending saved fault pause session =
        invoke services entered (fun value retry reached => success (.inr value) retry reached)
          (drive encoding services atWindow fuel next success pending saved fault pause)
          saved fault pause session :=
  driveUsing_enters_with_a_live_retry encoding _ _ _ atWindow fuel frontier next entered session moves

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch
