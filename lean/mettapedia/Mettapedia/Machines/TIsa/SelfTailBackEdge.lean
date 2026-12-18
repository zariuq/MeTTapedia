module

public import Mettapedia.Machines.TIsa.WordLiveness

/-!
# A self-tail call as a direct back edge

An equation lowered to t-ISA runs one activation per call. Its body returns, or
falls through at its self call with the new arguments staged; no work of the
caller follows that call. The call-based evaluator decides each call against
the current program, pays the call's debit and runs the callee in a fresh
activation whose parameters receive the staged values. Between two polls the
program is fixed. A host answers each poll, and may edit the program before the
pending call proceeds.

The back edge pays the same debit and moves the staged values into the
parameters, inside a t-ISA counted loop whose bound is the number of calls
before the next poll. The target is admitted when a segment starts and
revalidated whenever a poll returns. Between polls a back edge needs no check,
because only the host changes the program.

By `back_edge_drive_observes_calls`, for every host both give the same answer,
the same checked-arithmetic outcome, the same storage at every return (hence,
for every budget, the same first failed debit with the same receipt), and the
same polls with agreeing staged arguments, from which resumption continues
identically. The premises are `Admitted` (every parameter receives an argument,
the moves read every argument before replacing a parameter, the other registers
are dead at entry, the loop's own registers hold no argument), a loop bound
within the static cap, and a host that reads only the pending arguments and
storage. Tail position is part of `Equation`.

Each control is a proved counterexample with one premise dropped: replacement
in order, a stale register read, pending work after the call, an edit at a poll
that is not revalidated, a host that reads the loop's counter, and a back edge
without the debit.

In CeTTa the call path is the prepared native code's tail call through its
dispatch and head entry; the loop is the proposed direct lowering.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SelfTailBackEdge

open SourceSyntax WordExecution WordLiveness

/-! ## Equations and calls -/

/-- A self-tail equation lowered to t-ISA. An activation runs `body` from its
parameter registers. The body returns, or falls through at its self call with
the arguments staged in `staged`; no work of this activation follows the call. -/
structure Equation where
  params : List Reg
  staged : List Reg
  body : Stmt
  deriving DecidableEq

/-- Bind registers in order; a later pair overrides an earlier one. -/
def bindRegs (base : Registers) (pairs : List (Reg × Word)) : Registers :=
  pairs.foldl (fun registers pair => Function.update registers pair.1 pair.2) base

/-- A call's fresh activation: the callee's parameters receive the caller's
staged values and every other register holds `junk`. Storage is shared. -/
def enter (junk : Registers) (caller callee : Equation) (state : State) : State :=
  {state with registers := bindRegs junk (callee.params.zip (caller.staged.map state.registers))}

variable {World : Type}

/-- One call decided against the current `world`: the head's current equation,
the call's debit, a fresh activation and the callee's body. A head without a
definition declines. `next` continues at the callee's own call. -/
def call (program : World → Option Equation) (world : World) (junk : Registers)
    (debit : BitVec 32) (next : Equation → State → Flow) (caller : Equation) (state : State) :
    Flow :=
  match program world with
  | none => fail .unsupported state
  | some callee =>
    (fund state debit).thenContinue fun paid =>
      (execute (enter junk caller callee paid) callee.body).thenContinue (next callee)

/-- The call-based evaluator between two polls: the pending call and `count`
further calls proceed; the run stops at the next call, a poll point, with its
arguments staged. -/
def callSegment (program : World → Option Equation) (world : World) (junk : Registers)
    (debit : BitVec 32) : Nat → Equation → State → Flow
  | 0 => call program world junk debit fun _ => Structured.Flow.continuing
  | count + 1 => call program world junk debit (callSegment program world junk debit count)

/-! ## The back edge -/

/-- Register moves, performed in order. -/
def moves : List (Reg × Reg) → Stmt
  | [] => .skip
  | (destination, source) :: rest =>
    .seq (.instruction (.move .u64 destination source)) (moves rest)

/-- No move reads a register that an earlier move writes. -/
def sequential : List (Reg × Reg) → Bool
  | [] => true
  | (destination, _) :: rest => rest.all (fun pair => pair.2 != destination) && sequential rest

/-- The direct back edge: the call's debit, then the staged arguments moved
into the parameters. -/
def backEdge (equation : Equation) (debit : BitVec 32) : Stmt :=
  .seq (.fund debit) (moves (equation.params.zip equation.staged))

/-- A t-ISA counted loop of `count + 1` rounds, each an edge and then the body. -/
def loopWith (edge body : Stmt) (index bound : Reg) (cap : BitVec 32) (count : Nat) : Stmt :=
  .seq (.instruction (.immediate .u64 bound (BitVec.ofNat 64 (count + 1))))
    (.counted index bound cap (.seq edge body))

/-- The loop between two polls: `count + 1` back edges, each followed by the body. -/
def backEdgeLoop (equation : Equation) (debit : BitVec 32) (index bound : Reg)
    (cap : BitVec 32) (count : Nat) : Stmt :=
  loopWith (backEdge equation debit) equation.body index bound cap count

/-- What the back edge needs of an equation and of the loop's registers. -/
structure Admitted (equation : Equation) (index bound : Reg) : Prop where
  /-- Every parameter receives an argument. -/
  arity : equation.params.length ≤ equation.staged.length
  /-- The moves read every staged argument before replacing a parameter. -/
  parallel : sequential (equation.params.zip equation.staged) = true
  /-- Registers other than the parameters are dead at entry. -/
  dead : ∀ left right, Agree equation.params.toFinset left right →
    Observes equation.staged.toFinset (execute left equation.body) (execute right equation.body)
  /-- The loop's counter holds no staged argument. -/
  indexFree : index ∉ equation.staged
  /-- The loop's bound holds no staged argument. -/
  boundFree : bound ∉ equation.staged

/-- The backward liveness pass establishes deadness. -/
theorem dead_of_liveBefore {equation : Equation}
    (contained : liveBefore equation.body equation.staged.toFinset ⊆ equation.params.toFinset)
    (left right : State) (agree : Agree equation.params.toFinset left right) :
    Observes equation.staged.toFinset (execute left equation.body) (execute right equation.body) :=
  statement_observes equation.body _ left right (agree.mono contained)

/-! ## Flows and agreement -/

theorem thenContinue_assoc (flow : Flow) (first second : State → Flow) :
    (flow.thenContinue first).thenContinue second =
      flow.thenContinue fun state => (first state).thenContinue second := by
  cases flow <;> rfl

theorem then_observes {inside outside : Finset Reg} {first second : Flow}
    (same : Observes inside first second) {next next' : State → Flow}
    (later : ∀ left right, Agree inside left right →
      Observes outside (next left) (next' right)) :
    Observes outside (first.thenContinue next) (second.thenContinue next') := by
  cases same with
  | continuing related => exact later _ _ related
  | returned storage => exact .returned storage

theorem agree_write_outside {live : Finset Reg} {left right : State} (same : Agree live left right)
    {register : Reg} (outside : register ∉ live) (value : Word) :
    Agree live left (right.write register value) := by
  refine ⟨⟨same.regions, same.frame, same.memory, same.budget, same.spent⟩, ?_⟩
  intro other member
  have different : other ≠ register := fun equal => outside (equal ▸ member)
  simp only [State.write, Function.update_of_ne different]
  exact same.registers other member

/-! ## The parallel move -/

theorem bindRegs_cons (base : Registers) (register : Reg) (value : Word)
    (rest : List (Reg × Word)) :
    bindRegs base ((register, value) :: rest) =
      bindRegs (Function.update base register value) rest := rfl

theorem bindRegs_outside (base : Registers) (pairs : List (Reg × Word)) (register : Reg)
    (outside : register ∉ pairs.map Prod.fst) : bindRegs base pairs register = base register := by
  induction pairs generalizing base with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    simp only [List.map_cons, List.mem_cons, not_or] at outside
    rw [bindRegs_cons, ih _ outside.2, Function.update_of_ne outside.1]

/-- A bound register does not depend on the base. -/
theorem bindRegs_bound (first second : Registers) (pairs : List (Reg × Word)) (register : Reg)
    (bound : register ∈ pairs.map Prod.fst) :
    bindRegs first pairs register = bindRegs second pairs register := by
  induction pairs generalizing first second with
  | nil => simp at bound
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    rw [bindRegs_cons, bindRegs_cons]
    by_cases later : register ∈ rest.map Prod.fst
    · exact ih _ _ later
    · have same : register = key := by
        simp only [List.map_cons, List.mem_cons] at bound
        exact bound.resolve_right later
      subst same
      rw [bindRegs_outside _ _ _ later, bindRegs_outside _ _ _ later,
        Function.update_self, Function.update_self]

/-- The registers after moves that read their sources in the original state. -/
def moveTo (pairs : List (Reg × Reg)) (state : State) : State :=
  { state with
    registers := bindRegs state.registers (pairs.map fun pair => (pair.1, state.registers pair.2)) }

/-- Moves in order are one simultaneous replacement when no move reads a
register that an earlier move writes. -/
theorem moves_execute (pairs : List (Reg × Reg)) (ordered : sequential pairs = true)
    (state : State) : execute state (moves pairs) = .continuing (moveTo pairs state) := by
  induction pairs generalizing state with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨destination, source⟩ := pair
    simp only [sequential, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ordered
    change execute (state.write destination (state.registers source)) (moves rest) = _
    rw [ih ordered.2]
    have reads : rest.map (fun pair =>
          (pair.1, (state.write destination (state.registers source)).registers pair.2)) =
        rest.map (fun pair => (pair.1, state.registers pair.2)) :=
      List.map_congr_left fun pair member => by
        rw [show (state.write destination (state.registers source)).registers pair.2 =
          state.registers pair.2 from Function.update_of_ne (ordered.1 pair member) _ _]
    simp only [moveTo, List.map_cons, bindRegs_cons, reads]
    rfl

/-- **The parallel move.** After every argument is staged, the moves replace
the parameters as one simultaneous update. On every parameter and on storage
this agrees with the call's binding of a fresh activation. -/
theorem moveTo_agrees_enter (equation : Equation) (junk : Registers) {left right : State}
    (arity : equation.params.length ≤ equation.staged.length)
    (agree : Agree equation.staged.toFinset left right) :
    Agree equation.params.toFinset (enter junk equation equation left)
      (moveTo (equation.params.zip equation.staged) right) := by
  have staged : equation.staged.map left.registers = equation.staged.map right.registers :=
    List.map_congr_left fun register member =>
      agree.registers register (List.mem_toFinset.mpr member)
  have zipped : (equation.params.zip equation.staged).map
      (fun pair => (pair.1, right.registers pair.2)) =
        equation.params.zip (equation.staged.map right.registers) := by
    rw [List.zip_map_right]
    rfl
  refine ⟨⟨agree.regions, agree.frame, agree.memory, agree.budget, agree.spent⟩, ?_⟩
  intro register member
  simp only [enter, moveTo, zipped, staged]
  apply bindRegs_bound
  rw [List.map_fst_zip (by simpa using arity)]
  exact List.mem_toFinset.mp member

/-- The executed moves, stated in the call's own terms. -/
theorem parallel_move_binds_like_call (equation : Equation) (junk : Registers) (state : State)
    (arity : equation.params.length ≤ equation.staged.length)
    (parallel : sequential (equation.params.zip equation.staged) = true) :
    execute state (moves (equation.params.zip equation.staged)) =
        .continuing (moveTo (equation.params.zip equation.staged) state) ∧
      Agree equation.params.toFinset (enter junk equation equation state)
        (moveTo (equation.params.zip equation.staged) state) :=
  ⟨moves_execute _ parallel state,
    moveTo_agrees_enter equation junk arity ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩⟩

/-- Two calls from states with the same staged arguments enter equal
activations. -/
theorem enter_congr (junk : Registers) (caller callee : Equation) {left right : State}
    (agree : Agree caller.staged.toFinset left right) :
    enter junk caller callee left = enter junk caller callee right := by
  have staged : caller.staged.map left.registers = caller.staged.map right.registers :=
    List.map_congr_left fun register member =>
      agree.registers register (List.mem_toFinset.mpr member)
  obtain ⟨⟨regions, frame, memory, budget, spent⟩, -⟩ := agree
  unfold enter
  rw [staged]
  cases left
  cases right
  simp only at regions frame memory budget spent
  subst regions frame memory budget spent
  rfl

/-! ## One segment between polls -/

/-- One round: the call's debit and fresh activation on one side, the back edge
on the other, then the body on both. -/
theorem round_observes (junk : Registers) (debit : BitVec 32) {equation : Equation}
    {index bound : Reg} (admitted : Admitted equation index bound) {next next' : State → Flow}
    {left right : State} (agree : Agree equation.staged.toFinset left right)
    (later : ∀ left right, Agree equation.staged.toFinset left right →
      Observes equation.staged.toFinset (next left) (next' right)) :
    Observes equation.staged.toFinset
      ((fund left debit).thenContinue fun paid =>
        (execute (enter junk equation equation paid) equation.body).thenContinue next)
      ((execute right (.seq (backEdge equation debit) equation.body)).thenContinue next') := by
  have edge : execute right (.seq (backEdge equation debit) equation.body) =
      (fund right debit).thenContinue fun paid =>
        execute (moveTo (equation.params.zip equation.staged) paid) equation.body := by
    change ((fund right debit).thenContinue
      fun paid => execute paid (moves (equation.params.zip equation.staged))).thenContinue
        (fun moved => execute moved equation.body) = _
    rw [thenContinue_assoc]
    congr 1
    funext paid
    rw [moves_execute _ admitted.parallel]
    rfl
  rw [edge, thenContinue_assoc]
  apply then_observes (statement_observes (.fund debit) _ left right agree)
  intro paid paid' same
  exact then_observes (admitted.dead _ _ (moveTo_agrees_enter equation junk admitted.arity same))
    later

theorem rounds_observe (program : World → Option Equation) (world : World) (junk : Registers)
    (debit : BitVec 32) {equation : Equation} {index bound : Reg}
    (admitted : Admitted equation index bound) (current : program world = some equation) :
    ∀ count left right, Agree equation.staged.toFinset left right →
      Observes equation.staged.toFinset (callSegment program world junk debit count equation left)
        (loop (execute · (.seq (backEdge equation debit) equation.body)) index none (count + 1)
          right) := by
  have indexed : index ∉ equation.staged.toFinset := fun member =>
    admitted.indexFree (List.mem_toFinset.mp member)
  intro count
  induction count with
  | zero =>
    intro left right agree
    simp only [callSegment, call, current]
    exact round_observes junk debit admitted agree fun _ _ same =>
      .continuing (agree_write_outside same indexed _)
  | succ count ih =>
    intro left right agree
    simp only [callSegment, call, current]
    exact round_observes junk debit admitted agree fun _ _ same =>
      ih _ _ (agree_write_outside same indexed _)

/-- **The segment law.** Between two polls, the t-ISA back-edge loop and the
call-based evaluator stop alike: the same returned status, payload and storage,
or the same poll with agreeing staged arguments. -/
theorem segment_observes (program : World → Option Equation) (world : World) (junk : Registers)
    (debit : BitVec 32) {equation : Equation} {index bound : Reg}
    (admitted : Admitted equation index bound) (current : program world = some equation)
    (cap : BitVec 32) (count : Nat) (fits : count + 1 ≤ cap.toNat) {left right : State}
    (agree : Agree equation.staged.toFinset left right) :
    Observes equation.staged.toFinset (callSegment program world junk debit count equation left)
      (execute right (backEdgeLoop equation debit index bound cap count)) := by
  have small : count + 1 < 2 ^ 64 := by
    have := cap.isLt
    omega
  have loaded : ((right.write bound (BitVec.ofNat 64 (count + 1))).registers bound).toNat =
      count + 1 := by
    simp only [State.write, Function.update_self, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  have entered : execute right (backEdgeLoop equation debit index bound cap count) =
      loop (execute · (.seq (backEdge equation debit) equation.body)) index none (count + 1)
        ((right.write bound (BitVec.ofNat 64 (count + 1))).write index 0) := by
    have unfolded : execute right (backEdgeLoop equation debit index bound cap count) =
        if cap.toNat < ((right.write bound (BitVec.ofNat 64 (count + 1))).registers bound).toNat
        then fail .unsupported (right.write bound (BitVec.ofNat 64 (count + 1)))
        else loop (execute · (.seq (backEdge equation debit) equation.body)) index none
          ((right.write bound (BitVec.ofNat 64 (count + 1))).registers bound).toNat
          ((right.write bound (BitVec.ofNat 64 (count + 1))).write index 0) := rfl
    rw [unfolded, loaded]
    simp only [show ¬ cap.toNat < count + 1 by omega, ↓reduceIte]
  rw [entered]
  have bounded : bound ∉ equation.staged.toFinset := fun member =>
    admitted.boundFree (List.mem_toFinset.mp member)
  have indexed : index ∉ equation.staged.toFinset := fun member =>
    admitted.indexFree (List.mem_toFinset.mp member)
  exact rounds_observe program world junk debit admitted current count left _
    (agree_write_outside (agree_write_outside agree bounded _) indexed _)

/-- Calls from states with the same staged arguments behave identically. -/
theorem call_congr (program : World → Option Equation) (world : World) (junk : Registers)
    (debit : BitVec 32) (next : Equation → State → Flow) (caller : Equation) (live : Finset Reg)
    {left right : State} (agree : Agree caller.staged.toFinset left right) :
    Observes live (call program world junk debit next caller left)
      (call program world junk debit next caller right) := by
  unfold call
  cases program world with
  | none => exact .returned agree.toStorage
  | some callee =>
    apply then_observes (statement_observes (.fund debit) _ left right agree)
    intro paid paid' same
    rw [enter_congr junk caller callee same]
    exact observes_refl _ _

theorem callSegment_congr (program : World → Option Equation) (world : World) (junk : Registers)
    (debit : BitVec 32) (count : Nat) (caller : Equation) (live : Finset Reg) {left right : State}
    (agree : Agree caller.staged.toFinset left right) :
    Observes live (callSegment program world junk debit count caller left)
      (callSegment program world junk debit count caller right) := by
  cases count <;> exact call_congr program world junk debit _ caller live agree

/-! ## Polls, resumption and the current program -/

/-- Where a driven run stops. -/
inductive Stop where
  | returned (status : ExitStatus) (payload : Word) (state : State)
  | interrupted (caller : Equation) (state : State)
  | pending (caller : Equation) (state : State)

/-- Stops a host cannot tell apart: the same outcome and storage, or the same
pending call with the same staged arguments. -/
inductive StopObserves : Stop → Stop → Prop where
  | returned {status payload left right} (same : Storage left right) :
      StopObserves (.returned status payload left) (.returned status payload right)
  | interrupted {caller left right} (same : Agree caller.staged.toFinset left right) :
      StopObserves (.interrupted caller left) (.interrupted caller right)
  | pending {caller left right} (same : Agree caller.staged.toFinset left right) :
      StopObserves (.pending caller left) (.pending caller right)

/-- Status, payload and receipt when a run returns. -/
def stopOutcome : Stop → Option (ExitStatus × Word × Word)
  | .returned status payload state => some (status, payload, state.spent)
  | _ => none

/-- Indistinguishable stops return alike: the same answer or checked outcome,
and the same receipt at a failed debit. -/
theorem StopObserves.outcome_eq {first second : Stop} (same : StopObserves first second) :
    stopOutcome first = stopOutcome second := by
  cases same with
  | returned same => simp only [stopOutcome, same.spent]
  | interrupted => rfl
  | pending => rfl

/-- A host answers each poll: stop, or resume in a world whose definitions it
may have edited. It sees the poll's index, the world, the pending call and the
state. -/
abbrev Host (World : Type) := Nat → World → Equation → State → Option World

/-- Segments separated by polls. After a segment in `world`, the pending call
was staged by the head's equation in that world. `fuel` bounds the segments. -/
def drive (program : World → Option Equation) (segment : World → Equation → State → Flow)
    (host : Host World) : Nat → Nat → World → Equation → State → Stop
  | 0, _, _, caller, state => .pending caller state
  | fuel + 1, poll, world, caller, state =>
    match segment world caller state with
    | .returned status payload after => .returned status payload after
    | .continuing after =>
      match host poll world ((program world).getD caller) after with
      | none => .interrupted ((program world).getD caller) after
      | some resumed =>
        drive program segment host fuel (poll + 1) resumed ((program world).getD caller) after

/-- Driven runs agree when their segments do and the host reads only the
pending arguments and storage. -/
theorem drive_observes (program : World → Option Equation)
    (segment segment' : World → Equation → State → Flow) (host : Host World)
    (segments : ∀ world caller left right, Agree caller.staged.toFinset left right →
      Observes ((program world).getD caller).staged.toFinset (segment world caller left)
        (segment' world caller right))
    (reads : ∀ poll world caller left right, Agree caller.staged.toFinset left right →
      host poll world caller left = host poll world caller right) :
    ∀ fuel poll world caller left right, Agree caller.staged.toFinset left right →
      StopObserves (drive program segment host fuel poll world caller left)
        (drive program segment' host fuel poll world caller right) := by
  intro fuel
  induction fuel with
  | zero =>
    intro poll world caller left right agree
    exact .pending agree
  | succ fuel ih =>
    intro poll world caller left right agree
    have observed := segments world caller left right agree
    simp only [drive]
    generalize segment world caller left = first at observed ⊢
    generalize segment' world caller right = second at observed ⊢
    cases observed with
    | returned same => exact .returned same
    | @continuing after after' same =>
      dsimp only
      rw [reads poll world _ after after' same]
      cases host poll world ((program world).getD caller) after' with
      | none => exact .interrupted same
      | some resumed => exact ih _ _ _ _ _ same

/-- The call-based evaluator, segment after segment. -/
def callDrive (program : World → Option Equation) (junk : Registers) (debit : BitVec 32)
    (count : Nat) (host : Host World) : Nat → Nat → World → Equation → State → Stop :=
  drive program (fun world caller state => callSegment program world junk debit count caller state)
    host

/-- Revalidation where a segment starts: the back-edge loop runs while the
current program still defines the head by the admitted equation, for a call
staged by that equation. Otherwise the call proceeds as a call. -/
def revalidated (program : World → Option Equation) (junk : Registers) (debit : BitVec 32)
    (admitted : Equation) (index bound : Reg) (cap : BitVec 32) (count : Nat) :
    World → Equation → State → Flow := fun world caller state =>
  if program world = some admitted ∧ caller = admitted then
    execute state (backEdgeLoop admitted debit index bound cap count)
  else callSegment program world junk debit count caller state

/-- The back-edge loop, segment after segment, revalidated at every resumption. -/
def loopDrive (program : World → Option Equation) (junk : Registers) (debit : BitVec 32)
    (admitted : Equation) (index bound : Reg) (cap : BitVec 32) (count : Nat) (host : Host World) :
    Nat → Nat → World → Equation → State → Stop :=
  drive program (revalidated program junk debit admitted index bound cap count) host

/-- **The back-edge law.** For an admitted self-tail equation, every host, every
program evolution and every number of polls, the revalidated t-ISA back-edge
loop and the call-based evaluator give the same observations: the same answer
or checked-arithmetic outcome with the same storage (so, for every budget, the
same first failed debit with the same receipt), and the same polls and
interruptions with agreeing staged arguments. -/
theorem back_edge_drive_observes_calls (program : World → Option Equation) (junk : Registers)
    (debit : BitVec 32) {equation : Equation} {index bound : Reg}
    (admitted : Admitted equation index bound) (cap : BitVec 32) (count : Nat)
    (fits : count + 1 ≤ cap.toNat) (host : Host World)
    (reads : ∀ poll world caller left right, Agree caller.staged.toFinset left right →
      host poll world caller left = host poll world caller right) :
    ∀ fuel poll world caller left right, Agree caller.staged.toFinset left right →
      StopObserves (callDrive program junk debit count host fuel poll world caller left)
        (loopDrive program junk debit equation index bound cap count host fuel poll world caller
          right) := by
  apply drive_observes program _ _ host _ reads
  intro world caller left right agree
  by_cases valid : program world = some equation ∧ caller = equation
  · obtain ⟨current, rfl⟩ := valid
    simp only [revalidated, current, and_self, ↓reduceIte, Option.getD_some]
    exact segment_observes program world junk debit admitted current cap count fits agree
  · simp only [revalidated, valid, ↓reduceIte]
    exact callSegment_congr program world junk debit count caller _ agree

/-! ## Examples: an accumulator and a permutation -/

namespace Examples

/-- `(= (sum-next $n $a) (if (<= $n 0) $a (sum-next (- $n 1) (+ $a $n))))`.
Registers: `n` 1, `a` 2, staged 3 and 4, test 5, scratch 7 to 9. The addition
declines on signed overflow. -/
def sumNext : Equation where
  params := [1, 2]
  staged := [3, 4]
  body :=
    .seq (.instruction (.compare .lessEqualSigned .u64 5 1 (.immediate 0)))
      (.branch 5 (.ret .completed 2)
        (.seq (.instruction (.immediate .u64 7 1))
        (.seq (.instruction (.binary .sub .u64 3 1 7))
        (.seq (.instruction (.binary .add .u64 4 2 1))
        (.seq (.instruction (.binary .bxor .u64 8 2 4))
        (.seq (.instruction (.binary .bxor .u64 9 1 4))
        (.seq (.instruction (.binary .band .u64 8 8 9))
        (.seq (.instruction (.compare .lessSigned .u64 5 8 (.immediate 0)))
          (.branch 5 (.ret .unsupported 4) .skip)))))))))

/-- `(= (fib-next $a $b $n) (if (<= $n 0) $a (fib-next $b (+ $a $b) (- $n 1))))`,
the permutation `(a, b) ↦ (b, a + b)`. Registers: `a` 1, `b` 2, `n` 3, staged 4
to 6, test 7, scratch 8 and 9. -/
def fibNext : Equation where
  params := [1, 2, 3]
  staged := [4, 5, 6]
  body :=
    .seq (.instruction (.compare .lessEqualSigned .u64 7 3 (.immediate 0)))
      (.branch 7 (.ret .completed 1)
        (.seq (.instruction (.move .u64 4 2))
        (.seq (.instruction (.immediate .u64 9 1))
        (.seq (.instruction (.binary .sub .u64 6 3 9))
        (.seq (.instruction (.binary .add .u64 5 1 2))
        (.seq (.instruction (.binary .bxor .u64 8 1 5))
        (.seq (.instruction (.binary .bxor .u64 9 2 5))
        (.seq (.instruction (.binary .band .u64 8 8 9))
        (.seq (.instruction (.compare .lessSigned .u64 7 8 (.immediate 0)))
          (.branch 7 (.ret .unsupported 5) .skip))))))))))

theorem sumNext_admitted : Admitted sumNext 10 11 where
  arity := by decide
  parallel := by decide
  dead := dead_of_liveBefore (by decide)
  indexFree := by decide
  boundFree := by decide

theorem fibNext_admitted : Admitted fibNext 10 11 where
  arity := by decide
  parallel := by decide
  dead := dead_of_liveBefore (by decide)
  indexFree := by decide
  boundFree := by decide

/-- A state whose registers are `registers`, with an allowance and nothing spent. -/
def start (budget : Word) (registers : Registers) : State where
  registers := registers
  regions := fun _ => ⟨0, 0, .absent⟩
  frame := fun _ => 0
  memory := fun _ => none
  budget := budget
  spent := 0

/-- Status, payload and receipt of a returned flow. -/
def outcome : Flow → Option (ExitStatus × Word × Word)
  | .returned status payload state => some (status, payload, state.spent)
  | .continuing _ => none

/-- A pending `sum-next` call with arguments `n` and `a`. -/
def pendingSum (budget n a : Word) : State :=
  start budget fun register => if register = 3 then n else if register = 4 then a else 0

def single : Unit → Option Equation := fun _ => some sumNext

/-- `sum-next 10 0`: eleven calls, eleven debits, the answer 55, on both sides. -/
theorem sum_next_runs :
    outcome (callSegment single () (fun _ => 0) 1 20 sumNext (pendingSum 100 10 0)) =
        some (.completed, 55, 11) ∧
      outcome (execute (pendingSum 100 10 0) (backEdgeLoop sumNext 1 10 11 1000 20)) =
        some (.completed, 55, 11) := by
  decide +kernel

/-- The checked addition overflows at the second call on both sides, after the
same two debits. -/
theorem sum_next_overflow :
    outcome (callSegment single () (fun _ => 0) 1 20 sumNext
        (pendingSum 100 3 0x7ffffffffffffffb)) =
        some (.unsupported, 0x8000000000000000, 2) ∧
      outcome (execute (pendingSum 100 3 0x7ffffffffffffffb)
        (backEdgeLoop sumNext 1 10 11 1000 20)) =
        some (.unsupported, 0x8000000000000000, 2) := by
  decide +kernel

/-- With an allowance of two, the third call's debit fails on both sides with
the same receipt. -/
theorem sum_next_exhausts :
    outcome (callSegment single () (fun _ => 0) 1 20 sumNext (pendingSum 2 5 0)) =
        some (.exhausted, ExitStatus.exhausted.word, 2) ∧
      outcome (execute (pendingSum 2 5 0) (backEdgeLoop sumNext 1 10 11 1000 20)) =
        some (.exhausted, ExitStatus.exhausted.word, 2) := by
  decide +kernel

/-- A pending `fib-next` call with arguments `a`, `b` and `n`. -/
def pendingFib (a b n : Word) : State :=
  start 100 fun register =>
    if register = 4 then a else if register = 5 then b else if register = 6 then n else 0

def fibProgram : Unit → Option Equation := fun _ => some fibNext

/-- `fib-next 0 1 10 = 55` on both sides. -/
theorem fib_next_runs :
    outcome (callSegment fibProgram () (fun _ => 0) 1 20 fibNext (pendingFib 0 1 10)) =
        some (.completed, 55, 11) ∧
      outcome (execute (pendingFib 0 1 10) (backEdgeLoop fibNext 1 10 11 1000 20)) =
        some (.completed, 55, 11) := by
  decide +kernel

/-- The law for `sum-next`, with a poll every 256 calls: every program, host,
debit and number of polls. -/
theorem sum_next_law (program : World → Option Equation) (junk : Registers) (debit : BitVec 32)
    (host : Host World)
    (reads : ∀ poll world caller left right, Agree caller.staged.toFinset left right →
      host poll world caller left = host poll world caller right) :
    ∀ fuel poll world left right, Agree sumNext.staged.toFinset left right →
      StopObserves (callDrive program junk debit 255 host fuel poll world sumNext left)
        (loopDrive program junk debit sumNext 10 11 1000 255 host fuel poll world sumNext right) :=
  fun fuel poll world =>
    back_edge_drive_observes_calls program junk debit sumNext_admitted 1000 255 (by decide) host
      reads fuel poll world sumNext

/-- The law for the permutation `fib-next`, with a poll every 256 calls. -/
theorem fib_next_law (program : World → Option Equation) (junk : Registers) (debit : BitVec 32)
    (host : Host World)
    (reads : ∀ poll world caller left right, Agree caller.staged.toFinset left right →
      host poll world caller left = host poll world caller right) :
    ∀ fuel poll world left right, Agree fibNext.staged.toFinset left right →
      StopObserves (callDrive program junk debit 255 host fuel poll world fibNext left)
        (loopDrive program junk debit fibNext 10 11 1000 255 host fuel poll world fibNext right) :=
  fun fuel poll world =>
    back_edge_drive_observes_calls program junk debit fibNext_admitted 1000 255 (by decide) host
      reads fuel poll world fibNext

end Examples

/-! ## Controls -/

namespace Controls

open Examples

/-- Registers 1 and 2 of a continuing flow. -/
def pairAt : Flow → Option (Word × Word)
  | .continuing state => some (state.registers 1, state.registers 2)
  | .returned .. => none

/-- `a = 1` in register 1 and `b = 2` in register 2. -/
def oneTwo : State :=
  start 100 fun register => if register = 1 then 1 else if register = 2 then 2 else 0

/-- `(a, b) ↦ (b, a + b)` staged first and then moved gives the call's binding
`(2, 3)`. Replaced in order, the second argument reads the new `a` and gives
`(2, 4)`. -/
theorem permutation_in_order :
    pairAt (execute oneTwo (.seq (.instruction (.move .u64 4 2))
        (.seq (.instruction (.binary .add .u64 5 1 2)) (moves [(1, 4), (2, 5)])))) = some (2, 3) ∧
      pairAt (execute oneTwo
        (.seq (.instruction (.move .u64 1 2)) (.instruction (.binary .add .u64 2 1 2)))) =
        some (2, 4) := by
  decide +kernel

/-- `fib-next` whose back edge replaces in order: the answer is 512, not 55. -/
def fibInOrder : Stmt :=
  .seq (.instruction (.compare .lessEqualSigned .u64 7 3 (.immediate 0)))
    (.branch 7 (.ret .completed 1)
      (.seq (.instruction (.move .u64 1 2))
      (.seq (.instruction (.binary .add .u64 2 1 2))
      (.seq (.instruction (.immediate .u64 9 1))
        (.instruction (.binary .sub .u64 3 3 9))))))

theorem fib_in_order_differs :
    outcome (execute (start 100 fun register =>
        if register = 1 then 0 else if register = 2 then 1 else if register = 3 then 10 else 0)
      (loopWith .skip fibInOrder 10 11 1000 20)) = some (.completed, 512, 0) ∧
      outcome (callSegment fibProgram () (fun _ => 0) 1 20 fibNext (pendingFib 0 1 10)) =
        some (.completed, 55, 11) := by
  decide +kernel

/-- The swap `(a, b) ↦ (b, a)` with arguments staged in the parameters: the
moves are not sequential, and in order they give `(2, 2)` where the call binds
`(2, 1)`. -/
def swap : Equation := ⟨[1, 2], [2, 1], .skip⟩

theorem swap_needs_parallel_move :
    sequential (swap.params.zip swap.staged) = false ∧
      pairAt (execute oneTwo (moves (swap.params.zip swap.staged))) = some (2, 2) ∧
      pairAt (.continuing (enter (fun _ => 0) swap swap oneTwo)) = some (2, 1) := by
  decide +kernel

/-- An equation whose final activation returns register 9, which only an
earlier activation wrote: on the tail path it saves `n` there. -/
def staleRead : Equation where
  params := [1]
  staged := [3]
  body :=
    .seq (.instruction (.compare .lessEqualSigned .u64 5 1 (.immediate 0)))
      (.branch 5 (.ret .completed 9)
        (.seq (.instruction (.move .u64 9 1))
        (.seq (.instruction (.immediate .u64 7 1)) (.instruction (.binary .sub .u64 3 1 7)))))

/-- A pending `staleRead` call with argument 2. -/
def pendingStale : State := start 100 fun register => if register = 3 then 2 else 0

/-- Every premise but deadness holds, and the liveness check refuses register 9.
The call's fresh activation returns its cleared register 9, 0; the loop returns
the 1 that the previous iteration left there. -/
theorem stale_register_needs_deadness :
    staleRead.params.length ≤ staleRead.staged.length ∧
      sequential (staleRead.params.zip staleRead.staged) = true ∧
      (10 : Reg) ∉ staleRead.staged ∧ (11 : Reg) ∉ staleRead.staged ∧
      ¬ liveBefore staleRead.body staleRead.staged.toFinset ⊆ staleRead.params.toFinset ∧
      outcome (callSegment (fun _ : Unit => some staleRead) () (fun _ => 0) 1 20 staleRead
        pendingStale) = some (.completed, 0, 3) ∧
      outcome (execute pendingStale (backEdgeLoop staleRead 1 10 11 1000 20)) =
        some (.completed, 1, 3) := by
  decide +kernel

/-- A self call followed by pending work: when the callee answers, the
caller's registers are restored, the answer is delivered in `result`, and
`rest` runs. -/
structure PendingCall where
  equation : Equation
  result : Reg
  rest : Stmt

/-- Call-based evaluation with returns; `depth` bounds the nested calls. -/
def pendingAnswer (junk : Registers) (debit : BitVec 32) : Nat → PendingCall → State → Flow
  | 0, _, state => .continuing state
  | depth + 1, pending, state =>
    (execute state pending.equation.body).thenContinue fun atCall =>
      (fund atCall debit).thenContinue fun paid =>
        match pendingAnswer junk debit depth pending
            (enter junk pending.equation pending.equation paid) with
        | .returned .completed value callee =>
          execute {callee with registers := Function.update atCall.registers pending.result value}
            pending.rest
        | other => other

/-- `(= (ordinary-sum $n) (if (<= $n 0) 0 (+ $n (ordinary-sum (- $n 1)))))`:
the addition is pending after the self call. Registers: `n` 1, staged 3,
result 4, test 5, scratch 6 to 8. -/
def ordinarySum : PendingCall where
  equation :=
    { params := [1]
      staged := [3]
      body :=
        .seq (.instruction (.compare .lessEqualSigned .u64 5 1 (.immediate 0)))
          (.branch 5 (.seq (.instruction (.immediate .u64 6 0)) (.ret .completed 6))
            (.seq (.instruction (.immediate .u64 7 1)) (.instruction (.binary .sub .u64 3 1 7)))) }
  result := 4
  rest := .seq (.instruction (.binary .add .u64 8 1 4)) (.ret .completed 8)

/-- An activation of `ordinary-sum 3`. -/
def sumThree : State := start 100 fun register => if register = 1 then 3 else 0

/-- The same call when nothing follows it: the caller returns the callee's
answer. -/
def ordinarySumTail : PendingCall := {ordinarySum with rest := .ret .completed 4}

/-- With its pending addition the call answers 6; as a back edge, which drops
that work, it answers 0. Without pending work the call also answers 0, so the
difference is the pending addition. -/
theorem pending_work_forbids_back_edge :
    outcome (pendingAnswer (fun _ => 0) 1 10 ordinarySum sumThree) = some (.completed, 6, 3) ∧
      outcome ((execute sumThree ordinarySum.equation.body).thenContinue fun atCall =>
        execute atCall (backEdgeLoop ordinarySum.equation 1 10 11 1000 20)) =
        some (.completed, 0, 3) ∧
      outcome (pendingAnswer (fun _ => 0) 1 10 ordinarySumTail sumThree) =
        some (.completed, 0, 3) := by
  decide +kernel

/-- At the first poll the host redefines the head: `sum-next` becomes an
equation that answers its accumulator. -/
def answerAccumulator : Equation := ⟨[1, 2], [3, 4], .ret .completed 2⟩

def edited : Bool → Option Equation
  | false => some sumNext
  | true => some answerAccumulator

def editHost : Host Bool := fun _ _ _ _ => some true

/-- A loop that reuses its admitted target without revalidation. -/
def staleDrive (count : Nat) : Nat → Nat → Bool → Equation → State → Stop :=
  drive edited (fun _ _ state => execute state (backEdgeLoop sumNext 1 10 11 1000 count)) editHost

/-- After the edit the next call enters the new definition and answers 3. The
stale loop continues the old body and answers 6. The revalidated loop answers 3. -/
theorem edit_needs_revalidation :
    stopOutcome (callDrive edited (fun _ => 0) 1 0 editHost 8 0 false sumNext
        (pendingSum 100 3 0)) =
        some (.completed, 3, 2) ∧
      stopOutcome (staleDrive 0 8 0 false sumNext (pendingSum 100 3 0)) =
        some (.completed, 6, 4) ∧
      stopOutcome (loopDrive edited (fun _ => 0) 1 sumNext 10 11 1000 0 editHost 8 0 false sumNext
        (pendingSum 100 3 0)) = some (.completed, 3, 2) := by
  decide +kernel

/-- The revalidated loop and the call path agree for this edit, as the law says. -/
theorem edit_revalidated_observes :
    StopObserves (callDrive edited (fun _ => 0) 1 0 editHost 8 0 false sumNext (pendingSum 100 3 0))
      (loopDrive edited (fun _ => 0) 1 sumNext 10 11 1000 0 editHost 8 0 false sumNext
        (pendingSum 100 3 0)) :=
  back_edge_drive_observes_calls edited (fun _ => 0) 1 sumNext_admitted 1000 0 (by decide) editHost
    (fun _ _ _ _ _ _ => rfl) 8 0 false sumNext _ _
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- A host that resumes only while register 10, the loop's counter, is zero. -/
def counterHost : Host Unit := fun _ _ _ state =>
  if state.registers 10 = 0 then some () else none

def isInterrupted : Stop → Bool
  | .interrupted .. => true
  | _ => false

/-- A host that reads beyond the pending arguments tells the two apart. At the
first poll the loop's counter holds 1 where the call path's register 10 is
still clear: the call path runs to its answer, the loop is interrupted. -/
theorem host_must_read_only_arguments :
    stopOutcome (callDrive single (fun _ => 0) 1 0 counterHost 8 0 () sumNext
        (pendingSum 100 3 0)) = some (.completed, 6, 4) ∧
      isInterrupted (loopDrive single (fun _ => 0) 1 sumNext 10 11 1000 0 counterHost 8 0 ()
        sumNext (pendingSum 100 3 0)) = true := by
  decide +kernel

/-- A back edge without the debit: with an allowance of two, the call path
fails its third debit with receipt 2, while the loop runs to the answer 15. -/
theorem dropped_debit_moves_exhaustion :
    outcome (callSegment single () (fun _ => 0) 1 20 sumNext (pendingSum 2 5 0)) =
        some (.exhausted, ExitStatus.exhausted.word, 2) ∧
      outcome (execute (pendingSum 2 5 0)
        (loopWith (moves (sumNext.params.zip sumNext.staged)) sumNext.body 10 11 1000 20)) =
        some (.completed, 15, 0) := by
  decide +kernel

end Controls

end Mettapedia.Machines.TIsa.SelfTailBackEdge

#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.back_edge_drive_observes_calls
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.segment_observes
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.parallel_move_binds_like_call
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Examples.sum_next_law
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Examples.fib_next_law
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.permutation_in_order
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.fib_in_order_differs
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.swap_needs_parallel_move
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.pending_work_forbids_back_edge
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.edit_needs_revalidation
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.dropped_debit_moves_exhaustion
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.stale_register_needs_deadness
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.host_must_read_only_arguments
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.Controls.edit_revalidated_observes
#print axioms Mettapedia.Machines.TIsa.SelfTailBackEdge.StopObserves.outcome_eq
