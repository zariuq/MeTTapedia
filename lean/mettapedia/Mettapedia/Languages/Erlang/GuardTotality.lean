module

public import Mettapedia.Languages.Erlang.GuardProperties

/-!
# Guards: the guard sublanguage and its totality

Erlang restricts guards to guard expressions: variables, constants, term construction, type tests and the other guard
BIFs, term comparisons, arithmetic and boolean expressions. The restriction exists because evaluating a guard must be
free of side effects and must terminate. An exception in a guard makes the guard fail.

A clause's guard in the machine is any code, so a guard could call a function and diverge. Here the guard
sublanguage is a check on programs, and a program whose guards fail it is refused at entry.

* `guardCheck`: guard code is literals, variables, value vectors, tuples, conses and primitives (type tests,
  comparisons, arithmetic and boolean operators) over guard code, and `let` and sequencing of guard code. Applications,
  `letrec`, `case`, actor operations and `match_fail` are excluded. The check runs to a depth, so a cyclic reference
  fails it.
* `Program.load`: a program whose guards pass starts; any other is refused with an `EntryRefusal`, before any step.
* `evalGuard`: the outcome of guard code. It returns values, raises a fault or stops with an internal error; it is
  defined wherever the check passes (`evalGuard_isSome`).
* `evalGuard_advance`: the machine reaches that outcome from any continuation in at most `guardSize` steps. A fault
  passes the frames of the guard's own evaluation and reaches the continuation's guard frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang

/-! ## The guard sublanguage -/

/-- **Guard code**, checked to a depth. A reference deeper than the depth, as a cyclic one is, fails the check. -/
def guardCheck (program : Program) : Nat → Code → Bool
  | 0, _ => false
  | n + 1, c => match program.instruction? c with
    | some (.literal _) | some (.variable _) => true
    | some (.values fields) | some (.tuple fields) | some (.primitive _ fields) => fields.all (guardCheck program n)
    | some (.cons first second) | some (.letValues _ first second) | some (.sequence first second) =>
        guardCheck program n first && guardCheck program n second
    | _ => false

/-- The guards of a program's `case` clauses. -/
def Program.guards (program : Program) : List Code :=
  program.code.toList.flatMap fun
    | .caseValues _ clauses => clauses.map Clause.guard
    | _ => []

/-- **A program whose guards are guard code**, checked to the depth of its size. -/
def Program.WellFormedGuards (program : Program) : Prop :=
  ∀ g ∈ program.guards, guardCheck program program.code.size g = true

instance (program : Program) : Decidable program.WellFormedGuards :=
  decidable_of_iff (program.guards.all fun g => guardCheck program program.code.size g) (by
    simp [Program.WellFormedGuards])

/-- Why a program is refused at entry. -/
inductive EntryRefusal where
  | illFormedGuard (guard : Code)
  deriving Repr, BEq

/-- **Entry**: a program whose guards are guard code starts; any other is refused with its first offending guard, and
never runs. -/
def Program.load (program : Program) : Except EntryRefusal MachineState :=
  match program.guards.find? (fun g => !guardCheck program program.code.size g) with
  | some g => .error (.illFormedGuard g)
  | none => .ok (begin program)

theorem Program.load_ok {program : Program} {s : MachineState} (loaded : program.load = .ok s) :
    s = begin program ∧ program.WellFormedGuards := by
  unfold Program.load at loaded
  split at loaded
  · cases loaded
  · rename_i none_
    cases loaded
    refine ⟨rfl, fun g member => ?_⟩
    have := List.find?_eq_none.mp none_ g member
    simpa using this

theorem Program.load_refused {program : Program} (illFormed : ¬ program.WellFormedGuards) :
    ∃ g, program.load = .error (.illFormedGuard g) := by
  unfold Program.load
  split
  · exact ⟨_, rfl⟩
  · rename_i none_
    exact absurd (fun g member => by simpa using List.find?_eq_none.mp none_ g member) illFormed

/-- The guards of a `case` instruction are guards of the program. -/
theorem Program.guard_mem {program : Program} {c argument : Code} {clauses : List Clause}
    (found : program.instruction? c = some (.caseValues argument clauses)) {clause : Clause}
    (member : clause ∈ clauses) : clause.guard ∈ program.guards := by
  unfold Program.instruction? at found
  obtain ⟨below, found⟩ := Array.getElem?_eq_some_iff.mp found
  simp only [Program.guards, List.mem_flatMap]
  refine ⟨.caseValues argument clauses, ?_, List.mem_map_of_mem member⟩
  rw [← found]
  exact Array.getElem_mem_toList below

/-! ## The outcome of guard code -/

/-- How guard code ends: with values, with a fault, or with an internal error. -/
inductive GuardOutcome where
  | returned (values : List Value)
  | faulted (fault : Fault)
  | failed (error : InternalError)

/-- Arguments evaluated left to right, each to one value; the first that does not stops them. -/
def evalArgs (evaluate : Code → Option GuardOutcome) : List Code → Option (Except GuardOutcome (List Value))
  | [] => some (.ok [])
  | first :: rest => (evaluate first).bind fun
    | .returned [value] => (evalArgs evaluate rest).map (·.map (value :: ·))
    | .returned values => some (.error (.failed (.returnArity 1 values.length)))
    | outcome => some (.error outcome)

/-- The outcome of a primitive on its arguments. -/
def GuardOutcome.ofPrimitive (result : PrimitiveResult) : GuardOutcome :=
  match result with
  | .ok (.ok value) => .returned [value]
  | .ok (.error fault) => .faulted fault
  | .error error => .failed error

/-- **The outcome of guard code**, to a depth. -/
def evalGuard (program : Program) : Nat → Code → Environment → Option GuardOutcome
  | 0, _, _ => none
  | n + 1, c, env => match program.instruction? c with
    | none => some (.failed (.missingCode c))
    | some (.literal datum) => some (.returned [.literal datum])
    | some (.variable index) => some (match env[index]? with
        | some value => .returned [value]
        | none => .failed (.unboundVariable index))
    | some (.values fields) => (evalArgs (fun f => evalGuard program n f env) fields).map fun
        | .ok values => .returned values
        | .error outcome => outcome
    | some (.tuple fields) => (evalArgs (fun f => evalGuard program n f env) fields).map fun
        | .ok values => .returned [.tuple values]
        | .error outcome => outcome
    | some (.cons first second) => (evalArgs (fun f => evalGuard program n f env) [first, second]).map fun
        | .ok [head, tail] => .returned [.cons head tail]
        | .ok values => .failed (.returnArity 2 values.length)
        | .error outcome => outcome
    | some (.primitive operator fields) => (evalArgs (fun f => evalGuard program n f env) fields).map fun
        | .ok values => GuardOutcome.ofPrimitive (operator.eval values)
        | .error outcome => outcome
    | some (.letValues arity argument body) => (evalGuard program n argument env).bind fun
        | .returned values =>
            if values.length = arity then evalGuard program n body (extend env values)
            else some (.failed (.returnArity arity values.length))
        | outcome => some outcome
    | some (.sequence first second) => (evalGuard program n first env).bind fun
        | .returned _ => evalGuard program n second env
        | outcome => some outcome
    | some _ => none

/-- **The size of guard code**, to a depth: one step per instruction, and one per value returned to its frame. -/
def guardSize (program : Program) : Nat → Code → Nat
  | 0, _ => 0
  | n + 1, c => match program.instruction? c with
    | some (.values fields) | some (.tuple fields) | some (.primitive _ fields) =>
        1 + (fields.map fun f => guardSize program n f + 1).sum
    | some (.cons first second) | some (.letValues _ first second) | some (.sequence first second) =>
        1 + (guardSize program n first + 1) + (guardSize program n second + 1)
    | _ => 1

theorem evalArgs_isSome {evaluate : Code → Option GuardOutcome} :
    ∀ {fields : List Code}, (∀ f ∈ fields, (evaluate f).isSome) → (evalArgs evaluate fields).isSome
  | [], _ => rfl
  | first :: rest, defined => by
      obtain ⟨o, found⟩ := Option.isSome_iff_exists.mp (defined first (List.mem_cons_self ..))
      have later := evalArgs_isSome (fun f member => defined f (List.mem_cons_of_mem _ member))
      simp only [evalArgs, found, Option.bind_some]
      rcases o with (_ | ⟨v, _ | _⟩) | f | e <;> simp [later]

/-- **Guard code has an outcome**: the check and the evaluation descend together. -/
theorem evalGuard_isSome (program : Program) :
    ∀ (n : Nat) (c : Code) (env : Environment), guardCheck program n c = true → (evalGuard program n c env).isSome
  | 0, _, _, checked => by cases checked
  | n + 1, c, env, checked => by
      unfold guardCheck at checked
      unfold evalGuard
      have ih := evalGuard_isSome program n
      cases found : program.instruction? c with
      | none => rfl
      | some instruction =>
          rw [found] at checked
          cases instruction <;> simp only [Bool.false_eq_true] at checked
          case literal => rfl
          case «variable» => rfl
          case values fields | tuple fields | primitive operator fields =>
            have defined := evalArgs_isSome (evaluate := fun f => evalGuard program n f env)
              (fields := fields) fun f member => ih f env (List.all_eq_true.mp checked f member)
            simpa only [Option.isSome_map] using defined
          case cons first second =>
            obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp checked
            have defined := evalArgs_isSome (evaluate := fun f => evalGuard program n f env)
              (fields := [first, second]) fun f member => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl
                · exact ih _ env c₁
                · exact ih _ env c₂
            simpa only [Option.isSome_map] using defined
          case letValues arity argument body =>
            obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp checked
            obtain ⟨o, found'⟩ := Option.isSome_iff_exists.mp (ih argument env c₁)
            simp only [found', Option.bind_some]
            rcases o with values | fault | error
            · by_cases arity' : values.length = arity
              · simp only [arity', ↓reduceIte]
                exact ih body _ c₂
              · simp [arity']
            · rfl
            · rfl
          case sequence first second =>
            obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp checked
            obtain ⟨o, found'⟩ := Option.isSome_iff_exists.mp (ih first env c₁)
            simp only [found', Option.bind_some]
            rcases o with values | fault | error
            · exact ih second env c₂
            · rfl
            · rfl

/-! ## The machine reaches the outcome -/

/-- The machine's state, or its internal error, where guard code with this outcome ends, at continuation `k`. -/
def GuardOutcome.state (k : Continuation) : GuardOutcome → Except InternalError MachineState
  | .returned values => .ok (.returned values k)
  | .faulted fault => .ok (raiseFault fault k)
  | .failed error => .error error

theorem advance_succ (program : Program) (m : Nat) (s : MachineState) :
    advance program (m + 1) s = match s.step? program with
      | .error error => .error error
      | .ok none => .ok s
      | .ok (some next) => advance program m next := rfl

theorem advance_evaluate (program : Program) (m : Nat) (c : Code) (env : Environment) (k : Continuation) :
    advance program (m + 1) (.evaluate c env k) = match evaluateInstruction program c env k with
      | .ok next => advance program m next
      | .error error => .error error := by
  rw [advance_succ]
  simp only [MachineState.step?]
  cases evaluateInstruction program c env k <;> rfl

theorem advance_returned (program : Program) (m : Nat) (values : List Value) (k : Continuation) :
    advance program (m + 1) (.returned values k) = match returnValues program values k with
      | .ok next => advance program m next
      | .error error => .error error := by
  rw [advance_succ]
  simp only [MachineState.step?]
  cases returnValues program values k <;> rfl

theorem advance_choose (program : Program) (m : Nat) (arguments : List Value) (clauses : List Clause)
    (env : Environment) (k : Continuation) :
    advance program (m + 1) (.choose arguments clauses env k) = match chooseClause arguments clauses env k with
      | .ok next => advance program m next
      | .error error => .error error := by
  rw [advance_succ]
  simp only [MachineState.step?]
  cases chooseClause arguments clauses env k <;> rfl

/-- One more step from where a run ends. -/
theorem advance_then {program : Program} {m : Nat} {s s' : MachineState} (reached : advance program m s = .ok s')
    (m' : Nat) : advance program (m + m') s = advance program m' s' := by
  rw [advance_add, reached]
  rfl

theorem advance_failed {program : Program} {m : Nat} {s : MachineState} {e : InternalError}
    (failed : advance program m s = .error e) (m' : Nat) : advance program (m + m') s = .error e := by
  rw [advance_add, failed]
  rfl

theorem advance_zero (program : Program) (s : MachineState) : advance program 0 s = .ok s := rfl

theorem finishBuild_primitive (program : Program) (operator : Primitive) (values : List Value) (k : Continuation) :
    finishBuild program (.primitive operator) values k = (GuardOutcome.ofPrimitive (operator.eval values)).state k := by
  simp only [finishBuild]
  rcases evaluated : operator.eval values with e | (f | v) <;>
    simp [GuardOutcome.ofPrimitive, GuardOutcome.state, bind, Except.bind, pure, Except.pure]

/-- A guard's own frames pass a fault on. -/
theorem raiseFault_gather (fault : Fault) (kind : Build) (rest : List Code) (env : Environment)
    (collected : List Value) (k : Continuation) :
    raiseFault fault (.gather kind rest env collected :: k) = raiseFault fault k := rfl

section Simulation

variable (program : Program) (n : Nat) (env : Environment)

/-- **Arguments in the machine**: from the first argument with its gather frame, the machine reaches the build of all
the values, or the outcome that stopped them. -/
theorem evalArgs_advance (kind : Build) (k : Continuation)
    (simulated : ∀ f o, evalGuard program n f env = some o → ∀ k', ∃ m, m ≤ guardSize program n f ∧
      advance program m (.evaluate f env k') = o.state k') :
    ∀ (rest : List Code) (first : Code) (collected : List Value) (r : Except GuardOutcome (List Value)),
      evalArgs (fun f => evalGuard program n f env) (first :: rest) = some r →
      ∃ m, m ≤ ((first :: rest).map fun f => guardSize program n f + 1).sum ∧
        advance program m (.evaluate first env (.gather kind rest env collected :: k)) =
          match r with
          | .ok values => finishBuild program kind (collected.reverse ++ values) k
          | .error outcome => outcome.state k
  | rest, first, collected, r, evaluated => by
      simp only [evalArgs] at evaluated
      cases found : evalGuard program n first env with
      | none => rw [found] at evaluated; cases evaluated
      | some o =>
          rw [found, Option.bind_some] at evaluated
          obtain ⟨m₁, bound₁, ran₁⟩ := simulated first o found (.gather kind rest env collected :: k)
          have total : ((first :: rest).map fun f => guardSize program n f + 1).sum =
              guardSize program n first + 1 + (rest.map fun f => guardSize program n f + 1).sum := by
            simp [List.map_cons, List.sum_cons]
          rcases o with values | fault | error
          · rcases values with _ | ⟨v, _ | ⟨w, more⟩⟩
            · dsimp only at evaluated
              obtain rfl := Option.some.inj evaluated
              refine ⟨m₁ + 1, by omega, ?_⟩
              rw [advance_then ran₁]
              rfl
            · cases rest with
              | nil =>
                  simp only [evalArgs, Option.map_some] at evaluated
                  obtain rfl := Option.some.inj evaluated
                  refine ⟨m₁ + 1, by omega, ?_⟩
                  rw [advance_then ran₁, advance_returned]
                  simp only [returnValues, oneValue, bind, Except.bind, List.reverse_cons]
                  show _ = finishBuild program kind (collected.reverse ++ [v]) k
                  cases finishBuild program kind (collected.reverse ++ [v]) k <;> rfl
              | cons second rest' =>
                  dsimp only at evaluated
                  cases later : evalArgs (fun f => evalGuard program n f env) (second :: rest') with
                  | none => rw [later] at evaluated; cases evaluated
                  | some r' =>
                      rw [later] at evaluated
                      simp only [Option.map_some, Option.some.injEq] at evaluated
                      subst evaluated
                      obtain ⟨m₂, bound₂, ran₂⟩ := evalArgs_advance kind k simulated rest' second (v :: collected) r'
                        later
                      refine ⟨m₁ + (m₂ + 1), ?_, ?_⟩
                      · simp only [List.map_cons, List.sum_cons] at bound₂ total ⊢
                        omega
                      · rw [advance_then ran₁, advance_returned]
                        simp only [returnValues, oneValue, bind, Except.bind, pure, Except.pure]
                        rw [ran₂]
                        rcases r' with outcome | values
                        · rfl
                        · simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
                          rfl
            · dsimp only at evaluated
              obtain rfl := Option.some.inj evaluated
              refine ⟨m₁ + 1, by omega, ?_⟩
              rw [advance_then ran₁]
              rfl
          · dsimp only at evaluated
            obtain rfl := Option.some.inj evaluated
            exact ⟨m₁, by omega, ran₁⟩
          · dsimp only at evaluated
            obtain rfl := Option.some.inj evaluated
            exact ⟨m₁, by omega, ran₁⟩

/-- **Guard code in the machine**: from any continuation, the machine reaches the outcome of guard code in at most
`guardSize` steps. A fault passes the guard's own frames, so it is raised to the continuation. -/
theorem evalGuard_advance : ∀ (n : Nat) (c : Code) (env : Environment) (o : GuardOutcome),
    evalGuard program n c env = some o → ∀ k : Continuation,
      ∃ m, m ≤ guardSize program n c ∧ advance program m (.evaluate c env k) = o.state k
  | 0, _, _, _, evaluated, _ => by cases evaluated
  | n + 1, c, env, o, evaluated, k => by
      have ih := evalGuard_advance n
      have simulated : ∀ env' f o', evalGuard program n f env' = some o' → ∀ k', ∃ m, m ≤ guardSize program n f ∧
          advance program m (.evaluate f env' k') = o'.state k' := fun env' f o' h k' => ih f env' o' h k'
      unfold evalGuard at evaluated
      unfold guardSize
      cases found : program.instruction? c with
      | none =>
          rw [found] at evaluated
          obtain rfl := Option.some.inj evaluated
          refine ⟨0 + 1, by simp, ?_⟩
          rw [advance_evaluate]
          simp [evaluateInstruction, found, GuardOutcome.state]
          rfl
      | some instruction =>
          cases instruction with
          | literal datum =>
              simp only [found] at evaluated ⊢
              obtain rfl := Option.some.inj evaluated
              refine ⟨0 + 1, by simp, ?_⟩
              rw [advance_evaluate]
              simp [evaluateInstruction, execute, found, pure, Except.pure]
              rfl
          | «variable» index =>
              simp only [found] at evaluated ⊢
              refine ⟨0 + 1, by simp, ?_⟩
              rw [advance_evaluate]
              cases bound : env[index]? with
              | none =>
                  simp only [bound, Option.some.injEq] at evaluated
                  subst evaluated
                  simp [evaluateInstruction, execute, found, bound]
                  rfl
              | some value =>
                  simp only [bound, Option.some.injEq] at evaluated
                  subst evaluated
                  simp [evaluateInstruction, execute, found, bound, pure, Except.pure]
                  rfl
          | values fields | tuple fields | primitive operator fields =>
              simp only [found] at evaluated ⊢
              cases fields with
              | nil =>
                  simp only [evalArgs, Option.map_some, Option.some.injEq] at evaluated
                  subst evaluated
                  refine ⟨0 + 1, by simp, ?_⟩
                  rw [advance_evaluate]
                  simp only [evaluateInstruction, execute, found, startArguments]
                  first
                    | (rw [finishBuild_primitive]; cases (GuardOutcome.ofPrimitive (operator.eval [])).state k <;> rfl)
                    | rfl
              | cons first rest =>
                  cases args : evalArgs (fun f => evalGuard program n f env) (first :: rest) with
                  | none => rw [args] at evaluated; cases evaluated
                  | some r =>
                      rw [args, Option.map_some, Option.some.injEq] at evaluated
                      subst evaluated
                      first
                        | (obtain ⟨m₂, bound₂, ran₂⟩ := evalArgs_advance program n env (.primitive operator) k
                              (simulated env) rest first [] r args
                           refine ⟨m₂ + 1, by simp only [List.map_cons, List.sum_cons] at bound₂ ⊢; omega, ?_⟩
                           rw [advance_evaluate]
                           simp only [evaluateInstruction, execute, found, startArguments,
                             ]
                           rw [ran₂]
                           rcases r with outcome | values
                           · rfl
                           · simp only [List.reverse_nil, List.nil_append]
                             exact finishBuild_primitive program operator values k)
                        | (obtain ⟨m₂, bound₂, ran₂⟩ := evalArgs_advance program n env .values k
                              (simulated env) rest first [] r args
                           refine ⟨m₂ + 1, by simp only [List.map_cons, List.sum_cons] at bound₂ ⊢; omega, ?_⟩
                           rw [advance_evaluate]
                           simp only [evaluateInstruction, execute, found, startArguments,
                             ]
                           rw [ran₂]
                           rcases r with outcome | values <;> rfl)
                        | (obtain ⟨m₂, bound₂, ran₂⟩ := evalArgs_advance program n env .tuple k
                              (simulated env) rest first [] r args
                           refine ⟨m₂ + 1, by simp only [List.map_cons, List.sum_cons] at bound₂ ⊢; omega, ?_⟩
                           rw [advance_evaluate]
                           simp only [evaluateInstruction, execute, found, startArguments,
                             ]
                           rw [ran₂]
                           rcases r with outcome | values <;> rfl)
          | cons first second =>
              simp only [found] at evaluated ⊢
              cases args : evalArgs (fun f => evalGuard program n f env) [first, second] with
              | none => rw [args] at evaluated; cases evaluated
              | some r =>
                  rw [args, Option.map_some, Option.some.injEq] at evaluated
                  subst evaluated
                  obtain ⟨m₂, bound₂, ran₂⟩ := evalArgs_advance program n env .cons k (simulated env) [second] first []
                    r args
                  have total : m₂ + 1 ≤ 1 + (guardSize program n first + 1) + (guardSize program n second + 1) := by
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at bound₂
                    omega
                  refine ⟨m₂ + 1, total, ?_⟩
                  rw [advance_evaluate]
                  simp only [evaluateInstruction, execute, found, startArguments]
                  rw [ran₂]
                  rcases r with outcome | values
                  · rfl
                  · rcases values with _ | ⟨a, _ | ⟨b, _ | ⟨c', more⟩⟩⟩ <;> rfl
          | letValues arity argument body =>
              simp only [found] at evaluated ⊢
              cases first : evalGuard program n argument env with
              | none => rw [first] at evaluated; cases evaluated
              | some o₁ =>
                  rw [first, Option.bind_some] at evaluated
                  obtain ⟨m₁, bound₁, ran₁⟩ := ih argument env o₁ first (.letValues arity body env :: k)
                  rcases o₁ with values | fault | error
                  · by_cases arity' : values.length = arity
                    · simp only [arity', ↓reduceIte] at evaluated
                      obtain ⟨m₃, bound₃, ran₃⟩ := ih body (extend env values) o evaluated k
                      refine ⟨(m₁ + (m₃ + 1)) + 1, by omega, ?_⟩
                      rw [advance_evaluate]
                      simp only [evaluateInstruction, execute, found, pure, Except.pure]
                      rw [advance_then ran₁, advance_returned]
                      simp only [GuardOutcome.state, returnValues, arity', ↓reduceIte, pure, Except.pure]
                      exact ran₃
                    · simp only [arity', ↓reduceIte, Option.some.injEq] at evaluated
                      subst evaluated
                      refine ⟨(m₁ + (0 + 1)) + 1, by omega, ?_⟩
                      rw [advance_evaluate]
                      simp only [evaluateInstruction, execute, found, pure, Except.pure]
                      rw [advance_then ran₁, advance_returned]
                      simp only [GuardOutcome.state, returnValues, arity', ↓reduceIte]
                      rfl
                  · obtain rfl := Option.some.inj evaluated
                    refine ⟨m₁ + 1, by omega, ?_⟩
                    rw [advance_evaluate]
                    simp only [evaluateInstruction, execute, found, pure, Except.pure]
                    exact ran₁
                  · obtain rfl := Option.some.inj evaluated
                    refine ⟨m₁ + 1, by omega, ?_⟩
                    rw [advance_evaluate]
                    simp only [evaluateInstruction, execute, found, pure, Except.pure]
                    exact ran₁
          | sequence first' second =>
              simp only [found] at evaluated ⊢
              cases first : evalGuard program n first' env with
              | none => rw [first] at evaluated; cases evaluated
              | some o₁ =>
                  rw [first, Option.bind_some] at evaluated
                  obtain ⟨m₁, bound₁, ran₁⟩ := ih first' env o₁ first (.sequence second env :: k)
                  rcases o₁ with values | fault | error
                  · obtain ⟨m₃, bound₃, ran₃⟩ := ih second env o evaluated k
                    refine ⟨(m₁ + (m₃ + 1)) + 1, by omega, ?_⟩
                    rw [advance_evaluate]
                    simp only [evaluateInstruction, execute, found, pure, Except.pure]
                    rw [advance_then ran₁, advance_returned]
                    simp only [GuardOutcome.state, returnValues, pure, Except.pure]
                    exact ran₃
                  · obtain rfl := Option.some.inj evaluated
                    refine ⟨m₁ + 1, by omega, ?_⟩
                    rw [advance_evaluate]
                    simp only [evaluateInstruction, execute, found, pure, Except.pure]
                    exact ran₁
                  · obtain rfl := Option.some.inj evaluated
                    refine ⟨m₁ + 1, by omega, ?_⟩
                    rw [advance_evaluate]
                    simp only [evaluateInstruction, execute, found, pure, Except.pure]
                    exact ran₁
          | lambda _ _ => simp only [found] at evaluated; cases evaluated
          | apply _ _ => simp only [found] at evaluated; cases evaluated
          | letRecursive _ _ => simp only [found] at evaluated; cases evaluated
          | caseValues _ _ => simp only [found] at evaluated; cases evaluated
          | actor _ _ => simp only [found] at evaluated; cases evaluated
          | matchFail _ => simp only [found] at evaluated; cases evaluated

end Simulation

/-- **Guard code finishes**: a guard that passes the check reaches its outcome from any continuation, within its size.
-/
theorem guard_total (program : Program) {n : Nat} {c : Code} (checked : guardCheck program n c = true)
    (env : Environment) (k : Continuation) :
    ∃ o m, evalGuard program n c env = some o ∧ m ≤ guardSize program n c ∧
      advance program m (.evaluate c env k) = o.state k := by
  obtain ⟨o, found⟩ := Option.isSome_iff_exists.mp (evalGuard_isSome program n c env checked)
  obtain ⟨m, bound, ran⟩ := evalGuard_advance program n c env o found k
  exact ⟨o, m, found, bound, ran⟩

end Mettapedia.Languages.Erlang
