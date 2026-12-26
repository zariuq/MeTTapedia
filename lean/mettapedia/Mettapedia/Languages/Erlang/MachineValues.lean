module

public import Mettapedia.Languages.Erlang.PatternProperties
public import Mettapedia.Languages.Erlang.Machine

/-!
# A step of the Erlang machine makes its values from those it has

The sequential machine (`Machine`) computes with literals, identities of processes, tuples, lists and closures. This
module says what no step of it does: make up a value whose parts it didn't have. A property of values *goes by parts*
(`ByParts`) if every literal has it, and a compound value has it exactly if its parts do. If all values in a state of
the machine have such a property, then so have all values in the next state (`ByParts.step`).

The property that this is made for is not to mention certain identities (`Value.Without`, `without_byParts`). So a
process that doesn't have an identity never gets it by computing, whatever its program says.
`GSLT/Coordination/InteractionLaws/ErlangIdentities` draws the consequence for processes that send each other messages.

A property that doesn't go by parts isn't kept (`Controls.needs_parts`). A number is no identity, and the machine has no
step that makes one of it (`Controls.number_is_no_identity`). This is a fact of the model: Erlang itself has a function
that makes an identity from a text (`list_to_pid/1` in the module `erlang`), and the model has none.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang

/-- **A property that goes by the parts of a value**: every literal has it, and a compound value has it exactly if its
parts have it. -/
structure ByParts (P : Value → Prop) : Prop where
  literal (l : Literal) : P (.literal l)
  tuple (fields : List Value) : P (.tuple fields) ↔ ∀ v ∈ fields, P v
  cons (head tail : Value) : P (.cons head tail) ↔ P head ∧ P tail
  closure (arity : Nat) (function : FunctionRef) (captured : List Value) :
    P (.closure arity function captured) ↔ ∀ v ∈ captured, P v

/-! ## The values in a state -/

section States

variable (P : Value → Prop)

/-- All values in a fault. -/
def Fault.All : Fault → Prop
  | .badarith | .badarg => True
  | .badfun value => P value
  | .badarity function arguments => P function ∧ ∀ v ∈ arguments, P v
  | .caseClause values => ∀ v ∈ values, P v
  | .matchFail reason => P reason

/-- All values in what is being built. -/
def Build.All : Build → Prop
  | .apply function => P function
  | _ => True

/-- All values in a frame. The error that a guard waits for ends the run, and goes nowhere else. -/
def Frame.All : Frame → Prop
  | .applyFunction _ environment => ∀ v ∈ environment, P v
  | .letValues _ _ environment => ∀ v ∈ environment, P v
  | .sequence _ environment => ∀ v ∈ environment, P v
  | .gather kind _ environment collected => kind.All P ∧ (∀ v ∈ environment, P v) ∧ ∀ v ∈ collected, P v
  | .caseArgument _ environment => ∀ v ∈ environment, P v
  | .guardResult arguments _ _ bound outer => (∀ v ∈ arguments, P v) ∧ (∀ v ∈ bound, P v) ∧ ∀ v ∈ outer, P v
  | .guardRequired _ arguments _ outer => (∀ v ∈ arguments, P v) ∧ ∀ v ∈ outer, P v
  | .matchFail => True

/-- All values in a request. Who sends to an identity has it. -/
def ActorRequest.All : ActorRequest → Prop
  | .spawn function => P function
  | .send receiver message => P (.pid receiver) ∧ P message
  | _ => True

/-- All values in a state of the machine. -/
def MachineState.All : MachineState → Prop
  | .evaluate _ environment continuation => (∀ v ∈ environment, P v) ∧ ∀ frame ∈ continuation, frame.All P
  | .returned values continuation => (∀ v ∈ values, P v) ∧ ∀ frame ∈ continuation, frame.All P
  | .choose arguments _ environment continuation =>
      (∀ v ∈ arguments, P v) ∧ (∀ v ∈ environment, P v) ∧ ∀ frame ∈ continuation, frame.All P
  | .request operation continuation => operation.All P ∧ ∀ frame ∈ continuation, frame.All P
  | .halted (.ok values) => ∀ v ∈ values, P v
  | .halted (.error fault) => fault.All P

variable {P}

theorem Fault.All.mono {Q : Value → Prop} (more : ∀ v, P v → Q v) {fault : Fault} (has : fault.All P) :
    fault.All Q := by
  cases fault with
  | badarith | badarg => trivial
  | badfun value => exact more _ has
  | badarity function arguments => exact ⟨more _ has.1, fun v member => more v (has.2 v member)⟩
  | caseClause values => exact fun v member => more v (has v member)
  | matchFail reason => exact more _ has

theorem Build.All.mono {Q : Value → Prop} (more : ∀ v, P v → Q v) {kind : Build} (has : kind.All P) :
    kind.All Q := by
  cases kind with
  | apply function => exact more _ has
  | _ => trivial

theorem Frame.All.mono {Q : Value → Prop} (more : ∀ v, P v → Q v) {frame : Frame} (has : frame.All P) :
    frame.All Q := by
  have each : ∀ {values : List Value}, (∀ v ∈ values, P v) → ∀ v ∈ values, Q v := fun all v member =>
    more v (all v member)
  cases frame with
  | applyFunction | letValues | sequence | caseArgument => exact each has
  | gather => exact ⟨has.1.mono more, each has.2.1, each has.2.2⟩
  | guardResult => exact ⟨each has.1, each has.2.1, each has.2.2⟩
  | guardRequired => exact ⟨each has.1, each has.2⟩
  | matchFail => trivial

theorem ActorRequest.All.mono {Q : Value → Prop} (more : ∀ v, P v → Q v) {operation : ActorRequest}
    (has : operation.All P) : operation.All Q := by
  cases operation with
  | spawn function => exact more _ has
  | send receiver message => exact ⟨more _ has.1, more _ has.2⟩
  | _ => trivial

/-- A weaker property holds of all values, too. -/
theorem MachineState.All.mono {Q : Value → Prop} (more : ∀ v, P v → Q v) {state : MachineState} (has : state.All P) :
    state.All Q := by
  have each : ∀ {values : List Value}, (∀ v ∈ values, P v) → ∀ v ∈ values, Q v := fun all v member =>
    more v (all v member)
  have frames : ∀ {continuation : Continuation}, (∀ frame ∈ continuation, frame.All P) →
      ∀ frame ∈ continuation, frame.All Q := fun all frame member => (all frame member).mono more
  cases state with
  | evaluate => exact ⟨each has.1, frames has.2⟩
  | returned => exact ⟨each has.1, frames has.2⟩
  | choose => exact ⟨each has.1, each has.2.1, frames has.2.2⟩
  | request => exact ⟨has.1.mono more, frames has.2⟩
  | halted result =>
      cases result with
      | ok values => exact each has
      | error fault => exact Fault.All.mono more has

end States

namespace ByParts

variable {P : Value → Prop} (parts : ByParts P)

include parts

theorem boolean (b : Bool) : P (Erlang.boolean b) := parts.literal _

/-! ## Patterns and environments -/

/-- What a pattern binds is a part of the value that it matches. -/
theorem matchPattern (environment : Environment) (pattern : MatchPattern) : ∀ (value : Value) (bindings : List Value),
    P value → Erlang.matchPattern environment pattern value = .ok (some bindings) → ∀ v ∈ bindings, P v := by
  refine MatchPattern.rec
    (motive_1 := fun pattern => ∀ (value : Value) (bindings : List Value), P value →
      Erlang.matchPattern environment pattern value = .ok (some bindings) → ∀ v ∈ bindings, P v)
    (motive_2 := fun patterns => ∀ (values : List Value) (bindings : List Value), (∀ v ∈ values, P v) →
      matchFields environment patterns values = .ok (some bindings) → ∀ v ∈ bindings, P v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pattern
  · intro value bindings has matched
    simp only [Erlang.matchPattern, Except.ok.injEq, Option.some.injEq] at matched
    subst matched
    simpa using has
  · intro value bindings _ matched
    simp only [Erlang.matchPattern, Except.ok.injEq, Option.some.injEq] at matched
    subst matched
    simp
  · intro expected value bindings _ matched
    simp only [Erlang.matchPattern] at matched
    cases same : sameData (.literal expected) value with
    | error _ => simp [same, Except.map] at matched
    | ok b =>
        cases b <;> simp [same, Except.map] at matched
        subst matched
        simp
  · intro index value bindings _ matched
    simp only [Erlang.matchPattern] at matched
    cases found : environment[index]? with
    | none => simp [found] at matched
    | some existing =>
        cases same : sameData existing value with
        | error _ => simp [found, same, Except.map] at matched
        | ok b =>
            cases b <;> simp [found, same, Except.map] at matched
            subst matched
            simp
  · intro pattern ih value bindings has matched
    simp only [Erlang.matchPattern] at matched
    cases found : Erlang.matchPattern environment pattern value with
    | error _ => simp [found, Except.map] at matched
    | ok inner =>
        cases inner with
        | none => simp [found, Except.map] at matched
        | some inner =>
            simp only [found, Except.map, Option.map_some, Except.ok.injEq, Option.some.injEq] at matched
            subst matched
            intro v member
            rcases List.mem_cons.mp member with rfl | member
            · exact has
            · exact ih value inner has found v member
  · intro fields ih value bindings has matched
    cases value
    case tuple actual => exact ih actual bindings ((parts.tuple _).mp has) matched
    all_goals simp [Erlang.matchPattern] at matched
  · intro head tail firstIH restIH value bindings has matched
    cases value
    case cons first rest =>
      simp only [Erlang.matchPattern] at matched
      obtain ⟨a, b, firstMatch, restMatch, rfl⟩ := both_isOk_some matched
      obtain ⟨hasFirst, hasRest⟩ := (parts.cons _ _).mp has
      intro v member
      rcases List.mem_append.mp member with member | member
      · exact firstIH first _ hasFirst firstMatch v member
      · exact restIH rest _ hasRest restMatch v member
    all_goals simp [Erlang.matchPattern] at matched
  · intro values bindings _ matched
    cases values <;> simp [matchFields] at matched
    subst matched
    simp
  · intro pattern rest firstIH restIH values bindings has matched
    cases values with
    | nil => simp [matchFields] at matched
    | cons first tail =>
        simp only [matchFields] at matched
        obtain ⟨a, b, firstMatch, restMatch, rfl⟩ := both_isOk_some matched
        intro v member
        rcases List.mem_append.mp member with member | member
        · exact firstIH first _ (has _ List.mem_cons_self) firstMatch v member
        · exact restIH tail _ (fun v later => has v (List.mem_cons_of_mem _ later)) restMatch v member

theorem matchFields (environment : Environment) (patterns : List MatchPattern) {values bindings : List Value}
    (has : ∀ v ∈ values, P v) (matched : Erlang.matchFields environment patterns values = .ok (some bindings)) :
    ∀ v ∈ bindings, P v :=
  parts.matchPattern environment (.tuple patterns) (.tuple values) bindings ((parts.tuple _).mpr has) matched

omit parts in
theorem extend {environment bindings : List Value} (outer : ∀ v ∈ environment, P v) (inner : ∀ v ∈ bindings, P v) :
    ∀ v ∈ Erlang.extend environment bindings, P v := by
  intro v member
  rcases List.mem_append.mp member with member | member
  · exact inner v (List.mem_reverse.mp member)
  · exact outer v member

theorem recursiveEnvironment (group : Code) (definitions : List FunctionDefinition) {captured : List Value}
    (has : ∀ v ∈ captured, P v) : ∀ v ∈ Erlang.recursiveEnvironment group definitions captured, P v := by
  refine extend has fun v member => ?_
  obtain ⟨⟨definition, slot⟩, _, rfl⟩ := List.mem_map.mp member
  exact (parts.closure _ _ _).mpr has

/-! ## Primitives -/

omit parts in
/-- A primitive answers with a literal, or with a fault that has no values. -/
theorem primitive_answers (operator : Primitive) (arguments : List Value) {answer : Except Fault Value}
    (found : operator.eval arguments = .ok answer) :
    (∃ l, answer = .ok (.literal l)) ∨ answer = .error .badarith ∨ answer = .error .badarg := by
  cases operator <;> simp only [Primitive.eval] at found <;> split at found
  all_goals first
    | (cases found; first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    | (split at found <;> cases found <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    | (rename_i left right
       cases same : sameData left right <;> rw [same] at found <;> cases found
       exact Or.inl ⟨_, rfl⟩)
    | (rename_i left right
       cases same : compareData left right <;> rw [same] at found <;> cases found
       exact Or.inl ⟨_, rfl⟩)

/-! ## The step -/

omit parts in
/-- A fault goes to the next guard, or ends the run. -/
theorem raiseFault {fault : Fault} (own : fault.All P) {continuation : Continuation}
    (rest : ∀ frame ∈ continuation, frame.All P) : (Erlang.raiseFault fault continuation).All P := by
  induction continuation with
  | nil => exact own
  | cons frame continuation ih =>
      have here := rest frame List.mem_cons_self
      have later : ∀ frame ∈ continuation, frame.All P := fun f member => rest f (List.mem_cons_of_mem _ member)
      cases frame with
      | guardResult arguments clauses body bound outer => exact ⟨here.1, here.2.2, later⟩
      | guardRequired required arguments clauses outer => exact ⟨here.1, here.2, later⟩
      | _ => exact ih later

theorem applyClosure {program : Program} {function : Value} {arguments : List Value} {continuation : Continuation}
    {next : MachineState} (own : P function) (given : ∀ v ∈ arguments, P v)
    (rest : ∀ frame ∈ continuation, frame.All P)
    (step : Erlang.applyClosure program function arguments continuation = .ok next) : next.All P := by
  cases function with
  | closure arity reference captured =>
      have inside := (parts.closure _ _ _).mp own
      simp only [Erlang.applyClosure] at step
      split at step
      · cases step
        exact raiseFault (fault := .badarity _ _) ⟨own, given⟩ rest
      · cases reference with
        | lambda code =>
            simp only at step
            split at step
            · split at step
              · cases step
                exact ⟨extend inside given, rest⟩
              · cases step
            · cases step
        | recursive group slot =>
            simp only at step
            split at step
            · split at step
              · split at step
                · cases step
                · cases step
                  exact ⟨extend (parts.recursiveEnvironment _ _ inside) given, rest⟩
              · cases step
            · cases step
  | _ =>
      cases step
      exact raiseFault (fault := .badfun _) own rest

omit parts in
theorem actorRequest {operation : ActorOperation} {arguments : List Value} {continuation : Continuation}
    {next : MachineState} (given : ∀ v ∈ arguments, P v) (rest : ∀ frame ∈ continuation, frame.All P)
    (step : Erlang.actorRequest operation arguments continuation = .ok next) : next.All P := by
  simp only [Erlang.actorRequest] at step
  split at step
  · cases step
  · split at step
    · rename_i request found
      cases step
      refine ⟨?_, rest⟩
      split at found <;> cases found
      case h_2 => exact given _ List.mem_cons_self
      case h_3 => exact ⟨given _ List.mem_cons_self, given _ (by simp)⟩
      all_goals exact trivial
    · rename_i fault found
      cases step
      split at found <;> cases found
      exact raiseFault (fault := .badarg) trivial rest

theorem finishBuild {program : Program} {kind : Build} {values : List Value} {continuation : Continuation}
    {next : MachineState} (own : kind.All P) (given : ∀ v ∈ values, P v) (rest : ∀ frame ∈ continuation, frame.All P)
    (step : Erlang.finishBuild program kind values continuation = .ok next) : next.All P := by
  cases kind with
  | values => cases step; exact ⟨given, rest⟩
  | tuple => cases step; exact ⟨by simpa using (parts.tuple _).mpr given, rest⟩
  | cons =>
      simp only [Erlang.finishBuild] at step
      split at step <;> cases step
      exact ⟨by simpa using (parts.cons _ _).mpr ⟨given _ List.mem_cons_self, given _ (by simp)⟩, rest⟩
  | apply function => exact parts.applyClosure own given rest step
  | primitive operator =>
      simp only [Erlang.finishBuild] at step
      cases found : operator.eval values with
      | error error => rw [found] at step; cases step
      | ok answer =>
          rw [found] at step
          rcases primitive_answers operator values found with ⟨l, rfl⟩ | rfl | rfl <;> cases step
          · exact ⟨by simpa using parts.literal l, rest⟩
          · exact raiseFault (fault := .badarith) trivial rest
          · exact raiseFault (fault := .badarg) trivial rest
  | actor operation => exact actorRequest given rest step

theorem startArguments {program : Program} {kind : Build} {arguments : List Code} {environment : Environment}
    {continuation : Continuation} {next : MachineState} (own : kind.All P) (has : ∀ v ∈ environment, P v)
    (rest : ∀ frame ∈ continuation, frame.All P)
    (step : Erlang.startArguments program kind arguments environment continuation = .ok next) : next.All P := by
  cases arguments with
  | nil => exact parts.finishBuild own (by simp) rest step
  | cons first later =>
      cases step
      refine ⟨has, fun frame member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨own, has, by simp⟩
      · exact rest frame member

omit parts in
/-- One more frame. -/
theorem onto {frame : Frame} {continuation : Continuation} (own : frame.All P)
    (rest : ∀ frame ∈ continuation, frame.All P) : ∀ f ∈ frame :: continuation, f.All P := fun f member =>
  (List.mem_cons.mp member).elim (fun same => same ▸ own) (rest f)

theorem execute {program : Program} {reference : Code} {instruction : Instruction} {environment : Environment}
    {continuation : Continuation} {next : MachineState} (has : ∀ v ∈ environment, P v)
    (rest : ∀ frame ∈ continuation, frame.All P)
    (step : Erlang.execute program reference instruction environment continuation = .ok next) : next.All P := by
  cases instruction with
  | literal value => cases step; exact ⟨by simpa using parts.literal value, rest⟩
  | «variable» index =>
      simp only [Erlang.execute] at step
      split at step
      · rename_i value found
        cases step
        exact ⟨by simpa using has value (List.mem_of_getElem? found), rest⟩
      · cases step
  | lambda arity body => cases step; exact ⟨by simpa using (parts.closure _ _ _).mpr has, rest⟩
  | apply function arguments => cases step; exact ⟨has, onto (frame := .applyFunction _ _) has rest⟩
  | letValues arity argument body => cases step; exact ⟨has, onto (frame := .letValues _ _ _) has rest⟩
  | letRecursive definitions body => cases step; exact ⟨parts.recursiveEnvironment _ _ has, rest⟩
  | sequence first second => cases step; exact ⟨has, onto (frame := .sequence _ _) has rest⟩
  | values fields => exact parts.startArguments (kind := .values) trivial has rest step
  | tuple fields => exact parts.startArguments (kind := .tuple) trivial has rest step
  | cons head tail =>
      exact parts.startArguments (program := program) (kind := .cons) (arguments := [head, tail]) trivial has rest step
  | caseValues argument clauses => cases step; exact ⟨has, onto (frame := .caseArgument _ _) has rest⟩
  | primitive operator arguments => exact parts.startArguments (kind := .primitive _) trivial has rest step
  | actor operation arguments => exact parts.startArguments (kind := .actor _) trivial has rest step
  | matchFail reason => cases step; exact ⟨has, onto (frame := .matchFail) trivial rest⟩

omit parts in
theorem oneValue {values : List Value} {value : Value} (given : ∀ v ∈ values, P v)
    (found : Erlang.oneValue values = .ok value) : P value := by
  unfold Erlang.oneValue at found
  split at found <;> cases found
  exact given _ List.mem_cons_self

theorem returnValues {program : Program} {values : List Value} {continuation : Continuation} {next : MachineState}
    (given : ∀ v ∈ values, P v) (rest : ∀ frame ∈ continuation, frame.All P)
    (step : Erlang.returnValues program values continuation = .ok next) : next.All P := by
  cases continuation with
  | nil => cases step; exact given
  | cons frame continuation =>
      have own := rest frame List.mem_cons_self
      replace rest : ∀ frame ∈ continuation, frame.All P := fun f member => rest f (List.mem_cons_of_mem _ member)
      cases frame with
      | applyFunction arguments environment =>
          simp only [Erlang.returnValues] at step
          cases found : Erlang.oneValue values with
          | error error => rw [found] at step; cases step
          | ok function =>
              rw [found] at step
              exact parts.startArguments (kind := .apply function) (oneValue given found) own rest step
      | letValues arity body environment =>
          simp only [Erlang.returnValues] at step
          split at step <;> cases step
          exact ⟨extend own given, rest⟩
      | sequence second environment => cases step; exact ⟨own, rest⟩
      | gather kind remaining environment collected =>
          simp only [Erlang.returnValues] at step
          cases found : Erlang.oneValue values with
          | error error => rw [found] at step; cases step
          | ok value =>
              rw [found] at step
              have all : ∀ v ∈ value :: collected, P v := fun v member =>
                (List.mem_cons.mp member).elim (fun same => same ▸ oneValue given found) (own.2.2 v)
              cases remaining with
              | nil => exact parts.finishBuild own.1 (fun v member => all v (List.mem_reverse.mp member)) rest step
              | cons first later =>
                  cases step
                  exact ⟨own.2.1, onto (frame := .gather _ _ _ _) ⟨own.1, own.2.1, all⟩ rest⟩
      | caseArgument clauses environment => cases step; exact ⟨given, own, rest⟩
      | guardResult arguments clauses body bound outer =>
          simp only [Erlang.returnValues] at step
          split at step <;> cases step
          · exact ⟨own.2.1, rest⟩
          · exact ⟨own.1, own.2.2, rest⟩
      | guardRequired required arguments clauses outer =>
          simp only [Erlang.returnValues] at step
          split at step <;> cases step
          exact ⟨own.1, own.2, rest⟩
      | matchFail =>
          simp only [Erlang.returnValues] at step
          cases found : Erlang.oneValue values with
          | error error => rw [found] at step; cases step
          | ok reason =>
              rw [found] at step
              cases step
              exact raiseFault (fault := .matchFail _) (oneValue given found) rest

theorem chooseClause {arguments : List Value} {clauses : List Clause} {environment : Environment}
    {continuation : Continuation} {next : MachineState} (given : ∀ v ∈ arguments, P v) (has : ∀ v ∈ environment, P v)
    (rest : ∀ frame ∈ continuation, frame.All P)
    (step : Erlang.chooseClause arguments clauses environment continuation = .ok next) : next.All P := by
  cases clauses with
  | nil => cases step; exact raiseFault (fault := .caseClause _) given rest
  | cons clause later =>
      simp only [Erlang.chooseClause] at step
      split at step
      · cases step
        exact ⟨given, has, rest⟩
      · rename_i bindings found
        cases step
        have bound := extend has (parts.matchFields _ _ given found)
        exact ⟨bound, onto (frame := .guardResult _ _ _ _ _) ⟨given, bound, has⟩ rest⟩
      · split at step
        · rename_i bindings found
          cases step
          exact ⟨extend has (parts.matchFields _ _ given found),
            onto (frame := .guardRequired _ _ _ _) ⟨given, has⟩ rest⟩
        · cases step

/-- **A step makes its values from those it has.** If all values in a state have a property that goes by the parts of a
value, then so have all in the next state. -/
theorem step {program : Program} {state next : MachineState} (has : state.All P)
    (step : state.step? program = .ok (some next)) : next.All P := by
  cases state with
  | evaluate reference environment continuation =>
      cases found : evaluateInstruction program reference environment continuation with
      | error error => simp only [MachineState.step?, found] at step; cases step
      | ok result =>
          simp only [MachineState.step?, found] at step
          cases step
          unfold evaluateInstruction at found
          split at found
          · exact parts.execute has.1 has.2 found
          · cases found
  | returned values continuation =>
      cases found : Erlang.returnValues program values continuation with
      | error error => simp only [MachineState.step?, found] at step; cases step
      | ok result =>
          simp only [MachineState.step?, found] at step
          cases step
          exact parts.returnValues has.1 has.2 found
  | choose arguments clauses environment continuation =>
      cases found : Erlang.chooseClause arguments clauses environment continuation with
      | error error => simp only [MachineState.step?, found] at step; cases step
      | ok result =>
          simp only [MachineState.step?, found] at step
          cases step
          exact parts.chooseClause has.1 has.2.1 has.2.2 found
  | request operation continuation => cases step
  | halted result => cases step

end ByParts

/-! ## The identities in a value -/

/-- The identity `n` is in the value: the value is this identity, or it is in a part. -/
inductive Value.Mentions (n : Nat) : Value → Prop
  | itself : Mentions n (.pid n)
  | field {fields : List Value} {v : Value} (member : v ∈ fields) (inside : v.Mentions n) : Mentions n (.tuple fields)
  | head {head tail : Value} (inside : head.Mentions n) : Mentions n (.cons head tail)
  | tail {head tail : Value} (inside : tail.Mentions n) : Mentions n (.cons head tail)
  | captured {arity : Nat} {function : FunctionRef} {captured : List Value} {v : Value} (member : v ∈ captured)
      (inside : v.Mentions n) : Mentions n (.closure arity function captured)

/-- None of these identities is in the value. -/
def Value.Without (hidden : Nat → Prop) (v : Value) : Prop := ∀ n, hidden n → ¬ v.Mentions n

theorem Value.mentions_pid {n m : Nat} : (Value.pid m).Mentions n ↔ m = n :=
  ⟨fun mentions => by cases mentions; rfl, fun same => same ▸ .itself⟩

theorem Value.pid_without {hidden : Nat → Prop} {m : Nat} : (Value.pid m).Without hidden ↔ ¬ hidden m :=
  ⟨fun without here => without m here .itself, fun not _ here mentions =>
    not (Value.mentions_pid.mp mentions ▸ here)⟩

theorem Value.Without.mono {fewer hidden : Nat → Prop} (among : ∀ n, fewer n → hidden n) {v : Value}
    (without : v.Without hidden) : v.Without fewer := fun n here => without n (among n here)

/-- **To have none of these identities goes by the parts of a value.** -/
theorem without_byParts (hidden : Nat → Prop) : ByParts (Value.Without hidden) where
  literal l := fun n _ mentions => by cases mentions
  tuple fields := ⟨fun without v member n here inside => without n here (.field member inside),
    fun each n here mentions => by cases mentions with | field member inside => exact each _ member n here inside⟩
  cons head tail := ⟨fun without => ⟨fun n here inside => without n here (.head inside),
      fun n here inside => without n here (.tail inside)⟩,
    fun both n here mentions => by
      cases mentions with
      | head inside => exact both.1 n here inside
      | tail inside => exact both.2 n here inside⟩
  closure arity function captured := ⟨fun without v member n here inside => without n here (.captured member inside),
    fun each n here mentions => by cases mentions with | captured member inside => exact each _ member n here inside⟩

/-! ## Examples -/

namespace Controls

/-- To be no tuple. Every literal has this property, but a tuple of literals hasn't. -/
def NoTuple : Value → Prop
  | .tuple _ => False
  | _ => True

/-- **The property has to go by the parts.** The machine has two numbers, neither a tuple, and makes a tuple of them. -/
theorem needs_parts : ∃ state next : MachineState, state.All NoTuple ∧ state.step? ⟨#[], 0⟩ = .ok (some next) ∧
    ¬ next.All NoTuple := by
  refine ⟨.returned [.literal (.integer 2)] [.gather .tuple [] [] [.literal (.integer 1)]], _, ?_, rfl, ?_⟩
  · simp [MachineState.All, Frame.All, Build.All, NoTuple]
  · simp [MachineState.All, NoTuple]

/-- **A number is no identity**: to send a message to a number is a fault. -/
theorem number_is_no_identity (n : Nat) (message : Value) :
    (MachineState.returned [message] [.gather (.actor .send) [] [] [.literal (.integer n)]]).step? ⟨#[], 0⟩ =
      .ok (some (.halted (.error .badarg))) := rfl

/-- With the identity in the place of the number the same step asks for the message to be sent. -/
theorem identity_is_one (n : Nat) (message : Value) :
    (MachineState.returned [message] [.gather (.actor .send) [] [] [.pid n]]).step? ⟨#[], 0⟩ =
      .ok (some (.request (.send n message) [])) := rfl

end Controls

#print axioms ByParts.step
#print axioms without_byParts
#print axioms Controls.needs_parts
#print axioms Controls.number_is_no_identity
#print axioms Controls.identity_is_one

end Mettapedia.Languages.Erlang
