module

public import Mettapedia.Languages.Erlang.GuardTotality
public import Mettapedia.Languages.Erlang.ClauseDispatch

/-!
# The machine's clause choice is Erlang's clause selection

On guards that pass the guard check, the machine's choice of a clause is `ClauseDispatch.select`, with the guards'
verdicts given by running them (`guardVerdict`). The choice is reached in finitely many steps.

* `choose_select`:
  * where selection dispatches, the machine reaches the clause's body in the environment its bindings extend;
  * where selection is exhausted, the machine raises `case_clause`;
  * where selection is pending, the machine stops with an internal error.
* Patterns that need the identity profile beside a guard that does not return `true` pass to the next clause, in the
  machine as in selection.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang

open Mettapedia.OSLF.MeTTaIL.Syntax
open TermEncoding
open ClauseDispatch (select selectWith sharedBindings)
open Mettapedia.GSLT.Control (Resolution)

/-- **The machine's verdict on a guard**: true where it returns the atom `true`, false where it returns anything else
or raises a fault, none where it stops with an internal error. -/
def guardVerdict (program : Program) (guard : Code) (env : Environment) : Option Bool :=
  match evalGuard program program.code.size guard env with
  | some (.returned values) => some (acceptsGuard values)
  | some (.faulted _) => some false
  | _ => none

/-- The machine's verdict on a guard, in an environment given as terms. -/
noncomputable def machineVerdict (program : Program) (guard : Code) (terms : List Pattern) : Option Bool :=
  match terms.mapM (decode value) with
  | some env => guardVerdict program guard env
  | none => none

theorem mapM_decode_values : ∀ env : Environment, (env.map value).mapM (decode value) = some env
  | [] => rfl
  | v :: rest => by
      simp only [List.map_cons, List.mapM_cons, decode_encode value_injective, mapM_decode_values rest]
      rfl

theorem machineVerdict_values (program : Program) (guard : Code) (env : Environment) :
    machineVerdict program guard (env.map value) = guardVerdict program guard env := by
  simp only [machineVerdict, mapM_decode_values]

/-- The machine run from a clause choice that selection's outcome describes. -/
def ChoiceReached (program : Program) (arguments : List Value) (clauses : List Clause) (env : Environment)
    (k : Continuation) : Resolution Nat (Code × List Pattern) → Prop
  | .dispatched _ (body, terms) => ∃ m bound, terms = bound.map value ∧
      advance program m (.choose arguments clauses env k) = .ok (.evaluate body bound k)
  | .exhausted => ∃ m, advance program m (.choose arguments clauses env k) = .ok (raiseFault (.caseClause arguments) k)
  | .pending _ => ∃ m e, advance program m (.choose arguments clauses env k) = .error e

/-- A run that reaches the remaining clauses reaches what they reach. -/
theorem ChoiceReached.of_next {program : Program} {arguments : List Value} {clause : Clause} {rest : List Clause}
    {env : Environment} {k : Continuation} {m₀ : Nat}
    (passed : advance program m₀ (.choose arguments (clause :: rest) env k) = .ok (.choose arguments rest env k))
    {r : Resolution Nat (Code × List Pattern)} (reached : ChoiceReached program arguments rest env k r) :
    ChoiceReached program arguments (clause :: rest) env k r := by
  rcases r with ⟨label, body, terms⟩ | label | _
  · obtain ⟨m, bound, same, ran⟩ := reached
    exact ⟨m₀ + m, bound, same, by rw [advance_then passed, ran]⟩
  · obtain ⟨m, e, ran⟩ := reached
    exact ⟨m₀ + m, e, by rw [advance_then passed, ran]⟩
  · obtain ⟨m, ran⟩ := reached
    exact ⟨m₀ + m, by rw [advance_then passed, ran]⟩

/-- **The machine chooses as Erlang selects**, on clauses whose guards pass the check: finitely, and with the guards'
verdicts given by running them. -/
theorem choose_select (program : Program) (env : Environment) (arguments : List Value) (k : Continuation) :
    ∀ (index : Nat) (clauses : List Clause),
      (∀ clause ∈ clauses, guardCheck program program.code.size clause.guard = true) →
        ChoiceReached program arguments clauses env k (select (machineVerdict program) env arguments index clauses)
  | _, [], _ => ⟨0 + 1, by rw [advance_choose]; rfl⟩
  | index, clause :: rest, checked => by
      have ih := choose_select program env arguments k (index + 1) rest
        fun c member => checked c (List.mem_cons_of_mem _ member)
      have guarded := checked clause (List.mem_cons_self ..)
      simp only [select, selectWith]
      cases matched : matchFields env clause.patterns arguments with
      | ok found =>
          cases found with
          | none =>
              exact ChoiceReached.of_next (m₀ := 0 + 1)
                (by rw [advance_choose, choose_failed_pattern _ _ _ _ _ matched]; rfl) ih
          | some bs =>
              obtain ⟨o, m₁, evaluated, -, ran⟩ := guard_total program guarded (extend env bs)
                (.guardResult arguments rest clause.body (extend env bs) env :: k)
              have start : advance program (0 + 1) (.choose arguments (clause :: rest) env k) =
                  .ok (.evaluate clause.guard (extend env bs)
                    (.guardResult arguments rest clause.body (extend env bs) env :: k)) := by
                rw [advance_choose, choose_matched_pattern _ _ _ _ _ _ matched]; rfl
              dsimp only
              rw [machineVerdict_values]
              simp only [guardVerdict, evaluated]
              rcases o with values | fault | error <;> dsimp only
              · cases accepted : acceptsGuard values <;> dsimp only
                · refine ChoiceReached.of_next (m₀ := (0 + 1) + (m₁ + (0 + 1))) ?_ ih
                  rw [advance_then start, advance_then ran, advance_returned]
                  simp only [returnValues, accepted, Bool.false_eq_true, ↓reduceIte]
                  rfl
                · refine ⟨(0 + 1) + (m₁ + (0 + 1)), extend env bs, rfl, ?_⟩
                  rw [advance_then start, advance_then ran, advance_returned]
                  simp only [returnValues, accepted, ↓reduceIte]
                  rfl
              · exact ChoiceReached.of_next (m₀ := (0 + 1) + m₁) (by rw [advance_then start, ran]; rfl) ih
              · exact ⟨(0 + 1) + m₁, error, by rw [advance_then start, ran]; rfl⟩
      | error required =>
          obtain ⟨bs, -, erased⟩ := matchFields_required_shared env clause.patterns arguments required matched
          have assumed : sharedBindings env arguments clause.patterns = some bs := by
            simp [sharedBindings, erased]
          obtain ⟨o, m₁, evaluated, -, ran⟩ := guard_total program guarded (extend env bs)
            (.guardRequired required arguments rest env :: k)
          have start : advance program (0 + 1) (.choose arguments (clause :: rest) env k) =
              .ok (.evaluate clause.guard (extend env bs) (.guardRequired required arguments rest env :: k)) := by
            rw [advance_choose, choose_profile_required _ _ _ _ _ _ _ matched erased]; rfl
          dsimp only
          rw [assumed, Option.bind_some, machineVerdict_values]
          simp only [guardVerdict, evaluated]
          rcases o with values | fault | error <;> dsimp only
          · cases accepted : acceptsGuard values <;> dsimp only
            · refine ChoiceReached.of_next (m₀ := (0 + 1) + (m₁ + (0 + 1))) ?_ ih
              rw [advance_then start, advance_then ran, advance_returned]
              simp only [returnValues, accepted, Bool.false_eq_true, ↓reduceIte]
              rfl
            · refine ⟨(0 + 1) + (m₁ + (0 + 1)), required, ?_⟩
              rw [advance_then start, advance_then ran, advance_returned]
              simp only [returnValues, accepted, ↓reduceIte]
              rfl
          · exact ChoiceReached.of_next (m₀ := (0 + 1) + m₁) (by rw [advance_then start, ran]; rfl) ih
          · exact ⟨(0 + 1) + m₁, error, by rw [advance_then start, ran]; rfl⟩

/-- **On a program whose guards pass the check**, a `case` of the program chooses as Erlang selects. -/
theorem choose_select_of_case {program : Program} (wellFormed : program.WellFormedGuards) {c argument : Code}
    {clauses : List Clause} (found : program.instruction? c = some (.caseValues argument clauses))
    (env : Environment) (arguments : List Value) (k : Continuation) (index : Nat) :
    ChoiceReached program arguments clauses env k (select (machineVerdict program) env arguments index clauses) :=
  choose_select program env arguments k index clauses fun _ member =>
    wellFormed _ (Program.guard_mem found member)

/-! ## Selection is exact

Under a completion of the identity profile every comparison is decided, so matching is decided and selection is first
match on decided outcomes (`selectUnder`). Selection's decided outcomes are those of every completion, and where it is
pending because the patterns need the profile, two completions disagree. Where it is pending because a guard has no
verdict, it is pending under every completion: the profile does not decide a guard. -/

/-- Clause selection under a completion of the profile. -/
def selectUnder (verdict : Code → List Pattern → Option Bool) (env : Environment) (arguments : List Value)
    (c : Completion) : Nat → List Clause → Resolution Nat (Code × List Pattern) :=
  selectWith verdict env (fun patterns => .ok (matchFieldsUnder c env patterns arguments))
    (fun patterns => matchFieldsUnder c env patterns arguments)

theorem selectWith_label (verdict : Code → List Pattern → Option Bool) (env : Environment)
    (matched : List MatchPattern → Except InternalError (Option (List Value)))
    (assumed : List MatchPattern → Option (List Value)) :
    ∀ (index : Nat) (clauses : List Clause) (label : Nat),
      (∃ result, selectWith verdict env matched assumed index clauses = .dispatched label result) ∨
        selectWith verdict env matched assumed index clauses = .pending label → index ≤ label
  | _, [], _, outcome => by rcases outcome with ⟨_, h⟩ | h <;> cases h
  | index, clause :: rest, label, outcome => by
      have later := selectWith_label verdict env matched assumed (index + 1) rest label
      simp only [selectWith] at outcome
      split at outcome
      · have := later outcome; omega
      · split at outcome
        · have := later outcome; omega
        · rcases outcome with ⟨_, h⟩ | h <;> cases h; omega
      · split at outcome
        · rcases outcome with ⟨_, h⟩ | h <;> cases h; omega
        · have := later outcome; omega
        · rcases outcome with ⟨_, h⟩ | h <;> cases h; omega

theorem erased_unique {env : Environment} {patterns : List MatchPattern} {arguments : List Value} {c : Completion}
    {bs bs' : List Value} (shared : matchFields env (MatchPattern.erasePinsFields patterns) arguments = .ok (some bs))
    (under : matchFieldsUnder c env patterns arguments = some bs') : bs' = bs := by
  have := matchFields_erasePins c env patterns arguments bs' under
  rw [shared] at this
  simp only [Except.ok.injEq, Option.some.injEq] at this
  exact this.symm

variable (verdict : Code → List Pattern → Option Bool) (env : Environment) (arguments : List Value)

theorem select_cons (index : Nat) (clause : Clause) (rest : List Clause) :
    select verdict env arguments index (clause :: rest) =
      match matchFields env clause.patterns arguments with
      | .ok none => select verdict env arguments (index + 1) rest
      | .error _ =>
          match (sharedBindings env arguments clause.patterns).bind fun bindings =>
              verdict clause.guard ((extend env bindings).map value) with
          | some false => select verdict env arguments (index + 1) rest
          | _ => .pending index
      | .ok (some bindings) =>
          match verdict clause.guard ((extend env bindings).map value) with
          | some true => .dispatched index (clause.body, (extend env bindings).map value)
          | some false => select verdict env arguments (index + 1) rest
          | none => .pending index := rfl

theorem selectUnder_cons (c : Completion) (index : Nat) (clause : Clause) (rest : List Clause) :
    selectUnder verdict env arguments c index (clause :: rest) =
      match matchFieldsUnder c env clause.patterns arguments with
      | none => selectUnder verdict env arguments c (index + 1) rest
      | some bindings =>
          match verdict clause.guard ((extend env bindings).map value) with
          | some true => .dispatched index (clause.body, (extend env bindings).map value)
          | some false => selectUnder verdict env arguments c (index + 1) rest
          | none => .pending index := by
  simp only [selectUnder, selectWith]
  cases matchFieldsUnder c env clause.patterns arguments <;> rfl

/-- Where the patterns need the profile and the guard on the shared bindings returns something other than `true`,
every completion goes on to the remaining clauses. -/
theorem selectUnder_passes {c : Completion} {index : Nat} {clause : Clause} {rest : List Clause} {bs : List Value}
    (erased : matchFields env (MatchPattern.erasePinsFields clause.patterns) arguments = .ok (some bs))
    (guard : verdict clause.guard ((extend env bs).map value) = some false) :
    selectUnder verdict env arguments c index (clause :: rest) =
      selectUnder verdict env arguments c (index + 1) rest := by
  rw [selectUnder_cons]
  cases under : matchFieldsUnder c env clause.patterns arguments with
  | none => rfl
  | some bs' =>
      obtain rfl := erased_unique erased under
      dsimp only
      rw [guard]

/-- **Decided selection is settled**: a decided outcome is the outcome under every completion of the profile. -/
theorem select_settled :
    ∀ (index : Nat) (clauses : List Clause), (select verdict env arguments index clauses).decided = true →
      ∀ c, selectUnder verdict env arguments c index clauses = select verdict env arguments index clauses
  | _, [], _, _ => rfl
  | index, clause :: rest, decided, c => by
      have ih := select_settled (index + 1) rest
      rw [select_cons] at decided ⊢
      rw [selectUnder_cons]
      cases matched : matchFields env clause.patterns arguments with
      | ok found =>
          rw [matched] at decided
          rw [matchFields_decided c env clause.patterns arguments found matched]
          cases found with
          | none => exact ih decided c
          | some bs =>
              dsimp only at decided ⊢
              cases guard : verdict clause.guard ((extend env bs).map value) with
              | none => simp [guard, Resolution.decided] at decided
              | some b =>
                  rw [guard] at decided
                  cases b
                  · exact ih decided c
                  · rfl
      | error required =>
          rw [matched] at decided
          obtain ⟨bs, -, erased⟩ := matchFields_required_shared env clause.patterns arguments required matched
          have assumed : sharedBindings env arguments clause.patterns = some bs := by simp [sharedBindings, erased]
          dsimp only at decided ⊢
          rw [assumed, Option.bind_some] at decided ⊢
          cases guard : verdict clause.guard ((extend env bs).map value) with
          | none => rw [guard] at decided; cases decided
          | some b =>
              rw [guard] at decided
              cases b
              · rw [← selectUnder_cons, selectUnder_passes verdict env arguments erased guard]
                exact ih decided c
              · cases decided

/-- **Pending selection is exact**: it is pending under every completion, where a guard has no verdict; or two
completions of the profile select differently. -/
theorem select_pending :
    ∀ (index : Nat) (clauses : List Clause) (label : Nat), select verdict env arguments index clauses = .pending label →
      (∀ c, selectUnder verdict env arguments c index clauses = .pending label) ∨
        ∃ c₁ c₂, selectUnder verdict env arguments c₁ index clauses ≠ selectUnder verdict env arguments c₂ index clauses
  | _, [], _, pending => by cases pending
  | index, clause :: rest, label, pending => by
      have ih := select_pending (index + 1) rest label
      rw [select_cons] at pending
      cases matched : matchFields env clause.patterns arguments with
      | ok found =>
          rw [matched] at pending
          have under := fun c => matchFields_decided c env clause.patterns arguments found matched
          cases found with
          | none =>
              have same : ∀ c, selectUnder verdict env arguments c index (clause :: rest) =
                  selectUnder verdict env arguments c (index + 1) rest := fun c => by
                rw [selectUnder_cons, under c]
              simp only [same]
              exact ih pending
          | some bs =>
              dsimp only at pending
              cases guard : verdict clause.guard ((extend env bs).map value) with
              | none =>
                  rw [guard] at pending
                  left
                  intro c
                  rw [selectUnder_cons, under c]
                  dsimp only
                  rw [guard]
                  exact pending
              | some b =>
                  rw [guard] at pending
                  cases b
                  · have same : ∀ c, selectUnder verdict env arguments c index (clause :: rest) =
                        selectUnder verdict env arguments c (index + 1) rest := fun c => by
                      rw [selectUnder_cons, under c]
                      dsimp only
                      rw [guard]
                    simp only [same]
                    exact ih pending
                  · cases pending
      | error required =>
          rw [matched] at pending
          obtain ⟨bs, total, erased⟩ := matchFields_required_shared env clause.patterns arguments required matched
          obtain ⟨c₂, missing⟩ := (matchFields_required env clause.patterns arguments required matched).1
          have assumed : sharedBindings env arguments clause.patterns = some bs := by simp [sharedBindings, erased]
          dsimp only at pending
          rw [assumed, Option.bind_some] at pending
          have second : selectUnder verdict env arguments c₂ index (clause :: rest) =
              selectUnder verdict env arguments c₂ (index + 1) rest := by
            rw [selectUnder_cons, missing]
          have later (r : Resolution Nat (Code × List Pattern))
              (agree : selectUnder verdict env arguments Completion.total index (clause :: rest) =
                selectUnder verdict env arguments c₂ index (clause :: rest))
              (first : selectUnder verdict env arguments Completion.total index (clause :: rest) = r)
              (labelled : (∃ result, r = .dispatched index result) ∨ r = .pending index) : False := by
            have := selectWith_label verdict env (fun patterns => .ok (matchFieldsUnder c₂ env patterns arguments))
              (fun patterns => matchFieldsUnder c₂ env patterns arguments) (index + 1) rest index
            rw [← first, agree, second] at labelled
            have := this labelled
            omega
          cases guard : verdict clause.guard ((extend env bs).map value) with
          | some b =>
              cases b
              · rw [guard] at pending
                have same : ∀ c, selectUnder verdict env arguments c index (clause :: rest) =
                    selectUnder verdict env arguments c (index + 1) rest :=
                  fun c => selectUnder_passes verdict env arguments erased guard
                simp only [same]
                exact ih pending
              · right
                refine ⟨Completion.total, c₂, fun agree => later
                  (.dispatched index (clause.body, (extend env bs).map value)) agree ?_ (.inl ⟨_, rfl⟩)⟩
                rw [selectUnder_cons, total]
                dsimp only
                rw [guard]
          | none =>
              right
              refine ⟨Completion.total, c₂, fun agree => later (.pending index) agree ?_ (.inr rfl)⟩
              rw [selectUnder_cons, total]
              dsimp only
              rw [guard]

end Mettapedia.Languages.Erlang
