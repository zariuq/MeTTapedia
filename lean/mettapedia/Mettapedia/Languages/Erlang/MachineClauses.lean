module

public import Mettapedia.Languages.Erlang.MachineMatching

/-!
# The machine's clause choice and fault raising

Unwind raises a fault through a continuation (`raiseFault`): to the next guard attempt, which then tries the remaining
clauses, or to the top, where the machine halts with the fault. ChooseClause tries the first clause of a `case`
(`chooseClause`): its patterns asked of MatchFields, its guard evaluated under the extended environment, the remaining
clauses kept in the guard frame; no clause left raises `case_clause`; a match that needs the identity profile stops the
machine with that diagnostic. Each is a dispatch group whose first match computes
its function (`…_dispatches`), whose arms are sound (`…_sound`) and whose lowered rules make every closed step relation
answer it (`…_complete`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.MachineJudgments

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open TermEncoding
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node nibble word orderIs lexQ)
open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (decision)

/-! ## Unwind -/

/-- `ErUnwind(f, ErKDone) ~> ErFault(f)`. -/
def unwindDone : MArm := ⟨"UnwindDone", .con "ErUnwind" [.hole, .con "ErKDone" []], [], fun σ =>
    node "ErFault" [bound σ 0]⟩

/-- A fault raised to a guard attempt tries the remaining clauses under the outer environment. -/
def unwindGuard : MArm :=
  ⟨"UnwindGuard", .con "ErUnwind" [.hole, .con "ErKGuard" (Shape.holes 6)], [],
    fun σ => node "ErChoose" [bound σ 1, bound σ 2, bound σ 5, bound σ 6]⟩

/-- A fault raised to a guard run where the patterns need the identity profile tries the remaining clauses. -/
def unwindGuardRequired : MArm :=
  ⟨"UnwindGuardRequired", .con "ErUnwind" [.hole, .con "ErKGuardRequired" (Shape.holes 5)], [],
    fun σ => node "ErChoose" [bound σ 2, bound σ 3, bound σ 4, bound σ 5]⟩

/-- A fault raised through any other frame, whose last argument is the rest of the continuation, passes it. -/
def unwindBelow (label frame : String) (holes : Nat) : MArm :=
  ⟨label, .con "ErUnwind" [.hole, .con frame (Shape.holes holes)],
    [⟨[0, holes], fun xs => unwindQ (read xs 0) (read xs 1), .state, .hole⟩], fun σ => bound σ (holes + 1)⟩

/-- **Raising a fault through a continuation** (`raiseFault`). -/
def unwindGroup : Group machine String :=
  ⟨"ErUnwind", [unwindDone, unwindGuard, unwindGuardRequired, unwindBelow "UnwindApply" "ErKApply" 3,
    unwindBelow "UnwindLet" "ErKLet" 4,
    unwindBelow "UnwindSequence" "ErKSequence" 3, unwindBelow "UnwindGather" "ErKGather" 5,
    unwindBelow "UnwindCase" "ErKCase" 3, unwindBelow "UnwindMatchFail" "ErKMatchFail" 1]⟩

theorem unwind_dispatches (f : Fault) (frames : Continuation) : ∃ label,
    firstMatch answer unwindGroup.arms (unwindQ (fault f) (continuation frames)) =
      .dispatched label (state (raiseFault f frames)) := by
  show ∃ label, firstMatch answer [unwindDone, unwindGuard, unwindGuardRequired, unwindBelow "UnwindApply" "ErKApply" 3,
    unwindBelow "UnwindLet" "ErKLet" 4, unwindBelow "UnwindSequence" "ErKSequence" 3,
    unwindBelow "UnwindGather" "ErKGather" 5, unwindBelow "UnwindCase" "ErKCase" 3,
    unwindBelow "UnwindMatchFail" "ErKMatchFail" 1] _ = _
  cases frames with
  | nil => exact ⟨"UnwindDone", rfl⟩
  | cons frame rest =>
      cases frame with
      | applyFunction arguments env =>
          exact ⟨"UnwindApply", by
            fire_arm (unwindBelow "UnwindApply" "ErKApply" 3)
              [fault f, codes arguments, TermEncoding.environment env, continuation rest]
              (run_one (answer_unwind f rest) rfl)⟩
      | letValues arity body env =>
          exact ⟨"UnwindLet", by
            fire_arm (unwindBelow "UnwindLet" "ErKLet" 4)
              [fault f, count arity, TermEncoding.code body, TermEncoding.environment env, continuation rest]
              (run_one (answer_unwind f rest) rfl)⟩
      | sequence second env =>
          exact ⟨"UnwindSequence", by
            fire_arm (unwindBelow "UnwindSequence" "ErKSequence" 3)
              [fault f, TermEncoding.code second, TermEncoding.environment env, continuation rest]
              (run_one (answer_unwind f rest) rfl)⟩
      | gather kind remaining env collected =>
          exact ⟨"UnwindGather", by
            fire_arm (unwindBelow "UnwindGather" "ErKGather" 5)
              [fault f, build kind, codes remaining, TermEncoding.environment env, TermEncoding.values collected,
                continuation rest]
              (run_one (answer_unwind f rest) rfl)⟩
      | caseArgument alternatives env =>
          exact ⟨"UnwindCase", by
            fire_arm (unwindBelow "UnwindCase" "ErKCase" 3)
              [fault f, clauses alternatives, TermEncoding.environment env, continuation rest]
              (run_one (answer_unwind f rest) rfl)⟩
      | guardResult arguments remaining body boundEnv outer => exact ⟨"UnwindGuard", rfl⟩
      | guardRequired required arguments remaining outer => exact ⟨"UnwindGuardRequired", rfl⟩
      | matchFail =>
          exact ⟨"UnwindMatchFail", by
            fire_arm (unwindBelow "UnwindMatchFail" "ErKMatchFail" 1) [fault f, continuation rest]
              (run_one (answer_unwind f rest) rfl)⟩

theorem unwind_sound : ∀ arm ∈ unwindGroup.arms, arm.Sound machineValues answer "ErUnwind" := by
  intro arm member
  simp only [unwindGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  all_goals
    refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [unwindBelow, List.mem_singleton] at premise
    subst premise
    exact ⟨.hole, fun σ a answered => unwind_conforms answered⟩

/-! ## Erasing pinned variables -/

def erasePinned : MArm := ⟨"ErasePinned", .con "ErErasePins" [.con "ErPPinned" [.hole]], [], fun _ =>
    node "ErPWildcard"⟩

def eraseAlias : MArm :=
  ⟨"EraseAlias", .con "ErErasePins" [.con "ErPAlias" [.hole]],
    [⟨[0], fun xs => erasePinsQ (read xs 0), .pattern, .hole⟩], fun σ => node "ErPAlias" [bound σ 1]⟩

def eraseTuple : MArm :=
  ⟨"EraseTuple", .con "ErErasePins" [.con "ErPTuple" [.hole]],
    [⟨[0], fun xs => erasePinsFieldsQ (read xs 0), .patterns, .hole⟩], fun σ => node "ErPTuple" [bound σ 1]⟩

def eraseCons : MArm :=
  ⟨"EraseCons", .con "ErErasePins" [.con "ErPCons" [.hole, .hole]],
    [⟨[0], fun xs => erasePinsQ (read xs 0), .pattern, .hole⟩,
        ⟨[1], fun xs => erasePinsQ (read xs 0), .pattern, .hole⟩],
    fun σ => node "ErPCons" [bound σ 2, bound σ 3]⟩

/-- Variables, wildcards and literals are kept. -/
def eraseOther : MArm := ⟨"EraseOther", .con "ErErasePins" [.hole], [], fun σ => bound σ 0⟩

/-- **A pattern with its pinned variables erased** (`MatchPattern.erasePins`). -/
def erasePinsGroup : Group machine String :=
  ⟨"ErErasePins", [erasePinned, eraseAlias, eraseTuple, eraseCons, eraseOther]⟩

def erasePinsNil : MArm :=
  ⟨"ErasePinsNil", .con "ErErasePinsFields" [.con "ErPatternsNil" []], [], fun _ => node "ErPatternsNil"⟩

def erasePinsCons : MArm :=
  ⟨"ErasePinsCons", .con "ErErasePinsFields" [.con "ErPatternsCons" [.hole, .hole]],
    [⟨[0], fun xs => erasePinsQ (read xs 0), .pattern, .hole⟩,
      ⟨[1], fun xs => erasePinsFieldsQ (read xs 0), .patterns, .hole⟩],
    fun σ => node "ErPatternsCons" [bound σ 2, bound σ 3]⟩

/-- **A vector of patterns with their pinned variables erased** (`MatchPattern.erasePinsFields`). -/
def erasePinsFieldsGroup : Group machine String := ⟨"ErErasePinsFields", [erasePinsNil, erasePinsCons]⟩

theorem erasePins_dispatches (p : MatchPattern) : ∃ label,
    firstMatch answer erasePinsGroup.arms (erasePinsQ (TermEncoding.matchPattern p)) =
      .dispatched label (TermEncoding.matchPattern p.erasePins) := by
  show ∃ label, firstMatch answer [erasePinned, eraseAlias, eraseTuple, eraseCons, eraseOther] _ = _
  cases p with
  | pinned index => exact ⟨"ErasePinned", rfl⟩
  | «alias» inner =>
      exact ⟨"EraseAlias", by
        fire_arm eraseAlias [TermEncoding.matchPattern inner] (run_one (answer_erasePins inner) rfl)⟩
  | tuple fields =>
      exact ⟨"EraseTuple", by
        fire_arm eraseTuple [matchPatterns fields] (run_one (answer_erasePinsFields fields) rfl)⟩
  | cons head tail =>
      exact ⟨"EraseCons", by
        fire_arm eraseCons [TermEncoding.matchPattern head, TermEncoding.matchPattern tail]
          (Eq.trans (run_hole (answer_erasePins head) rfl) (run_one (answer_erasePins tail) rfl))⟩
  | bind => exact ⟨"EraseOther", rfl⟩
  | wildcard => exact ⟨"EraseOther", rfl⟩
  | literal datum => exact ⟨"EraseOther", rfl⟩

theorem erasePinsFields_dispatches (ps : List MatchPattern) : ∃ label,
    firstMatch answer erasePinsFieldsGroup.arms (erasePinsFieldsQ (matchPatterns ps)) =
      .dispatched label (matchPatterns (MatchPattern.erasePinsFields ps)) := by
  show ∃ label, firstMatch answer [erasePinsNil, erasePinsCons] _ = _
  cases ps with
  | nil => exact ⟨"ErasePinsNil", rfl⟩
  | cons p rest =>
      exact ⟨"ErasePinsCons", by
        fire_arm erasePinsCons [TermEncoding.matchPattern p, matchPatterns rest]
          (Eq.trans (run_hole (answer_erasePins p) rfl) (run_one (answer_erasePinsFields rest) rfl))⟩

theorem erasePins_sound : ∀ arm ∈ erasePinsGroup.arms, arm.Sound machineValues answer "ErErasePins" := by
  intro arm member
  simp only [erasePinsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩ <;>
    simp only [erasePinned, eraseAlias, eraseTuple, eraseCons, eraseOther, List.mem_cons, List.not_mem_nil,
      or_false] at premise <;>
    rcases premise with rfl | rfl <;>
    first
      | exact ⟨.hole, fun σ a answered => erasePins_conforms answered⟩
      | exact ⟨.hole, fun σ a answered => erasePinsFields_conforms answered⟩

theorem erasePinsFields_sound :
    ∀ arm ∈ erasePinsFieldsGroup.arms, arm.Sound machineValues answer "ErErasePinsFields" := by
  intro arm member
  simp only [erasePinsFieldsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [erasePinsCons, List.mem_cons, List.not_mem_nil, or_false] at premise
    rcases premise with rfl | rfl
    · exact ⟨.hole, fun σ a answered => erasePins_conforms answered⟩
    · exact ⟨.hole, fun σ a answered => erasePinsFields_conforms answered⟩

/-- A step relation closed under the two erasure groups. -/
structure EraseClosed (step : Pattern → Pattern → Prop) : Prop where
  erase : erasePinsGroup.Closed machineValues step
  eraseFields : erasePinsFieldsGroup.Closed machineValues step

section EraseComplete

variable {step : Pattern → Pattern → Prop}

mutual

theorem erasePins_complete (closed : EraseClosed step) :
    ∀ p : MatchPattern, step (erasePinsQ (TermEncoding.matchPattern p)) (TermEncoding.matchPattern p.erasePins) :=
  fun p => by
    obtain ⟨label, fired⟩ := erasePins_dispatches p
    refine Group.derives (g := erasePinsGroup) closed.erase (ts := [TermEncoding.matchPattern p]) rfl
      (.cons (conforms_matchPattern p) .nil) erasePins_sound (P := Agrees step) ?_
      (fun q a agrees answered => agrees a answered) fired
    intro arm member σ bound
    simp only [erasePinsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact trivial
    · cases p <;> cases bound
      exact asked_one (agrees_of (answer_erasePins _) (erasePins_complete closed _))
    · cases p <;> cases bound
      exact asked_one (agrees_of (answer_erasePinsFields _) (erasePinsFields_complete closed _))
    · cases p <;> cases bound
      exact asked_hole (answer_erasePins _) (agrees_of (answer_erasePins _) (erasePins_complete closed _))
        (asked_one (agrees_of (answer_erasePins _) (erasePins_complete closed _)))
    · exact trivial

theorem erasePinsFields_complete (closed : EraseClosed step) :
    ∀ ps : List MatchPattern,
      step (erasePinsFieldsQ (matchPatterns ps)) (matchPatterns (MatchPattern.erasePinsFields ps)) :=
  fun ps => by
    obtain ⟨label, fired⟩ := erasePinsFields_dispatches ps
    refine Group.derives (g := erasePinsFieldsGroup) closed.eraseFields (ts := [matchPatterns ps]) rfl
      (.cons (conforms_matchPatterns ps) .nil) erasePinsFields_sound (P := Agrees step) ?_
      (fun q a agrees answered => agrees a answered) fired
    intro arm member σ bound
    simp only [erasePinsFieldsGroup, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact trivial
    · cases ps <;> cases bound
      exact asked_hole (answer_erasePins _) (agrees_of (answer_erasePins _) (erasePins_complete closed _))
        (asked_one (agrees_of (answer_erasePinsFields _) (erasePinsFields_complete closed _)))

end

end EraseComplete

/-! ## ChooseClause -/

/-- No clause left: `case_clause` raised with the arguments. -/
def chooseExhausted : MArm :=
  ⟨"ChooseExhausted", .con "ErChooseClause" [.hole, .con "ErClausesNil" [], .hole, .hole],
    [⟨[0, 2], fun xs => unwindQ (node "ErCaseClause" [read xs 0]) (read xs 1), .state, .hole⟩], fun σ => bound σ 3⟩

/-- The first clause's patterns match: its guard is evaluated under the extended environment, the remaining clauses
kept in the guard frame. -/
def chooseMatched : MArm :=
  ⟨"ChooseMatched", .con "ErChooseClause" [.hole, .con "ErClausesCons" (Shape.holes 4), .hole, .hole],
    [boundThat [1, 0, 5] fun xs => matchFieldsQ (read xs 0) (read xs 1) (read xs 2),
      ⟨[5, 7], fun xs => extendQ (read xs 0) (read xs 1), .environment, .hole⟩],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 8,
      node "ErKGuard" [bound σ 0, bound σ 4, bound σ 3, bound σ 8, bound σ 5, bound σ 6]]⟩

/-- The first clause's patterns do not match: the remaining clauses are tried. -/
def chooseNext : MArm :=
  ⟨"ChooseNext", .con "ErChooseClause" [.hole, .con "ErClausesCons" (Shape.holes 4), .hole, .hole],
    [⟨[1, 0, 5], fun xs => matchFieldsQ (read xs 0) (read xs 1) (read xs 2), .matched, .con "ErNoMatch" []⟩],
    fun σ => node "ErChoose" [bound σ 0, bound σ 4, bound σ 5, bound σ 6]⟩

/-- The first clause's patterns need the identity profile: its guard runs on the bindings of its patterns with their
pinned variables erased, which every completion of the profile shares, in a guard frame that keeps the diagnostic. -/
def chooseRequired : MArm :=
  ⟨"ChooseRequired", .con "ErChooseClause" [.hole, .con "ErClausesCons" (Shape.holes 4), .hole, .hole],
    [⟨[1, 0, 5], fun xs => matchFieldsQ (read xs 0) (read xs 1) (read xs 2), .matched, .con "ErMatchInvalid" [.hole]⟩,
      ⟨[1], fun xs => erasePinsFieldsQ (read xs 0), .patterns, .hole⟩,
      boundThat [8, 0, 5] fun xs => matchFieldsQ (read xs 0) (read xs 1) (read xs 2),
      ⟨[5, 9], fun xs => extendQ (read xs 0) (read xs 1), .environment, .hole⟩],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 10,
      node "ErKGuardRequired" [bound σ 7, bound σ 0, bound σ 4, bound σ 5, bound σ 6]]⟩

/-- The first clause's patterns need the identity profile and the erased patterns do not bind: the machine stops
with that diagnostic. -/
def chooseInvalid : MArm :=
  ⟨"ChooseInvalid", .con "ErChooseClause" [.hole, .con "ErClausesCons" (Shape.holes 4), .hole, .hole],
    [⟨[1, 0, 5], fun xs => matchFieldsQ (read xs 0) (read xs 1) (read xs 2), .matched, .con "ErMatchInvalid" [.hole]⟩],
    fun σ => node "ErInvalid" [bound σ 7]⟩

/-- **Trying the first clause of a `case`** (`chooseClause`). -/
def chooseClauseGroup : Group machine String :=
  ⟨"ErChooseClause", [chooseExhausted, chooseMatched, chooseNext, chooseRequired, chooseInvalid]⟩

theorem chooseClause_dispatches (arguments : List Value) (alternatives : List Clause) (env : Environment)
    (frames : Continuation) : ∃ label,
    firstMatch answer chooseClauseGroup.arms (chooseClauseQ (TermEncoding.values arguments) (clauses alternatives)
        (TermEncoding.environment env) (continuation frames)) =
      .dispatched label (outcome (chooseClause arguments alternatives env frames)) := by
  show ∃ label, firstMatch answer [chooseExhausted, chooseMatched, chooseNext, chooseRequired, chooseInvalid] _ = _
  cases alternatives with
  | nil =>
      exact ⟨"ChooseExhausted", by
        fire_arm chooseExhausted [TermEncoding.values arguments, TermEncoding.environment env, continuation frames]
          (run_one (answer_unwind (.caseClause arguments) frames) rfl)⟩
  | cons clause rest =>
      cases matched : matchFields env clause.patterns arguments with
      | error e =>
          have σ₀ := [TermEncoding.values arguments, matchPatterns clause.patterns, TermEncoding.code clause.guard,
            TermEncoding.code clause.body, clauses rest, TermEncoding.environment env, continuation frames]
          cases shared : matchFields env (MatchPattern.erasePinsFields clause.patterns) arguments with
          | ok found =>
              cases found with
              | some bs =>
                  rw [show chooseClause arguments (clause :: rest) env frames = .ok (.evaluate clause.guard
                      (extend env bs) (.guardRequired e arguments rest env :: frames)) by
                    simp [chooseClause, matched, shared, pure, Except.pure]]
                  exact ⟨"ChooseRequired", by
                    pass_arm chooseMatched [TermEncoding.values arguments, matchPatterns clause.patterns,
                        TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                        TermEncoding.environment env, continuation frames]
                      (run_unbound (answer_matchFields_of matched) (fun _ => by simp) rfl)
                    pass_arm chooseNext [TermEncoding.values arguments, matchPatterns clause.patterns,
                        TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                        TermEncoding.environment env, continuation frames]
                      (run_misfit (V := terms) answer (answer_matchFields_of matched) rfl)
                    fire_arm chooseRequired [TermEncoding.values arguments, matchPatterns clause.patterns,
                        TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                        TermEncoding.environment env, continuation frames]
                      (Eq.trans (run_fit (V := terms) answer (answer_matchFields_of matched) rfl)
                        (Eq.trans (run_hole (answer_erasePinsFields clause.patterns) rfl)
                          (Eq.trans (run_bound (answer_matchFields_of shared) rfl)
                            (run_one (answer_extend env bs) rfl))))⟩
              | none =>
                  rw [show chooseClause arguments (clause :: rest) env frames = .error e by
                    simp [chooseClause, matched, shared]; rfl]
                  exact ⟨"ChooseInvalid", by
                    pass_arm chooseMatched [TermEncoding.values arguments, matchPatterns clause.patterns,
                        TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                        TermEncoding.environment env, continuation frames]
                      (run_unbound (answer_matchFields_of matched) (fun _ => by simp) rfl)
                    pass_arm chooseNext [TermEncoding.values arguments, matchPatterns clause.patterns,
                        TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                        TermEncoding.environment env, continuation frames]
                      (run_misfit (V := terms) answer (answer_matchFields_of matched) rfl)
                    pass_arm chooseRequired [TermEncoding.values arguments, matchPatterns clause.patterns,
                        TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                        TermEncoding.environment env, continuation frames]
                      (Eq.trans (run_fit (V := terms) answer (answer_matchFields_of matched) rfl)
                        (Eq.trans (run_hole (answer_erasePinsFields clause.patterns) rfl)
                          (run_unbound (answer_matchFields_of shared) (fun _ => by simp) rfl)))
                    fire_arm chooseInvalid [TermEncoding.values arguments, matchPatterns clause.patterns,
                        TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                        TermEncoding.environment env, continuation frames]
                      (Eq.trans (run_fit (V := terms) answer (answer_matchFields_of matched) rfl)
                        (run_nil (V := terms) answer _))⟩
          | error e' =>
              rw [show chooseClause arguments (clause :: rest) env frames = .error e by
                simp [chooseClause, matched, shared]; rfl]
              exact ⟨"ChooseInvalid", by
                pass_arm chooseMatched [TermEncoding.values arguments, matchPatterns clause.patterns,
                    TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                    TermEncoding.environment env, continuation frames]
                  (run_unbound (answer_matchFields_of matched) (fun _ => by simp) rfl)
                pass_arm chooseNext [TermEncoding.values arguments, matchPatterns clause.patterns,
                    TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                    TermEncoding.environment env, continuation frames]
                  (run_misfit (V := terms) answer (answer_matchFields_of matched) rfl)
                pass_arm chooseRequired [TermEncoding.values arguments, matchPatterns clause.patterns,
                    TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                    TermEncoding.environment env, continuation frames]
                  (Eq.trans (run_fit (V := terms) answer (answer_matchFields_of matched) rfl)
                    (Eq.trans (run_hole (answer_erasePinsFields clause.patterns) rfl)
                      (run_unbound (answer_matchFields_of shared) (fun _ => by simp) rfl)))
                fire_arm chooseInvalid [TermEncoding.values arguments, matchPatterns clause.patterns,
                    TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                    TermEncoding.environment env, continuation frames]
                  (Eq.trans (run_fit (V := terms) answer (answer_matchFields_of matched) rfl)
                    (run_nil (V := terms) answer _))⟩
      | ok found =>
          cases found with
          | none =>
              rw [show chooseClause arguments (clause :: rest) env frames = .ok (.choose arguments rest env frames) by
                simp [chooseClause, matched, pure, Except.pure]]
              exact ⟨"ChooseNext", by
                pass_arm chooseMatched [TermEncoding.values arguments, matchPatterns clause.patterns,
                    TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                    TermEncoding.environment env, continuation frames]
                  (run_unbound (answer_matchFields_of matched) (fun _ => by simp) rfl)
                fire_arm chooseNext [TermEncoding.values arguments, matchPatterns clause.patterns,
                    TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                    TermEncoding.environment env, continuation frames]
                  (Eq.trans (run_fit (V := terms) answer (answer_matchFields_of matched) rfl)
                    (run_nil (V := terms) answer _))⟩
          | some bs =>
              rw [show chooseClause arguments (clause :: rest) env frames = .ok (.evaluate clause.guard (extend env bs)
                  (.guardResult arguments rest clause.body (extend env bs) env :: frames)) by
                simp [chooseClause, matched, pure, Except.pure]]
              exact ⟨"ChooseMatched", by
                fire_arm chooseMatched [TermEncoding.values arguments, matchPatterns clause.patterns,
                    TermEncoding.code clause.guard, TermEncoding.code clause.body, clauses rest,
                    TermEncoding.environment env, continuation frames]
                  (Eq.trans (run_bound (answer_matchFields_of matched) rfl) (run_one (answer_extend env bs) rfl))⟩

theorem chooseClause_sound : ∀ arm ∈ chooseClauseGroup.arms, arm.Sound machineValues answer "ErChooseClause" := by
  intro arm member
  simp only [chooseClauseGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩ <;>
    simp only [chooseExhausted, chooseMatched, chooseNext, chooseRequired, chooseInvalid, boundThat, List.mem_cons,
      List.not_mem_nil, or_false] at premise <;>
    rcases premise with rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨.hole, fun σ a answered => unwind_conforms answered⟩
      | exact ⟨by sorted, fun σ a answered => matchFields_conforms answered⟩
      | exact ⟨.hole, fun σ a answered => extend_conforms answered⟩
      | exact ⟨.hole, fun σ a answered => erasePinsFields_conforms answered⟩

/-! ## Clause choice is complete -/

/-- A step relation closed under clause choice, fault raising, and the groups they ask. -/
structure ClauseClosed (step : Pattern → Pattern → Prop) : Prop extends MatchClosed step, EraseClosed step where
  unwind : unwindGroup.Closed machineValues step
  choose : chooseClauseGroup.Closed machineValues step
  extend : extendGroup.Closed machineValues step

section ClauseComplete

variable {step : Pattern → Pattern → Prop}

theorem unwind_complete (closed : unwindGroup.Closed machineValues step) (f : Fault) :
    ∀ frames : Continuation, step (unwindQ (fault f) (continuation frames)) (state (raiseFault f frames)) :=
  fun frames => by
    obtain ⟨label, fired⟩ := unwind_dispatches f frames
    refine Group.derives (g := unwindGroup) closed (ts := [fault f, continuation frames]) rfl
      (.cons (conforms_fault f) (.cons (conforms_continuation frames) .nil)) unwind_sound (P := Agrees step) ?_
      (fun q a agrees answered => agrees a answered) fired
    intro arm member σ bound
    simp only [unwindGroup, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · exact trivial
    all_goals
      cases frames with
      | nil => cases bound
      | cons frame rest =>
          cases frame <;> first
            | (cases bound; exact asked_one (agrees_of (answer_unwind f rest) (unwind_complete closed f rest)))
            | cases bound

/-- Every matching question agrees, whatever its terms: a term that is not a matching question has no answer. -/
theorem matchFields_agrees_all (closed : MatchClosed step) (x y z : Pattern) : Agrees step (matchFieldsQ x y z) := by
  intro a answered
  question_of answered
  simp only [true_and, List.cons.injEq, and_true] at termOf
  obtain ⟨rfl, rfl, rfl⟩ := termOf
  simp only [denote, Option.some.injEq] at denoted
  subst denoted
  exact matchFields_complete closed _ _ _

theorem erasePinsFields_agrees_all (closed : EraseClosed step) (x : Pattern) : Agrees step (erasePinsFieldsQ x) := by
  intro a answered
  question_of answered
  simp only [true_and, List.cons.injEq, and_true] at termOf
  subst termOf
  simp only [denote, Option.some.injEq] at denoted
  subst denoted
  exact erasePinsFields_complete closed _

theorem extend_agrees_all (closed : extendGroup.Closed machineValues step) (x y : Pattern) :
    Agrees step (extendQ x y) := by
  intro a answered
  question_of answered
  simp only [true_and, List.cons.injEq, and_true] at termOf
  obtain ⟨rfl, rfl⟩ := termOf
  simp only [denote, Option.some.injEq] at denoted
  subst denoted
  exact extend_complete closed _ _

theorem chooseClause_complete (closed : ClauseClosed step) (arguments : List Value) (alternatives : List Clause)
    (env : Environment) (frames : Continuation) :
    step (chooseClauseQ (TermEncoding.values arguments) (clauses alternatives) (TermEncoding.environment env)
      (continuation frames)) (outcome (chooseClause arguments alternatives env frames)) := by
  obtain ⟨label, fired⟩ := chooseClause_dispatches arguments alternatives env frames
  refine Group.derives (g := chooseClauseGroup) closed.choose
    (ts := [TermEncoding.values arguments, clauses alternatives, TermEncoding.environment env, continuation frames])
    rfl (.cons (conforms_values arguments) (.cons (conforms_clauses alternatives) (.cons (conforms_environment env)
      (.cons (conforms_continuation frames) .nil)))) chooseClause_sound (P := Agrees step) ?_
    (fun q a agrees answered => agrees a answered) fired
  intro arm member σ bound
  simp only [chooseClauseGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · cases alternatives with
    | nil =>
        cases bound
        exact asked_one (agrees_of (answer_unwind (.caseClause arguments) frames)
          (unwind_complete closed.unwind (.caseClause arguments) frames))
    | cons _ _ => cases bound
  · cases alternatives with
    | nil => cases bound
    | cons clause rest =>
        cases bound
        exact asked_bound (answer_matchFields env clause.patterns arguments)
          (agrees_of (answer_matchFields env clause.patterns arguments)
            (matchFields_complete closed.toMatchClosed env clause.patterns arguments)) (by simp) fun bs _ =>
              asked_one (agrees_of (answer_extend env bs) (extend_complete closed.extend bs env))
  · cases alternatives with
    | nil => cases bound
    | cons clause rest =>
        cases bound
        exact asked_closed (agrees_of (answer_matchFields env clause.patterns arguments)
          (matchFields_complete closed.toMatchClosed env clause.patterns arguments)) trivial
  · refine AskedWithin.of_forall (fun p member xs => ?_) _
    simp only [chooseRequired, boundThat, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact matchFields_agrees_all closed.toMatchClosed _ _ _
    · exact erasePinsFields_agrees_all closed.toEraseClosed _
    · exact matchFields_agrees_all closed.toMatchClosed _ _ _
    · exact extend_agrees_all closed.extend _ _
  · cases alternatives with
    | nil => cases bound
    | cons clause rest =>
        cases bound
        exact asked_one (agrees_of (answer_matchFields env clause.patterns arguments)
          (matchFields_complete closed.toMatchClosed env clause.patterns arguments))

end ClauseComplete

set_option maxRecDepth 100000 in
theorem unwindGroup_ruleCount : loweredRuleCount machineValues unwindGroup.arms = 82 := by decide

set_option maxRecDepth 100000 in
theorem chooseClauseGroup_ruleCount : loweredRuleCount machineValues chooseClauseGroup.arms = 21 := by decide

set_option maxRecDepth 100000 in
theorem erasePinsGroup_ruleCount : loweredRuleCount machineValues erasePinsGroup.arms = 30 := by decide

set_option maxRecDepth 100000 in
theorem erasePinsFieldsGroup_ruleCount : loweredRuleCount machineValues erasePinsFieldsGroup.arms = 5 := by decide



end Mettapedia.Languages.Erlang.MachineJudgments
