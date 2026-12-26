module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangMailboxSteps

/-! The authored rules of a wait with a time limit, for arbitrary payloads,
queues, limits and timers: the answers they reach are exactly the ones of the
independent model (`wait_answers_iff`, `later_wait_times_out_iff`,
`first_wait_iff`). Nothing else is reached, and a timeout holds every message
in the order of arrival (`whole_contents`). -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout.Execution

open Mettapedia.OSLF.MeTTaIL Syntax Match ContextualStep
open ReflectiveCanonical ReflectiveSubstitution
open ErlangMailbox (node values mailbox)
open Mettapedia.Languages.Erlang

/-! ## One step -/

/-- The rules that a time limit adds to those of the mailbox. -/
def schemata : List (Pattern × Pattern) :=
  let saved := .fvar "saved"
  let front := .fvar "front"
  let rear := .fvar "rear"
  let limit := .fvar "limit"
  let left := .fvar "left"
  let anyTimer := .fvar "timer"
  let some_ := node "ErValuesCons" [.fvar "head", .fvar "tail"]
  let none_ := node "ErValuesNil"
  let box := fun front rear => node "ErMailbox" [saved, front, rear]
  let zero := node "ErTimerLeft" [node "ErZero"]
  let more := node "ErTimerLeft" [node "ErSucc" [left]]
  [(node "ErTick" [node "ErTimerOff"], node "ErTicked" [node "ErTimerOff"]),
    (node "ErTick" [more], node "ErTicked" [node "ErTimerLeft" [left]]),
    (node "ErTick" [zero], node "ErTicked" [zero]),
    (node "ErWaitTimeout" [limit, anyTimer, box some_ rear], node "ErTimedReady" [anyTimer, box some_ rear]),
    (node "ErWaitTimeout" [limit, anyTimer, box none_ some_], node "ErTimedReady" [anyTimer, box none_ some_]),
    (node "ErWaitTimeout" [limit, node "ErTimerOff", box none_ none_],
      node "ErWaitTimeout" [limit, node "ErTimerLeft" [limit], box none_ none_]),
    (node "ErWaitTimeout" [limit, more, box none_ none_], node "ErTimedWaiting" [more, box none_ none_]),
    (node "ErWaitTimeout" [limit, zero, box front rear], node "ErTimeoutRestore" [saved, front, rear]),
    (node "ErTimeoutRestore" [some_, front, rear],
      node "ErTimeoutRestore" [.fvar "tail", node "ErValuesCons" [.fvar "head", front], rear]),
    (node "ErTimeoutRestore" [none_, front, rear], node "ErTimedOut" [node "ErMailbox" [none_, front, rear]])]

theorem schemata_exact : language.rewrites.map (fun rule => (rule.left, rule.right)) =
    ErlangMailbox.Execution.schemata ++ schemata := rfl

theorem premises_empty {rule : RewriteRule} (member : rule ∈ language.rewrites) : rule.premises = [] := by
  have all : language.rewrites.all (fun rule => rule.premises.isEmpty) = true := by decide_cbv
  exact List.isEmpty_iff.mp (List.all_eq_true.mp all rule member)

theorem depth_aligned {rule : RewriteRule} (member : rule ∈ language.rewrites) : ruleDepthAligned rule = true := by
  have all : language.rewrites.all ruleDepthAligned = true := by decide_cbv
  exact List.all_eq_true.mp all rule member

def reducts (source : Pattern) : List Pattern :=
  (ErlangMailbox.Execution.schemata ++ schemata).flatMap fun schema =>
    (matchPattern schema.1 source).map fun bindings => applyBindings bindings schema.2

theorem step_iff_mem (base : BasePremiseEvaluator) (source target : Pattern) :
    ContextualStep.Step base language source target ↔ target ∈ reducts source := by
  have once : ∀ fuel, ContextualStep.rewriteAt base language (fuel + 1) source = reducts source := by
    intro fuel
    unfold ContextualStep.rewriteAt reducts
    rw [← schemata_exact, List.flatMap_map]
    apply List.flatMap_congr
    intro rule member
    simp only [applyRuleUsing, matchPatternForRule_eq_syntactic, premises_empty member, premisesUsing,
      List.map_singleton]
    simp only [applyBindingsForRule_eq_syntactic, applyRuleBindings_eq_applyBindings _ _ (depth_aligned member)]
    exact List.map_eq_flatMap.symm
  rw [← exists_mem_rewriteAt_iff_step]
  constructor
  · rintro ⟨fuel, found⟩
    cases fuel with
    | zero => cases found
    | succ fuel => simpa only [once] using found
  · intro found
    exact ⟨1, by simpa only [once] using found⟩

/-- One unit of time: a running clock loses it, a clock at zero stays there, and no clock stays none. -/
theorem tick_iff (base : BasePremiseEvaluator) (left : Option Nat) (target : Pattern) :
    ContextualStep.Step base language (tick left) target ↔ target = ticked (left.map (· - 1)) := by
  rw [step_iff_mem]
  rcases left with _ | _ | left <;>
    simp [reducts, ErlangMailbox.Execution.schemata, schemata, tick, ticked, timer, count, node, matchPattern,
      matchArgs, mergeBindings, applyBindings]

variable {α : Type*} (encode : α → Pattern)

/-- The restoration of the skipped messages, inside a timeout. -/
def restoring (saved front rear : List α) : Pattern :=
  node "ErTimeoutRestore" [values (saved.map encode), values (front.map encode), values (rear.map encode)]

theorem wait_step_iff (base : BasePremiseEvaluator) (limit : Nat) (left : Option Nat) (box : Mailbox α)
    (target : Pattern) :
    ContextualStep.Step base language (wait encode limit left box) target ↔
      (box.unread ≠ [] ∧ target = ready encode left box) ∨
      (box.unread = [] ∧ left = none ∧ target = wait encode limit (some limit) box) ∨
      (box.unread = [] ∧ (∃ n, left = some (n + 1)) ∧ target = waiting encode left box) ∨
      (left = some 0 ∧ target = restoring encode box.savedRev box.front box.rearRev) := by
  rw [step_iff_mem]
  obtain ⟨saved, front, rear⟩ := box
  rcases left with _ | _ | left <;> cases front <;> cases rear <;>
    simp [reducts, ErlangMailbox.Execution.schemata, schemata, wait, ready, waiting, restoring, timer, count, node,
      mailbox, values, Mailbox.unread, matchPattern, matchArgs, mergeBindings, applyBindings]

theorem restoring_step_iff (base : BasePremiseEvaluator) (saved front rear : List α) (target : Pattern) :
    ContextualStep.Step base language (restoring encode saved front rear) target ↔
      target = match saved with
        | [] => timedOut encode ⟨[], front, rear⟩
        | head :: tail => restoring encode tail (head :: front) rear := by
  rw [step_iff_mem]
  cases saved <;>
    simp [reducts, ErlangMailbox.Execution.schemata, schemata, timedOut, restoring, node, mailbox, values,
      matchPattern, matchArgs, mergeBindings, applyBindings]

/-- What a wait hands out has no step of its own, also when a payload has the syntax of a command. -/
theorem answer_no_step (base : BasePremiseEvaluator) (label : String) (arguments : List Pattern)
    (answer : label ∈ ["ErTicked", "ErTimedReady", "ErTimedWaiting", "ErTimedOut"]) (target : Pattern) :
    ¬ ContextualStep.Step base language (node label arguments) target := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at answer
  rcases answer with rfl | rfl | rfl | rfl <;>
    simp [step_iff_mem, reducts, ErlangMailbox.Execution.schemata, schemata, node, matchPattern]

/-! ## All steps -/

abbrev Path (base : BasePremiseEvaluator) := Relation.ReflTransGen (ContextualStep.Step base language)

/-- An answer: reached, and with no step of its own. -/
def Answers (base : BasePremiseEvaluator) (source target : Pattern) : Prop :=
  Path base source target ∧ ∀ next, ¬ ContextualStep.Step base language target next

theorem answers_stop {base : BasePremiseEvaluator} {source : Pattern}
    (still : ∀ next, ¬ ContextualStep.Step base language source next) (target : Pattern) :
    Answers base source target ↔ target = source := by
  constructor
  · rintro ⟨path, _⟩
    rcases path.cases_head with same | ⟨next, step, _⟩
    · exact same.symm
    · exact absurd step (still next)
  · rintro rfl
    exact ⟨.refl, still⟩

theorem answers_step {base : BasePremiseEvaluator} {source : Pattern}
    (some_ : ∃ next, ContextualStep.Step base language source next) (target : Pattern) :
    Answers base source target ↔ ∃ next, ContextualStep.Step base language source next ∧ Answers base next target := by
  constructor
  · rintro ⟨path, still⟩
    rcases path.cases_head with rfl | ⟨next, step, rest⟩
    · obtain ⟨next, step⟩ := some_
      exact absurd step (still next)
    · exact ⟨next, step, rest, still⟩
  · rintro ⟨next, step, path, still⟩
    exact ⟨path.head step, still⟩

/-- Every message, the skipped ones back in front of the unread ones. -/
def whole (box : Mailbox α) : Mailbox α := ⟨[], box.savedRev.reverse ++ box.front, box.rearRev⟩

theorem whole_contents (box : Mailbox α) : (whole box).contents = box.contents := by
  simp [whole, Mailbox.contents, Mailbox.unread, List.append_assoc]

theorem restoring_answers_iff (base : BasePremiseEvaluator) (saved front rear : List α) (target : Pattern) :
    Answers base (restoring encode saved front rear) target ↔
      target = timedOut encode (whole ⟨saved, front, rear⟩) := by
  induction saved generalizing front with
  | nil =>
      rw [answers_step ⟨_, (restoring_step_iff encode base [] front rear _).mpr rfl⟩]
      simp only [restoring_step_iff, exists_eq_left]
      exact answers_stop (answer_no_step base "ErTimedOut" _ (by simp)) target
  | cons head tail ih =>
      rw [answers_step ⟨_, (restoring_step_iff encode base (head :: tail) front rear _).mpr rfl⟩]
      simp only [restoring_step_iff, exists_eq_left, ih]
      simp [whole]

/-- **The answers of a wait whose clock runs**: with a message unread the process may scan on; with nothing
unread and time left it sleeps; with the time over it may time out, whatever is unread. -/
theorem running_answers_iff (base : BasePremiseEvaluator) (limit n : Nat) (box : Mailbox α) (target : Pattern) :
    Answers base (wait encode limit (some n) box) target ↔
      (box.unread ≠ [] ∧ target = ready encode (some n) box) ∨
      (box.unread = [] ∧ n ≠ 0 ∧ target = waiting encode (some n) box) ∨
      (n = 0 ∧ target = timedOut encode (whole box)) := by
  have readyStill := answers_stop (answer_no_step base "ErTimedReady" [timer (some n), mailbox encode box] (by simp))
  have waitingStill :=
    answers_stop (answer_no_step base "ErTimedWaiting" [timer (some n), mailbox encode box] (by simp))
  have moves : ∃ next, ContextualStep.Step base language (wait encode limit (some n) box) next := by
    simp only [wait_step_iff]
    by_cases unread : box.unread = [] <;> rcases n with _ | n <;> simp [unread]
  rw [answers_step moves]
  simp only [wait_step_iff]
  constructor
  · rintro ⟨next, ⟨unread, rfl⟩ | ⟨_, off, _⟩ | ⟨unread, ⟨m, same⟩, rfl⟩ | ⟨over, rfl⟩, answers⟩
    · exact .inl ⟨unread, (readyStill target).mp answers⟩
    · cases off
    · obtain rfl := Option.some.inj same
      exact .inr (.inl ⟨unread, Nat.succ_ne_zero m, (waitingStill target).mp answers⟩)
    · exact .inr (.inr ⟨Option.some.inj over, (restoring_answers_iff encode base _ _ _ target).mp answers⟩)
  · rintro (⟨unread, rfl⟩ | ⟨unread, left, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, .inl ⟨unread, rfl⟩, (readyStill _).mpr rfl⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero left
      exact ⟨_, .inr (.inr (.inl ⟨unread, ⟨m, rfl⟩, rfl⟩)), (waitingStill _).mpr rfl⟩
    · exact ⟨_, .inr (.inr (.inr ⟨rfl, rfl⟩)), (restoring_answers_iff encode base _ _ _ _).mpr rfl⟩

/-- **The answers of the wait that starts the clock**: with a message unread the process scans on and no
clock runs yet; otherwise the clock starts with the limit. -/
theorem starting_answers_iff (base : BasePremiseEvaluator) (limit : Nat) (box : Mailbox α) (target : Pattern) :
    Answers base (wait encode limit none box) target ↔
      (box.unread ≠ [] ∧ target = ready encode none box) ∨
      (box.unread = [] ∧ limit ≠ 0 ∧ target = waiting encode (some limit) box) ∨
      (box.unread = [] ∧ limit = 0 ∧ target = timedOut encode (whole box)) := by
  have readyStill := answers_stop (answer_no_step base "ErTimedReady" [timer none, mailbox encode box] (by simp))
  have moves : ∃ next, ContextualStep.Step base language (wait encode limit none box) next := by
    simp only [wait_step_iff]
    by_cases unread : box.unread = [] <;> simp [unread]
  rw [answers_step moves]
  simp only [wait_step_iff]
  constructor
  · rintro ⟨next, ⟨unread, rfl⟩ | ⟨unread, _, rfl⟩ | ⟨_, ⟨_, on⟩, _⟩ | ⟨on, _⟩, answers⟩
    · exact .inl ⟨unread, (readyStill target).mp answers⟩
    · rcases (running_answers_iff encode base limit limit box target).mp answers with ⟨some_, _⟩ | sleeps | over
      · exact absurd unread some_
      · exact .inr (.inl sleeps)
      · exact .inr (.inr ⟨unread, over⟩)
    · cases on
    · cases on
  · rintro (⟨unread, rfl⟩ | sleeps | ⟨unread, over⟩)
    · exact ⟨_, .inl ⟨unread, rfl⟩, (readyStill _).mpr rfl⟩
    · exact ⟨_, .inr (.inl ⟨sleeps.1, trivial, rfl⟩),
        (running_answers_iff encode base limit limit box _).mpr (.inr (.inl sleeps))⟩
    · exact ⟨_, .inr (.inl ⟨unread, trivial, rfl⟩),
        (running_answers_iff encode base limit limit box _).mpr (.inr (.inr over))⟩

/-! ## The independent model -/

variable {β : Type*} (select : α → Option β)

/-- **A later wait times out exactly when the model permits it**, and then holds the model's queue. -/
theorem later_wait_times_out_iff (base : BasePremiseEvaluator) (limit n : Nat) (box : Mailbox α) :
    Answers base (wait encode limit (some n) box) (timedOut encode (whole box)) ↔
      ReceiveTimeout.Awake select ⟨box.contents, n⟩ (.timedOut (whole box).contents) := by
  rw [running_answers_iff, ReceiveTimeout.decides_timedOut, whole_contents]
  simp [ready, waiting, timedOut, node]

/-- **A later wait sleeps on exactly when the model does**, once every message it holds was refused. -/
theorem later_wait_sleeps_iff (base : BasePremiseEvaluator) (limit n : Nat) {box : Mailbox α}
    (nothing : box.unread = []) (refused : ∀ message ∈ box.contents, select message = none) :
    Answers base (wait encode limit (some n) box) (waiting encode (some n) box) ↔
      ∀ answer, ¬ ReceiveTimeout.Awake select ⟨box.contents, n⟩ answer := by
  rw [running_answers_iff, ReceiveTimeout.sleeps_on_iff]
  simp [nothing, ready, waiting, timedOut, node, and_iff_right refused]

/-- **The first wait is the model's first look**, once every message was refused: it times out at once
with the limit zero, and sleeps with the whole limit otherwise. -/
theorem first_wait_iff (base : BasePremiseEvaluator) (limit : Nat) {box : Mailbox α} (nothing : box.unread = [])
    (refused : ∀ message ∈ box.contents, select message = none) :
    (Answers base (wait encode limit none box) (timedOut encode (whole box)) ↔
        ReceiveTimeout.first select limit box.contents = .inl (.timedOut (whole box).contents)) ∧
      (Answers base (wait encode limit none box) (waiting encode (some limit) box) ↔
        ReceiveTimeout.first select limit box.contents = .inr ⟨box.contents, limit⟩) := by
  have none_ : Mailbox.selectFirst select box.contents = none := (Mailbox.selectFirst_none_iff _ _).mpr refused
  rw [starting_answers_iff, starting_answers_iff, whole_contents]
  cases limit <;> simp [ReceiveTimeout.first, none_, nothing, ready, waiting, timedOut, node]

#print axioms running_answers_iff
#print axioms starting_answers_iff
#print axioms later_wait_times_out_iff
#print axioms later_wait_sleeps_iff
#print axioms first_wait_iff

end Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangReceiveTimeout.Execution
