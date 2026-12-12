module

public import Mettapedia.Languages.MeTTa.HE.Spec.EquationFrontierFrames

/-!
# Checked annotated unification for the retained equation port

The unifier computes in the actual contextual environment. It retains annotations on a
value assigned to a variable and threads the reached environment through the remaining
operands. An insufficient schedule allowance declines the port, not the source match.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedUnification

open Spec.Eval
open Spec.Eval.Completed (Frame Policy)
open Spec.Eval.Steps (EquationWork EquationFrontierRel UnifyCandidateRel)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value RebuildPolicy)
open Spec.Eval.Entry.Value (Environment AppliedUnifyRel UnifyRel UnifyListRel)

abbrev ListUnifier := Environment → List Value → List Value → Option Environment

def variableName : Value → Option String
  | .var name => some name
  | _ => none

theorem variableName_some {value : Value} {name : String} :
    variableName value = some name → value = .var name := by
  cases value <;> simp [variableName]

theorem variableName_none {value : Value} (absent : variableName value = none) :
    ∀ name, value.erase ≠ .var name := by
  cases value <;> simp_all [variableName, Value.erase]

/-- The common structural choice, independently of the interpretation of
success, conflict, and list descent. -/
def reduceInto {Answer : Type*} (policy : RebuildPolicy) (keep : Environment → Answer) (clash : Answer)
    (walk : Environment → List Value → List Value → Answer) (environment : Environment) (left right : Value) :
    Answer :=
  if left.erase = right.erase then keep environment
  else
    match variableName left, variableName right with
    | some name, _ => if name ∈ typeVars right.erase then clash else keep (Value.bind policy environment name right)
    | none, some name => if name ∈ typeVars left.erase then clash else keep (Value.bind policy environment name left)
    | none, none =>
      match left, right with
      | .expression _ lefts, .expression _ rights => walk environment lefts rights
      | _, _ => clash

def reduced (policy : RebuildPolicy) (walk : ListUnifier) (environment : Environment) (left right : Value) :
    Option Environment :=
  reduceInto policy some none walk environment left right

theorem reduced_sound (policy : RebuildPolicy) (walk : ListUnifier)
    (certified : ∀ before lefts rights after, walk before lefts rights = some after →
      UnifyListRel policy before lefts rights after)
    {before after : Environment} {left right : Value}
    (found : reduced policy walk before left right = some after) : AppliedUnifyRel policy before left right after := by
  unfold reduced reduceInto at found
  split at found
  · cases found
    exact .identical ‹_›
  · cases lhs : variableName left with
    | some name =>
      obtain rfl := variableName_some lhs
      by_cases occurrence : name ∈ typeVars right.erase
      · simp [lhs, occurrence] at found
      · have identity : Value.bind policy before name right = after := by simpa [lhs, occurrence] using found
        subst after
        exact .bindLeft occurrence
    | none =>
      cases rhs : variableName right with
      | some name =>
        obtain rfl := variableName_some rhs
        by_cases occurrence : name ∈ typeVars left.erase
        · simp [lhs, rhs, occurrence] at found
        · have identity : Value.bind policy before name left = after := by simpa [lhs, rhs, occurrence] using found
          subst after
          exact .bindRight (variableName_none lhs) occurrence
      | none =>
        simp only [lhs, rhs] at found
        cases left <;> cases right <;> try cases found
        exact .expression (certified _ _ _ _ found)

mutual

def solve (policy : RebuildPolicy) : Nat → Environment → Value → Value → Option Environment
  | 0, _, _, _ => none
  | n + 1, env, left, right => reduced policy (solveList policy n) env
      (Value.substitute policy (Value.resolve env) left) (Value.substitute policy (Value.resolve env) right)

def solveList (policy : RebuildPolicy) : Nat → ListUnifier
  | _, env, [], [] => some env
  | n + 1, env, left :: lefts, right :: rights =>
    (solve policy n env left right).bind fun next => solveList policy n next lefts rights
  | _, _, _, _ => none

end

mutual

theorem solve_sound (policy : RebuildPolicy) : ∀ (fuel : Nat) {before left right after},
    solve policy fuel before left right = some after → UnifyRel policy before left right after
  | 0, _, _, _, _, proof => by cases proof
  | n + 1, _, _, _, _, proof => .ordinary (reduced_sound policy (solveList policy n)
      (fun _ _ _ _ found => solveList_sound policy n found) proof)
termination_by n => n

theorem solveList_sound (policy : RebuildPolicy) : ∀ (fuel : Nat) {before lefts rights after},
    solveList policy fuel before lefts rights = some after → UnifyListRel policy before lefts rights after
  | 0, before, [], [], _, result => by cases result; exact .nil before
  | 0, _, [], _ :: _, _, result => by cases result
  | 0, _, _ :: _, _, _, result => by cases result
  | _ + 1, before, [], [], _, result => by cases result; exact .nil before
  | _ + 1, _, [], _ :: _, _, result => by cases result
  | _ + 1, _, _ :: _, [], _, result => by cases result
  | n + 1, before, left :: lefts, right :: rights, after, result => by
    rw [solveList] at result
    cases first : solve policy n before left right with
    | none => simp [first] at result
    | some next =>
      exact .cons (solve_sound policy n first) (solveList_sound policy n (by simpa only [first, Option.bind_some] using result))
termination_by n => n

end

private theorem unification_identity (policy : RebuildPolicy) :
    (∀ {env left right after}, AppliedUnifyRel policy env left right after → left.erase = right.erase → after = env) ∧
    (∀ {env left right after}, UnifyRel policy env left right after → left.erase = right.erase → after = env) ∧
    (∀ {env lefts rights after}, UnifyListRel policy env lefts rights after →
      lefts.map Value.erase = rights.map Value.erase → after = env) := by
  let a := fun env left right after (_ : AppliedUnifyRel policy env left right after) => left.erase = right.erase → after = env
  let u := fun env left right after (_ : UnifyRel policy env left right after) => left.erase = right.erase → after = env
  let l := fun env lefts rights after (_ : UnifyListRel policy env lefts rights after) =>
    lefts.map Value.erase = rights.map Value.erase → after = env
  have identical {e x y} (same : x.erase = y.erase) : a e x y e (.identical same) := fun _ => rfl
  have bindLeft {e v y} (safe : v ∉ typeVars y.erase) : a e (.var v) y (Value.bind policy e v y) (.bindLeft safe) := by
    intro same
    apply False.elim (safe ?_)
    rw [← same]
    simp [Value.erase, typeVars]
  have bindRight {e x v} (plain : ∀ n, x.erase ≠ .var n) (safe : v ∉ typeVars x.erase) :
      a e x (.var v) (Value.bind policy e v x) (.bindRight plain safe) :=
    fun same => (plain v (by simpa only [Value.erase] using same)).elim
  have expression {e out xs ys o s} (proof : UnifyListRel policy e xs ys out) (ih : l e xs ys out proof) :
      a e (.expression o xs) (.expression s ys) out (.expression proof) := by
    intro same
    exact ih (Atom.expression.inj (by simpa only [Value.erase] using same))
  have ordinary {e out x y} (proof : AppliedUnifyRel policy e
      (Value.substitute policy (Value.resolve e) x) (Value.substitute policy (Value.resolve e) y) out)
      (ih : a e _ _ out proof) : u e x y out (.ordinary proof) := by
    intro same
    apply ih
    rw [Value.erase_substitute_environment, Value.erase_substitute_environment, same]
  have nil (e) : l e [] [] e (.nil e) := fun _ => rfl
  have cons {e middle out x y xs ys} (head : UnifyRel policy e x y middle) (tail : UnifyListRel policy middle xs ys out)
      (ih : u e x y middle head) (it : l middle xs ys out tail) : l e (x :: xs) (y :: ys) out (.cons head tail) := by
    intro same
    rcases List.cons.inj same with ⟨first, rest⟩
    exact (it rest).trans (ih first)
  exact ⟨fun proof => AppliedUnifyRel.rec (motive_1 := a) (motive_2 := u) (motive_3 := l)
      identical bindLeft bindRight expression ordinary nil cons proof,
    fun proof => UnifyRel.rec (motive_1 := a) (motive_2 := u) (motive_3 := l)
      identical bindLeft bindRight expression ordinary nil cons proof,
    fun proof => UnifyListRel.rec (motive_1 := a) (motive_2 := u) (motive_3 := l)
      identical bindLeft bindRight expression ordinary nil cons proof⟩

private def Eventually (run : Nat → Option Environment) (out : Environment) : Prop :=
  ∃ cutoff, ∀ budget, cutoff ≤ budget → run budget = some out

/-- Bounded execution eventually realizes every permitted annotated unifier, not only
the first one tried. In particular, the identity branch and list decomposition do not
introduce extra reached environments. -/
private theorem eventually_unification (policy : RebuildPolicy) :
    (∀ {env left right after}, AppliedUnifyRel policy env left right after →
      Eventually (fun n => reduced policy (solveList policy n) env left right) after) ∧
    (∀ {env left right after}, UnifyRel policy env left right after → Eventually (fun n => solve policy n env left right) after) ∧
    (∀ {env lefts rights after}, UnifyListRel policy env lefts rights after →
      Eventually (fun n => solveList policy n env lefts rights) after) := by
  let a := fun env left right after (_ : AppliedUnifyRel policy env left right after) =>
    Eventually (fun n => reduced policy (solveList policy n) env left right) after
  let u := fun env left right after (_ : UnifyRel policy env left right after) =>
    Eventually (fun n => solve policy n env left right) after
  let l := fun env lefts rights after (_ : UnifyListRel policy env lefts rights after) =>
    Eventually (fun n => solveList policy n env lefts rights) after
  have identical {e x y} (same : x.erase = y.erase) : a e x y e (.identical same) :=
    ⟨0, fun _ _ => by simp [reduced, reduceInto, same]⟩
  have bindLeft {e v y} (safe : v ∉ typeVars y.erase) : a e (.var v) y (Value.bind policy e v y) (.bindLeft safe) := by
    have different : (Value.var v).erase ≠ y.erase := by
      intro same
      apply safe
      rw [← same]
      simp [Value.erase, typeVars]
    exact ⟨0, fun _ _ => by simp [reduced, reduceInto, different, variableName, safe]⟩
  have bindRight {e x v} (plain : ∀ n, x.erase ≠ .var n) (safe : v ∉ typeVars x.erase) :
      a e x (.var v) (Value.bind policy e v x) (.bindRight plain safe) := by
    have noVariable : variableName x = none := by
      cases x <;> simp_all [variableName, Value.erase]
    have different : x.erase ≠ (Value.var v).erase := by simpa only [Value.erase] using plain v
    have rightVariable : variableName (.var v) = some v := rfl
    exact ⟨0, fun _ _ => by simp only [reduced, reduceInto, different, ite_false, noVariable, rightVariable, safe]⟩
  have expression {e out xs ys o s} (proof : UnifyListRel policy e xs ys out) (ih : l e xs ys out proof) :
      a e (.expression o xs) (.expression s ys) out (.expression proof) := by
    by_cases same : (Value.expression o xs).erase = (Value.expression s ys).erase
    · have stays := (unification_identity policy).1 (AppliedUnifyRel.expression (earlier := o) (later := s) proof) same
      subst out
      exact ⟨0, fun _ _ => by simp [reduced, reduceInto, same]⟩
    · obtain ⟨cutoff, atFuel⟩ := ih
      exact ⟨cutoff, fun n enough => by simpa only [reduced, reduceInto, same, ite_false, variableName] using atFuel n enough⟩
  have ordinary {e out x y} (proof : AppliedUnifyRel policy e
      (Value.substitute policy (Value.resolve e) x) (Value.substitute policy (Value.resolve e) y) out)
      (ih : a e _ _ out proof) : u e x y out (.ordinary proof) := by
    obtain ⟨cutoff, atFuel⟩ := ih
    refine ⟨cutoff + 1, ?_⟩
    intro budget enough
    cases budget with
    | zero => cases enough
    | succ n => exact atFuel n (Nat.le_of_succ_le_succ enough)
  have nil (e) : l e [] [] e (.nil e) := ⟨0, fun n _ => by cases n <;> rfl⟩
  have cons {e middle out x y xs ys} (head : UnifyRel policy e x y middle) (tail : UnifyListRel policy middle xs ys out)
      (ih : u e x y middle head) (it : l middle xs ys out tail) : l e (x :: xs) (y :: ys) out (.cons head tail) := by
    obtain ⟨a, atHead⟩ := ih
    obtain ⟨b, atTail⟩ := it
    refine ⟨max a b + 1, ?_⟩
    intro budget enough
    cases budget with
    | zero => cases enough
    | succ n =>
      have room := Nat.le_of_succ_le_succ enough
      have reached := atHead n ((Nat.le_max_left _ _).trans room)
      have complete := atTail n ((Nat.le_max_right _ _).trans room)
      unfold solveList
      simp only [reached, Option.bind_some]
      exact complete
  exact ⟨fun proof => AppliedUnifyRel.rec (motive_1 := a) (motive_2 := u) (motive_3 := l)
      identical bindLeft bindRight expression ordinary nil cons proof,
    fun proof => UnifyRel.rec (motive_1 := a) (motive_2 := u) (motive_3 := l)
      identical bindLeft bindRight expression ordinary nil cons proof,
    fun proof => UnifyListRel.rec (motive_1 := a) (motive_2 := u) (motive_3 := l)
      identical bindLeft bindRight expression ordinary nil cons proof⟩

theorem solve_eventually (policy : RebuildPolicy) {env left right after} (proof : UnifyRel policy env left right after) :
    ∃ cutoff, ∀ budget, cutoff ≤ budget → solve policy budget env left right = some after :=
  (eventually_unification policy).2.1 proof

/-- The annotation-preserving environment is determined by the unification
judgment. Both derivations are computed at a common sufficient allowance. -/
theorem environment_unique {policy : RebuildPolicy} {before first second : Environment}
    {left right : Value} (one : UnifyRel policy before left right first)
    (two : UnifyRel policy before left right second) : first = second := by
  obtain ⟨m, leftRun⟩ := solve_eventually policy one
  obtain ⟨n, rightRun⟩ := solve_eventually policy two
  exact Option.some.inj ((leftRun _ (Nat.le_max_left m n)).symm.trans
    (rightRun _ (Nat.le_max_right m n)))

open Spec.Type.Presentation.BindingTheory Spec.Type.Presentation.Theory in
/-- A contextual unifier certified by the original binding record cannot
change the environment. The canonical valuation of the old environment
already satisfies the added equation, so the materialized operands are
identical after erasure. No rebinding of an annotated value is necessary. -/
theorem unchanged_of_same_theory {policy : RebuildPolicy} {before after : Environment}
    {left right : Value} {bindings : Bindings}
    (source : UnifyRel policy before left right after)
    (initial : ReadoutCertificate bindings (Value.eraseEnvironment before))
    (reached : ReadoutCertificate bindings (Value.eraseEnvironment after)) :
    after = before := by
  let valuation := presentedValuation (Value.eraseEnvironment before)
  have oldModel : TypeSubstSatisfied valuation (Value.eraseEnvironment before) :=
    normal_presentedValuation_satisfied initial.normal
  have newModel : TypeSubstSatisfied valuation (Value.eraseEnvironment after) :=
    (reached.theory valuation).mpr ((initial.theory valuation).mp oldModel)
  have agrees := ((source.solutions initial.normal valuation).mp newModel).2
  cases source with
  | ordinary applied =>
    apply (unification_identity policy).1 applied
    rw [Value.erase_substitute_environment, Value.erase_substitute_environment]
    simpa only [valuation, applyTypeValuation_presented_eq_apply] using agrees

def renew (policy : Policy) (before : Frame) (value : Value) (work : EquationWork) (fuel : Nat)
    (viable : UnifyCandidateRel value.erase (Value.ofAtom work.pattern).erase before.bindings work.bindings) : Option Frame :=
  match computed : solve policy.rebuilding fuel before.environment value (Value.ofAtom work.pattern) with
  | none => none
  | some environment => some ⟨work.bindings, environment, (solve_sound policy.rebuilding fuel computed).certifies before.certified viable⟩

theorem renew_sound (policy : Policy) (before : Frame) (value : Value) (work : EquationWork) (fuel : Nat)
    (viable : UnifyCandidateRel value.erase (Value.ofAtom work.pattern).erase before.bindings work.bindings)
    {after : Frame} (found : renew policy before value work fuel viable = some after) :
    after.bindings = work.bindings ∧
      UnifyRel policy.rebuilding before.environment value (Value.ofAtom work.pattern) after.environment := by
  unfold renew at found
  split at found
  · cases found
  · cases found
    exact ⟨rfl, solve_sound policy.rebuilding fuel ‹_›⟩

theorem frontier_candidate {space : Space} {live : List Atom} {before : Frame} {query : Value} {works : List EquationWork}
    (covered : EquationFrontierRel space live query.erase before.bindings works) {work : EquationWork}
    (member : work ∈ works) : UnifyCandidateRel query.erase (Value.ofAtom work.pattern).erase before.bindings work.bindings := by
  obtain ⟨matched, found⟩ := covered.occurrence member
  simpa only [Value.erase_ofAtom] using
    (show UnifyCandidateRel query.erase work.pattern before.bindings work.bindings from ⟨matched, found.selected.2, found.result.1⟩)

theorem renew_eventually (policy : Policy) (before : Frame) (value : Value) (work : EquationWork)
    (viable : UnifyCandidateRel value.erase (Value.ofAtom work.pattern).erase before.bindings work.bindings) :
    ∃ cutoff, ∀ budget, cutoff ≤ budget → ∃ after, renew policy before value work budget viable = some after := by
  obtain ⟨_, legal, _⟩ := UnifyRel.of_source_candidate (policy := policy.rebuilding) before.certified viable
  obtain ⟨cutoff, completed⟩ := solve_eventually policy.rebuilding legal
  refine ⟨cutoff, fun budget enough => ?_⟩
  have derived := completed budget enough
  unfold renew
  split
  · rename_i notComputed
    cases derived.symm.trans notComputed
  · exact ⟨_, rfl⟩

end Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedUnification
