module

public import Mettapedia.GSLT.Compilation.FiniteInference.Arithmetic
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore

/-!
# The finite arithmetic program as Transform rules

The selected frame has exactly one state fact. A firing takes that fact and
makes the next instruction state or answer. Undefined arithmetic terminates
immediately. The stack-height judgment distinguishes a compiled program from
malformed input independently of its numerical values.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference

namespace Instruction

/-- The structural stack effect, independent of the field operations. -/
def heightStep {R : Type} : Option Nat → Instruction R → Option Nat
  | some n, .push _ => some (n + 1)
  | some (n + 2), .apply _ => some (n + 1)
  | _, _ => none

theorem compile_height {R : Type} (expr : Scalar R) (height : Nat) :
    (compile expr).foldl heightStep (some height) = some (height + 1) := by
  induction expr generalizing height with
  | literal => rfl
  | apply op lhs rhs lh rh =>
    simp only [compile, List.foldl_append, lh, rh, List.foldl_cons, List.foldl_nil]
    rfl

end Instruction

namespace Transform

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax

inductive Answer
  | value (value : ℚ)
  | undefined
  | malformed
  deriving DecidableEq, Repr

inductive Fact
  | running (program : List (Instruction ℚ)) (stack : List ℚ)
  | answer (output : Answer)
  deriving DecidableEq

def next : Fact → Option Fact
  | .running [] [value] => some (.answer (.value value))
  | .running [] _ => some (.answer .malformed)
  | .running (.push z :: rest) stack => some (.running rest (z :: stack))
  | .running (.apply op :: rest) (right :: left :: stack) =>
    match op.execute left right with
    | some value => some (.running rest (value :: stack))
    | none => some (.answer .undefined)
  | .running (.apply _ :: _) _ => some (.answer .malformed)
  | .answer _ => none

def Step (source target : Fact) : Prop := next source = some target

def Firing (source target : Finset Fact) : Prop :=
  ∃ taken ∈ source, ∃ made, Step taken made ∧ target = SetStore.update id source {taken} {made}

theorem singleton_firing_iff (source : Fact) (target : Finset Fact) :
    Firing {source} target ↔ ∃ result, Step source result ∧ target = {result} := by
  simp [Firing, SetStore.update]

def decode : Option (List ℚ) → Answer
  | none => .undefined
  | some [value] => .value value
  | some _ => .malformed

def completed : Fact → Answer
  | .running code stack => decode (code.foldl Instruction.execute (some stack))
  | .answer result => result

def WellTyped : Fact → Prop
  | .running code stack => code.foldl Instruction.heightStep (some stack.length) = some 1
  | .answer result => result ≠ .malformed

private theorem bad_height (code : List (Instruction ℚ)) :
    code.foldl Instruction.heightStep none = none := by
  induction code with
  | nil => rfl
  | cons instruction rest ih => cases instruction <;> exact ih

theorem preserves (source target : Fact) (typed : WellTyped source) (step : Step source target) :
    WellTyped target ∧ completed source = completed target := by
  cases source with
  | answer => simp [Step, next] at step
  | running code stack =>
    cases code with
    | nil =>
      cases stack with
      | nil => simp [WellTyped] at typed
      | cons x tail =>
        cases tail with
        | nil => simp [Step, next] at step; subst target; exact ⟨by simp [WellTyped], rfl⟩
        | cons y rest => simp [WellTyped] at typed
    | cons instruction rest =>
      cases instruction with
      | push value =>
        simp [Step, next] at step
        subst target
        exact ⟨typed, rfl⟩
      | apply op =>
        cases stack with
        | nil => simp [WellTyped, Instruction.heightStep, bad_height] at typed
        | cons right tail =>
          cases tail with
          | nil => simp [WellTyped, Instruction.heightStep, bad_height] at typed
          | cons left stack =>
            cases computed : op.execute left right with
            | some value =>
              simp [Step, next, computed] at step
              subst target
              refine ⟨typed, ?_⟩
              simp [completed, Instruction.execute, computed]
            | none =>
              simp [Step, next, computed] at step
              subst target
              exact ⟨by simp [WellTyped], by
                simp [completed, Instruction.execute, computed, Instruction.execute_failed, decode]⟩

theorem run (code : List (Instruction ℚ)) (stack : List ℚ)
    (typed : WellTyped (.running code stack)) :
    Relation.ReflTransGen Step (.running code stack) (.answer (completed (.running code stack))) := by
  induction code generalizing stack with
  | nil =>
    cases stack with
    | nil => simp [WellTyped] at typed
    | cons value tail =>
      cases tail with
      | nil => exact .single rfl
      | cons right rest => simp [WellTyped] at typed
  | cons instruction rest ih =>
    cases instruction with
    | push value =>
      have transition : Step (.running (.push value :: rest) stack) (.running rest (value :: stack)) := rfl
      have agreement := preserves _ _ typed transition
      rw [agreement.2]
      exact .head transition (ih _ agreement.1)
    | apply op =>
      cases stack with
      | nil => simp [WellTyped, Instruction.heightStep, bad_height] at typed
      | cons right tail =>
        cases tail with
        | nil => simp [WellTyped, Instruction.heightStep, bad_height] at typed
        | cons left stack =>
          cases computed : op.execute left right with
          | some value =>
            have transition : Step (.running (.apply op :: rest) (right :: left :: stack))
                (.running rest (value :: stack)) := by simp [Step, next, computed]
            have agreement := preserves _ _ typed transition
            rw [agreement.2]
            exact .head transition (ih _ agreement.1)
          | none =>
            apply Relation.ReflTransGen.single
            simp [Step, next, completed, Instruction.execute, computed, Instruction.execute_failed, decode]

theorem reach_singletons (source : Fact) (target : Finset Fact)
    (reachable : Relation.ReflTransGen Firing {source} target) :
    ∃ result, Relation.ReflTransGen Step source result ∧ target = {result} := by
  induction reachable with
  | refl => exact ⟨source, .refl, rfl⟩
  | tail _ step ih =>
    obtain ⟨middle, path, rfl⟩ := ih
    obtain ⟨next, transition, rfl⟩ := (singleton_firing_iff _ _).1 step
    exact ⟨next, path.tail transition, rfl⟩

theorem path_preserves {source target : Fact} (typed : WellTyped source)
    (path : Relation.ReflTransGen Step source target) :
    WellTyped target ∧ completed source = completed target := by
  induction path with
  | refl => exact ⟨typed, rfl⟩
  | tail _ step ih =>
    have advanced := preserves _ _ ih.1 step
    exact ⟨advanced.1, ih.2.trans advanced.2⟩

def answerOf : Option ℚ → Answer
  | some x => .value x
  | none => .undefined

/-- Ends of Transform executions from a compiled request are precisely
the source answers, including an undefined result. -/
theorem compiled_answer_iff (expr : Scalar ℚ) (outcome : Answer) :
    Relation.ReflTransGen Firing {Fact.running (Instruction.compile expr) []} {.answer outcome} ↔
      outcome = answerOf expr.value := by
  have typed : WellTyped (.running (Instruction.compile expr) []) := Instruction.compile_height expr 0
  have answer : completed (.running (Instruction.compile expr) []) = answerOf expr.value := by
    change decode ((Instruction.compile expr).foldl Instruction.execute (some [])) = _
    rw [Instruction.compile_stack]
    cases expr.value <;> rfl
  constructor
  · intro reachable
    obtain ⟨result, path, equal⟩ := reach_singletons _ _ reachable
    have eq : Fact.answer outcome = result := Finset.singleton_inj.mp equal
    subst result
    exact (path_preserves typed path).2.symm.trans answer
  · rintro rfl
    rw [← answer]
    exact Relation.ReflTransGen.lift (p := Firing) (fun f : Fact => ({f} : Finset Fact))
      (fun a b transition => (singleton_firing_iff a {b}).mpr ⟨b, transition, rfl⟩)
      _ _ (run (Instruction.compile expr) [] typed)

theorem compiled_step_iff (expr : Scalar ℚ) (answer : Option ℚ) :
    Relation.ReflTransGen Firing {Fact.running (Instruction.compile expr) []}
      {.answer (answerOf answer)} ↔ Scalar.Step (.ready expr) (.result answer) := by
  rw [compiled_answer_iff]
  constructor
  · intro same
    apply Scalar.Step.calculate
    apply (Scalar.evaluates_iff _ _).2
    cases h : expr.value <;> cases answer <;> simp_all [answerOf]
  · intro step
    cases step with
    | calculate rule => rw [(Scalar.evaluates_iff _ _).1 rule]

theorem addition_needs_more_than_one_firing (a b : ℚ) :
    let expr := Scalar.apply .add (.literal a) (.literal b)
    Relation.ReflTransGen Firing {Fact.running (Instruction.compile expr) []} {.answer (.value (a + b))} ∧
      ¬ Firing {Fact.running (Instruction.compile expr) []} {.answer (.value (a + b))} := by
  dsimp only
  constructor
  · exact (compiled_step_iff _ (some (a + b))).2 (.calculate (.apply (.literal a) (.literal b)))
  · intro one
    obtain ⟨target, step, published⟩ := (singleton_firing_iff _ _).1 one
    have equal := Finset.singleton_inj.mp published
    subst target
    simp [Instruction.compile, Step, next] at step

end Transform

end Mettapedia.GSLT.Compilation.FiniteInference
