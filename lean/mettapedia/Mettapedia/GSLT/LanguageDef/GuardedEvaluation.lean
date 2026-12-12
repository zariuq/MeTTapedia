module

public import MeTTaIL.Semantics.Eval

/-! Guarded simulation for the deterministic fuel-bounded evaluator. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.GuardedEvaluation

open MeTTaIL

/-- An ordered root reduct takes priority over every recursive argument step. -/
theorem step_of_root_head {p : Presentation} {source target : AST}
    (head : ∃ tail, baseReducts p source = target :: tail) :
    oneStep p source = some target := by
  obtain ⟨tail, ordered⟩ := head
  cases source <;> simp only [oneStep, ordered]

/-- Once root rewriting is ruled out, the exact recursive result is retained. -/
theorem step_sexp_of_no_root {p : Presentation} {label : Label} {args : List AST}
    (noRoot : baseReducts p (.sexp label args) = []) :
    oneStep p (.sexp label args) = (oneStepList p args).map (.sexp label) := by
  simp only [oneStep, noRoot]

theorem stepList_none_iff (p : Presentation) (args : List AST) :
    oneStepList p args = none ↔ ∀ arg ∈ args, IsNormal p arg := by
  induction args with
  | nil => simp [oneStepList]
  | cons arg args ih =>
      cases first : oneStep p arg <;>
        simp [oneStepList, first, IsNormal, ih]

/-- A compound is normal exactly when its root and every argument are silent. -/
theorem normal_sexp_iff (p : Presentation) (label : Label) (args : List AST) :
    IsNormal p (.sexp label args) ↔
      baseReducts p (.sexp label args) = [] ∧ ∀ arg ∈ args, IsNormal p arg := by
  cases root : baseReducts p (.sexp label args) with
  | nil => simp [IsNormal, step_sexp_of_no_root root, stepList_none_iff]
  | cons target tail =>
      rw [IsNormal, step_of_root_head ⟨tail, root⟩]
      simp

theorem normal_sexp {p : Presentation} {label : Label} {args : List AST}
    (noRoot : baseReducts p (.sexp label args) = [])
    (normal : ∀ arg ∈ args, IsNormal p arg) : IsNormal p (.sexp label args) :=
  (normal_sexp_iff p label args).2 ⟨noRoot, normal⟩

/-- An exact leftmost-child step keeps the normal prefix and the whole suffix. -/
theorem stepList_at_first {p : Presentation} {before after : AST}
    (earlier later : List AST) (normal : ∀ arg ∈ earlier, IsNormal p arg)
    (step : oneStep p before = some after) :
    oneStepList p (earlier ++ before :: later) = some (earlier ++ after :: later) := by
  induction earlier with
  | nil => simp [oneStepList, step]
  | cons arg earlier ih =>
      have argNormal : oneStep p arg = none := normal arg (List.mem_cons_self ..)
      have tailNormal (a : AST) (member : a ∈ earlier) : IsNormal p a :=
        normal a (List.mem_cons_of_mem arg member)
      simp [oneStepList, argNormal, ih tailNormal]

/-- A compound steps at the first active argument after the root is ruled out. -/
theorem step_sexp_at_first {p : Presentation} {label : Label} {before after : AST}
    (earlier later : List AST)
    (noRoot : baseReducts p (.sexp label (earlier ++ before :: later)) = [])
    (normal : ∀ arg ∈ earlier, IsNormal p arg) (step : oneStep p before = some after) :
    oneStep p (.sexp label (earlier ++ before :: later)) =
      some (.sexp label (earlier ++ after :: later)) := by
  simp only [step_sexp_of_no_root noRoot, stepList_at_first earlier later normal step,
    Option.map_some]

theorem stepList_some_iff (p : Presentation) (args result : List AST) :
    oneStepList p args = some result ↔
      ∃ (earlier : List AST) (before after : AST) (later : List AST),
        args = earlier ++ before :: later ∧ result = earlier ++ after :: later ∧
        (∀ arg ∈ earlier, IsNormal p arg) ∧ oneStep p before = some after := by
  constructor
  · induction args generalizing result with
    | nil => simp [oneStepList]
    | cons arg args ih =>
        intro step
        cases first : oneStep p arg with
        | some after =>
            simp only [oneStepList, first, Option.some.injEq] at step
            exact ⟨[], arg, after, args, rfl, step.symm, by simp, first⟩
        | none =>
            cases rest : oneStepList p args with
            | none => simp [oneStepList, first, rest] at step
            | some next =>
                simp only [oneStepList, first, rest, Option.map_some, Option.some.injEq] at step
                obtain ⟨earlier, before, after, later, argsEq, resultEq, normal, moved⟩ :=
                  ih next rest
                refine ⟨arg :: earlier, before, after, later, ?_, ?_, ?_, moved⟩
                · simp [argsEq]
                · simp [← step, resultEq]
                · exact List.forall_mem_cons.mpr ⟨first, normal⟩
  · rintro ⟨earlier, before, after, later, rfl, rfl, normal, step⟩
    exact stepList_at_first earlier later normal step

/-- Simulate the prefix that takes actual steps. Its length is bounded by the
source fuel. The target agrees at every index within that prefix. -/
theorem eval_prefix
    (source target : Presentation) (wrap : AST → AST) (guard : AST → Prop)
    (step : ∀ s t, guard s → oneStep source s = some t →
      oneStep target (wrap s) = some (wrap t))
    (fuel : Nat) (state : AST)
    (active : ∀ k, k < fuel → guard (eval source k state)) :
    ∃ used, used ≤ fuel ∧ eval source used state = eval source fuel state ∧
      (∀ k, k ≤ used → eval target k (wrap state) = wrap (eval source k state)) ∧
      (∀ k, k < used → ∃ next, oneStep source (eval source k state) = some next) ∧
      (used < fuel → oneStep source (eval source used state) = none) := by
  induction fuel generalizing state with
  | zero =>
      refine ⟨0, Nat.le_refl 0, rfl, ?_, ?_, ?_⟩
      · intro k bounded
        obtain rfl := Nat.eq_zero_of_le_zero bounded
        rfl
      · intro k before
        exact (Nat.not_lt_zero k before).elim
      · intro before
        exact (Nat.lt_irrefl 0 before).elim
  | succ fuel ih =>
      cases sourceStep : oneStep source state with
      | none =>
          refine ⟨0, Nat.zero_le _, by simp only [eval, sourceStep], ?_, ?_, ?_⟩
          · intro k bounded
            obtain rfl := Nat.eq_zero_of_le_zero bounded
            rfl
          · intro k before
            exact (Nat.not_lt_zero k before).elim
          · intro _
            exact sourceStep
      | some next =>
          have targetStep := step state next (active 0 (Nat.zero_lt_succ fuel)) sourceStep
          have nextActive : ∀ k, k < fuel → guard (eval source k next) := by
            intro k bounded
            simpa only [eval, sourceStep] using active (k + 1) (Nat.succ_lt_succ bounded)
          obtain ⟨used, budget, final, follows, progresses, stops⟩ := ih next nextActive
          refine ⟨used + 1, Nat.succ_le_succ budget, ?_, ?_, ?_, ?_⟩
          · simpa only [eval, sourceStep] using final
          · intro k bounded
            cases k with
            | zero => rfl
            | succ k =>
                simpa only [eval, sourceStep, targetStep] using
                  follows k (Nat.le_of_succ_le_succ bounded)
          · intro k before
            cases k with
            | zero => exact ⟨next, sourceStep⟩
            | succ k => simpa only [eval, sourceStep] using
                progresses k (Nat.lt_of_succ_lt_succ before)
          · intro before
            simpa only [eval, sourceStep] using stops (Nat.lt_of_succ_lt_succ before)

/-- A guard preserved by the wrapping map holds at each proper target prefix. -/
theorem eval_with_guard
    (source target : Presentation) (wrap : AST → AST)
    (sourceGuard targetGuard : AST → Prop)
    (guard : ∀ s, sourceGuard s → targetGuard (wrap s))
    (step : ∀ s t, sourceGuard s → oneStep source s = some t →
      oneStep target (wrap s) = some (wrap t))
    (fuel : Nat) {state value : AST} (evaluated : eval source fuel state = value)
    (active : ∀ k, k < fuel → sourceGuard (eval source k state)) :
    ∃ used, eval target used (wrap state) = wrap value ∧
      ∀ k, k < used → targetGuard (eval target k (wrap state)) := by
  obtain ⟨used, budget, final, follows, _, _⟩ :=
    eval_prefix source target wrap sourceGuard step fuel state active
  refine ⟨used, ?_, ?_⟩
  · rw [follows used (Nat.le_refl used), final, evaluated]
  · intro k bounded
    rw [follows k (Nat.le_of_lt bounded)]
    exact guard _ (active k (Nat.lt_of_lt_of_le bounded budget))

/-- Read the terminal result from a simulated prefix. -/
theorem eval_result
    (source target : Presentation) (wrap : AST → AST) (guard : AST → Prop)
    (step : ∀ s t, guard s → oneStep source s = some t →
      oneStep target (wrap s) = some (wrap t))
    (fuel : Nat) {state value : AST} (evaluated : eval source fuel state = value)
    (active : ∀ k, k < fuel → guard (eval source k state)) :
    ∃ used, eval target used (wrap state) = wrap value := by
  obtain ⟨used, _, final, follows, _, _⟩ :=
    eval_prefix source target wrap guard step fuel state active
  exact ⟨used, (follows used (Nat.le_refl used)).trans (congrArg wrap (final.trans evaluated))⟩

/-- Read the terminal result when the wrapping map transports every source step. -/
theorem eval_result_of_step
    (source target : Presentation) (wrap : AST → AST)
    (step : ∀ s t, oneStep source s = some t →
      oneStep target (wrap s) = some (wrap t))
    (fuel : Nat) {state value : AST} (evaluated : eval source fuel state = value) :
    ∃ used, eval target used (wrap state) = wrap value :=
  eval_result source target wrap
    (fun s => ∀ t, oneStep source s = some t → oneStep target (wrap s) = some (wrap t))
    (fun _ t transports next => transports t next) fuel evaluated (fun _ _ => step _)

/-- A wrapper with a guarded image supplies the guard at every simulated step. -/
theorem eval_with_wrapper
    (source target : Presentation) (wrap : AST → AST) (guard : AST → Prop)
    (inside : ∀ s, guard (wrap s))
    (step : ∀ s t, oneStep source s = some t →
      oneStep target (wrap s) = some (wrap t))
    (fuel : Nat) {state value : AST} (evaluated : eval source fuel state = value) :
    ∃ used, eval target used (wrap state) = wrap value ∧
      ∀ k, k < used → guard (eval target k (wrap state)) :=
  eval_with_guard source target wrap (fun s => guard (wrap s)) guard
    (fun _ allowed => allowed) (fun s t _ => step s t)
    fuel evaluated (fun _ _ => inside _)

/-- Joining two guarded runs preserves the guard at every proper prefix. -/
theorem eval_guard_append (p : Presentation) {guard : AST → Prop}
    {first second : Nat} {state mid : AST}
    (reached : eval p first state = mid)
    (prefixGuard : ∀ k, k < first → guard (eval p k state))
    (suffixGuard : ∀ k, k < second → guard (eval p k mid)) :
    ∀ k, k < first + second → guard (eval p k state) := by
  intro k beforeEnd
  by_cases beforeSplit : k < first
  · exact prefixGuard k beforeSplit
  · have afterSplit := Nat.le_of_not_gt beforeSplit
    have withinSuffix := (Nat.sub_lt_iff_lt_add afterSplit).mpr
      (Nat.add_comm first second ▸ beforeEnd)
    have position := Nat.add_sub_of_le afterSplit
    rw [← position, eval_add, reached]
    exact suffixGuard _ withinSuffix

/-- A step invariant holds at every evaluation index, including a halted run. -/
theorem eval_invariant (p : Presentation) (invariant : AST → Prop)
    (preserves : ∀ s t, invariant s → oneStep p s = some t → invariant t)
    {state : AST} (start : invariant state) (fuel : Nat) :
    invariant (eval p fuel state) := by
  induction fuel generalizing state with
  | zero => exact start
  | succ fuel ih =>
      cases nextStep : oneStep p state with
      | none => simpa only [eval, nextStep] using start
      | some next =>
          simpa only [eval, nextStep] using ih (preserves state next start nextStep)

private def symbol (name : String) : AST := .sexp (.id name) []

private def stopped : Presentation := .mk [] [] [] [] []

private def advancing : Presentation :=
  .mk [] [] []
    [{ name := "advance", rw := .base (symbol "before") (symbol "after") }] []

example : eval advancing 1 (symbol "before") = symbol "after" := by rfl

/-- A target can keep stepping after the source has stopped. -/
example : (eval advancing 1 (symbol "before") == eval stopped 1 (symbol "before")) =
    false := by rfl

end Mettapedia.GSLT.LanguageDef.GuardedEvaluation
