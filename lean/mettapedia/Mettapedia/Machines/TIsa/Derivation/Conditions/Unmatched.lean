module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows
public import Mettapedia.GSLT.Compilation.Uniform.ScopedQueriesOnTheStep

/-!
# Rows that a pattern cannot match

A row pattern **clashes** with a ground row (`clash`) when, at some position, the pattern has a
constant or a former that the row does not have; no instance of the pattern is then the row
(`inst_ne_of_clash`), so the matcher refuses it (`extend_none_of_clash`), also when the clash is
found at a path of both (`extend_none_of_clash_at`).

* `completeAt_of_unmatched`: at a store where the first premise of every rule with conditions
  matches no row, the rule never reaches its conditions, so **any answers are complete there**.
* `firing_made`: the made rows of a firing are instances of the rule's produced terms at bindings
  that some substitution denotes; with `instance_at`, a symbol of a produced term at a path is the
  symbol of the made row at that path.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.Rows

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (rowSig RowConstant RowFunction toTerm head tail body inst
  inst_groundPart)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Mettapedia.GSLT.Compilation.Uniform.ScopedQueriesOnTheStep (Side termAt expressionAt expression_at_inst)
open NamesOnTheStep (Expr)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-- **A pattern clashes with a ground row**: at some position the pattern has a constant or a former
the row does not have. -/
def clash : RTm → Expr → Bool
  | .var _, _ => false
  | .const (.sym k), .sym k' => k != k'
  | .const (.name n), .name n' => n != n'
  | .const _, _ => true
  | .app .app ts, .app f a => clash (ts head) f || clash (ts tail) a
  | .app .code ts, .code e => clash (ts body) e
  | .app _ _, _ => true

/-- **No pattern clashes with its own instances.** -/
theorem clash_inst (θ : ℕ → Expr) : ∀ p : RTm, clash p (inst θ p) = false
  | .var _ => rfl
  | .const (.sym k) => by simp [clash, inst]
  | .const (.name n) => by simp [clash, inst]
  | .app .app ts => by
      show (clash (ts head) (inst θ (ts head)) || clash (ts tail) (inst θ (ts tail))) = false
      rw [clash_inst θ (ts head), clash_inst θ (ts tail)]
      rfl
  | .app .code ts => by
      show clash (ts body) (inst θ (ts body)) = false
      exact clash_inst θ (ts body)

theorem inst_ne_of_clash (θ : ℕ → Expr) {p : RTm} {e : Expr} (clashes : clash p e = true) :
    inst θ p ≠ e := by
  intro same
  rw [← same, clash_inst] at clashes
  cases clashes

/-- A pattern the matcher accepts against a row is instantiated to the row by a ground
instantiation. -/
theorem inst_of_extend {θ θ' : Bindings} {p : RTm} {e : Expr} (extended : matcher.extend θ p e = some θ') :
    ∃ g : ℕ → Expr, inst g p = e := by
  obtain ⟨σ, denoted⟩ := semantics.extend_inhabited θ p e θ' extended
  have solved := ((semantics.extend_iff θ p e σ).mp ⟨θ', extended, denoted⟩).2
  exact ⟨_, (inst_groundPart σ p e solved).1⟩

/-- **The matcher refuses a row the pattern clashes with.** -/
theorem extend_none_of_clash (θ : Bindings) {p : RTm} {e : Expr} (clashes : clash p e = true) :
    matcher.extend θ p e = none := by
  cases extended : matcher.extend θ p e with
  | none => rfl
  | some θ' =>
      obtain ⟨g, same⟩ := inst_of_extend extended
      exact absurd same (inst_ne_of_clash g clashes)

/-- **The matcher refuses a row the pattern clashes with at a path of both.** -/
theorem extend_none_of_clash_at (θ : Bindings) {p : RTm} {e : Expr} (path : List Side) {q : RTm}
    {e' : Expr} (patternAt : termAt path p = some q) (rowAt : expressionAt path e = some e')
    (clashes : clash q e' = true) : matcher.extend θ p e = none := by
  cases extended : matcher.extend θ p e with
  | none => rfl
  | some θ' =>
      obtain ⟨g, same⟩ := inst_of_extend extended
      have projected := expression_at_inst path g p q patternAt
      rw [same, rowAt] at projected
      exact absurd (Option.some.inj projected).symm (inst_ne_of_clash g clashes)

/-- **Answers are complete where no rule with conditions reaches its conditions**: if the first
premise of every rule with conditions matches no row of the store, every answers are complete at the
store. -/
theorem completeAt_of_unmatched {Ans : Answers ℕ RTm Expr Bindings} {G : Set RTm}
    {P : List (RuleWithCondition ℕ RTm)} {s : Store Expr}
    (unmatched : ∀ ρ ∈ P, ρ.conditions ≠ [] → ∃ p ps, ρ.rule.body.take = p :: ps ∧
      ∀ x ∈ s.occurrences, matcher.extend [] p x.2 = none) :
    CompleteAt semantics Ans G P s := by
  intro ρ inP xs ys m₁ m₂ xsIn _ takes _ before after c split
  have nonempty : ρ.conditions ≠ [] := by rw [split]; simp
  obtain ⟨p, ps, takeEq, refused⟩ := unmatched ρ inP nonempty
  rw [takeEq] at takes
  cases xs with
  | nil => simp [attemptAll] at takes
  | cons x xs =>
      have none : attempt matcher .take p (Match.start matcher) x = none := by
        have here := refused x (xsIn x List.mem_cons_self)
        simp only [attempt]
        split
        · change (matcher.extend [] p x.2).map _ = none
          rw [here]
          rfl
        · rfl
      simp [attemptAll, none] at takes

/-- **The made rows of a firing** are instances of the rule's produced terms, at bindings some
substitution denotes, after its premises matched rows of the store. -/
theorem firing_made {Ans : Answers ℕ RTm Expr Bindings} {P : List (RuleWithCondition ℕ RTm)}
    {s : Store Expr} {ρ : RuleWithCondition ℕ RTm} {m : PointedMatch Expr Bindings}
    (found : (ρ, m) ∈ firings matcher Ans P s) :
    ∃ (θ : Bindings) (xs : List (ℕ × Expr)) (m₁ : Match Expr Bindings),
      (∀ x ∈ xs, x ∈ s.occurrences) ∧
      attemptAll matcher .take ρ.rule.body.take (Match.start matcher) xs = some m₁ ∧
      (∃ σ, semantics.Denotes θ σ) ∧
      List.Forall₂ (fun t w => matcher.instantiate θ t = some w) ρ.rule.body.produce m.base.made := by
  obtain ⟨_, solved⟩ := (mem_firings P s ρ m).mp found
  obtain ⟨xs, ys, points, m₁, m₂, m₃, xsIn, _, takes, reads, listed, dets, _⟩ :=
    (mem_solve_goals s ρ m).mp solved
  have answered := answerAll_of_listed _ _ _ _ listed
  obtain ⟨_, _, _, made₃, _, _⟩ := answerAll_fields _ _ _ _ answered
  obtain ⟨_, _, _, made₁, _, _⟩ := attemptAll_take ρ.rule.body.take _ m₁ xs takes
  obtain ⟨_, _, _, made₂, _⟩ := attemptAll_read ρ.rule.body.read m₁ m₂ ys reads
  obtain ⟨_, _, cs, ws, _, wsRel, baseEq⟩ := (applyAll_determinates_iff s ρ.rule m₃.base m.base).mp dets
  have inhabited := answerAll_inhabited semantics _ _ _ _ answered
    (semantics.attemptAll_inhabited .read _ _ _ ys reads
      (semantics.attemptAll_inhabited .take _ _ _ xs takes
        ⟨(FirstOrder.action rowSig).identity, semantics.denotes_empty _⟩))
  have made : m.base.made = ws := by
    rw [baseEq]
    change m₃.base.made ++ ws = ws
    rw [made₃]
    change m₂.made ++ ws = ws
    rw [made₂, made₁]
    rfl
  exact ⟨m₃.base.bindings, xs, m₁, xsIn, takes, inhabited, made ▸ wsRel⟩

/-- **A produced term's subterm at a path is the made row's subterm there**, for a made row that
instantiates it at denoted bindings. -/
theorem instance_at {θ : Bindings} {t : RTm} {w : Expr} (denoted : ∃ σ, semantics.Denotes θ σ)
    (instantiated : matcher.instantiate θ t = some w) (path : List Side) (e : Expr)
    (at_path : termAt path t = some (toTerm e)) : expressionAt path w = some e := by
  obtain ⟨σ, d⟩ := denoted
  have solved := semantics.instantiate_sound θ t w σ instantiated d
  obtain ⟨same, _⟩ := inst_groundPart σ t w solved
  have projected := expression_at_inst path (RuleSyntax.Presentation.Schematic.groundPart σ) t (toTerm e) at_path
  rw [same, RuleSyntax.Presentation.Schematic.inst_toTerm] at projected
  exact projected

end Mettapedia.Machines.TIsa.Derivation.Conditions.Rows
