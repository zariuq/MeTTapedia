module

public import Mettapedia.GSLT.Compilation.DemandExecution
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure

/-!
# Fair saturation of demand rules

Each round runs the emitted read rules on the current table and a finite
prefix of their external answers, then inserts all the results. Every
individual ground firing is covered eventually. The union of the tables
is the existing positive set-store closure of the emitted ground rules.

The oracle interface distinguishes an answer prefix from evidence of
exhaustion. This distinction is needed even for a call with no outputs.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandSaturation

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.DemandExecution
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.OpenEnded
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic (Tm inst)
open RuleSyntax.ComputedConditions
open RuleSyntax.ComputedConditions.Executable (Builtins)

abbrev Rules := List (RuleWithCondition ℕ Tm)

/-- An effective source of answers for an abstract relation. The same call
can be retried with more fuel. An exhausted call has supplied all its answers. -/
structure AnswerSource (R : Relations) where
  answers : ℕ → Builtins
  exhausted : ℕ → ℕ → List Expr → Bool
  sound : ∀ budget name args value, value ∈ answers budget name args → R name args value
  complete : ∀ name args value, R name args value → ∃ budget, value ∈ answers budget name args
  monotone : ∀ {budget later}, budget ≤ later → ∀ {name args value},
    value ∈ answers budget name args → value ∈ answers later name args
  exhaustion_sound : ∀ budget name args, exhausted budget name args = true →
    ∀ value, R name args value → value ∈ answers budget name args
  exhaustion_monotone : ∀ {budget later}, budget ≤ later → ∀ {name args},
    exhausted budget name args = true → exhausted later name args = true

def AnswerSource.finite (builtins : Builtins) : AnswerSource builtins.relates where
  answers _ := builtins
  exhausted _ _ _ := true
  sound _ _ _ _ := id
  complete _ _ _ found := ⟨0, found⟩
  monotone _ := id
  exhaustion_sound _ _ _ _ _ := id
  exhaustion_monotone _ := id

/-- The actual emitted rule, a ground assignment, and its external evidence.
The finite list of reads and writes is the set-store rule at that instance. -/
structure Firing (R : Relations) (rules : Rules) where
  rule : RuleWithCondition ℕ Tm
  member : rule ∈ rules
  assignment : ℕ → Expr
  holds : ∀ c ∈ rule.conditions, R c.name (c.arguments.map (inst assignment)) (inst assignment c.value)

def consequence {R : Relations} {rules : Rules} (firing : Firing R rules) :
    SetStoreClosure.Instance Expr :=
  ⟨(firing.rule.rule.body.read.map (inst firing.assignment)).toFinset,
    (firing.rule.rule.body.produce.map (inst firing.assignment)).toFinset⟩

def closure (R : Relations) (rules : Rules) (seed : List Expr) : Set Expr :=
  SetStoreClosure.closure (consequence (R := R) (rules := rules)) seed.toFinset

def round (builtins : Builtins) (rules : Rules) (rows : List Expr) : List Expr :=
  (rows ++ rules.flatMap (fun rule => additions builtins rule rows)).eraseDups

theorem mem_round_iff (builtins : Builtins) {rules : Rules} (executable : ExecutableReads rules)
    (rows : List Expr) (row : Expr) :
    row ∈ round builtins rules rows ↔ row ∈ rows ∨
      ∃ firing : Firing builtins.relates rules,
        (consequence firing).read ⊆ rows.toFinset ∧ row ∈ (consequence firing).made := by
  simp only [round, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  apply or_congr_right
  constructor
  · rintro ⟨rule, member, fires⟩
    obtain ⟨reads, produce, conditions, rfl, ready⟩ := executable rule member
    obtain ⟨θ, present, held, made⟩ :=
      (mem_additions_readRule builtins reads produce conditions rows row ready).mp fires
    refine ⟨⟨readRule reads produce conditions, member, θ, held⟩, ?_, List.mem_toFinset.mpr made⟩
    intro read inside
    obtain ⟨p, hit, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact List.mem_toFinset.mpr (present p hit)
  · rintro ⟨⟨rule, member, θ, held⟩, present, made⟩
    obtain ⟨reads, produce, conditions, rfl, ready⟩ := executable rule member
    refine ⟨readRule reads produce conditions, member,
      (mem_additions_readRule builtins reads produce conditions rows row ready).mpr
        ⟨θ, ?_, held, List.mem_toFinset.mp made⟩⟩
    intro p inside
    exact List.mem_toFinset.mp (present (List.mem_toFinset.mpr (List.mem_map_of_mem inside)))

theorem mem_round_of_mem (builtins : Builtins) (rules : Rules) {rows : List Expr} {row : Expr}
    (member : row ∈ rows) : row ∈ round builtins rules rows := by
  simp only [round, List.mem_eraseDups, List.mem_append]
  exact .inl member

/-- Bounded execution that retains the answers from every previous round. -/
def tableAt {R : Relations} (source : AnswerSource R) (rules : Rules) (seed : List Expr) : ℕ → List Expr
  | 0 => seed.eraseDups
  | budget + 1 => round (source.answers budget) rules (tableAt source rules seed budget)

theorem tableAt_monotone {R : Relations} (source : AnswerSource R) (rules : Rules) (seed : List Expr)
    {budget later : ℕ} (le : budget ≤ later) :
    ∀ row ∈ tableAt source rules seed budget, row ∈ tableAt source rules seed later := by
  induction le with
  | refl => exact fun _ present => present
  | @step later _ ih => exact fun row present => mem_round_of_mem _ _ (ih row present)

theorem tableAt_sound {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) :
    ∀ budget row, row ∈ tableAt source rules seed budget → row ∈ closure R rules seed := by
  intro budget
  induction budget with
  | zero =>
      intro row present
      exact SetStoreClosure.seed_subset_closure _ seed.toFinset
        (List.mem_toFinset.mpr (List.mem_eraseDups.mp present))
  | succ budget ih =>
      intro row present
      rcases (mem_round_iff _ executable _ _).mp present with prior | ⟨firing, reads, made⟩
      · exact ih row prior
      · let original : Firing R rules := ⟨firing.rule, firing.member, firing.assignment,
          fun c present => source.sound budget _ _ _ (firing.holds c present)⟩
        exact SetStoreClosure.closure_closed consequence seed.toFinset original
          ⟨fun read inside => ih read (List.mem_toFinset.mp (reads inside)), made⟩

theorem exists_common_budget {A : Type} (items : List A) (P : ℕ → A → Prop)
    (mono : ∀ {i j item}, i ≤ j → P i item → P j item)
    (each : ∀ item ∈ items, ∃ budget, P budget item) :
    ∃ budget, ∀ item ∈ items, P budget item := by
  induction items with
  | nil => exact ⟨0, by simp⟩
  | cons first rest ih =>
      obtain ⟨one, atOne⟩ := each first List.mem_cons_self
      obtain ⟨more, atMore⟩ := ih (fun item member => each item (List.mem_cons_of_mem _ member))
      refine ⟨max one more, ?_⟩
      intro item member
      rcases List.mem_cons.mp member with rfl | later
      · exact mono (Nat.le_max_left _ _) atOne
      · exact mono (Nat.le_max_right _ _) (atMore item later)

/-- The increasing union of the computed tables is closed under every
ground firing. Its finite premises eventually appear in a common round. -/
theorem tableAt_complete {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) {row : Expr}
    (reachable : row ∈ closure R rules seed) :
    ∃ budget, row ∈ tableAt source rules seed budget := by
  let seen : Set Expr := {row | ∃ budget, row ∈ tableAt source rules seed budget}
  have closed : (closure R rules seed) ⊆ seen := by
    apply (ChaoticIteration.isLeast_target (fun firing : Firing R rules =>
      SetStoreClosure.action (consequence firing)) (seed.toFinset : Set Expr)).2
    constructor
    · intro value present
      exact ⟨0, List.mem_eraseDups.mpr (List.mem_toFinset.mp present)⟩
    · intro firing value ⟨enabled, made⟩
      obtain ⟨readAt, allReads⟩ := exists_common_budget
        (firing.rule.rule.body.read.map (inst firing.assignment)) (fun budget row =>
          row ∈ tableAt source rules seed budget)
        (fun le present => tableAt_monotone source rules seed le _ present)
        (fun _ present => enabled (List.mem_toFinset.mpr present))
      obtain ⟨answerAt, allAnswers⟩ := exists_common_budget firing.rule.conditions
        (fun budget condition => inst firing.assignment condition.value ∈
          source.answers budget condition.name (condition.arguments.map (inst firing.assignment)))
        (fun le present => source.monotone le present)
        (fun c present => source.complete _ _ _ (firing.holds c present))
      let budget := max readAt answerAt
      let instanceAt : Firing (source.answers budget).relates rules :=
        ⟨firing.rule, firing.member, firing.assignment, fun c present =>
          source.monotone (Nat.le_max_right readAt answerAt) (allAnswers c present)⟩
      refine ⟨budget + 1, (mem_round_iff _ executable _ _).mpr (.inr ⟨instanceAt, ?_, made⟩)⟩
      intro read present
      exact List.mem_toFinset.mpr (tableAt_monotone source rules seed (Nat.le_max_left readAt answerAt)
        _ (allReads _ (List.mem_toFinset.mp present)))
  exact closed reachable

theorem tableAt_iff {R : Relations} (source : AnswerSource R) {rules : Rules}
    (executable : ExecutableReads rules) (seed : List Expr) (row : Expr) :
    (∃ budget, row ∈ tableAt source rules seed budget) ↔ row ∈ closure R rules seed :=
  ⟨fun ⟨budget, present⟩ => tableAt_sound source executable seed budget row present,
    tableAt_complete source executable seed⟩

end Mettapedia.GSLT.Compilation.DemandSaturation
