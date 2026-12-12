module

public import Mettapedia.Machines.TIsa.Derivation.Solutions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Syntax

/-!
# The evaluator of rules with computed conditions

A rule with conditions (`RuleWithCondition`) is a rule together with conditions
`value := name(arguments)`. In the step theory a condition is read at a point of its function's
graph: the rule tells the condition's call row equal to the point (`RuleWithCondition.at`). The
evaluator reads a condition as a goal: at the bindings reached so far it is given a finite list of
values for the call row (`Answers.list`), and it matches the call row against each in turn,
extending the bindings. A condition is thus a choice point over computed values, as a premise is a
choice point over the occurrences of the store; a condition whose list has at most one value is a
determinate goal, and one whose call row is already instantiated decides a predicate of the
bindings.

* `goals`: a rule's take premises, its read premises, its conditions, then its determinate goals.
* `solve`, `firings`, `run`: as for rules without conditions; a match also records the point chosen
  for each condition (`PointedMatch`).
* **The condition-free case** (`solve_ofGoal`, `firings_plain`, `run_plain`): on rules without
  conditions every definition is the existing one.
* **The matches of a rule** (`mem_solve_goals`): occurrences for its takes and reads, then listed
  points for its conditions (`answerListed`), then its determinate goals.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation callRow)

universe uF u v w

/-- **How conditions are answered**: the call row of each condition in its function's table, and, at
bindings, the finite list of values offered for that row. -/
structure Answers (F : Type uF) (T : Type u) (V : Type v) (B : Type w) where
  table : Tabulation F T
  list : Condition F T → B → List V

/-- **A match of a rule with conditions**: the match of its goals and the point chosen for each of
its conditions so far. -/
structure PointedMatch (V : Type v) (B : Type w) where
  base : Match V B
  points : List V

/-- **A goal of a rule with conditions**: a premise, a condition, or a determinate goal. -/
inductive Goal (F : Type uF) (T : Type u) where
  | premise (role : Role) (pattern : T)
  | condition (c : Condition F T)
  | determinate (d : Determinate T)

variable {F : Type uF} {T : Type u} {V : Type v} {B : Type w}

/-- A goal of a rule without conditions. -/
def Goal.ofGoal : Derivation.Goal T → Goal F T
  | .premise role pattern => .premise role pattern
  | .determinate d => .determinate d

/-- **A rule with conditions as goals**: its take premises, its read premises, its conditions, then
its determinate goals. -/
def goals (ρ : RuleWithCondition F T) : List (Goal F T) :=
  ρ.rule.body.take.map (Goal.premise .take) ++ ρ.rule.body.read.map (Goal.premise .read) ++
    ρ.conditions.map Goal.condition ++ (determinates ρ.rule).map Goal.determinate

/-- **A rule without conditions.** -/
def plain (r : Rule T) : RuleWithCondition F T := ⟨r, []⟩

/-- **The goals of a rule without conditions are its goals.** -/
theorem goals_plain (r : Rule T) : goals (plain (F := F) r) = (Derivation.goals r).map Goal.ofGoal := by
  rw [Derivation.goals_eq]
  simp [goals, plain, Goal.ofGoal, List.map_append, Function.comp_def]

/-- The empty match of a rule with conditions. -/
def PointedMatch.start (M : Matcher T V B) : PointedMatch V B := ⟨Match.start M, []⟩

section Goals

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)

/-- **A condition at one point**: its call row matches the point under the bindings so far; the
match records the point. -/
def answer (c : Condition F T) (m : PointedMatch V B) (point : V) : Option (PointedMatch V B) :=
  (M.extend m.base.bindings (callRow A.table c) point).map fun θ =>
    ⟨{ m.base with bindings := θ }, m.points ++ [point]⟩

/-- **Every match of a goal list**, in order: a premise tries the occurrences of the store, a
condition tries the values listed at the bindings so far, a determinate goal has at most one
solution. -/
def solve (s : Store V) : List (Goal F T) → PointedMatch V B → List (PointedMatch V B)
  | [], m => [m]
  | .premise role pattern :: gs, m =>
      s.occurrences.flatMap fun x =>
        match attempt M role pattern m.base x with
        | some m' => solve s gs ⟨m', m.points⟩
        | none => []
  | .condition c :: gs, m =>
      (A.list c m.base.bindings).flatMap fun point =>
        match answer M A c m point with
        | some m' => solve s gs m'
        | none => []
  | .determinate d :: gs, m =>
      match d.apply M s m.base with
      | some m' => solve s gs ⟨m', m.points⟩
      | none => []

/-- **Every firing of a program of rules with conditions at a store**: rules in order, each with its
matches in order. -/
def firings (P : List (RuleWithCondition F T)) (s : Store V) :
    List (RuleWithCondition F T × PointedMatch V B) :=
  P.flatMap fun ρ => (solve M A s (goals ρ) (PointedMatch.start M)).map fun m => (ρ, m)

/-- **A run under the scheduler that fires the first firing**, with an allowance of firings. -/
def run (P : List (RuleWithCondition F T)) : ℕ → Store V → Outcome V
  | 0, s =>
      match firings M A P s with
      | [] => .quiescent s
      | _ :: _ => .exhausted s
  | a + 1, s =>
      match firings M A P s with
      | [] => .quiescent s
      | f :: _ => run P a (publish s f.2.base)

/-! ## The condition-free case -/

/-- **On goals without conditions, the evaluator is the existing one**, the points untouched. -/
theorem solve_ofGoal (s : Store V) :
    ∀ (gs : List (Derivation.Goal T)) (m : Match V B) (points : List V),
      solve M A s (gs.map Goal.ofGoal) ⟨m, points⟩ =
        (Derivation.solve M s gs m).map fun m' => ⟨m', points⟩
  | [], m, points => rfl
  | .premise role pattern :: gs, m, points => by
      simp only [List.map_cons, Goal.ofGoal, solve, Derivation.solve, List.map_flatMap]
      apply List.flatMap_congr
      intro x _
      cases attempt M role pattern m x with
      | none => rfl
      | some m' => exact solve_ofGoal s gs m' points
  | .determinate d :: gs, m, points => by
      simp only [List.map_cons, Goal.ofGoal, solve, Derivation.solve]
      cases d.apply M s m with
      | none => rfl
      | some m' => exact solve_ofGoal s gs m' points

/-- **On rules without conditions, the firings are the existing ones.** -/
theorem firings_plain (P : List (Rule T)) (s : Store V) :
    firings M A (P.map plain) s =
      (Derivation.firings M P s).map fun f => (plain f.1, (⟨f.2, []⟩ : PointedMatch V B)) := by
  simp only [firings, Derivation.firings, List.flatMap_map, List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro r _
  rw [goals_plain, PointedMatch.start, solve_ofGoal, List.map_map]
  rfl

/-- **On rules without conditions, the run is the existing one.** -/
theorem run_plain (P : List (Rule T)) :
    ∀ (a : ℕ) (s : Store V), run M A (P.map plain) a s = Derivation.run M P a s
  | 0, s => by
      rw [run, Derivation.run, firings_plain]
      cases Derivation.firings M P s <;> rfl
  | a + 1, s => by
      rw [run, Derivation.run, firings_plain]
      cases Derivation.firings M P s with
      | nil => rfl
      | cons f rest => exact run_plain P a (publish s f.2)

/-! ## What the matches are -/

/-- Conditions answered one after another at given points. -/
def answerAll : List (Condition F T) → PointedMatch V B → List V → Option (PointedMatch V B)
  | [], m, [] => some m
  | c :: cs, m, point :: points => (answer M A c m point).bind fun m' => answerAll cs m' points
  | _, _, _ => none

/-- Conditions answered one after another at points each listed at the bindings so far. -/
def answerListed : List (Condition F T) → PointedMatch V B → List V → Option (PointedMatch V B)
  | [], m, [] => some m
  | c :: cs, m, point :: points =>
      if point ∈ A.list c m.base.bindings then
        (answer M A c m point).bind fun m' => answerListed cs m' points
      else none
  | _, _, _ => none

variable {M A}

omit [DecidableEq V] in
theorem answer_some_iff (c : Condition F T) (m m' : PointedMatch V B) (point : V) :
    answer M A c m point = some m' ↔
      ∃ θ, M.extend m.base.bindings (callRow A.table c) point = some θ ∧
        m' = ⟨{ m.base with bindings := θ }, m.points ++ [point]⟩ := by
  unfold answer
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨θ, extended, rfl⟩
    exact ⟨θ, extended, rfl⟩
  · rintro ⟨θ, extended, rfl⟩
    exact ⟨θ, extended, rfl⟩

/-- Listed points are answered points. -/
theorem answerAll_of_listed : ∀ (cs : List (Condition F T)) (m m' : PointedMatch V B) (points : List V),
    answerListed M A cs m points = some m' → answerAll M A cs m points = some m'
  | [], m, m', [], listed => listed
  | [], _, _, _ :: _, listed => by simp [answerListed] at listed
  | _ :: _, _, _, [], listed => by simp [answerListed] at listed
  | c :: cs, m, m', point :: points, listed => by
      simp only [answerListed] at listed
      split at listed
      · simp only [answerAll]
        cases tried : answer M A c m point with
        | none => simp [tried] at listed
        | some m₁ =>
            rw [tried, Option.bind_some] at listed
            rw [Option.bind_some]
            exact answerAll_of_listed cs m₁ m' points listed
      · cases listed

omit [DecidableEq V] in
/-- **Answered conditions change only the bindings and the points**: the occurrences, the seen sets
and the made values are kept, and the points are extended by the word of points. -/
theorem answerAll_fields : ∀ (cs : List (Condition F T)) (m m' : PointedMatch V B) (points : List V),
    answerAll M A cs m points = some m' →
      m'.base.taken = m.base.taken ∧ m'.base.read = m.base.read ∧ m'.base.seen = m.base.seen ∧
        m'.base.made = m.base.made ∧ m'.points = m.points ++ points ∧ cs.length = points.length
  | [], m, m', [], accepted => by
      simp only [answerAll, Option.some.injEq] at accepted
      subst accepted
      simp
  | [], _, _, _ :: _, accepted => by simp [answerAll] at accepted
  | _ :: _, _, _, [], accepted => by simp [answerAll] at accepted
  | c :: cs, m, m', point :: points, accepted => by
      simp only [answerAll] at accepted
      cases tried : answer M A c m point with
      | none => simp [tried] at accepted
      | some m₁ =>
          rw [tried, Option.bind_some] at accepted
          obtain ⟨θ, _, rfl⟩ := (answer_some_iff c m m₁ point).mp tried
          obtain ⟨taken, read, seen, made, pointsEq, lengths⟩ := answerAll_fields cs _ m' points accepted
          exact ⟨taken, read, seen, made, by simp [pointsEq], by simp [lengths]⟩

theorem solve_append (s : Store V) (first second : List (Goal F T)) (m : PointedMatch V B) :
    solve M A s (first ++ second) m = (solve M A s first m).flatMap (solve M A s second) := by
  induction first generalizing m with
  | nil => simp [solve]
  | cons g gs ih =>
      cases g with
      | premise role pattern =>
          simp only [List.cons_append, solve, List.flatMap_assoc]
          apply List.flatMap_congr
          intro x _
          cases attempt M role pattern m.base x with
          | none => rfl
          | some m' => exact ih _
      | condition c =>
          simp only [List.cons_append, solve, List.flatMap_assoc]
          apply List.flatMap_congr
          intro point _
          cases answer M A c m point with
          | none => rfl
          | some m' => exact ih m'
      | determinate d =>
          simp only [List.cons_append, solve]
          cases d.apply M s m.base with
          | none => rfl
          | some m' => exact ih _

theorem mem_solve_premises (s : Store V) (role : Role) (patterns : List T) (m : PointedMatch V B)
    (m' : PointedMatch V B) :
    m' ∈ solve M A s (patterns.map (Goal.premise role)) m ↔
      ∃ xs : List (ℕ × V), (∀ x ∈ xs, x ∈ s.occurrences) ∧
        ∃ base, attemptAll M role patterns m.base xs = some base ∧ m' = ⟨base, m.points⟩ := by
  induction patterns generalizing m with
  | nil =>
      simp only [List.map_nil, solve, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], by simp, _, rfl, rfl⟩
      · rintro ⟨xs, _, base, accepted, rfl⟩
        cases xs with
        | nil =>
            simp only [attemptAll, Option.some.injEq] at accepted
            subst accepted
            rfl
        | cons _ _ => simp [attemptAll] at accepted
  | cons p ps ih =>
      simp only [List.map_cons, solve, List.mem_flatMap]
      constructor
      · rintro ⟨x, inside, found⟩
        cases tried : attempt M role p m.base x with
        | none => simp [tried] at found
        | some m₁ =>
            rw [tried] at found
            obtain ⟨xs, within, base, accepted, rfl⟩ := (ih ⟨m₁, m.points⟩).mp found
            refine ⟨x :: xs, ?_, base, ?_, rfl⟩
            · intro y member
              rcases List.mem_cons.mp member with rfl | later
              · exact inside
              · exact within y later
            · simp [attemptAll, tried, accepted]
      · rintro ⟨xs, within, base, accepted, rfl⟩
        cases xs with
        | nil => simp [attemptAll] at accepted
        | cons x xs =>
            simp only [attemptAll] at accepted
            cases tried : attempt M role p m.base x with
            | none => simp [tried] at accepted
            | some m₁ =>
                rw [tried, Option.bind_some] at accepted
                refine ⟨x, within x (by simp), ?_⟩
                rw [tried]
                exact (ih ⟨m₁, m.points⟩).mpr ⟨xs, fun y member => within y (by simp [member]), base,
                  accepted, rfl⟩

theorem mem_solve_conditions (s : Store V) (cs : List (Condition F T)) (m m' : PointedMatch V B) :
    m' ∈ solve M A s (cs.map Goal.condition) m ↔ ∃ points : List V, answerListed M A cs m points = some m' := by
  induction cs generalizing m with
  | nil =>
      simp only [List.map_nil, solve, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], rfl⟩
      · rintro ⟨points, listed⟩
        cases points with
        | nil =>
            simp only [answerListed, Option.some.injEq] at listed
            exact listed.symm
        | cons _ _ => simp [answerListed] at listed
  | cons c cs ih =>
      simp only [List.map_cons, solve, List.mem_flatMap]
      constructor
      · rintro ⟨point, listedHere, found⟩
        cases tried : answer M A c m point with
        | none => simp [tried] at found
        | some m₁ =>
            rw [tried] at found
            obtain ⟨points, rest⟩ := (ih m₁).mp found
            exact ⟨point :: points, by simp [answerListed, listedHere, tried, rest]⟩
      · rintro ⟨points, listed⟩
        cases points with
        | nil => simp [answerListed] at listed
        | cons point points =>
            simp only [answerListed] at listed
            split at listed
            · rename_i listedHere
              cases tried : answer M A c m point with
              | none => simp [tried] at listed
              | some m₁ =>
                  rw [tried, Option.bind_some] at listed
                  exact ⟨point, listedHere, by rw [tried]; exact (ih m₁).mpr ⟨points, listed⟩⟩
            · cases listed

theorem solve_determinates (s : Store V) (ds : List (Determinate T)) (m : PointedMatch V B) :
    solve M A s (ds.map Goal.determinate) m =
      ((applyAll M s ds m.base).map fun base => (⟨base, m.points⟩ : PointedMatch V B)).toList := by
  induction ds generalizing m with
  | nil => simp [solve, applyAll]
  | cons d ds ih =>
      simp only [List.map_cons, solve, applyAll]
      cases d.apply M s m.base with
      | none => rfl
      | some m' => simpa using ih ⟨m', m.points⟩

/-- **The matches of a rule with conditions**: occurrences of the store for its takes and its reads,
points listed at the bindings reached for its conditions, then its determinate goals. -/
theorem mem_solve_goals (s : Store V) (ρ : RuleWithCondition F T) (m : PointedMatch V B) :
    m ∈ solve M A s (goals ρ) (PointedMatch.start M) ↔
      ∃ (xs ys : List (ℕ × V)) (points : List V) (m₁ m₂ : Match V B) (m₃ : PointedMatch V B),
        (∀ x ∈ xs, x ∈ s.occurrences) ∧ (∀ y ∈ ys, y ∈ s.occurrences) ∧
        attemptAll M .take ρ.rule.body.take (Match.start M) xs = some m₁ ∧
        attemptAll M .read ρ.rule.body.read m₁ ys = some m₂ ∧
        answerListed M A ρ.conditions ⟨m₂, []⟩ points = some m₃ ∧
        applyAll M s (determinates ρ.rule) m₃.base = some m.base ∧ m.points = m₃.points := by
  unfold goals
  rw [solve_append, solve_append, solve_append]
  simp only [List.mem_flatMap, solve_determinates, Option.mem_toList, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m₃, ⟨m₂', ⟨m₁', inTake, inRead⟩, inConditions⟩, base, applied, rfl⟩
    obtain ⟨xs, xsInside, m₁, xsAccepted, rfl⟩ := (mem_solve_premises s .take _ _ _).mp inTake
    obtain ⟨ys, ysInside, m₂, ysAccepted, rfl⟩ := (mem_solve_premises s .read _ _ _).mp inRead
    obtain ⟨points, listed⟩ := (mem_solve_conditions s _ _ _).mp inConditions
    exact ⟨xs, ys, points, m₁, m₂, m₃, xsInside, ysInside, xsAccepted, ysAccepted, listed, applied, rfl⟩
  · rintro ⟨xs, ys, points, m₁, m₂, m₃, xsInside, ysInside, xsAccepted, ysAccepted, listed, applied, same⟩
    refine ⟨m₃, ⟨⟨m₂, []⟩, ⟨⟨m₁, []⟩, ?_, ?_⟩, (mem_solve_conditions s _ _ _).mpr ⟨points, listed⟩⟩,
      m.base, applied, ?_⟩
    · exact (mem_solve_premises s .take _ _ _).mpr ⟨xs, xsInside, m₁, xsAccepted, rfl⟩
    · exact (mem_solve_premises s .read _ _ _).mpr ⟨ys, ysInside, m₂, ysAccepted, rfl⟩
    · cases m
      simp only at same
      rw [same]

theorem mem_firings (P : List (RuleWithCondition F T)) (s : Store V) (ρ : RuleWithCondition F T)
    (m : PointedMatch V B) :
    (ρ, m) ∈ firings M A P s ↔ ρ ∈ P ∧ m ∈ solve M A s (goals ρ) (PointedMatch.start M) := by
  simp only [firings, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨ρ', member, m', found, rfl, rfl⟩
    exact ⟨member, found⟩
  · rintro ⟨member, found⟩
    exact ⟨ρ, member, m, found, rfl, rfl⟩

end Goals

/-! ## Determinate conditions -/

/-- **Answers by a partial function**: at most one value for each condition at each bindings. A
predicate of the bindings is the case where the function gives the instantiated call row exactly when
the predicate holds. -/
def Answers.ofFunction (table : Tabulation F T) (f : Condition F T → B → Option V) : Answers F T V B :=
  ⟨table, fun c θ => (f c θ).toList⟩

/-- **With answers by a partial function, a condition is a determinate goal**: it has at most one
solution. -/
theorem condition_determinate [DecidableEq V] (M : Matcher T V B) (table : Tabulation F T)
    (f : Condition F T → B → Option V) (s : Store V) (c : Condition F T) (m : PointedMatch V B) :
    (solve M (Answers.ofFunction table f) s [.condition c] m).length ≤ 1 := by
  simp only [solve, Answers.ofFunction]
  cases f c m.base.bindings with
  | none => simp
  | some point =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases answer M ⟨table, fun c θ => (f c θ).toList⟩ c m point <;> simp

end Mettapedia.Machines.TIsa.Derivation.Conditions
