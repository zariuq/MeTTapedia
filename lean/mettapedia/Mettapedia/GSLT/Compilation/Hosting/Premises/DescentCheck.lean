module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.Descent

/-!
# Checking that calls descend

`Descent.finiteTables_of_descent` asks for a well-founded order in which every call descends. This module checks the
clauses against one: calls are ordered by the rank of their relation, then by the size of the part of their input at a
path chosen for the relation (`byPart`). A question to a relation of lower rank descends. A question to a relation of
the same rank descends when its part is smaller than the part of the clause's input, for every instance whose earlier
goals hold. The empty path measures the whole input.

Sizes are compared by linear accounting, the inter-argument size relations of logic programs:
* **The size of an instance** of a pattern is the pattern's own constructors plus the sizes of the values of its
  unknowns (`nodes_inst`).
* **The part of an instance at a path** is the instance of the pattern's part when the path does not end inside an
  unknown (`part_inst`), and is never larger than it (`part_inst_le`).
* **A size fact** of a relation bounds each answer by the size of its call plus a constant (`SizeFacts`). Facts are
  checked clause by clause, assuming the facts of the questions each clause asks, by induction on derivations
  (`sizeFacts_of_check`).
* **A budget** is a multiset of unknowns and a number. The part of the clause's input is its first budget. A question
  with a size fact whose input's unknowns are held may be exchanged for its output: the input's unknowns leave, the
  output's come in, and the number changes by the difference of constructors less the fact. An exchange never grows the
  size of a budget (`exchange_size`), so the budget stays within the size of the part of the clause's input
  (`budgetAt_size`).
* A pattern is smaller than that part when its unknowns are held and its constructors are fewer than the budget's
  number plus the unknowns it leaves held, each of which has size at least one (`smaller_of_check`).

`descentCheck` checks the conditions of `CallsDescend` for given ranks, paths and size facts, over a settled module
whose calls are finite by a proof of its own. Its soundness is `callsDescend_of_check`, and its conclusion
`finiteTables_of_check`. For the run rule by rule the conditions are finitely valued (`premiseRelations_finite`), so a
passing check gives saturation (`perRule_saturates_of_check`). The questions to exchange are chosen by a pass back from
the pattern compared (`plan`); soundness holds for every choice.

Controls (`Controls`):
* `cmp (s a) (s b) ⇝ r if cmp a b ⇝ r` passes with one rank, the whole input and no facts (`compare_check`).
* A walk that recurses on a part of a swapped pair passes with the swap's size fact (`walk_check`) and fails without it
  (`walk_needs_fact`).
* `count (s n) a ⇝ r if count n (s a) ⇝ r` keeps the size of its input while its first argument shrinks: it passes
  measured by the first argument (`count_check`) and fails measured whole (`count_needs_path`).
* With nothing settled, `x ⇝ y if x ⇝ y` and `x ⇝ y if s(x) ⇝ y` fail for every rank, path, fact and set of relations
  (`loop_fails`, `grow_fails`). The first has finite tables (`Descent.Controls.loop_finiteTables`): the check is
  sufficient, not necessary.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RootRewritesOnTheStep (symTerm appTerm)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (Relations)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent

/-! ## The size of an instance -/

/-- The constructors of a pattern outside its unknowns. -/
def shape : Tm → ℕ
  | .var _ => 0
  | .const _ => 1
  | .app .app ts => shape (ts head) + shape (ts tail) + 1
  | .app .code ts => shape (ts body) + 1

/-- The sizes of the values of some unknowns, with repetition. -/
def sizes (θ : ℕ → Expr) (xs : Multiset ℕ) : ℤ := (xs.map fun x => (nodes (θ x) : ℤ)).sum

theorem sizes_add (θ : ℕ → Expr) (xs ys : Multiset ℕ) : sizes θ (xs + ys) = sizes θ xs + sizes θ ys := by
  simp [sizes, Multiset.map_add, Multiset.sum_add]

/-- Each value has size at least one. -/
theorem card_le_sizes (θ : ℕ → Expr) (xs : Multiset ℕ) : (Multiset.card xs : ℤ) ≤ sizes θ xs := by
  have atLeast := Multiset.card_nsmul_le_sum (s := xs.map fun x => (nodes (θ x) : ℤ)) (a := 1) fun v inside => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp inside
    exact_mod_cast one_le_nodes (θ x)
  simpa [sizes, Multiset.card_map, nsmul_eq_mul] using atLeast

/-- **The size of an instance**: the pattern's constructors and the sizes of the values of its unknowns. -/
theorem nodes_inst (θ : ℕ → Expr) : ∀ t : Tm, (nodes (inst θ t) : ℤ) = shape t + sizes θ (unknowns t)
  | .var x => by simp [inst, shape, unknowns, sizes]
  | .const (.sym _) => by simp [inst, shape, unknowns, sizes, nodes]
  | .const (.name _) => by simp [inst, shape, unknowns, sizes, nodes]
  | .app .app ts => by
      have first := nodes_inst θ (ts head)
      have second := nodes_inst θ (ts tail)
      have split : sizes θ (unknowns (.app RowFunction.app ts : Tm)) =
          sizes θ (unknowns (ts head)) + sizes θ (unknowns (ts tail)) := by
        rw [show unknowns (.app RowFunction.app ts : Tm) = unknowns (ts head) ++ unknowns (ts tail) from rfl,
          ← Multiset.coe_add, sizes_add]
      rw [split]
      show ((nodes (inst θ (ts head)) + nodes (inst θ (ts tail)) + 1 : ℕ) : ℤ) =
        ((shape (ts head) + shape (ts tail) + 1 : ℕ) : ℤ) + (sizes θ (unknowns (ts head)) + sizes θ (unknowns (ts tail)))
      push_cast
      omega
  | .app .code ts => by
      have inner := nodes_inst θ (ts body)
      show ((nodes (inst θ (ts body)) + 1 : ℕ) : ℤ) = ((shape (ts body) + 1 : ℕ) : ℤ) + sizes θ (unknowns (ts body))
      push_cast
      omega

/-! ## Parts -/

/-- **The part of a value at a path**: `false` goes into the function of an application and `true` into its argument;
a path stops at a value that is not an application. -/
def part : List Bool → Expr → Expr
  | b :: path, .app f a => part path (cond b a f)
  | _, e => e

/-- A part is never larger than the value. -/
theorem nodes_part_le : ∀ (path : List Bool) (e : Expr), nodes (part path e) ≤ nodes e
  | [], _ => le_refl _
  | false :: path, .app f a => (nodes_part_le path f).trans (by simp only [nodes]; omega)
  | true :: path, .app f a => (nodes_part_le path a).trans (by simp only [nodes]; omega)
  | _ :: _, .sym _ => le_refl _
  | _ :: _, .name _ => le_refl _
  | _ :: _, .code _ => le_refl _

/-- The part of a pattern at a path, stopping at an unknown, a constant or a code. -/
def partTm : List Bool → Tm → Tm
  | b :: path, .app .app ts => partTm path (cond b (ts tail) (ts head))
  | _, t => t

/-- **A path is exact in a pattern** when it does not end inside an unknown. -/
def exactPart : List Bool → Tm → Bool
  | b :: path, .app .app ts => exactPart path (cond b (ts tail) (ts head))
  | _ :: _, .var _ => false
  | _, _ => true

/-- **The part of an instance is never larger than the instance of the part.** -/
theorem part_inst_le (θ : ℕ → Expr) : ∀ (path : List Bool) (t : Tm),
    nodes (part path (inst θ t)) ≤ nodes (inst θ (partTm path t))
  | [], _ => le_refl _
  | _ :: _, .var _ => nodes_part_le _ _
  | _ :: _, .const (.sym _) => le_refl _
  | _ :: _, .const (.name _) => le_refl _
  | false :: path, .app .app ts => part_inst_le θ path (ts head)
  | true :: path, .app .app ts => part_inst_le θ path (ts tail)
  | _ :: _, .app .code _ => le_refl _

/-- **At an exact path, the part of an instance is the instance of the part.** -/
theorem part_inst (θ : ℕ → Expr) : ∀ (path : List Bool) (t : Tm), exactPart path t = true →
    part path (inst θ t) = inst θ (partTm path t)
  | [], _, _ => rfl
  | _ :: _, .var _, exact => by simp [exactPart] at exact
  | _ :: _, .const (.sym _), _ => rfl
  | _ :: _, .const (.name _), _ => rfl
  | false :: path, .app .app ts, exact => part_inst θ path (ts head) exact
  | true :: path, .app .app ts, exact => part_inst θ path (ts tail) exact
  | _ :: _, .app .code _, _ => rfl

/-! ## Size facts -/

/-- **Size facts**: an answer of a relation with a fact is at most its call plus the fact. -/
def SizeFacts (fact : ℕ → Option ℤ) (derived : ℕ → Expr → Expr → Prop) : Prop :=
  ∀ (relation : ℕ) (k : ℤ) (x y : Expr), fact relation = some k → derived relation x y → (nodes y : ℤ) ≤ nodes x + k

/-! ## Budgets -/

/-- **A budget**: unknowns, with repetition, and a number. -/
structure Budget where
  held : Multiset ℕ
  number : ℤ

/-- The size of a budget at an instance: its number and the sizes of the values of the unknowns it holds. -/
def Budget.size (θ : ℕ → Expr) (b : Budget) : ℤ := b.number + sizes θ b.held

/-- The budget of a clause at a path: the unknowns and constructors of the part of its input. -/
def startAt (path : List Bool) (c : Clause) : Budget :=
  ⟨unknowns (partTm path c.input), shape (partTm path c.input)⟩

theorem startAt_size (θ : ℕ → Expr) (path : List Bool) (c : Clause) (exact : exactPart path c.input = true) :
    (startAt path c).size θ = nodes (part path (inst θ c.input)) := by
  rw [part_inst θ path c.input exact, nodes_inst]
  rfl

/-- **Exchanging a question for its answer**, when its relation has a size fact and its input's unknowns are held. -/
def exchange (fact : ℕ → Option ℤ) (b : Budget) : Goal → Budget
  | .ask relation input output =>
      match fact relation with
      | some k =>
          if (unknowns input : Multiset ℕ) ≤ b.held then
            ⟨b.held - unknowns input + unknowns output, b.number + shape output - shape input - k⟩
          else b
      | none => b
  | .query _ => b

/-- The budget after some goals, exchanging those marked. -/
def spend (fact : ℕ → Option ℤ) : Budget → List (Goal × Bool) → Budget
  | b, [] => b
  | b, (g, true) :: rest => spend fact (exchange fact b g) rest
  | b, (_, false) :: rest => spend fact b rest

/-- **What to exchange**, going back from the last goal: a question with a size fact is exchanged when its output holds
an unknown still needed, and then the unknowns of its input are needed too. -/
def planBack (fact : ℕ → Option ℤ) : List ℕ → List Goal → List (Goal × Bool)
  | _, [] => []
  | needed, .ask relation input output :: earlier =>
      if (fact relation).isSome && (unknowns output).any (· ∈ needed) then
        (.ask relation input output, true) :: planBack fact (needed ++ unknowns input) earlier
      else (.ask relation input output, false) :: planBack fact needed earlier
  | needed, .query condition :: earlier => (.query condition, false) :: planBack fact needed earlier

theorem planBack_goals (fact : ℕ → Option ℤ) :
    ∀ (needed : List ℕ) (goals : List Goal), (planBack fact needed goals).map Prod.fst = goals
  | _, [] => rfl
  | needed, .ask relation input output :: earlier => by
      simp only [planBack]
      split <;> simp [planBack_goals]
  | needed, .query condition :: earlier => by simp [planBack, planBack_goals]

/-- What to exchange among some goals to hold the needed unknowns. -/
def plan (fact : ℕ → Option ℤ) (needed : List ℕ) (goals : List Goal) : List (Goal × Bool) :=
  (planBack fact needed goals.reverse).reverse

theorem mem_plan {fact : ℕ → Option ℤ} {needed : List ℕ} {goals : List Goal} {p : Goal × Bool}
    (inside : p ∈ plan fact needed goals) : p.1 ∈ goals := by
  have same : (plan fact needed goals).map Prod.fst = goals := by
    rw [plan, List.map_reverse, planBack_goals, List.reverse_reverse]
  rw [← same]
  exact List.mem_map_of_mem inside

/-- The budget a pattern is compared against at a position of a clause, starting from the part of its input at a
path. -/
def budgetAt (fact : ℕ → Option ℤ) (path : List Bool) (c : Clause) (passed : ℕ) (target : Tm) : Budget :=
  spend fact (startAt path c) (plan fact (unknowns target) (c.body.take passed))

section Budgets

variable {R : Relations} {fact : ℕ → Option ℤ} {derived : ℕ → Expr → Expr → Prop}

/-- **An exchange never grows a budget** at an instance where its goal holds. -/
theorem exchange_size (facts : SizeFacts fact derived) {θ : ℕ → Expr} (b : Budget) {g : Goal}
    (holds : goalHolds R derived θ g) : (exchange fact b g).size θ ≤ b.size θ := by
  cases g with
  | query condition => exact le_refl _
  | ask relation input output =>
      simp only [exchange]
      split
      · rename_i k known
        split
        · rename_i held
          have answer := facts relation k _ _ known holds
          rw [nodes_inst, nodes_inst] at answer
          have parts : sizes θ b.held = sizes θ (b.held - (unknowns input : Multiset ℕ)) + sizes θ (unknowns input) := by
            rw [← sizes_add, tsub_add_cancel_of_le held]
          simp only [Budget.size, sizes_add]
          linarith
        · exact le_refl _
      · exact le_refl _

/-- Spending never grows a budget at an instance where the goals hold. -/
theorem spend_size (facts : SizeFacts fact derived) {θ : ℕ → Expr} :
    ∀ (b : Budget) (marked : List (Goal × Bool)), (∀ p ∈ marked, goalHolds R derived θ p.1) →
      (spend fact b marked).size θ ≤ b.size θ
  | _, [], _ => le_refl _
  | b, (g, true) :: rest, holds => by
      simp only [spend]
      exact (spend_size facts _ rest fun p inside => holds p (List.mem_cons_of_mem _ inside)).trans
        (exchange_size facts b (holds (g, true) List.mem_cons_self))
  | b, (_, false) :: rest, holds => by
      simp only [spend]
      exact spend_size facts b rest fun p inside => holds p (List.mem_cons_of_mem _ inside)

/-- **The budget at a position is within the size of the part of the clause's input** at an exact path, when the goals
before it hold. -/
theorem budgetAt_size (facts : SizeFacts fact derived) {θ : ℕ → Expr} {path : List Bool} {c : Clause} {passed : ℕ}
    (exact : exactPart path c.input = true) (target : Tm)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    (budgetAt fact path c passed target).size θ ≤ nodes (part path (inst θ c.input)) := by
  rw [← startAt_size θ path c exact]
  exact spend_size facts _ _ fun p inside => goals p.1 (mem_plan inside)

end Budgets

/-- **A pattern held by a budget**: its instance, the budget's number and the unknowns it leaves held add up to at most
the budget and its constructors. -/
theorem nodes_le_of_held {θ : ℕ → Expr} {b : Budget} {t : Tm} (held : (unknowns t : Multiset ℕ) ≤ b.held) :
    (nodes (inst θ t) : ℤ) + b.number + Multiset.card (b.held - (unknowns t : Multiset ℕ)) ≤ b.size θ + shape t := by
  have parts : sizes θ b.held = sizes θ (b.held - (unknowns t : Multiset ℕ)) + sizes θ (unknowns t) := by
    rw [← sizes_add, tsub_add_cancel_of_le held]
  have rest := card_le_sizes θ (b.held - (unknowns t : Multiset ℕ))
  rw [nodes_inst]
  simp only [Budget.size]
  linarith

/-! ## The checks -/

/-- **A pattern is smaller than the part of the clause's input** at a position: the path is exact in the input, the
pattern's unknowns are held there, and its constructors are fewer than the budget's number plus the unknowns it leaves
held. -/
def smallerCheck (fact : ℕ → Option ℤ) (path : List Bool) (c : Clause) (passed : ℕ) (target : Tm) : Bool :=
  exactPart path c.input &&
    decide ((unknowns target : Multiset ℕ) ≤ (budgetAt fact path c passed target).held) &&
    decide ((shape target : ℤ) < (budgetAt fact path c passed target).number +
      Multiset.card ((budgetAt fact path c passed target).held - (unknowns target : Multiset ℕ)))

/-- **The output is at most the input plus a constant**, after all goals. -/
def boundedCheck (fact : ℕ → Option ℤ) (c : Clause) (k : ℤ) : Bool :=
  decide ((unknowns c.output : Multiset ℕ) ≤ (budgetAt fact [] c c.body.length c.output).held) &&
    decide ((shape c.output : ℤ) ≤ (budgetAt fact [] c c.body.length c.output).number +
      Multiset.card ((budgetAt fact [] c c.body.length c.output).held - (unknowns c.output : Multiset ℕ)) + k)

/-- **The size facts hold of the clauses**: each clause of a relation with a fact passes `boundedCheck`. -/
def factsCheck (fact : ℕ → Option ℤ) (program : List Clause) : Bool :=
  program.all fun c => match fact c.relation with
    | some k => boundedCheck fact c k
    | none => true

section Sound

variable {R : Relations} {fact : ℕ → Option ℤ} {derived : ℕ → Expr → Expr → Prop}

theorem smaller_of_check (facts : SizeFacts fact derived) {θ : ℕ → Expr} {path : List Bool} {c : Clause}
    {passed : ℕ} {target : Tm} (checked : smallerCheck fact path c passed target = true)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    nodes (inst θ target) < nodes (part path (inst θ c.input)) := by
  simp only [smallerCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨exact, held⟩, fewer⟩ := checked
  have bound := nodes_le_of_held (θ := θ) held
  have within := budgetAt_size facts exact target goals
  have smaller : (nodes (inst θ target) : ℤ) < nodes (part path (inst θ c.input)) := by linarith
  exact_mod_cast smaller

theorem bounded_of_check (facts : SizeFacts fact derived) {θ : ℕ → Expr} {c : Clause} {k : ℤ}
    (checked : boundedCheck fact c k = true) (goals : ∀ g ∈ c.body, goalHolds R derived θ g) :
    (nodes (inst θ c.output) : ℤ) ≤ nodes (inst θ c.input) + k := by
  simp only [boundedCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  have held := nodes_le_of_held (θ := θ) checked.1
  have within : (budgetAt fact [] c c.body.length c.output).size θ ≤ nodes (inst θ c.input) :=
    budgetAt_size facts (path := []) (passed := c.body.length) rfl c.output (by rwa [List.take_length])
  linarith [checked.2]

/-- **Checked size facts hold** of every derivation, by induction on its depth. -/
theorem sizeFacts_of_check {program : List Clause} (checked : factsCheck fact program = true) :
    SizeFacts fact (Derives R program) := by
  have atDepth : ∀ depth, SizeFacts fact (DerivesAt R program depth) := by
    intro depth
    induction depth with
    | zero => intro _ _ _ _ _ derived; exact derived.elim
    | succ depth ih =>
        intro relation k x y known derived
        obtain ⟨c, member, same, θ, atInput, atOutput, goals⟩ := derived
        have clause := List.all_eq_true.mp checked c member
        rw [same, known] at clause
        rw [← atInput, ← atOutput]
        exact bounded_of_check (R := R) ih clause goals
  intro relation k x y known derived
  obtain ⟨depth, derivedAt⟩ := derived
  exact atDepth depth relation k x y known derivedAt

end Sound

/-! ## Descent by rank and part -/

/-- **Calls ordered by the rank of their relation, then by the size of the part of their input at the relation's
path.** -/
def byPart (rank : ℕ → ℕ) (path : ℕ → List Bool) : ℕ × Expr → ℕ × Expr → Prop :=
  InvImage (Prod.Lex (· < ·) (· < ·)) fun call => (rank call.1, nodes (part (path call.1) call.2))

theorem byPart_wf (rank : ℕ → ℕ) (path : ℕ → List Bool) : WellFounded (byPart rank path) :=
  InvImage.wf _ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- The relations a clause asks. -/
def asked (c : Clause) : List ℕ :=
  c.body.filterMap fun g => match g with
    | .ask relation _ _ => some relation
    | .query _ => none

theorem mem_asked {c : Clause} {passed relation : ℕ} {input output : Tm}
    (goalFound : c.body[passed]? = some (.ask relation input output)) : relation ∈ asked c :=
  List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? goalFound, rfl⟩

/-- The names of the conditions a clause tests. -/
def queried (c : Clause) : List ℕ :=
  c.body.filterMap fun g => match g with
    | .query condition => some condition.name
    | .ask _ _ _ => none

theorem mem_queried {c : Clause} {condition : RuleSyntax.ComputedConditions.Condition ℕ Tm}
    (member : Goal.query condition ∈ c.body) : condition.name ∈ queried c :=
  List.mem_filterMap.mpr ⟨_, member, rfl⟩

/-- **Each question of a clause to a relation in `within` descends**: to a relation of lower rank, or to one of the
same rank on a smaller part. -/
def asksDescend (fact : ℕ → Option ℤ) (rank : ℕ → ℕ) (path : ℕ → List Bool) (within : List ℕ) (c : Clause) : Bool :=
  (List.range c.body.length).all fun passed => match c.body[passed]? with
    | some (.ask relation input _) =>
        !decide (relation ∈ within) || decide (rank relation < rank c.relation) ||
          (decide (rank relation = rank c.relation) &&
            smallerCheck fact (path c.relation) c passed (partTm (path relation) input))
    | _ => true

theorem descends_of_check {R : Relations} {fact : ℕ → Option ℤ} {derived : ℕ → Expr → Expr → Prop}
    (facts : SizeFacts fact derived) {rank : ℕ → ℕ} {path : ℕ → List Bool} {within : List ℕ} {c : Clause}
    (checked : asksDescend fact rank path within c = true) {θ : ℕ → Expr} {passed relation : ℕ} {input output : Tm}
    (goalFound : c.body[passed]? = some (.ask relation input output)) (inNext : relation ∈ within)
    (goals : ∀ g ∈ c.body.take passed, goalHolds R derived θ g) :
    byPart rank path (relation, inst θ input) (c.relation, inst θ c.input) := by
  have bound : passed < c.body.length := (List.getElem?_eq_some_iff.mp goalFound).1
  have atPassed := List.all_eq_true.mp checked passed (List.mem_range.mpr bound)
  rw [goalFound] at atPassed
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at atPassed
  show Prod.Lex _ _ (rank relation, nodes (part (path relation) (inst θ input)))
    (rank c.relation, nodes (part (path c.relation) (inst θ c.input)))
  rcases atPassed with (outside | lower) | ⟨same, smaller⟩
  · exact absurd inNext outside
  · exact Prod.Lex.left _ _ lower
  · rw [same]
    exact Prod.Lex.right _ ((part_inst_le θ _ input).trans_lt (smaller_of_check facts smaller goals))

/-- **What the check asks of one clause**: the clause of a relation with a size fact bounds its output by it; the
clause of a relation in `within` asks only relations in `within` or settled, descends and is moded; the clause of a
settled relation asks only settled relations. -/
def clauseCheck (fact : ℕ → Option ℤ) (rank : ℕ → ℕ) (path : ℕ → List Bool) (within settled : List ℕ)
    (c : Clause) : Bool :=
  (match fact c.relation with
    | some k => boundedCheck fact c k
    | none => true) &&
    (!decide (c.relation ∈ within) ||
      ((asked c).all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
        asksDescend fact rank path within c && modedCheck c)) &&
    (!decide (c.relation ∈ settled) || (asked c).all (· ∈ settled))

/-- What the check asks of a hosted clause: it asks only relations in `within` or settled, and is moded. -/
def hostedCheck (within settled : List ℕ) (c : Clause) : Bool :=
  (asked c).all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) && modedCheck c

/-- **The check of descent**: every clause passes `clauseCheck`, the seeded relations are in `within` or settled, and
every hosted clause passes `hostedCheck`. -/
def descentCheck (fact : ℕ → Option ℤ) (rank : ℕ → ℕ) (path : ℕ → List Bool) (within settled : List ℕ)
    (program : List Clause) (seeded top : List ℕ) : Bool :=
  program.all (clauseCheck fact rank path within settled) &&
    seeded.all (fun relation => decide (relation ∈ within ∨ relation ∈ settled)) &&
    top.all fun index => match program[index]? with
      | some c => hostedCheck within settled c
      | none => true

section Check

variable {fact : ℕ → Option ℤ} {rank : ℕ → ℕ} {path : ℕ → List Bool} {within settled : List ℕ}
  {program : List Clause} {seeded top : List ℕ}

/-- What `clauseCheck` says of a clause. -/
theorem of_clauseCheck {c : Clause} (checked : clauseCheck fact rank path within settled c = true) :
    (∀ k, fact c.relation = some k → boundedCheck fact c k = true) ∧
      (c.relation ∈ within → (∀ r ∈ asked c, r ∈ within ∨ r ∈ settled) ∧
        asksDescend fact rank path within c = true ∧ Moded c) ∧
      (c.relation ∈ settled → ∀ r ∈ asked c, r ∈ settled) := by
  simp only [clauseCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨bounded, inWithin⟩, inSettled⟩ := checked
  refine ⟨fun k known => ?_, fun inside => ?_, fun settledHere => ?_⟩
  · rw [known] at bounded
    exact bounded
  · rcases inWithin with outside | ⟨⟨asks, descends⟩, moded⟩
    · exact absurd inside outside
    · exact ⟨asks, descends, moded_of_check moded⟩
  · rcases inSettled with outside | asks
    · exact absurd settledHere outside
    · exact asks

/-- What `hostedCheck` says of a clause. -/
theorem of_hostedCheck {c : Clause} (checked : hostedCheck within settled c = true) :
    (∀ r ∈ asked c, r ∈ within ∨ r ∈ settled) ∧ Moded c := by
  simp only [hostedCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  exact ⟨checked.1, moded_of_check checked.2⟩

variable {R : Relations}

/-- **The check is local to the clauses it concerns.** When the clauses of the program whose relation has a size
fact, is in `within` or is settled are among `clauses`, which pass `clauseCheck`, the seeded relations are in `within`
or settled and the hosted clauses pass `hostedCheck`, the calls descend in the order by rank and part — given finitely
many values of the conditions those clauses and the hosted ones test, and finite settled calls. -/
theorem callsDescend_of_covered {clauses : List Clause}
    (valued : ∀ (index : ℕ) (c : Clause), program[index]? = some c → c.relation ∈ within ∨ index ∈ top →
      ∀ condition, Goal.query condition ∈ c.body → ∀ arguments, {value | R condition.name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (covered : ∀ c ∈ program, (fact c.relation).isSome ∨ c.relation ∈ within ∨ c.relation ∈ settled → c ∈ clauses)
    (checked : clauses.all (clauseCheck fact rank path within settled) = true)
    (seeds : ∀ relation ∈ seeded, relation ∈ within ∨ relation ∈ settled)
    (hostedChecked : ∀ index ∈ top, ∀ c : Clause, program[index]? = some c → hostedCheck within settled c = true) :
    CallsDescend R program seeded top (byPart rank path) (· ∈ within) (· ∈ settled) := by
  have clauseOf : ∀ c ∈ program, (fact c.relation).isSome ∨ c.relation ∈ within ∨ c.relation ∈ settled →
      clauseCheck fact rank path within settled c = true :=
    fun c member relevant => List.all_eq_true.mp checked c (covered c member relevant)
  have facts : SizeFacts fact (Derives R program) := by
    refine sizeFacts_of_check (List.all_eq_true.mpr fun c member => ?_)
    cases known : fact c.relation with
    | none => rfl
    | some k =>
        exact (of_clauseCheck (clauseOf c member (.inl (by rw [known]; rfl)))).1 k known
  exact {
    wf := byPart_wf rank path
    seeds := seeds
    hosted := fun index inTop c found _ relation _ _ goalFound =>
      (of_hostedCheck (hostedChecked index inTop c found)).1 relation (mem_asked goalFound)
    closed := fun _ c found inside _ relation _ _ goalFound =>
      ((of_clauseCheck (clauseOf c (List.mem_of_getElem? found) (.inr (.inl inside)))).2.1 inside).1 relation
        (mem_asked goalFound)
    settledClosed := fun _ c found settledHere _ relation _ _ goalFound =>
      (of_clauseCheck (clauseOf c (List.mem_of_getElem? found) (.inr (.inr settledHere)))).2.2 settledHere relation
        (mem_asked goalFound)
    settledFinite := fun relation v settledHere => settledFinite relation settledHere v
    descends := fun _ c found inside _ _ _ _ _ goalFound inNext goals =>
      descends_of_check facts
        ((of_clauseCheck (clauseOf c (List.mem_of_getElem? found) (.inr (.inl inside)))).2.1 inside).2.1
        goalFound inNext goals
    moded := fun index c found relevant => relevant.elim
      (fun inside => ((of_clauseCheck (clauseOf c (List.mem_of_getElem? found) (.inr (.inl inside)))).2.1
        inside).2.2)
      fun inTop => (of_hostedCheck (hostedChecked index inTop c found)).2
    valued := valued }

/-- **Soundness of the check**: when the conditions are finitely valued and the settled calls finite, a passing check
gives descent in the order by rank and part. -/
theorem callsDescend_of_check (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : descentCheck fact rank path within settled program seeded top = true) :
    CallsDescend R program seeded top (byPart rank path) (· ∈ within) (· ∈ settled) := by
  simp only [descentCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨clauses, seeds⟩, hosted⟩ := checked
  refine callsDescend_of_covered (clauses := program)
    (fun _ _ _ _ condition _ arguments => valued condition.name arguments) settledFinite (fun c member _ => member)
    (List.all_eq_true.mpr clauses) seeds fun index inTop c found => ?_
  have atIndex := hosted index inTop
  rw [found] at atIndex
  exact atIndex

/-- **A passing check gives finite tables at every term.** -/
theorem finiteTables_of_check (valued : ∀ (name : ℕ) (arguments : List Expr), {value | R name arguments value}.Finite)
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite R program (relation, v))
    (checked : descentCheck fact rank path within settled program seeded top = true) (x : Expr) :
    FiniteTables R program seeded top x :=
  finiteTables_of_descent (callsDescend_of_check valued settledFinite checked) x

end Check

/-! ## The run rule by rule -/

/-- **The conditions of the run rule by rule are finitely valued**: an environment relation's answers to a request
are the rows it lists, and a freshness check answers at most once. -/
theorem premiseRelations_finite (relEnv : RelationEnv) (language : LanguageDef.Source) (name : ℕ)
    (arguments : List Expr) : {value | DemandRules.premiseRelations relEnv language name arguments value}.Finite := by
  classical
  by_cases asked : ∃ relation request, name = RootRewritesOnTheStep.labelCode relation ∧
      arguments = [RootRewritesOnTheStep.encodeList request]
  · obtain ⟨relation, request, atName, atArguments⟩ := asked
    refine ((((QueryPremises.queryRows relEnv language relation request).map
      RootRewritesOnTheStep.encodeList).finite_toSet).union (Set.finite_singleton (Expr.sym 0))).subset ?_
    rintro value (⟨relation', request', row, atName', atArguments', rfl, inRows⟩ | ⟨_, _, _, rfl, _⟩)
    · have sameRelation := RootRewritesOnTheStep.labelCode_injective (atName.symm.trans atName')
      have sameRequest := RootRewritesOnTheStep.encodeList_inj _ _
        (List.head_eq_of_cons_eq (atArguments.symm.trans atArguments'))
      subst sameRelation
      subst sameRequest
      exact Or.inl (List.mem_map_of_mem inRows)
    · exact Or.inr rfl
  · refine (Set.finite_singleton (Expr.sym 0)).subset ?_
    rintro value (⟨relation, request, row, atName, atArguments, -, -⟩ | ⟨_, _, _, rfl, _⟩)
    · exact absurd ⟨relation, request, atName, atArguments⟩ asked
    · rfl

/-- **A passing check saturates the run rule by rule**, at every term, when the settled calls are finite. -/
theorem perRule_saturates_of_check (relEnv : RelationEnv) (language : LanguageDef.Source) (clauses : List Clause)
    {fact : ℕ → Option ℤ} {rank : ℕ → ℕ} {path : ℕ → List Bool} {within settled : List ℕ}
    (settledFinite : ∀ relation ∈ settled, ∀ v : Expr, CallFinite (DemandRules.premiseRelations relEnv language)
      (Compiler.perRuleProgram language clauses) (relation, v))
    (checked : descentCheck fact rank path within settled (Compiler.perRuleProgram language clauses) []
      (Compiler.hostedIndices language clauses) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language clauses) :=
  saturates_iff.mpr fun x _ => finiteTables_of_check (premiseRelations_finite relEnv language) settledFinite checked x

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent.Controls
open Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls (grow)

/-- No conditions. -/
def noConditions : Relations := fun _ _ _ => False

theorem noConditions_finite (name : ℕ) (arguments : List Expr) :
    {value | noConditions name arguments value}.Finite :=
  Set.finite_empty.subset fun _ inside => inside.elim

/-- Nothing settled is finite at every call. -/
theorem nothingSettled {program : List Clause} :
    ∀ relation ∈ ([] : List ℕ), ∀ v : Expr, CallFinite noConditions program (relation, v) :=
  fun _ inside => absurd inside List.not_mem_nil

/-- **The comparison passes** with one rank, the whole input and no facts. -/
theorem compare_check : descentCheck (fun _ => none) (fun _ => 0) (fun _ => []) [0] [] compare [0] [] = true := by
  decide

/-- `swap (a b) ⇝ (b a)`. -/
def swapClause : Clause :=
  { relation := 1, input := appTerm (.var 0) (.var 1), output := appTerm (.var 1) (.var 0), body := [] }

/-- `walk (#5 x) ⇝ y if swap x ⇝ (u v), walk u ⇝ y`. -/
def walkClause : Clause :=
  { relation := 0, input := appTerm (symTerm 5) (.var 0), output := .var 3,
    body := [.ask 1 (.var 0) (appTerm (.var 1) (.var 2)), .ask 0 (.var 1) (.var 3)] }

/-- A walk that recurses on a part of a swapped pair. -/
def walk : List Clause := [swapClause, walkClause]

/-- The swap keeps the size of a pair. -/
def swapFact : ℕ → Option ℤ := fun relation => if relation = 1 then some 0 else none

/-- **The walk passes with the swap's size fact.** -/
theorem walk_check : descentCheck swapFact (fun _ => 0) (fun _ => []) [0, 1] [] walk [0] [] = true := by decide

/-- **Without the swap's size fact the walk fails**: the part recursed on is not held. -/
theorem walk_needs_fact : descentCheck (fun _ => none) (fun _ => 0) (fun _ => []) [0, 1] [] walk [0] [] = false := by
  decide

/-- **The walk has finite tables at every term**, by the check. -/
theorem walk_finiteTables (x : Expr) : FiniteTables noConditions walk [0] [] x :=
  finiteTables_of_check noConditions_finite nothingSettled walk_check x

/-- `count (s n) a ⇝ r if count n (s a) ⇝ r`: the first argument shrinks as the second grows. -/
def countClause : Clause :=
  { relation := 0, input := appTerm (appTerm (symTerm 31) (.var 0)) (.var 1), output := .var 2,
    body := [.ask 0 (appTerm (.var 0) (appTerm (symTerm 31) (.var 1))) (.var 2)] }

/-- A count that moves one argument into the other. -/
def count : List Clause := [countClause]

/-- **The count passes measured by its first argument.** -/
theorem count_check : descentCheck (fun _ => none) (fun _ => 0) (fun _ => [false]) [0] [] count [0] [] = true := by
  decide

/-- **Measured whole, the count fails**: its input keeps its size. -/
theorem count_needs_path : descentCheck (fun _ => none) (fun _ => 0) (fun _ => []) [0] [] count [0] [] = false := by
  decide

/-- **The count has finite tables at every term**, by the check. -/
theorem count_finiteTables (x : Expr) : FiniteTables noConditions count [0] [] x :=
  finiteTables_of_check noConditions_finite nothingSettled count_check x

/-- **With nothing settled, the clause that asks its own call fails the check** for every fact, rank, path and set of
relations. -/
theorem loop_fails (fact : ℕ → Option ℤ) (rank : ℕ → ℕ) (path : ℕ → List Bool) (within : List ℕ) :
    descentCheck fact rank path within [] loop [0] [] = false := by
  cases checked : descentCheck fact rank path within [] loop [0] [] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, callsDescend_of_check noConditions_finite nothingSettled checked⟩
        (loop_no_descent noConditions fun _ inside => List.not_mem_nil inside)

/-- **With nothing settled, growing calls fail the check** for every fact, rank, path and set of relations. -/
theorem grow_fails (fact : ℕ → Option ℤ) (rank : ℕ → ℕ) (path : ℕ → List Bool) (within : List ℕ) :
    descentCheck fact rank path within [] grow [] [0] = false := by
  cases checked : descentCheck fact rank path within [] grow [] [0] with
  | false => rfl
  | true =>
      exact absurd ⟨_, _, _, callsDescend_of_check noConditions_finite nothingSettled checked⟩
        (grow_no_descent noConditions)

end Controls

#print axioms callsDescend_of_check
#print axioms finiteTables_of_check
#print axioms perRule_saturates_of_check
#print axioms Controls.compare_check
#print axioms Controls.walk_check
#print axioms Controls.walk_needs_fact
#print axioms Controls.walk_finiteTables
#print axioms Controls.count_check
#print axioms Controls.count_needs_path
#print axioms Controls.count_finiteTables
#print axioms Controls.loop_fails
#print axioms Controls.grow_fails

end Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck
