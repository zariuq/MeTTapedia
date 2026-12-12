module

public import Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure

/-!
# The demand rules saturate on the set store

The demand transformation compiles clauses on rows into rules that only read rows and make rows
(`DemandTransformation.demandRules_read`). A rule reads a row by its presence, so one copy of each row it reads is
enough for it to fire.

On the bag store (`DemandTransformation.bagSystem`) a row that is read stays, so an enabled rule fires again and
again, adding copies each time. From a demand that starts a clause, no reached state is terminal
(`bag_never_terminal`). The bag store shows answers in the may sense only, and it never quiesces.

The ground instances of rules that take nothing form a family of set-store instances (`consequence`). On the store
that holds each row once, the same rules saturate:

* `mem_closure_iff`: a row is in the least closure of a bag's rows iff some bag run from the bag reaches it, so the
  two stores reach the same rows;
* `answer_mem_closure_iff`: from sound rows holding a demand for a relation at an input, the least closure holds an
  answer iff the least model of the clauses derives it;
* `terminal_answers`: a terminal set-store state reached from such rows holds exactly the derived answers, so every
  terminating run computes the least model's outputs at the demand, whatever the order of its firings;
* `Controls`: for the one-clause program `p(x, x)`, the set-store run from a demand terminates holding exactly the
  derived answer, while the bag store from the same demand never stops.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.DemandSaturation

open Mettapedia.GSLT
open Mettapedia.GSLT.OpenEnded
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic (Tm inst equationsOf)
open RuleSyntax.ComputedConditions (RuleWithCondition Relations RelationStep)

/-! ## Rules that take nothing, on the two stores -/

section Stores

variable (R : Relations) (rules : List (RuleWithCondition ℕ Tm))

/-- **A ground instance of a rule that takes nothing**: the rule, with an assignment at which its equations and its
conditions hold. -/
structure Ground where
  rule : RuleWithCondition ℕ Tm
  member : rule ∈ rules
  takesNothing : rule.rule.body.take = []
  assignment : ℕ → Expr
  equations : ∀ e ∈ equationsOf rule.rule, inst assignment e.1 = inst assignment e.2
  conditions : ∀ c ∈ rule.conditions, R c.name (c.arguments.map (inst assignment)) (inst assignment c.value)

/-- What a ground instance reads and what it makes, as an instance of the set store. -/
def consequence (g : Ground R rules) : SetStoreClosure.Instance Expr :=
  ⟨(g.rule.rule.body.read.map (inst g.assignment)).toFinset,
    (g.rule.rule.body.produce.map (inst g.assignment)).toFinset⟩

variable {R rules}

/-- The rows a ground instance makes, one copy each, as a bag. -/
def Ground.made (g : Ground R rules) : Multiset Expr :=
  ((g.rule.rule.body.produce.map (inst g.assignment) : List Expr) : Multiset Expr)

theorem made_toFinset (g : Ground R rules) : g.made.toFinset = (consequence R rules g).made := by
  simp [Ground.made, consequence]

/-- **A bag firing of a rule that takes nothing is a ground instance** whose reads are present. It adds what the
instance makes. -/
theorem fired_ground (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) {bag next : Multiset Expr}
    (step : (bagSystem R rules).Step bag next) :
    ∃ g : Ground R rules, (consequence R rules g).read ⊆ bag.toFinset ∧ next = g.made + bag := by
  obtain ⟨ρ, member, θ, rest, split, reads, equations, conditions, rfl⟩ := step
  have takes := readOnly ρ member
  have same : rest = bag := by simpa [takes] using split
  subst same
  refine ⟨⟨ρ, member, takes, θ, equations, conditions⟩, fun row inside => ?_, rfl⟩
  simp only [consequence, List.mem_toFinset, List.mem_map] at inside
  obtain ⟨q, inRead, rfl⟩ := inside
  exact Multiset.mem_toFinset.mpr (reads q inRead)

/-- **A ground instance whose reads are present fires on the bag store.** -/
theorem ground_fires (g : Ground R rules) {bag : Multiset Expr}
    (enabled : (consequence R rules g).read ⊆ bag.toFinset) : (bagSystem R rules).Step bag (g.made + bag) :=
  ⟨g.rule, g.member, g.assignment, bag, by simp [g.takesNothing], fun q inRead => Multiset.mem_toFinset.mp
    (enabled (List.mem_toFinset.mpr (List.mem_map_of_mem inRead))), g.equations, g.conditions, rfl⟩

/-- The rows after a ground instance fires: the rows before, and what it makes. -/
theorem made_add_toFinset (g : Ground R rules) (bag : Multiset Expr) :
    (g.made + bag).toFinset = bag.toFinset ∪ (consequence R rules g).made := by
  rw [Multiset.toFinset_add, made_toFinset, Finset.union_comm]

/-- **One bag firing, on rows**: a ground instance whose reads are present adds what it makes. -/
theorem step_toFinset (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) {bag next : Multiset Expr}
    (step : (bagSystem R rules).Step bag next) :
    ∃ g : Ground R rules, (consequence R rules g).read ⊆ bag.toFinset ∧
      next.toFinset = bag.toFinset ∪ (consequence R rules g).made := by
  obtain ⟨g, enabled, rfl⟩ := fired_ground readOnly step
  exact ⟨g, enabled, made_add_toFinset g bag⟩

/-- A bag run keeps every row it starts with. -/
theorem keeps (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) {bag later : Multiset Expr}
    (run : (bagSystem R rules).MultiStep bag later) : bag.toFinset ⊆ later.toFinset :=
  multiStep_rec (S := bagSystem R rules) (fun (bag later : Multiset Expr) => bag.toFinset ⊆ later.toFinset)
    (fun _ => Finset.Subset.refl _) (fun head _ ih => by
      obtain ⟨g, -, next⟩ := step_toFinset readOnly head
      rw [next] at ih
      exact Finset.subset_union_left.trans ih) run

/-- **A bag run replays on any bag that holds the rows its start holds**: reads are by presence, so every firing of
the run stays enabled. -/
theorem replay (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) {bag later : Multiset Expr}
    (run : (bagSystem R rules).MultiStep bag later) :
    ∀ {big : Multiset Expr}, bag.toFinset ⊆ big.toFinset → ∃ big' : Multiset Expr,
      (bagSystem R rules).MultiStep big big' ∧ later.toFinset ⊆ big'.toFinset ∧ big.toFinset ⊆ big'.toFinset :=
  multiStep_rec (S := bagSystem R rules) (fun (bag later : Multiset Expr) => ∀ {big : Multiset Expr},
      bag.toFinset ⊆ big.toFinset → ∃ big' : Multiset Expr, (bagSystem R rules).MultiStep big big' ∧
        later.toFinset ⊆ big'.toFinset ∧ big.toFinset ⊆ big'.toFinset)
    (fun _ {big} inside => ⟨big, .refl _, inside, Finset.Subset.refl _⟩)
    (fun {_ u _} head _ ih {big} inside => by
      obtain ⟨g, enabled, next⟩ := step_toFinset readOnly head
      have larger : Multiset.toFinset u ⊆ (g.made + big).toFinset := by
        rw [next, made_add_toFinset]
        exact Finset.union_subset_union inside (Finset.Subset.refl _)
      obtain ⟨big', run', laterIn, middleIn⟩ := ih larger
      refine ⟨big', .step (ground_fires g (enabled.trans inside)) run', laterIn, Finset.Subset.trans ?_ middleIn⟩
      rw [made_add_toFinset]
      exact Finset.subset_union_left) run

/-- **Rows reached separately are reached together**: one bag run holds any finite set of rows that bag runs from
the same start reach one by one. -/
theorem jointly (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) {bag : Multiset Expr} (rows : Finset Expr)
    (each : ∀ x ∈ rows, ∃ later : Multiset Expr, (bagSystem R rules).MultiStep bag later ∧ x ∈ later) :
    ∃ later : Multiset Expr, (bagSystem R rules).MultiStep bag later ∧ rows ⊆ later.toFinset := by
  induction rows using Finset.induction_on with
  | empty => exact ⟨bag, .refl _, Finset.empty_subset _⟩
  | @insert x rows _ ih =>
      obtain ⟨first, firstRun, firstHolds⟩ := ih fun y inside => each y (Finset.mem_insert_of_mem inside)
      obtain ⟨second, secondRun, secondHolds⟩ := each x (Finset.mem_insert_self x rows)
      obtain ⟨big, run, secondIn, firstIn⟩ := replay readOnly secondRun (keeps readOnly firstRun)
      exact ⟨big, multiStep_trans firstRun run, Finset.insert_subset
        (secondIn (Multiset.mem_toFinset.mpr secondHolds)) (firstHolds.trans firstIn)⟩

/-- Every bag run stays inside the least closure of a seed that holds its start's rows. -/
theorem reached_le_closure (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) (seed : Finset Expr)
    {bag later : Multiset Expr} (run : (bagSystem R rules).MultiStep bag later)
    (inside : (bag.toFinset : Set Expr) ⊆ SetStoreClosure.closure (consequence R rules) seed) :
    (later.toFinset : Set Expr) ⊆ SetStoreClosure.closure (consequence R rules) seed :=
  multiStep_rec (S := bagSystem R rules) (fun (bag later : Multiset Expr) =>
      (bag.toFinset : Set Expr) ⊆ SetStoreClosure.closure (consequence R rules) seed →
        (later.toFinset : Set Expr) ⊆ SetStoreClosure.closure (consequence R rules) seed)
    (fun _ inside => inside) (fun head _ ih inside => by
      obtain ⟨g, enabled, next⟩ := step_toFinset readOnly head
      apply ih
      intro row member
      rw [Finset.mem_coe, next, Finset.mem_union] at member
      rcases member with old | made
      · exact inside old
      · exact SetStoreClosure.closure_closed _ seed g ⟨fun z inRead => inside (enabled inRead), made⟩) run inside

/-- **The two stores reach the same rows**: a row is in the least closure of a bag's rows iff some bag run from the
bag reaches it. -/
theorem mem_closure_iff (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) {bag : Multiset Expr} {row : Expr} :
    row ∈ SetStoreClosure.closure (consequence R rules) bag.toFinset ↔
      ∃ later : Multiset Expr, (bagSystem R rules).MultiStep bag later ∧ row ∈ later := by
  constructor
  · intro inside
    have closed : {x | ∃ later : Multiset Expr, (bagSystem R rules).MultiStep bag later ∧ x ∈ later} ∈
        {S : Set Expr | (bag.toFinset : Set Expr) ≤ S ∧
          ∀ g, SetStoreClosure.action (consequence R rules g) S ≤ S} := by
      refine ⟨fun x seeded => ⟨bag, .refl _, Multiset.mem_toFinset.mp seeded⟩, ?_⟩
      intro g x member
      obtain ⟨enabled, made⟩ := member
      obtain ⟨later, run, holds⟩ := jointly readOnly (consequence R rules g).read fun y inRead => enabled inRead
      refine ⟨g.made + later, multiStep_trans run (.step (ground_fires g holds) (.refl _)), ?_⟩
      rw [← made_toFinset] at made
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_toFinset.mp made))
    exact (ChaoticIteration.isLeast_target (fun g => SetStoreClosure.action (consequence R rules g))
      (bag.toFinset : Set Expr)).2 closed inside
  · rintro ⟨later, run, holds⟩
    exact reached_le_closure readOnly bag.toFinset run (SetStoreClosure.seed_subset_closure _ _)
      (Multiset.mem_toFinset.mpr holds)

end Stores

/-! ## The demand rules -/

section Demand

variable {R : Relations} {program : List Clause}

/-- Every demand rule takes nothing. -/
theorem demand_readOnly : ∀ ρ ∈ demandRules program, ρ.rule.body.take = [] := by
  intro ρ inside
  obtain ⟨read, produce, conditions, rfl⟩ := demandRules_read inside
  rfl

/-- **The least closure holds exactly the derived answers**: from sound rows holding a demand for a relation at an
input, the least closure of the demand rules holds an answer at that input iff the least model derives it. -/
theorem answer_mem_closure_iff {bag : Multiset Expr} (sound : ∀ row ∈ bag, RowSound R program row)
    {relation : ℕ} {x : Expr} (demanded : demand relation x ∈ bag) {y : Expr} :
    answer relation x y ∈ SetStoreClosure.closure (consequence R (demandRules program)) bag.toFinset ↔
      Derives R program relation x y := by
  rw [mem_closure_iff demand_readOnly]
  constructor
  · rintro ⟨later, run, holds⟩
    obtain ⟨added, rfl, addedSound⟩ := multiStep_adds run sound
    rcases Multiset.mem_add.mp holds with inAdded | inBag
    · exact (addedSound _ inAdded).1.1 relation x y rfl
    · exact (sound _ inBag).1 relation x y rfl
  · rintro ⟨depth, derived⟩
    exact answers_reachable depth derived demanded

/-- **A terminal set-store state holds exactly the derived answers**: every run of the demand rules on the set store
that reaches a terminal state from sound rows holding a demand computes the least model's outputs at that demand,
whatever the order of its firings. -/
theorem terminal_answers {bag : Multiset Expr} (sound : ∀ row ∈ bag, RowSound R program row)
    {relation : ℕ} {x : Expr} (demanded : demand relation x ∈ bag) {rows : Finset Expr}
    (run : Relation.ReflTransGen (SetStoreClosure.Step (consequence R (demandRules program))) bag.toFinset rows)
    (terminal : SetStoreClosure.Terminal (consequence R (demandRules program)) rows) {y : Expr} :
    answer relation x y ∈ rows ↔ Derives R program relation x y := by
  rw [← answer_mem_closure_iff sound demanded, ← SetStoreClosure.terminal_eq_closure _ _ run terminal]
  exact Iff.rfl

/-- **The bag store never quiesces**: from a demand that starts a clause, every reached bag has a firing to a
different bag, since the clause's entry rule stays enabled and adds a copy each time. -/
theorem bag_never_terminal {index : ℕ} {c : Clause} (found : program[index]? = some c) {θ : ℕ → Expr}
    {bag : Multiset Expr} (demanded : demand c.relation (inst θ c.input) ∈ bag) {later : Multiset Expr}
    (run : (bagSystem R (demandRules program)).MultiStep bag later) :
    ∃ next, (bagSystem R (demandRules program)).Step later next ∧ next ≠ later := by
  have kept := multiStep_keeps run demanded
  refine ⟨_, ⟨entryRule index c, entryRule_mem found, readRule_fires (R := R) (θ := θ) (bag := later)
    (produce := [supplementaryRow index 0 (valuesTerm (boundAt c 0))]) (conditions := [])
    (fun q inside => by rw [List.mem_singleton.mp inside, inst_demandRow]; exact kept)
    (fun _ inside => absurd inside List.not_mem_nil)⟩, fun same => ?_⟩
  have count := congrArg Multiset.card same
  simp only [Multiset.card_add, Multiset.coe_card, List.length_map, List.length_singleton] at count
  omega

end Demand

/-! ## Controls -/

namespace Controls

/-- The one clause `p(x, x)`: relation `0` holds from every input to itself. -/
def same : Clause := ⟨0, .var 0, .var 0, []⟩

/-- No relation is given. -/
def noRelations : Relations := fun _ _ _ => False

/-- The input `a`. -/
def a : Expr := .sym 3

theorem rules_eq : demandRules [same] = [entryRule 0 same, exitRule 0 same] := rfl

/-- The least model of `p(x, x)`: exactly the input itself. -/
theorem derives_iff {x y : Expr} : Derives noRelations [same] 0 x y ↔ y = x := by
  constructor
  · rintro ⟨_ | depth, derived⟩
    · exact derived.elim
    · obtain ⟨c, member, -, θ, inputIs, outputIs, -⟩ := derived
      rw [List.mem_singleton.mp member] at inputIs outputIs
      exact outputIs.symm.trans inputIs
  · intro equal
    subst equal
    exact ⟨1, same, List.mem_singleton_self _, rfl, fun _ => y, rfl, rfl, fun _ inside => absurd inside List.not_mem_nil⟩

/-- The rows of the finished run. -/
def finished : Finset Expr :=
  {demand 0 a, supplementary (Nat.pair 0 0) (.app a (.sym 0)), answer 0 a a}

/-- The seed holds only sound rows. -/
theorem seed_sound : ∀ row ∈ ({demand 0 a} : Multiset Expr), RowSound noRelations [same] row := by
  intro row inside
  rw [Multiset.mem_singleton.mp inside]
  exact rowSound_demand 0 a

theorem entry_read (θ : ℕ → Expr) : (entryRule 0 same).rule.body.read.map (inst θ) = [demand 0 (θ 0)] := rfl

theorem entry_made (θ : ℕ → Expr) :
    (entryRule 0 same).rule.body.produce.map (inst θ) = [supplementary (Nat.pair 0 0) (.app (θ 0) (.sym 0))] := rfl

theorem exit_read (θ : ℕ → Expr) :
    (exitRule 0 same).rule.body.read.map (inst θ) = [supplementary (Nat.pair 0 0) (.app (θ 0) (.sym 0))] := rfl

theorem exit_made (θ : ℕ → Expr) : (exitRule 0 same).rule.body.produce.map (inst θ) = [answer 0 (θ 0) (θ 0)] := rfl

theorem demand_mem_finished {x : Expr} (inside : demand 0 x ∈ finished) : x = a := by
  simpa [finished, demand, supplementary, answer] using inside

theorem supplementary_mem_finished {x : Expr} (inside : supplementary (Nat.pair 0 0) (.app x (.sym 0)) ∈ finished) :
    x = a := by
  simpa [finished, demand, supplementary, answer] using inside

/-- The finished rows are closed under every ground instance of the demand rules. -/
theorem finished_closed :
    SetStoreClosure.Closed (consequence noRelations (demandRules [same])) finished := by
  intro g
  obtain ⟨rule, member, -, θ, -, -⟩ := g
  intro enabled row made
  have inList : rule ∈ [entryRule 0 same, exitRule 0 same] := member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
  rcases inList with rfl | rfl
  · have value := demand_mem_finished (enabled (show demand 0 (θ 0) ∈
      ((entryRule 0 same).rule.body.read.map (inst θ)).toFinset by rw [entry_read]; simp))
    change row ∈ ((entryRule 0 same).rule.body.produce.map (inst θ)).toFinset at made
    rw [entry_made, List.mem_toFinset, List.mem_singleton] at made
    subst made
    simp [finished, value]
  · have value := supplementary_mem_finished (enabled (show supplementary (Nat.pair 0 0) (.app (θ 0) (.sym 0)) ∈
      ((exitRule 0 same).rule.body.read.map (inst θ)).toFinset by rw [exit_read]; simp))
    change row ∈ ((exitRule 0 same).rule.body.produce.map (inst θ)).toFinset at made
    rw [exit_made, List.mem_toFinset, List.mem_singleton] at made
    subst made
    simp [finished, value]

/-- **The set store finishes**: the run from the demand for `p` at `a` terminates. -/
theorem terminates : ∃ rows, Relation.ReflTransGen (SetStoreClosure.Step (consequence noRelations (demandRules [same])))
    ({demand 0 a} : Multiset Expr).toFinset rows ∧
      SetStoreClosure.Terminal (consequence noRelations (demandRules [same])) rows :=
  SetStoreClosure.exists_terminal _ finished finished_closed _ (by simp [finished])

/-- **Positive control**: every terminal state reached from the demand holds `p(a, y)` exactly for `y = a`. -/
theorem terminal_holds_exactly {rows : Finset Expr}
    (run : Relation.ReflTransGen (SetStoreClosure.Step (consequence noRelations (demandRules [same])))
      ({demand 0 a} : Multiset Expr).toFinset rows)
    (terminal : SetStoreClosure.Terminal (consequence noRelations (demandRules [same])) rows) (y : Expr) :
    answer 0 a y ∈ rows ↔ y = a :=
  (terminal_answers seed_sound (Multiset.mem_singleton_self _) run terminal).trans derives_iff

/-- **Negative control**: from the same demand, no bag the bag store reaches is terminal. -/
theorem bag_never_stops {later : Multiset Expr}
    (run : (bagSystem noRelations (demandRules [same])).MultiStep ({demand 0 a} : Multiset Expr) later) :
    ∃ next, (bagSystem noRelations (demandRules [same])).Step later next ∧ next ≠ later :=
  bag_never_terminal (c := same) (index := 0) rfl (θ := fun _ => a) (Multiset.mem_singleton_self _) run

end Controls

#print axioms fired_ground
#print axioms replay
#print axioms mem_closure_iff
#print axioms answer_mem_closure_iff
#print axioms terminal_answers
#print axioms bag_never_terminal
#print axioms Controls.terminates
#print axioms Controls.terminal_holds_exactly
#print axioms Controls.bag_never_stops

end Mettapedia.GSLT.Compilation.Hosting.DemandSaturation
