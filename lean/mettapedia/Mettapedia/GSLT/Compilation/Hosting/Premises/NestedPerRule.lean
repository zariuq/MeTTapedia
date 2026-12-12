module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Replacing

/-!
# Rewrites with premises on nested worlds: a move leaves nothing behind

`PerRule` hosts each clause of a move relation at the current term on a bag. After a move by a clause that asks, the
instance it started, the demands it made and their answers stay in the bag for ever. Here the same rules run on the
nested store (`Nested.Store`): the run at a term happens inside one world, and a move replaces that world whole
(`Nested.replacingRules`).

* **Ground instances** (`groundRule`, `groundInstances`): the instance of a rule at values of its unknowns takes the
  instances of the atoms the rule takes, reads each distinct instance of the atoms it reads once, and makes the
  instances of the atoms it produces. `RelationStep` checks a read atom by its membership in the rest, so it reads one
  occurrence of an atom however often the rule names it; the ground instance reads each distinct atom once, as one
  occurrence beside the rest. So a firing of a rule on a multiset is a firing of one of its ground instances on a list
  of the same atoms (`relationStep_iff_ground`), and in a world with no worlds the ground instances fire as the rules
  do on bags (`instances_fire_iff`).
* **The nested target** (`nestedTarget`): a state is a root world and a ledger. The ground instances of the rules of
  the composed run that take no `current` atom (starts, clause rules, demand rules, seeds) are quiet and fire inside
  the world; those that take one (the one firing of a clause that asks nothing, finishes, commits) are moving, and each
  replaces the world.
* **The hosting** (`nestedCorrespondence`): a state is at a term when its root holds exactly one world whose atoms are
  a run at the term (`NestedAt`). A firing keeps the run at its term, or moves it to a new term, and then the state is
  exactly the image of the new term, the root with one world holding the one atom `current y` (`moved_is_image`);
  the image of a term is at the term (`image_related`). Every move is quiet firings inside the world and then one
  replacing firing, ending at the image of the new term (`nested_forward`).
* **The flat end** (`nestedDirectWeak`, `nestedDirectWeak_strict`): when every hosted clause asks nothing and nothing
  is seeded, the nested hosting is a strict weak correspondence at images, as `PerRule.directWeak` is on bags.

Controls (`Controls`), on `a ⇝ b`, `f(x) ⇝ f(y) if x ⇝ y`: on the nested store the move `f(a) ⇝ f(b)` ends at exactly
the image of `f(b)` (`Controls.nested_reaches_image`); on the bag every state at `f(b)` reached from the image of
`f(a)` still holds the instance of the congruence started at `f(a)`, so none is the image of `f(b)`
(`Controls.flat_keeps_instance`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.NestedPerRule

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm inst equationsOf)
open RuleSyntax.ComputedConditions (RuleWithCondition Relations RelationStep)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open PerRule

variable {R : Relations} {program : List Clause}

/-! ## Ground instances -/

/-- **The ground instance of a rule** at the values `θ` of its unknowns, as an instance of the nested store: it takes
the instances of the atoms the rule takes, reads each distinct instance of the atoms the rule reads once, and makes the
instances of the atoms the rule produces. -/
def groundRule (ρ : RuleWithCondition ℕ Tm) (θ : ℕ → Expr) : Nested.Rule Expr :=
  { take := ρ.rule.body.take.map (inst θ), read := (ρ.rule.body.read.map (inst θ)).dedup,
    make := ρ.rule.body.produce.map (inst θ) }

variable (R) in
/-- **A rule admits its instance at `θ`** when the instance satisfies the rule's equations and the rule's conditions
hold in the relations. -/
def Admits (ρ : RuleWithCondition ℕ Tm) (θ : ℕ → Expr) : Prop :=
  (∀ e ∈ equationsOf ρ.rule, inst θ e.1 = inst θ e.2) ∧
    ∀ c ∈ ρ.conditions, R c.name (c.arguments.map (inst θ)) (inst θ c.value)

variable (R) in
/-- **The ground instances of some rules under the relations**: the instance of a rule at values it admits. It issues
no names. -/
def groundInstances (rules : List (RuleWithCondition ℕ Tm)) (rule : Nested.Rule Expr) (fresh : List ℕ) : Prop :=
  fresh = [] ∧ ∃ ρ ∈ rules, ∃ θ : ℕ → Expr, Admits R ρ θ ∧ rule = groundRule ρ θ

/-- A ground instance takes, reads and makes atoms only. -/
theorem groundRule_flat (ρ : RuleWithCondition ℕ Tm) (θ : ℕ → Expr) : (groundRule ρ θ).Flat :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every ground instance is flat. -/
theorem groundInstances_flat {rules : List (RuleWithCondition ℕ Tm)} :
    ∀ rule fresh, groundInstances R rules rule fresh → rule.Flat := by
  rintro rule fresh ⟨-, ρ, -, θ, -, rfl⟩
  exact groundRule_flat ρ θ

/-- **A firing of a rule on a multiset is a firing of one of its ground instances on a list of the same atoms.**
`RelationStep` checks a read atom by its membership in the rest, so it reads one occurrence of an atom however often
the rule names it; the ground instance reads each distinct atom once, as one occurrence beside the rest. -/
theorem relationStep_iff_ground {ρ : RuleWithCondition ℕ Tm} {atoms : List Expr} {after : Multiset Expr} :
    RelationStep R ρ (atoms : Multiset Expr) after ↔ ∃ (θ : ℕ → Expr) (rest : List Expr), Admits R ρ θ ∧
      atoms.Perm ((groundRule ρ θ).take ++ (groundRule ρ θ).read ++ rest) ∧
      after = (((groundRule ρ θ).make ++ (groundRule ρ θ).read ++ rest : List Expr) : Multiset Expr) := by
  constructor
  · rintro ⟨θ, others, split, reads, equations, conditions, rfl⟩
    have readLe : (((ρ.rule.body.read.map (inst θ)).dedup : List Expr) : Multiset Expr) ≤ others :=
      (Multiset.le_iff_subset (Multiset.coe_nodup.mpr (List.nodup_dedup _))).mpr fun a member => by
        obtain ⟨q, inRead, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (Multiset.mem_coe.mp member))
        exact reads q inRead
    have othersIs := add_tsub_cancel_of_le readLe
    refine ⟨θ, (others - ((ρ.rule.body.read.map (inst θ)).dedup : Multiset Expr)).toList, ⟨equations, conditions⟩,
      ?_, ?_⟩
    · rw [← Multiset.coe_eq_coe, ← split]
      simp only [groundRule, ← Multiset.coe_add, Multiset.coe_toList, add_assoc, othersIs]
    · simp only [groundRule, ← Multiset.coe_add, Multiset.coe_toList, add_assoc, othersIs]
  · rintro ⟨θ, rest, ⟨equations, conditions⟩, perm, rfl⟩
    refine ⟨θ, (((ρ.rule.body.read.map (inst θ)).dedup ++ rest : List Expr) : Multiset Expr), ?_, ?_, equations,
      conditions, ?_⟩
    · rw [Multiset.coe_eq_coe.mpr perm]
      simp only [groundRule, List.append_assoc, Multiset.coe_add]
    · intro q inRead
      exact Multiset.mem_coe.mpr (List.mem_append_left _ (List.mem_dedup.mpr (List.mem_map_of_mem inRead)))
    · simp only [groundRule, List.append_assoc, Multiset.coe_add]

/-- **In a world with no worlds the ground instances fire as the rules do on bags**, up to the order of the atoms the
firing leaves. -/
theorem instances_fire_iff {rules : List (RuleWithCondition ℕ Tm)} {issued : Set ℕ} {atoms : List Expr}
    {after : Multiset Expr} :
    (∃ atoms' : List Expr, Nested.Fires (groundInstances R rules) issued (.mk [] atoms []) (.mk [] atoms' []) [] ∧
        (atoms' : Multiset Expr) = after) ↔ ∃ ρ ∈ rules, RelationStep R ρ (atoms : Multiset Expr) after := by
  constructor
  · rintro ⟨atoms', fires, rfl⟩
    obtain ⟨rule, rest, ⟨-, ρ, inRules, θ, admits, rfl⟩, -, -, applies, same⟩ :=
      (Nested.fires_flat_iff groundInstances_flat).mp fires
    obtain ⟨-, rfl, -⟩ := Nested.World.mk.inj same
    exact ⟨ρ, inRules, relationStep_iff_ground.mpr ⟨θ, rest, admits, applies, rfl⟩⟩
  · rintro ⟨ρ, inRules, fired⟩
    obtain ⟨θ, rest, admits, applies, rfl⟩ := relationStep_iff_ground.mp fired
    exact ⟨_, (Nested.fires_flat_iff groundInstances_flat).mpr ⟨groundRule ρ θ, rest,
      ⟨rfl, ρ, inRules, θ, admits, rfl⟩, List.nodup_nil, fun _ none => absurd none List.not_mem_nil, applies, rfl⟩,
      rfl⟩

/-! ## The nested target -/

/-- **A ground instance takes the current term** when one of the atoms it takes is a `current` atom. -/
def TakesCurrent (rule : Nested.Rule Expr) : Prop := ∃ y, current y ∈ rule.take

variable (R program) in
/-- **The quiet instances of a composed run**: the ground instances of its rules that take no `current` atom. -/
def quietInstances (seeded top : List ℕ) (rule : Nested.Rule Expr) (fresh : List ℕ) : Prop :=
  groundInstances R (composedRules program seeded top) rule fresh ∧ ¬ TakesCurrent rule

variable (R program) in
/-- **The moving instances of a composed run**: the ground instances of its rules that take a `current` atom. -/
def movingInstances (seeded top : List ℕ) (rule : Nested.Rule Expr) (fresh : List ℕ) : Prop :=
  groundInstances R (composedRules program seeded top) rule fresh ∧ TakesCurrent rule

variable (R program) in
/-- **The nested target of a composed run**: a state is a root world and a ledger, and a step is a firing of a quiet
instance inside a world, or the replacing firing of a moving instance. -/
def nestedTarget (seeded top : List ℕ) : GSLT :=
  equalityGSLT (Nested.World Expr × Set ℕ)
    (Nested.Step (Nested.replacingRules (quietInstances R program seeded top) (movingInstances R program seeded top)))

/-- **Every rule of a composed run takes nothing and reads an atom, or takes one current atom and makes one.** -/
theorem composedRules_shape {seeded top : List ℕ} {ρ : RuleWithCondition ℕ Tm}
    (inside : ρ ∈ composedRules program seeded top) :
    (ρ.rule.body.take = [] ∧ ρ.rule.body.read ≠ []) ∨
      ∃ s t : Tm, ρ.rule.body.take = [currentRow s] ∧ ρ.rule.body.produce = [currentRow t] := by
  rcases List.mem_append.mp inside with hosted | inRun
  · obtain ⟨index, -, c, -, inTopRules⟩ := mem_hostedRules hosted
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        exact .inr ⟨c.input, c.output, rfl, rfl⟩
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · exact .inl ⟨rfl, List.cons_ne_nil _ _⟩
        · exact .inr ⟨c.input, c.output, rfl, rfl⟩
  · simp only [runRules, List.mem_append, List.mem_map] at inRun
    rcases inRun with (⟨relation, -, rfl⟩ | ⟨relation, -, rfl⟩) | inDemand
    · exact .inl ⟨rfl, List.cons_ne_nil _ _⟩
    · exact .inr ⟨.var 0, .var 1, rfl, rfl⟩
    · obtain ⟨q, inRead, -⟩ := demandRules_reads inDemand
      obtain ⟨read, produce, conditions, rfl⟩ := demandRules_read inDemand
      exact .inl ⟨rfl, List.ne_nil_of_mem inRead⟩

/-- Every quiet instance is flat. -/
theorem quiet_flat {seeded top : List ℕ} :
    ∀ rule fresh, quietInstances R program seeded top rule fresh → rule.Flat :=
  fun rule fresh quiet => groundInstances_flat rule fresh quiet.1

/-- **Every quiet instance reads an atom**, so none fires at the empty root. -/
theorem quiet_uses {seeded top : List ℕ} :
    ∀ rule fresh, quietInstances R program seeded top rule fresh → rule.take ++ rule.read ≠ [] := by
  rintro rule fresh ⟨⟨-, ρ, inRules, θ, -, rfl⟩, still⟩
  rcases composedRules_shape inRules with ⟨-, reads⟩ | ⟨s, t, takes, -⟩
  · intro empty
    obtain ⟨-, readEmpty⟩ := List.append_eq_nil_iff.mp empty
    simp only [groundRule, List.dedup_eq_nil, List.map_eq_nil_iff] at readEmpty
    exact reads readEmpty
  · exact (still ⟨inst θ s, by simp [groundRule, takes]⟩).elim

/-- A ground instance of a rule that takes nothing takes no current atom. -/
theorem groundRule_still {ρ : RuleWithCondition ℕ Tm} (empty : ρ.rule.body.take = []) (θ : ℕ → Expr) :
    ¬ TakesCurrent (groundRule ρ θ) := by
  rintro ⟨y, taken⟩
  simp [groundRule, empty] at taken

/-! ## The hosting -/

/-- **The image of a term** on the nested store: the root holding one world with the one atom `current x`. -/
def image (x : Expr) : Nested.World Expr := Nested.oneWorld [current x]

variable (R program) in
/-- **A nested state at a term**: its root holds exactly one world, whose atoms, as a multiset, are a run at the term
(`AtRow`). -/
def NestedAt (x : Expr) (state : Nested.World Expr × Set ℕ) : Prop :=
  ∃ atoms : List Expr, state.1 = Nested.oneWorld atoms ∧ AtRow R program x (atoms : Multiset Expr)

/-- **The image of a term is at the term**, at every ledger. -/
theorem image_related (x : Expr) (issued : Set ℕ) : NestedAt R program x (image x, issued) :=
  ⟨[current x], rfl, by rw [Multiset.coe_singleton]; exact atRow_single x⟩

/-- **A move leaves exactly the image of the new term.** From a state at `x`, a firing of the nested target keeps the
state at `x`, or moves the run to some `y`, and then the state is the image of `y`, the root with one world holding the
one atom `current y`, at the same ledger: whatever the old world held left with it. -/
theorem moved_is_image {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) {x : Expr}
    {state state' : Nested.World Expr × Set ℕ} (at_ : NestedAt R program x state)
    (stepped : (nestedTarget R program seeded top).Step state state') :
    NestedAt R program x state' ∨ ∃ y, Moves R program moves x y ∧ state' = (image y, state.2) := by
  obtain ⟨atoms, stateIs, atTerm⟩ := at_
  obtain ⟨fresh, fires, ledger⟩ := stepped
  rw [stateIs] at fires
  obtain ⟨rule, rest, -, -, applies, ⟨⟨⟨rfl, ρ, inRules, θ, admits, rfl⟩, still⟩, worldIs⟩ |
      ⟨⟨⟨rfl, ρ, inRules, θ, admits, rfl⟩, takesCurrent⟩, worldIs⟩⟩ :=
    (Nested.fires_oneWorld_iff quiet_flat quiet_uses).mp fires
  · have fired := relationStep_iff_ground.mpr ⟨θ, rest, admits, applies, rfl⟩
    refine .inl ⟨_, worldIs, readStep_keeps covers atTerm ⟨ρ, inRules, fired⟩ ?_⟩
    have present : current x ∈ atoms := by
      obtain ⟨others, atomsIs, -, -⟩ := atTerm
      exact Multiset.mem_coe.mp (by rw [atomsIs]; exact Multiset.mem_cons_self _ _)
    have kept := applies.subset present
    simp only [List.mem_append] at kept
    refine Multiset.mem_coe.mpr ?_
    simp only [List.mem_append]
    rcases kept with (taken | read) | inRest
    · exact (still ⟨x, taken⟩).elim
    · exact .inl (.inr read)
    · exact .inr inRest
  · have fired := relationStep_iff_ground.mpr ⟨θ, rest, admits, applies, rfl⟩
    have takes : ρ.rule.body.take ≠ [] := fun empty => groundRule_still empty θ takesCurrent
    obtain ⟨y, moved, atNext⟩ := readStep_takes covers atTerm inRules takes fired
    rcases composedRules_shape inRules with ⟨empty, -⟩ | ⟨s, t, -, produced⟩
    · exact absurd empty takes
    · have made : (groundRule ρ θ).make = [current (inst θ t)] := by simp [groundRule, produced]
      have same : inst θ t = y := eq_of_current_mem atNext (by rw [made]; simp)
      refine .inr ⟨y, moved, Prod.ext ?_ ?_⟩
      · rw [worldIs, made, same]
        rfl
      · rw [ledger, Nested.issue_nil]

/-- **Firings that take nothing run inside the world.** A run of rules of the composed run that take nothing, from the
atoms of the world, is a run of quiet firings inside it, to a world holding the run's end, at the same ledger. -/
theorem reading_lifts {seeded top : List ℕ} {reading : List (RuleWithCondition ℕ Tm)}
    (readingRules : ∀ ρ ∈ reading, ρ ∈ composedRules program seeded top ∧ ρ.rule.body.take = [])
    {bag before : Multiset Expr} (run : (bagSystem R reading).MultiStep bag before) (issued : Set ℕ) :
    ∀ {atoms : List Expr}, (atoms : Multiset Expr) = bag → ∃ atoms' : List Expr, (atoms' : Multiset Expr) = before ∧
      (nestedTarget R program seeded top).MultiStep (Nested.oneWorld atoms, issued)
        (Nested.oneWorld atoms', issued) := by
  refine multiStep_rec (S := bagSystem R reading) (fun (bag before : Multiset Expr) => ∀ {atoms : List Expr},
    (atoms : Multiset Expr) = bag → ∃ atoms' : List Expr, (atoms' : Multiset Expr) = before ∧
      (nestedTarget R program seeded top).MultiStep (Nested.oneWorld atoms, issued) (Nested.oneWorld atoms', issued))
    (fun _ {atoms} same => ⟨atoms, same, .refl _⟩) ?_ run
  intro bag middle before head _ recurse atoms same
  obtain ⟨ρ, inReading, fired⟩ := head
  obtain ⟨inRules, empty⟩ := readingRules ρ inReading
  rw [← same] at fired
  obtain ⟨θ, rest, admits, applies, rfl⟩ := relationStep_iff_ground.mp fired
  obtain ⟨atoms', reached, later⟩ := recurse rfl
  have firing : (nestedTarget R program seeded top).Step (Nested.oneWorld atoms, issued)
      (Nested.oneWorld ((groundRule ρ θ).make ++ (groundRule ρ θ).read ++ rest), issued) :=
    ⟨[], (Nested.fires_oneWorld_iff quiet_flat quiet_uses).mpr
      ⟨groundRule ρ θ, rest, List.nodup_nil, fun _ none => absurd none List.not_mem_nil, applies,
        .inl ⟨⟨⟨rfl, ρ, inRules, θ, admits, rfl⟩, groundRule_still empty θ⟩, rfl⟩⟩, (Nested.issue_nil _).symm⟩
  exact ⟨atoms', reached, .step firing later⟩

/-- **Every move is quiet firings inside the world, then one replacing firing**, ending at exactly the image of the
new term, at the same ledger. -/
theorem nested_forward {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) {x y : Expr}
    {state : Nested.World Expr × Set ℕ} (at_ : NestedAt R program x state) (moved : Moves R program moves x y) :
    (nestedTarget R program seeded top).MultiStep state (image y, state.2) := by
  obtain ⟨world, issued⟩ := state
  obtain ⟨atoms, stateIs, atTerm⟩ := at_
  have worldIs : world = Nested.oneWorld atoms := stateIs
  subst worldIs
  obtain ⟨reading, before, next, readingRules, run, ⟨ρ, inRules, takes, fired⟩, atNext⟩ :=
    forward_takes_last covers atTerm moved
  obtain ⟨atoms', atomsIs, quietRun⟩ := reading_lifts readingRules run issued rfl
  rw [← atomsIs] at fired
  obtain ⟨θ, rest, admits, applies, rfl⟩ := relationStep_iff_ground.mp fired
  rcases composedRules_shape inRules with ⟨empty, -⟩ | ⟨s, t, taken, produced⟩
  · exact absurd empty takes
  · have made : (groundRule ρ θ).make = [current (inst θ t)] := by simp [groundRule, produced]
    have same : inst θ t = y := eq_of_current_mem atNext (by rw [made]; simp)
    have replaced := Nested.replacing_fires (Quiet := quietInstances R program seeded top)
      (Moving := movingInstances R program seeded top) (rule := groundRule ρ θ)
      ⟨⟨rfl, ρ, inRules, θ, admits, rfl⟩, ⟨inst θ s, by simp [groundRule, taken]⟩⟩ List.nodup_nil
      (issued := issued) (fun _ none => absurd none List.not_mem_nil) applies
    rw [made, same] at replaced
    have last : (nestedTarget R program seeded top).Step (Nested.oneWorld atoms', issued) (image y, issued) :=
      ⟨[], replaced, (Nested.issue_nil _).symm⟩
    exact multiStep_trans quietRun (.step last (.refl _))

variable (R program) in
/-- **The move relations and the runs of a composed run, on the nested store.** A state is at a term when its root
holds exactly one world whose atoms are a run at the term. -/
def nestedCorrespondence {moves seeded top : List ℕ} (covers : Covers R program moves seeded top) :
    OperationalCorrespondence (equalityGSLT Expr (Moves R program moves)) (nestedTarget R program seeded top) where
  related := NestedAt R program
  readStep := fun at_ stepped => by
    rcases moved_is_image covers at_ stepped with same | ⟨y, moved, rfl⟩
    · exact .inl same
    · exact .inr ⟨y, moved, image_related y _⟩
  forward := fun at_ moved =>
    ⟨_, (executionPath_nonempty_iff_multiStep _ _ _).mpr (nested_forward covers at_ moved), image_related _ _⟩

/-! ## The flat end: every hosted clause asks nothing -/

section Direct

variable {moves top : List ℕ}

/-- **When every hosted clause asks nothing and nothing is seeded, a firing at the image of a term is one move to the
image of its successor**, at the same ledger. -/
theorem image_moves (direct : ∀ index ∈ top, ∀ c, program[index]? = some c → conditionsOf c.body ≠ none)
    (only : ∀ index ∈ top, ∀ c, program[index]? = some c → c.relation ∈ moves) {x : Expr} {issued : Set ℕ}
    {state' : Nested.World Expr × Set ℕ} (stepped : (nestedTarget R program [] top).Step (image x, issued) state') :
    ∃ y, Moves R program moves x y ∧ state' = (image y, issued) := by
  obtain ⟨fresh, fires, ledger⟩ := stepped
  obtain ⟨rule, rest, -, -, applies, ⟨⟨⟨rfl, ρ, inRules, θ, admits, rfl⟩, -⟩, worldIs⟩ |
      ⟨⟨⟨rfl, ρ, inRules, θ, admits, rfl⟩, takesCurrent⟩, worldIs⟩⟩ :=
    (Nested.fires_oneWorld_iff quiet_flat quiet_uses).mp fires
  · have fired := relationStep_iff_ground.mpr ⟨θ, rest, admits, applies, rfl⟩
    rw [Multiset.coe_singleton] at fired
    obtain ⟨y, moved, after⟩ := image_direct direct only ⟨ρ, inRules, fired⟩
    rw [Multiset.coe_eq_singleton] at after
    refine ⟨y, moved, Prod.ext ?_ ?_⟩
    · rw [worldIs, after]
      rfl
    · rw [ledger, Nested.issue_nil]
  · have fired := relationStep_iff_ground.mpr ⟨θ, rest, admits, applies, rfl⟩
    rw [Multiset.coe_singleton] at fired
    obtain ⟨y, moved, after⟩ := image_direct direct only ⟨ρ, inRules, fired⟩
    rw [Multiset.coe_eq_singleton] at after
    obtain ⟨z, taken⟩ := takesCurrent
    have lengths := applies.length_eq
    have one := List.length_pos_of_mem taken
    simp only [List.length_append, List.length_cons, List.length_nil] at lengths
    have noRead : (groundRule ρ θ).read = [] := List.eq_nil_of_length_eq_zero (by omega)
    have noRest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [noRead, noRest, List.append_nil, List.append_nil] at after
    refine ⟨y, moved, Prod.ext ?_ ?_⟩
    · rw [worldIs, after]
      rfl
    · rw [ledger, Nested.issue_nil]

variable (R program) in
/-- **The flat end on the nested store is a weak correspondence at images**: when every hosted clause asks nothing and
nothing is seeded, a term is related to its image, every firing there is one move to the image of its successor, and
every move is one firing. -/
def nestedDirectWeak (direct : ∀ index ∈ top, ∀ c, program[index]? = some c → conditionsOf c.body ≠ none)
    (covers : Covers R program moves [] top) :
    WeakCorrespondence (equalityGSLT Expr (Moves R program moves)) (nestedTarget R program [] top) :=
  strictOfEmbedding (fun x => (image x, ∅))
    (fun {_ _} same => current_inj.mp (List.singleton_inj.mp (Nested.oneWorld_injective (congrArg Prod.fst same))))
    (fun {_ _} stepped => image_moves direct covers.topMoves stepped)
    (by
      intro x y moved
      obtain ⟨relation, inMoves, derived⟩ := moved
      rcases covers.complete relation inMoves with isSeeded | hosted
      · exact absurd isSeeded List.not_mem_nil
      · obtain ⟨index, inTop, c, found, θ, rfl, rfl, goals⟩ := hosted _ _ derived
        cases asks : conditionsOf c.body with
        | none => exact absurd asks (direct index inTop c found)
        | some conditions =>
            have replaced := Nested.replacing_fires (Quiet := quietInstances R program [] top)
              (Moving := movingInstances R program [] top) (rule := groundRule (directRule c conditions) θ)
              (rest := []) ⟨⟨rfl, directRule c conditions, direct_mem inTop found asks, θ,
                ⟨by simp [directRule, equationsOf], conditions_hold asks goals⟩, rfl⟩,
                ⟨inst θ c.input, by simp [groundRule, directRule]⟩⟩ List.nodup_nil
              (issued := ∅) (fun _ none => absurd none List.not_mem_nil) (atoms := [current (inst θ c.input)])
              (by simp [groundRule, directRule])
            exact ⟨[], replaced, (Nested.issue_nil _).symm⟩)

/-- **The flat end on the nested store is strict**: no firing at an image is silent. -/
theorem nestedDirectWeak_strict (direct : ∀ index ∈ top, ∀ c, program[index]? = some c → conditionsOf c.body ≠ none)
    (covers : Covers R program moves [] top) : Strict (nestedDirectWeak R program direct covers) :=
  fun _ _ _ => rfl

end Direct

/-! ## What a firing of the composed run keeps -/

/-- **Every firing of a composed run keeps the atoms that are not current**: it takes at most one atom, a current
one. -/
theorem fired_keeps {seeded top : List ℕ} {ρ : RuleWithCondition ℕ Tm} (inRules : ρ ∈ composedRules program seeded top)
    {bag next : Multiset Expr} (fired : RelationStep R ρ bag next) {a : Expr} (present : a ∈ bag)
    (notCurrent : ∀ y, a ≠ current y) : a ∈ next := by
  obtain ⟨θ, rest, split, -, -, -, rfl⟩ := fired
  rw [← split] at present
  refine Multiset.mem_add.mpr (.inr ?_)
  rcases Multiset.mem_add.mp present with taken | inRest
  · rcases composedRules_shape inRules with ⟨empty, -⟩ | ⟨s, t, takes, -⟩
    · simp [empty] at taken
    · simp only [takes, List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton, inst_currentRow] at taken
      exact absurd taken (notCurrent _)
  · exact inRest

/-- **Runs of a composed run keep the atoms that are not current.** -/
theorem runs_keep {seeded top : List ℕ} {bag next : Multiset Expr}
    (run : (bagSystem R (composedRules program seeded top)).MultiStep bag next) {a : Expr} (present : a ∈ bag)
    (notCurrent : ∀ y, a ≠ current y) : a ∈ next := by
  revert present
  refine multiStep_rec (S := bagSystem R (composedRules program seeded top))
    (fun (bag next : Multiset Expr) => a ∈ bag → a ∈ next) (fun _ present => present) ?_ run
  intro bag middle next head _ recurse present
  obtain ⟨ρ, inRules, fired⟩ := head
  exact recurse (fired_keeps inRules fired present notCurrent)

/-! ## Controls -/

namespace Controls

open PerRule.Controls (twoRules ab under covers under_derives)

/-- **Positive: on the nested store the move `f(a) ⇝ f(b)` ends at exactly the image of `f(b)`**: the instance of the
congruence, its demand and the answer to it leave with the world. -/
theorem nested_reaches_image (R : Relations) (issued : Set ℕ) :
    (nestedTarget R twoRules [] [0, 1]).MultiStep (image (.app (.sym 22) (.sym 20)), issued)
      (image (.app (.sym 22) (.sym 21)), issued) :=
  nested_forward (covers R) (image_related _ _) ⟨0, List.mem_singleton_self _, under_derives R⟩

/-- **Negative: on the bag the move `f(a) ⇝ f(b)` leaves the instance behind.** Every state at `f(b)` that a run from
the image of `f(a)` reaches, the one `under_reached` gives among them, still holds the instance of the congruence
started at `f(a)`, so none is the image of `f(b)`. -/
theorem flat_keeps_instance (R : Relations) {next : Multiset Expr}
    (run : (bagSystem R (composedRules twoRules [] [0, 1])).MultiStep
      ({current (.app (.sym 22) (.sym 20))} : Multiset Expr) next)
    (at_ : AtRow R twoRules (.app (.sym 22) (.sym 21)) next) :
    supplementary (Nat.pair 1 0) (.app (.sym 20) (.sym 0)) ∈ next ∧
      next ≠ ({current (.app (.sym 22) (.sym 21))} : Multiset Expr) := by
  have kept : supplementary (Nat.pair 1 0) (.app (.sym 20) (.sym 0)) ∈ next := by
    revert at_
    refine multiStep_rec (S := bagSystem R (composedRules twoRules [] [0, 1]))
      (fun (bag next : Multiset Expr) => bag = {current (.app (.sym 22) (.sym 20))} →
        AtRow R twoRules (.app (.sym 22) (.sym 21)) next →
          supplementary (Nat.pair 1 0) (.app (.sym 20) (.sym 0)) ∈ next) ?_ ?_ run rfl
    · rintro _ rfl at_
      have same := eq_of_current_mem at_ (Multiset.mem_singleton_self _)
      simp at same
    · rintro bag middle next first later - rfl -
      obtain ⟨index, inTop, c, found, θ, inputIs, firing⟩ := image_fired first
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inTop
      rcases inTop with rfl | rfl
      · have cIs : ab = c := by simpa [twoRules] using found
        subst cIs
        exact Expr.noConfusion inputIs
      · have cIs : under = c := by simpa [twoRules] using found
        subst cIs
        rcases firing with ⟨conditions, asks, -, -⟩ | ⟨-, middleIs⟩
        · simp [under, conditionsOf] at asks
        · have valueIs : θ 0 = .sym 20 := by simpa [under] using inputIs
          refine runs_keep later ?_ (supplementary_ne_current _ _)
          rw [middleIs]
          simp [under, boundAt, valuesTerm, valueIs]
  exact ⟨kept, fun same => by rw [same] at kept; simp at kept⟩

end Controls

#print axioms relationStep_iff_ground
#print axioms instances_fire_iff
#print axioms moved_is_image
#print axioms image_related
#print axioms nested_forward
#print axioms nestedCorrespondence
#print axioms nestedDirectWeak_strict
#print axioms Controls.nested_reaches_image
#print axioms Controls.flat_keeps_instance

end Mettapedia.GSLT.Compilation.Hosting.Premises.NestedPerRule
