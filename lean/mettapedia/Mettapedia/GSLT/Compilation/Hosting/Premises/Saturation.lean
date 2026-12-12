module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler
public import Mettapedia.GSLT.Compilation.Hosting.DemandSaturation
public import Mettapedia.GSLT.Compilation.Hosting.SourceSemantics
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.SetEvaluation
public import Mettapedia.Logic.Relation.Normalization

/-!
# Rules that ask quiesce on the set store

On the bag store a rule that only reads and makes fires again and again at the same atoms: a hosted clause that asks
starts a new copy of its instance at every firing, and the demand route is in no weak correspondence at a term
without infinite runs (`DemandRoute.not_weak`). On the set store each atom is held once, and a firing that takes
nothing is a step only when it adds an atom (`ComputedConditions.SetStep`). So the start of a clause fires once for each
instance, and a run of the composed rules (`PerRule.composedRules`) saturates between its moves.

* `setWeak`: when the hosted clauses cover the moves and the least closure of the image of every term under the rules
  that take nothing is finite (`Saturates`), the composed run on the set store is a weak correspondence. A set is
  related to the term of its one current atom when every atom states what it says and lies in the closure of the image
  of a term (`WithinClosures`). A firing that takes nothing is silent and lowers the number of atoms of the closure the
  set still lacks (`lacking`); a firing that takes is one move.
* `closures_closed`, `closure_finite`: the closures at the images of terms are closed together, so a set within the
  closures at finitely many images has a finite closure. The one rule that reads two atoms passes a question with its
  answer, and the closure that holds the question's instance holds every derived answer to it.
* `hosted_iff_saturates`: for terms with no infinite run, the composed run hosts the terms at their images exactly when
  the rules saturate there.
* `runs_stop`: from a set at a term with no infinite run, every run of the set store stops.
* `terminal_normal`: a set at a term with no firing is at a normal form.
* `terminal_answers`: a set at a term with no firing holds, for every demand it holds, exactly the answers that the
  least model derives.
* `diverges`, `finite_of_weak`, `finite_of_setStoreWeak`: the hypothesis is necessary. From a set whose closure is
  infinite the set store runs for ever, so no weak correspondence into the set store, or into the set-store step,
  relates a source term without infinite runs to that set or to its encodings.
* `compileAt_perRule_setStore`: the presentations hosted on the set store are hosted on the set-store step of their
  program at one frame (`ComputedConditions.setStoreSystem`), at the point of the stuttering axis where a firing that
  takes an atom and whose result is the state is a step. A state is related to a term when it holds the encodings of a
  set at the term.
* `Controls.cycle_hosted`, `Controls.cycle_stuck`: that point is needed. The clause `a ⇝ a` is hosted there; at the
  point where no stuttering firing is a step the image of `a` has no step, so no weak correspondence relates `a` to it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.OpenEnded
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open NamesOnTheStep (Expr)
open RootRewritesOnTheStep (symTerm appTerm)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.ComputedConditions (RuleWithCondition Condition Relations RelationStep SetStep setEvaluation
  setStoreSystem liftSetWeak disciplinedStep_iff disciplinedStepWith_taking_iff specialized relationGraph rows)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Hosting.DemandSaturation (Ground consequence made_add_toFinset)
open Mettapedia.GSLT.Compilation.Hosting.Premises.PerRule

/-! ## The set store -/

section Store

variable (R : Relations) (rules : List (RuleWithCondition ℕ Tm))

/-- **The least closure** of a set of atoms under the ground instances of the rules that take nothing. -/
def closure (S : Finset Expr) : Set Expr := SetStoreClosure.closure (consequence R rules) S

/-- **The atoms of its closure a set still lacks.** -/
noncomputable def lacking (S : Finset Expr) : ℕ := (closure R rules S).ncard - S.card

end Store

/-! ## Least closures -/

section Closure

variable {R : Relations} {rules : List (RuleWithCondition ℕ Tm)}

theorem subset_closure (S : Finset Expr) : (S : Set Expr) ⊆ closure R rules S :=
  SetStoreClosure.seed_subset_closure _ S

/-- The closure is closed under every ground instance of a rule that takes nothing. -/
theorem closure_closed {S : Finset Expr} (g : Ground R rules)
    (enabled : ((consequence R rules g).read : Set Expr) ⊆ closure R rules S) :
    ((consequence R rules g).made : Set Expr) ⊆ closure R rules S :=
  fun _ made => SetStoreClosure.closure_closed _ S g ⟨enabled, made⟩

/-- **The closure is the least closed set holding the set.** -/
theorem closure_le {S : Finset Expr} {T : Set Expr} (seeded : (S : Set Expr) ⊆ T)
    (closed : ∀ g : Ground R rules, ((consequence R rules g).read : Set Expr) ⊆ T →
      ((consequence R rules g).made : Set Expr) ⊆ T) : closure R rules S ⊆ T :=
  (ChaoticIteration.isLeast_target (fun g => SetStoreClosure.action (consequence R rules g)) (S : Set Expr)).2
    ⟨seeded, fun g _ member => closed g member.1 member.2⟩

/-- What an instance whose reads are present makes is in the closure. -/
theorem made_mem_closure {S : Finset Expr} (g : Ground R rules) (enabled : (consequence R rules g).read ⊆ S) :
    ((consequence R rules g).made : Set Expr) ⊆ closure R rules S :=
  closure_closed g fun _ inRead => subset_closure S (enabled inRead)

/-- **An instance whose reads are in the closure makes atoms of the closure**, with reads and makes as lists. -/
theorem mem_closure_of_reads {S : Finset Expr} (g : Ground R rules)
    (enabled : ∀ a ∈ g.rule.rule.body.read.map (inst g.assignment), a ∈ closure R rules S) {a : Expr}
    (made : a ∈ g.rule.rule.body.produce.map (inst g.assignment)) : a ∈ closure R rules S :=
  closure_closed g (fun b inRead => enabled b (List.mem_toFinset.mp (Finset.mem_coe.mp inRead)))
    (Finset.mem_coe.mpr (List.mem_toFinset.mpr made))

/-- **A set between a set and its closure has the same closure.** -/
theorem closure_eq {S S' : Finset Expr} (sub : S ⊆ S') (inside : (S' : Set Expr) ⊆ closure R rules S) :
    closure R rules S' = closure R rules S :=
  Set.Subset.antisymm (closure_le inside fun g enabled => closure_closed g enabled)
    (closure_le (fun _ member => subset_closure S' (sub member)) fun g enabled => closure_closed g enabled)

/-- **A closed set is its own closure.** -/
theorem closure_of_closed {S : Finset Expr}
    (closed : ∀ g : Ground R rules, (consequence R rules g).read ⊆ S → (consequence R rules g).made ⊆ S) :
    closure R rules S = S :=
  Set.Subset.antisymm (closure_le subset_rfl fun g enabled _ inside => closed g enabled inside)
    (subset_closure S)

/-- **More rules close more.** -/
theorem closure_mono_rules {rules' : List (RuleWithCondition ℕ Tm)} (sub : ∀ ρ ∈ rules, ρ ∈ rules')
    (S : Finset Expr) : closure R rules S ⊆ closure R rules' S :=
  closure_le (subset_closure S) fun g enabled =>
    closure_closed (rules := rules') ⟨g.rule, sub _ g.member, g.takesNothing, g.assignment, g.equations,
      g.conditions⟩ enabled

end Closure

/-! ## Firings on the set store -/

section Firings

variable {R : Relations} {rules : List (RuleWithCondition ℕ Tm)}

/-- **A firing that takes nothing is a ground instance whose reads are present**; it adds what the instance makes. -/
theorem quiet_fired {ρ : RuleWithCondition ℕ Tm} (member : ρ ∈ rules) (takes : ρ.rule.body.take = [])
    {S : Finset Expr} {next : Multiset Expr} (fired : RelationStep R ρ S.val next) :
    ∃ g : Ground R rules, (consequence R rules g).read ⊆ S ∧ next = g.made + S.val := by
  obtain ⟨θ, rest, split, reads, equations, conditions, rfl⟩ := fired
  have same : rest = S.val := by simpa [takes] using split
  subst same
  refine ⟨⟨ρ, member, takes, θ, equations, conditions⟩, fun a inside => ?_, rfl⟩
  simp only [consequence, List.mem_toFinset, List.mem_map] at inside
  obtain ⟨q, inRead, rfl⟩ := inside
  exact reads q inRead

/-- **A ground instance whose reads are present fires.** -/
theorem ground_fired (g : Ground R rules) {S : Finset Expr} (enabled : (consequence R rules g).read ⊆ S) :
    RelationStep R g.rule S.val (g.made + S.val) :=
  ⟨g.assignment, S.val, by simp [g.takesNothing],
    fun q inRead => enabled (List.mem_toFinset.mpr (List.mem_map_of_mem inRead)), g.equations, g.conditions, rfl⟩

/-- The set after a ground instance fires: the set before, and what it makes. -/
theorem fired_toFinset (g : Ground R rules) (S : Finset Expr) :
    (g.made + S.val).toFinset = S ∪ (consequence R rules g).made := by
  rw [made_add_toFinset, Finset.val_toFinset]

/-- **An instance that adds an atom is a step of the set store.** -/
theorem ground_step (g : Ground R rules) {S : Finset Expr} (enabled : (consequence R rules g).read ⊆ S)
    (adds : S ∪ (consequence R rules g).made ≠ S) :
    SetStep R {ρ | ρ ∈ rules} S (S ∪ (consequence R rules g).made) :=
  ⟨g.rule, g.member, _, ground_fired g enabled, (fired_toFinset g S).symm, fun _ => adds⟩

/-- **A set with no step is closed** under the rules that take nothing. -/
theorem closed_of_terminal {S : Finset Expr} (terminal : ∀ S', ¬ SetStep R {ρ | ρ ∈ rules} S S')
    (g : Ground R rules)
    (enabled : (consequence R rules g).read ⊆ S) : (consequence R rules g).made ⊆ S := by
  by_contra outside
  exact terminal _ (ground_step g enabled fun same => outside (same ▸ Finset.subset_union_right))

/-- **On rules that take nothing, the set store is the closure step** of their ground instances: the read-only set
store (`SetStoreClosure.Step`) is the case of `SetStep` whose rules take nothing. -/
theorem setStep_iff_closureStep (readOnly : ∀ ρ ∈ rules, ρ.rule.body.take = []) {S S' : Finset Expr} :
    SetStep R {ρ | ρ ∈ rules} S S' ↔ SetStoreClosure.Step (consequence R rules) S S' := by
  have union : ∀ g : Ground R rules,
      SetStore.update id S ∅ (consequence R rules g).made = S ∪ (consequence R rules g).made := by
    intro g
    simp [SetStore.update]
  constructor
  · rintro ⟨ρ, member, next, fired, rfl, progress⟩
    obtain ⟨g, enabled, rfl⟩ := quiet_fired member (readOnly ρ member) fired
    exact ⟨g, enabled, by rw [fired_toFinset, union], progress (readOnly ρ member)⟩
  · rintro ⟨g, enabled, rfl, progress⟩
    rw [union] at progress ⊢
    exact ground_step g enabled progress

end Firings

/-! ## Sets at a term -/

section AtSet

variable {R : Relations} {program : List Clause}

variable (R program) in
/-- **A set at a term**: the term is its one current atom, and every atom states what it says. -/
def AtSet (x : Expr) (S : Finset Expr) : Prop := AtRow R program x S.val

/-- The term of a run is its one current atom. -/
theorem current_eq {x y : Expr} {bag : Multiset Expr} (at_ : AtRow R program x bag) (inside : current y ∈ bag) :
    y = x := by
  obtain ⟨rest, rfl, quiet, -⟩ := at_
  rcases Multiset.mem_cons.mp inside with same | inRest
  · exact current_inj.mp same
  · exact absurd rfl (quiet _ inRest y)

/-- **A run read as a set is at the same term.** -/
theorem atSet_toFinset {x : Expr} {bag : Multiset Expr} (at_ : AtRow R program x bag) :
    AtSet R program x bag.toFinset := by
  obtain ⟨rest, rfl, quiet, sound⟩ := at_
  have outside : current x ∉ rest := fun inside => quiet _ inside x rfl
  refine ⟨rest.dedup, ?_, fun row inside => quiet row (Multiset.mem_dedup.mp inside), fun row inside => sound row ?_⟩
  · rw [Multiset.toFinset_val, Multiset.dedup_cons_of_notMem outside]
  · exact Multiset.mem_toFinset.mp (Finset.mem_val.mp inside)

/-- A set at a term is at no other term. -/
theorem atSet_unique {x y : Expr} {S : Finset Expr} (atX : AtSet R program x S) (atY : AtSet R program y S) :
    x = y := by
  obtain ⟨rest, split, -, -⟩ := atX
  exact current_eq atY (by rw [split]; exact Multiset.mem_cons_self _ _)

/-- The image of a term, as a set, is at the term. -/
theorem atSet_single (x : Expr) : AtSet R program x {current x} := by
  have at_ := atSet_toFinset (atRow_single (R := R) (program := program) x)
  rwa [Multiset.toFinset_singleton] at at_

/-- **A set at a term other than its image holds residue**: its image is a proper part of it at the same term. -/
theorem atSet_holdsResidue {x : Expr} {S : Finset Expr} (at_ : AtSet R program x S) (more : S ≠ {current x}) :
    HoldsResidue (AtSet R program) (· ⊂ ·) x S := by
  obtain ⟨rest, split, -, -⟩ := at_
  have currentIn : current x ∈ S := by
    show current x ∈ S.val
    rw [split]
    exact Multiset.mem_cons_self _ _
  exact ⟨{current x}, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr currentIn, Ne.symm more⟩,
    atSet_single x⟩

/-- **Control: the image of a term holds no residue.** -/
theorem image_holds_no_residue (x : Expr) : ¬ HoldsResidue (AtSet R program) (· ⊂ ·) x {current x} := by
  rintro ⟨part, smaller, ⟨rest, split, -, -⟩⟩
  have currentIn : current x ∈ part := by
    show current x ∈ part.val
    rw [split]
    exact Multiset.mem_cons_self _ _
  exact smaller.ne (Finset.Subset.antisymm smaller.subset (Finset.singleton_subset_iff.mpr currentIn))

variable {moves seeded top : List ℕ}

/-- **A firing that takes nothing keeps the run at its term.** -/
theorem quiet_keeps (covers : Covers R program moves seeded top) {x : Expr} {bag next : Multiset Expr}
    (at_ : AtRow R program x bag) {ρ : RuleWithCondition ℕ Tm} (inRules : ρ ∈ composedRules program seeded top)
    (takes : ρ.rule.body.take = []) (fired : RelationStep R ρ bag next) : AtRow R program x next := by
  have kept : current x ∈ next := by
    obtain ⟨θ, rest, split, -, -, -, rfl⟩ := fired
    have same : rest = bag := by simpa [takes] using split
    obtain ⟨rest₀, rfl, -, -⟩ := at_
    rw [same]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_self _ _))
  rcases PerRule.readStep covers at_ ⟨ρ, inRules, fired⟩ with same | ⟨y, -, atY⟩
  · exact same
  · obtain rfl := current_eq atY kept
    exact atY

/-- **A firing that takes something moves the run** along one of the move relations: it is a direct firing, a finish
or a commit. -/
theorem taking_moves (covers : Covers R program moves seeded top) {x : Expr} {bag next : Multiset Expr}
    (at_ : AtRow R program x bag) {ρ : RuleWithCondition ℕ Tm} (inRules : ρ ∈ composedRules program seeded top)
    (takes : ρ.rule.body.take ≠ []) (fired : RelationStep R ρ bag next) :
    ∃ y, Moves R program moves x y ∧ AtRow R program y next := by
  rcases List.mem_append.mp inRules with hosted | inRun
  · obtain ⟨index, inTop, c, found, inTopRules⟩ := mem_hostedRules hosted
    have member : c ∈ program := List.mem_of_getElem? found
    have isMove : c.relation ∈ moves := covers.topMoves index inTop c found
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        obtain ⟨θ, rest, bagIs, holds, rfl⟩ := directRule_fired fired
        obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
        exact ⟨_, ⟨c.relation, isMove, derives_of_clause member θ (goals_hold asks holds)⟩, atRow_cons quiet sound⟩
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · exact absurd rfl takes
        · obtain ⟨θ, rest, bagIs, finished, rfl⟩ := finishRule_fired fired
          obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
          obtain ⟨-, goals⟩ := supplementary_read sound found finished
          rw [List.take_length] at goals
          exact ⟨_, ⟨c.relation, isMove, derives_of_clause member θ goals⟩, atRow_cons quiet sound⟩
  · simp only [runRules, List.mem_append, List.mem_map] at inRun
    rcases inRun with (⟨relation, -, rfl⟩ | ⟨relation, inSeeded, rfl⟩) | inDemand
    · exact absurd rfl takes
    · obtain ⟨θ, rest, bagIs, answered, rfl⟩ := commitRule_fired fired
      obtain ⟨rfl, quiet, sound⟩ := atRow_taken at_ bagIs
      exact ⟨θ 1, ⟨relation, covers.seededMoves relation inSeeded, (sound _ answered).1 relation (θ 0) (θ 1) rfl⟩,
        atRow_cons quiet sound⟩
    · exact absurd (DemandSaturation.demand_readOnly (program := program) _ inDemand) takes

/-- **A firing that takes nothing is silent**: from a set at a term whose closure is finite, it keeps the set at the
term and lowers the atoms of the closure the set lacks. -/
theorem quiet_silent (covers : Covers R program moves seeded top) {x : Expr} {S S' : Finset Expr}
    (at_ : AtSet R program x S) (finite : (closure R (composedRules program seeded top) S).Finite)
    {ρ : RuleWithCondition ℕ Tm} (inRules : ρ ∈ composedRules program seeded top) (takes : ρ.rule.body.take = [])
    {next : Multiset Expr} (fired : RelationStep R ρ S.val next) (result : S' = next.toFinset)
    (progress : S' ≠ S) :
    AtSet R program x S' ∧
      lacking R (composedRules program seeded top) S' < lacking R (composedRules program seeded top) S := by
  refine ⟨by rw [result]; exact atSet_toFinset (quiet_keeps covers at_ inRules takes fired), ?_⟩
  obtain ⟨g, enabled, rfl⟩ := quiet_fired inRules takes fired
  rw [fired_toFinset] at result
  have sub : S ⊆ S' := result ▸ Finset.subset_union_left
  have inside : (S' : Set Expr) ⊆ closure R (composedRules program seeded top) S := by
    rw [result, Finset.coe_union]
    exact Set.union_subset (subset_closure S) (made_mem_closure g enabled)
  have larger : S.card < S'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, progress.symm⟩)
  have bounded : S'.card ≤ (closure R (composedRules program seeded top) S).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard inside finite
  unfold lacking
  rw [closure_eq sub inside]
  omega

end AtSet

/-! ## Closures at the images of terms -/

section Images

variable {R : Relations} {program : List Clause} {moves seeded top : List ℕ}

/-- **The rules of a composed run that take nothing**: the seed of a seeded relation, the start of a hosted clause that
asks, or a rule of the demand transformation. -/
theorem quiet_cases {ρ : RuleWithCondition ℕ Tm} (inRules : ρ ∈ composedRules program seeded top)
    (takes : ρ.rule.body.take = []) :
    (∃ relation ∈ seeded, ρ = seedRule relation) ∨
      (∃ index ∈ top, ∃ c, program[index]? = some c ∧ conditionsOf c.body = none ∧ ρ = startRule index c) ∨
        ρ ∈ demandRules program := by
  rcases List.mem_append.mp inRules with hosted | inRun
  · obtain ⟨index, inTop, c, found, inTopRules⟩ := mem_hostedRules hosted
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        simp [directRule] at takes
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · exact .inr (.inl ⟨index, inTop, c, found, asks, rfl⟩)
        · simp [finishRule] at takes
  · simp only [runRules, List.mem_append, List.mem_map] at inRun
    rcases inRun with (⟨relation, inSeeded, rfl⟩ | ⟨relation, -, rfl⟩) | inDemand
    · exact .inl ⟨relation, inSeeded, rfl⟩
    · simp [commitRule] at takes
    · exact .inr (.inr inDemand)

/-- **A firing that takes keeps every atom but the current atom it makes**: a direct firing, a finish and a commit each
take one current atom and make one. -/
theorem taking_kept {ρ : RuleWithCondition ℕ Tm} (inRules : ρ ∈ composedRules program seeded top)
    (takes : ρ.rule.body.take ≠ []) {bag next : Multiset Expr} (fired : RelationStep R ρ bag next) :
    ∀ a ∈ next, a ∈ bag ∨ ∃ y, a = current y := by
  have kept : ∀ (z w : Expr) (rest : Multiset Expr) (a : Expr), a ∈ current w ::ₘ rest →
      a ∈ current z ::ₘ rest ∨ ∃ y, a = current y := fun _ w _ _ inside =>
    (Multiset.mem_cons.mp inside).elim (fun same => .inr ⟨w, same⟩) fun inRest => .inl (Multiset.mem_cons_of_mem inRest)
  rcases List.mem_append.mp inRules with hosted | inRun
  · obtain ⟨index, -, c, -, inTopRules⟩ := mem_hostedRules hosted
    cases asks : conditionsOf c.body with
    | some conditions =>
        simp only [topRules, asks, List.mem_singleton] at inTopRules
        subst inTopRules
        obtain ⟨θ, rest, rfl, -, rfl⟩ := directRule_fired fired
        exact kept _ _ rest
    | none =>
        simp only [topRules, asks, List.mem_cons, List.not_mem_nil, or_false] at inTopRules
        rcases inTopRules with rfl | rfl
        · exact absurd rfl takes
        · obtain ⟨θ, rest, rfl, -, rfl⟩ := finishRule_fired fired
          exact kept _ _ rest
  · simp only [runRules, List.mem_append, List.mem_map] at inRun
    rcases inRun with (⟨relation, -, rfl⟩ | ⟨relation, -, rfl⟩) | inDemand
    · exact absurd rfl takes
    · obtain ⟨θ, rest, rfl, -, rfl⟩ := commitRule_fired fired
      exact kept _ _ rest
    · exact absurd (DemandSaturation.demand_readOnly (program := program) _ inDemand) takes

/-- **A closure of atoms that state what they say states what it says.** -/
theorem closure_sound {S : Finset Expr} (sound : ∀ a ∈ S, RowSound R program a) :
    ∀ a ∈ closure R (composedRules program seeded top) S, RowSound R program a := by
  have within : closure R (composedRules program seeded top) S ⊆ {a | RowSound R program a} := by
    refine closure_le (fun a inside => sound a (Finset.mem_coe.mp inside)) fun g enabled a made => ?_
    rcases quiet_cases g.member g.takesNothing with ⟨relation, -, isSeed⟩ | ⟨index, -, c, found, -, isStart⟩ |
      inDemand
    · obtain ⟨ρ, member, takes, θ, equations, conditions⟩ := g
      subst isSeed
      have same : a = demand relation (θ 0) := by
        simpa [consequence, seedRule, readRule] using made
      rw [same]
      exact rowSound_demand _ _
    · obtain ⟨ρ, member, takes, θ, equations, conditions⟩ := g
      subst isStart
      have same : a = supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) := by
        simpa [consequence, startRule, readRule] using made
      rw [same]
      exact (started_sound found θ).1
    · obtain ⟨added, same, addedSound⟩ := fired_sound inDemand
        (fun row inside => enabled (Finset.mem_coe.mpr (Finset.mem_val.mp inside)))
        (ground_fired g (Finset.Subset.refl _))
      have madeIs : g.made = added := add_right_cancel same
      have inMade : a ∈ g.made := by
        rw [← DemandSaturation.made_toFinset] at made
        exact Multiset.mem_toFinset.mp made
      rw [madeIs] at inMade
      exact (addedSound a inMade).1
  exact fun a inside => within inside

/-- **A closure that holds a demand holds its answers**: every answer the least model derives to the demand. -/
theorem answer_mem_closure {S : Finset Expr} {relation : ℕ} {x y : Expr}
    (demanded : demand relation x ∈ closure R (composedRules program seeded top) S)
    (derived : Derives R program relation x y) :
    answer relation x y ∈ closure R (composedRules program seeded top) S := by
  have holds : answer relation x y ∈ closure R (demandRules program) ({demand relation x} : Multiset Expr).toFinset :=
    (DemandSaturation.answer_mem_closure_iff (fun row inside => by
      rw [Multiset.mem_singleton.mp inside]
      exact rowSound_demand _ _) (Multiset.mem_singleton_self _)).mpr derived
  rw [Multiset.toFinset_singleton] at holds
  refine closure_le (fun a inside => ?_) (fun g enabled => ?_) holds
  · rw [Finset.coe_singleton, Set.mem_singleton_iff] at inside
    rw [inside]
    exact demanded
  · exact closure_closed ⟨g.rule, run_mem (List.mem_append_right _ g.member), g.takesNothing, g.assignment,
      g.equations, g.conditions⟩ enabled

/-- **An instance whose goals hold passes them in a closure**: a closure that holds an instance of a clause before its
goals holds it after each of its goals that hold. -/
theorem passes_in_closure {S : Finset Expr} {index : ℕ} {c : Clause} (found : program[index]? = some c)
    {θ : ℕ → Expr}
    (started : supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ∈
      closure R (composedRules program seeded top) S) :
    ∀ passed ≤ c.body.length, (∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) →
      supplementary (Nat.pair index passed) (inst θ (valuesTerm (boundAt c passed))) ∈
        closure R (composedRules program seeded top) S
  | 0, _, _ => started
  | passed + 1, within, goals => by
      have inBody : passed < c.body.length := within
      obtain ⟨g, goalFound⟩ : ∃ g, c.body[passed]? = some g := ⟨c.body[passed], List.getElem?_eq_getElem inBody⟩
      have before : ∀ g' ∈ c.body.take passed, goalHolds R (Derives R program) θ g' := fun g' inside =>
        goals g' (by rw [take_succ_goals goalFound]; exact List.mem_append_left _ inside)
      have here : goalHolds R (Derives R program) θ g :=
        goals g (by rw [take_succ_goals goalFound]; exact List.mem_append_right _ (List.mem_singleton_self _))
      have previous := passes_in_closure found started passed (Nat.le_of_lt inBody) before
      have reads : ∀ a ∈ [supplementaryRow index passed (valuesTerm (boundAt c passed))].map (inst θ),
          a ∈ closure R (composedRules program seeded top) S := by
        intro a inside
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at inside
        rw [inside, inst_supplementaryRow]
        exact previous
      cases g with
      | query condition =>
          exact mem_closure_of_reads ⟨_, run_mem (List.mem_append_right _
              (goalRules_mem found goalFound (List.mem_singleton_self _))), rfl, θ,
            by simp [readRule, equationsOf], fun k inside => by
              rw [show k = condition from List.mem_singleton.mp inside]
              exact here⟩ reads (by simp [readRule])
      | ask relation input output =>
          have demanded : demand relation (inst θ input) ∈ closure R (composedRules program seeded top) S :=
            mem_closure_of_reads ⟨_, run_mem (List.mem_append_right _
                (goalRules_mem found goalFound List.mem_cons_self)), rfl, θ, by simp [readRule, equationsOf],
              by simp [readRule]⟩ reads (by simp [readRule])
          have answered := answer_mem_closure demanded here
          exact mem_closure_of_reads ⟨_, run_mem (List.mem_append_right _
              (goalRules_mem found goalFound (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), rfl, θ,
            by simp [readRule, equationsOf], by simp [readRule]⟩
            (fun a inside => by
              simp only [readRule, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
                at inside
              rcases inside with rfl | rfl
              · exact previous
              · exact answered)
            (by simp [readRule])

/-- **The closures at the images of terms are closed together**: an instance of a rule that takes nothing whose reads
lie in the closures at the images of some terms makes atoms of those closures. Every such rule but one reads one atom.
The rule that passes a question with its answer reads an instance and an answer; the closure that holds the instance
demands the question, so it holds every derived answer to it, and the answer read is one. -/
theorem closures_closed {Z : Expr → Prop} (g : Ground R (composedRules program seeded top))
    (enabled : ((consequence R (composedRules program seeded top) g).read : Set Expr) ⊆
      {a | ∃ z, Z z ∧ a ∈ closure R (composedRules program seeded top) {current z}}) :
    ((consequence R (composedRules program seeded top) g).made : Set Expr) ⊆
      {a | ∃ z, Z z ∧ a ∈ closure R (composedRules program seeded top) {current z}} := by
  suffices one : ∃ z, Z z ∧ ((consequence R (composedRules program seeded top) g).read : Set Expr) ⊆
      closure R (composedRules program seeded top) {current z} by
    obtain ⟨z, inZ, reads⟩ := one
    exact fun a made => ⟨z, inZ, closure_closed g reads made⟩
  obtain ⟨ρ, member, takes, θ, equations, conditions⟩ := g
  have single : ∀ q, ρ.rule.body.read = [q] → ∃ z, Z z ∧
      ((consequence R (composedRules program seeded top) ⟨ρ, member, takes, θ, equations, conditions⟩).read :
        Set Expr) ⊆ closure R (composedRules program seeded top) {current z} := by
    intro q readIs
    have only : (consequence R (composedRules program seeded top)
        ⟨ρ, member, takes, θ, equations, conditions⟩).read = {inst θ q} := by
      simp [consequence, readIs]
    have inRead : inst θ q ∈ ((consequence R (composedRules program seeded top)
        ⟨ρ, member, takes, θ, equations, conditions⟩).read : Set Expr) := by
      rw [only]
      exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
    obtain ⟨z, inZ, inClosure⟩ := enabled inRead
    refine ⟨z, inZ, fun a inside => ?_⟩
    rw [only, Finset.coe_singleton, Set.mem_singleton_iff] at inside
    rw [inside]
    exact inClosure
  rcases quiet_cases member takes with ⟨relation, -, rfl⟩ | ⟨index, -, c, -, -, rfl⟩ | inDemand
  · exact single _ rfl
  · exact single _ rfl
  · obtain ⟨index, c, found, rfl | rfl | ⟨passed, goal, goalFound, inGoal⟩⟩ := mem_demandRules inDemand
    · exact single _ rfl
    · exact single _ rfl
    · cases goal with
      | query condition =>
          rw [goalRules, List.mem_singleton] at inGoal
          subst inGoal
          exact single _ rfl
      | ask relation input output =>
          simp only [goalRules, List.mem_cons, List.not_mem_nil, or_false] at inGoal
          rcases inGoal with rfl | rfl
          · exact single _ rfl
          · have instanceRead : supplementary (Nat.pair index passed) (inst θ (valuesTerm (boundAt c passed))) ∈
                ((consequence R (composedRules program seeded top)
                  ⟨_, member, takes, θ, equations, conditions⟩).read : Set Expr) := by
              simp [consequence, readRule]
            have answerRead : answer relation (inst θ input) (inst θ output) ∈
                ((consequence R (composedRules program seeded top)
                  ⟨_, member, takes, θ, equations, conditions⟩).read : Set Expr) := by
              simp [consequence, readRule]
            obtain ⟨z, inZ, instanceIn⟩ := enabled instanceRead
            obtain ⟨w, -, answerIn⟩ := enabled answerRead
            have derived : Derives R program relation (inst θ input) (inst θ output) :=
              (closure_sound (fun a inside => by
                rw [Finset.mem_singleton.mp inside]
                exact rowSound_current _) _ answerIn).1 relation _ _ rfl
            have demanded : demand relation (inst θ input) ∈
                closure R (composedRules program seeded top) {current z} :=
              mem_closure_of_reads ⟨_, run_mem (List.mem_append_right _
                  (goalRules_mem found goalFound List.mem_cons_self)), rfl, θ,
                by simp [readRule, equationsOf], by simp [readRule]⟩
                (fun a inside => by
                  simp only [readRule, List.map_cons, List.map_nil, List.mem_singleton] at inside
                  rw [inside, inst_supplementaryRow]
                  exact instanceIn)
                (by simp [readRule])
            refine ⟨z, inZ, fun a inside => ?_⟩
            simp [consequence, readRule] at inside
            rcases inside with rfl | rfl
            · exact instanceIn
            · exact answer_mem_closure demanded derived

variable (R) in
/-- **A set within the closures at the images of terms**: each of its atoms is in the closure, under the rules that
take nothing, of the image of a term of `terms`. -/
def WithinClosures (rules : List (RuleWithCondition ℕ Tm)) (terms : Expr → Prop) (S : Finset Expr) : Prop :=
  ∀ a ∈ S, ∃ z, terms z ∧ a ∈ closure R rules {current z}

/-- The image of a term of `terms` lies within the closures at the images of `terms`. -/
theorem within_image {rules : List (RuleWithCondition ℕ Tm)} {terms : Expr → Prop} {x : Expr} (inTerms : terms x) :
    WithinClosures R rules terms {current x} := by
  intro a inside
  rw [Finset.mem_singleton.mp inside]
  exact ⟨x, inTerms, subset_closure _ (Finset.mem_singleton_self _)⟩

end Images

/-! ## The composed run on the set store -/

section Run

variable {R : Relations} {program : List Clause} {moves seeded top : List ℕ}

/-- **From a closed set at a term, every move is one firing that takes**: a set at a term that holds every atom the
rules that take nothing make from it has, for each move of its term, a firing to a set at the moved term. A seeded move
commits an answer of the relation; a hosted clause that asks nothing fires directly, and one that asks finishes its
instance. -/
theorem closed_fires (covers : Covers R program moves seeded top) {x y : Expr} {T : Finset Expr}
    (atT : AtSet R program x T)
    (closedT : ∀ g : Ground R (composedRules program seeded top),
      (consequence R (composedRules program seeded top) g).read ⊆ T →
        (consequence R (composedRules program seeded top) g).made ⊆ T)
    (moved : Moves R program moves x y) :
    ∃ T', SetStep R {ρ | ρ ∈ composedRules program seeded top} T T' ∧ AtSet R program y T' := by
  have demandsIn : ∀ a ∈ closure R (demandRules program) T, a ∈ T := by
    intro a inside
    have inComposed := closure_mono_rules (rules' := composedRules program seeded top)
      (fun ρ inside => run_mem (seeded := seeded) (top := top) (by
        simp only [runRules]
        exact List.mem_append_right _ inside)) T inside
    rw [closure_of_closed closedT] at inComposed
    exact inComposed
  obtain ⟨rest, TIs, quiet, sound⟩ := atT
  have soundRest : ∀ row ∈ rest, RowSound R program row :=
    fun row inside => sound row (by rw [TIs]; exact Multiset.mem_cons_of_mem inside)
  have inRest : ∀ {a : Expr}, a ∈ T → (∀ z, a ≠ current z) → a ∈ rest := by
    intro a inside notCurrent
    have inVal : a ∈ T.val := inside
    rw [TIs] at inVal
    rcases Multiset.mem_cons.mp inVal with same | inside'
    · exact absurd same (notCurrent x)
    · exact inside'
  have arrive : ∀ {z : Expr}, AtSet R program z (current z ::ₘ rest).toFinset :=
    atSet_toFinset (atRow_cons quiet soundRest)
  obtain ⟨relation, inMoves, derived⟩ := moved
  rcases covers.complete relation inMoves with isSeeded | hosted
  · have seedIn : seedRule relation ∈ composedRules program seeded top :=
      run_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨relation, isSeeded, rfl⟩)))
    have commitIn : commitRule relation ∈ composedRules program seeded top :=
      run_mem (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨relation, isSeeded, rfl⟩)))
    have currentIn : current x ∈ T := by
      show current x ∈ T.val
      rw [TIs]
      exact Multiset.mem_cons_self _ _
    have demanded : demand relation x ∈ T :=
      closedT ⟨seedRule relation, seedIn, rfl, fun _ => x, by simp [seedRule, readRule, equationsOf],
        by simp [seedRule, readRule]⟩
        (fun a inRead => by
          simp [consequence, seedRule, readRule] at inRead
          rw [inRead]
          exact currentIn)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_singleton_self _, rfl⟩))
    have answered : answer relation x y ∈ T := by
      have holds := (DemandSaturation.answer_mem_closure_iff (bag := T.val) sound demanded).mpr derived
      rw [Finset.val_toFinset] at holds
      exact demandsIn _ holds
    refine ⟨_, ⟨commitRule relation, commitIn, current y ::ₘ rest, ?_, rfl, fun none => ?_⟩, arrive⟩
    · rw [TIs]
      exact commitRule_fires (θ := fun n => if n = 0 then x else y)
        (by simpa using inRest answered (fun z => answer_ne_current _ _ _ _))
    · simp [commitRule] at none
  · obtain ⟨index, inTop, c, found, θ, rfl, rfl, goals⟩ := hosted x y derived
    cases asks : conditionsOf c.body with
    | some conditions =>
        refine ⟨_, ⟨directRule c conditions, direct_mem inTop found asks, _, ?_, rfl, fun none => ?_⟩, arrive⟩
        · rw [TIs]
          exact directRule_fires (conditions_hold asks goals)
        · simp [directRule] at none
    | none =>
        have currentIn : current (inst θ c.input) ∈ T := by
          show _ ∈ T.val
          rw [TIs]
          exact Multiset.mem_cons_self _ _
        have started : supplementary (Nat.pair index 0) (inst θ (valuesTerm (boundAt c 0))) ∈ T :=
          closedT ⟨startRule index c, start_mem inTop found asks, rfl, θ,
            by simp [startRule, readRule, equationsOf], by simp [startRule, readRule]⟩
            (fun a inRead => by
              simp [consequence, startRule, readRule] at inRead
              rw [inRead]
              exact currentIn)
            (by simp [consequence, startRule, readRule])
        obtain ⟨later, passing, finished⟩ :=
          passes_reachable (R := R) found goals (bag := T.val) started c.body.length le_rfl
        have finishedIn : supplementary (Nat.pair index c.body.length)
            (inst θ (valuesTerm (boundAt c c.body.length))) ∈ T := by
          have inClosure := (DemandSaturation.mem_closure_iff (DemandSaturation.demand_readOnly (program := program))
            (R := R)).mpr ⟨later, passing, finished⟩
          rw [Finset.val_toFinset] at inClosure
          exact demandsIn _ inClosure
        refine ⟨_, ⟨finishRule index c, finish_mem inTop found asks, _, ?_, rfl, fun none => ?_⟩, arrive⟩
        · rw [TIs]
          exact finishRule_fires (inRest finishedIn (fun z => supplementary_ne_current _ _ _))
        · simp [finishRule] at none

variable (R) in
/-- **The rules saturate at the terms of `terms`**: the least closure of the image of every term of `terms` under the
rules that take nothing is finite. -/
def Saturates (terms : Expr → Prop) (rules : List (RuleWithCondition ℕ Tm)) : Prop :=
  ∀ x, terms x → (closure R rules {current x}).Finite

/-- **A set within the closures at the images of terms where the rules saturate has a finite closure**: its closure
lies in the closures at the images of finitely many terms, one for each of its atoms. -/
theorem closure_finite {terms : Expr → Prop} (saturates : Saturates R terms (composedRules program seeded top))
    {S : Finset Expr} (within : WithinClosures R (composedRules program seeded top) terms S) :
    (closure R (composedRules program seeded top) S).Finite := by
  classical
  choose! pick inTerms holds using within
  have covered : closure R (composedRules program seeded top) S ⊆
      {a | ∃ z, z ∈ S.image pick ∧ a ∈ closure R (composedRules program seeded top) {current z}} :=
    closure_le (fun a inside => ⟨pick a, Finset.mem_image_of_mem pick (Finset.mem_coe.mp inside),
      holds a (Finset.mem_coe.mp inside)⟩) fun g enabled => closures_closed g enabled
  have finite :
      {a | ∃ z, z ∈ S.image pick ∧ a ∈ closure R (composedRules program seeded top) {current z}}.Finite := by
    refine ((S.image pick).finite_toSet.biUnion
      (t := fun z => closure R (composedRules program seeded top) {current z}) fun z inside => ?_).subset
        fun a inside => ?_
    · obtain ⟨b, inS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp inside)
      exact saturates _ (inTerms b inS)
    · obtain ⟨z, inImage, inClosure⟩ := inside
      exact Set.mem_biUnion (Finset.mem_coe.mpr inImage) inClosure
  exact finite.subset covered

/-- **Every firing keeps a set within the closures at the images of terms closed under moves**: a firing that takes
nothing makes atoms of those closures, and a firing that takes makes the image of the moved term. -/
theorem within_step (covers : Covers R program moves seeded top) {terms : Expr → Prop}
    (closedTerms : ∀ x y, terms x → Moves R program moves x y → terms y) {x : Expr} (inTerms : terms x)
    {S S' : Finset Expr} (at_ : AtSet R program x S)
    (within : WithinClosures R (composedRules program seeded top) terms S)
    (stepped : SetStep R {ρ | ρ ∈ composedRules program seeded top} S S') :
    WithinClosures R (composedRules program seeded top) terms S' := by
  obtain ⟨ρ, inRules, next, fired, rfl, -⟩ := stepped
  by_cases takes : ρ.rule.body.take = []
  · obtain ⟨g, enabled, rfl⟩ := quiet_fired inRules takes fired
    intro a inside
    rw [fired_toFinset] at inside
    rcases Finset.mem_union.mp inside with inS | made
    · exact within a inS
    · exact closures_closed g (fun b inRead => within b (enabled inRead)) made
  · obtain ⟨y, moved, atY⟩ := taking_moves covers at_ inRules takes fired
    intro a inside
    rcases taking_kept inRules takes fired a (Multiset.mem_toFinset.mp inside) with inBag | ⟨z, rfl⟩
    · exact within _ inBag
    · have same : z = y := current_eq atY (Multiset.mem_toFinset.mp inside)
      rw [same]
      exact ⟨y, closedTerms x y inTerms moved, subset_closure _ (Finset.mem_singleton_self _)⟩

/-- **A set at a term saturates by silent firings**: firings that take nothing reach the closure of the set, each one
silent and each keeping the set within the closures at the images of terms. -/
theorem saturate {terms : Expr → Prop} (covers : Covers R program moves seeded top)
    (saturates : Saturates R terms (composedRules program seeded top)) {x : Expr} (inTerms : terms x)
    {S : Finset Expr} (at_ : AtSet R program x S)
    (within : WithinClosures R (composedRules program seeded top) terms S) :
    ∃ T : Finset Expr,
      Relation.ReflTransGen (SilentStep (setEvaluation R {ρ | ρ ∈ composedRules program seeded top})
        (fun z U => terms z ∧ AtSet R program z U ∧ WithinClosures R (composedRules program seeded top) terms U)
        (fun _ => lacking R (composedRules program seeded top)) x) S T ∧
      AtSet R program x T ∧ WithinClosures R (composedRules program seeded top) terms T ∧
        (T : Set Expr) = closure R (composedRules program seeded top) S := by
  obtain ⟨T, run, terminal⟩ :=
    (SetStoreClosure.exists_terminal_iff_finite _ S).mpr (closure_finite saturates within)
  have lifted : ∀ {T : Finset Expr},
      Relation.ReflTransGen (SetStoreClosure.Step (consequence R (composedRules program seeded top))) S T →
      Relation.ReflTransGen (SilentStep (setEvaluation R {ρ | ρ ∈ composedRules program seeded top})
        (fun z U => terms z ∧ AtSet R program z U ∧ WithinClosures R (composedRules program seeded top) terms U)
        (fun _ => lacking R (composedRules program seeded top)) x) S T ∧
        AtSet R program x T ∧ WithinClosures R (composedRules program seeded top) terms T := by
    intro T path
    induction path with
    | refl => exact ⟨.refl, at_, within⟩
    | @tail b c _ step reached =>
        obtain ⟨path, atB, withinB⟩ := reached
        obtain ⟨g, enabled, result, progress⟩ := step
        have fired := ground_fired g enabled
        have resultIs : c = (g.made + b.val).toFinset := by
          rw [result, fired_toFinset]
          simp [SetStore.update]
        have withinC : WithinClosures R (composedRules program seeded top) terms c := by
          intro a inside
          rw [resultIs, fired_toFinset] at inside
          rcases Finset.mem_union.mp inside with inB | made
          · exact withinB a inB
          · exact closures_closed g (fun b' inRead => withinB b' (enabled inRead)) made
        obtain ⟨atNext, lower⟩ := quiet_silent covers atB (closure_finite saturates withinB) g.member
          g.takesNothing fired resultIs progress
        exact ⟨path.tail ⟨⟨g.rule, g.member, _, fired, resultIs, fun _ => progress⟩, ⟨inTerms, atNext, withinC⟩,
          lower⟩, atNext, withinC⟩
  obtain ⟨path, atT, withinT⟩ := lifted run
  exact ⟨T, path, atT, withinT, SetStoreClosure.terminal_eq_closure _ S run terminal⟩

variable (R program) in
/-- **The composed run on the set store is a weak correspondence** at the terms of a set closed under moves where the
rules saturate. A set is related to the term of its one current atom when every atom states what it says and lies in
the closure of the image of a term. A firing that takes nothing is silent and lowers the atoms of the closure the set
lacks; a firing that takes is one move; every move is a saturation followed by one firing that takes. -/
noncomputable def setWeak {terms : Expr → Prop} (covers : Covers R program moves seeded top)
    (closedTerms : ∀ x y, terms x → Moves R program moves x y → terms y)
    (saturates : Saturates R terms (composedRules program seeded top)) :
    WeakCorrespondence (equalityGSLT Expr (Moves R program moves))
      (setEvaluation R {ρ | ρ ∈ composedRules program seeded top}) where
  related x S := terms x ∧ AtSet R program x S ∧ WithinClosures R (composedRules program seeded top) terms S
  shows x S := terms x ∧ AtSet R program x S ∧ WithinClosures R (composedRules program seeded top) terms S
  shows_unique first second := atSet_unique first.2.1 second.2.1
  potential _ := lacking R (composedRules program seeded top)
  readStep := by
    rintro x S S' ⟨inTerms, at_, within⟩ stepped
    have within' := within_step covers closedTerms inTerms at_ within stepped
    obtain ⟨ρ, inRules, next, fired, result, progress⟩ := stepped
    by_cases takes : ρ.rule.body.take = []
    · obtain ⟨atNext, lower⟩ :=
        quiet_silent covers at_ (closure_finite saturates within) inRules takes fired result (progress takes)
      exact .inl ⟨⟨inTerms, atNext, within'⟩, lower⟩
    · obtain ⟨y, moved, atY⟩ := taking_moves covers at_ inRules takes fired
      have atY' : AtSet R program y S' := result ▸ atSet_toFinset atY
      exact .inr ⟨y, moved, ⟨closedTerms x y inTerms moved, atY', within'⟩,
        ⟨closedTerms x y inTerms moved, atY', within'⟩⟩
  forward := by
    rintro x y S ⟨inTerms, at_, within⟩ moved
    obtain ⟨T, path, atT, withinT, closureT⟩ := saturate covers saturates inTerms at_ within
    have closedT : ∀ g : Ground R (composedRules program seeded top), (consequence R _ g).read ⊆ T →
        (consequence R _ g).made ⊆ T := by
      intro g enabled made inside
      have inClosure := closure_closed g (fun a inRead => closureT ▸ Finset.mem_coe.mpr (enabled inRead))
        (Finset.mem_coe.mpr inside)
      rw [← closureT] at inClosure
      exact inClosure
    obtain ⟨T', stepped, atT'⟩ := closed_fires covers atT closedT moved
    have withinT' := within_step covers closedTerms inTerms atT withinT stepped
    exact ⟨T, T', path, stepped, ⟨closedTerms x y inTerms moved, atT', withinT'⟩,
      ⟨closedTerms x y inTerms moved, atT', withinT'⟩⟩

end Run

/-! ## What the correspondence gives -/

section Consequences

variable {R : Relations} {program : List Clause} {moves seeded top : List ℕ}

/-- **Every firing keeps a set at its term or moves it**, whatever the closures. -/
theorem setStep_at (covers : Covers R program moves seeded top) {x : Expr} {S S' : Finset Expr}
    (at_ : AtSet R program x S) (stepped : SetStep R {ρ | ρ ∈ composedRules program seeded top} S S') :
    AtSet R program x S' ∨ ∃ y, Moves R program moves x y ∧ AtSet R program y S' := by
  obtain ⟨ρ, inRules, next, fired, rfl, -⟩ := stepped
  by_cases takes : ρ.rule.body.take = []
  · exact .inl (atSet_toFinset (quiet_keeps covers at_ inRules takes fired))
  · obtain ⟨y, moved, atY⟩ := taking_moves covers at_ inRules takes fired
    exact .inr ⟨y, moved, atSet_toFinset atY⟩

/-- **Runs follow moves**: a set reached from a set at a term is at a term that the moves reach. -/
theorem reached_moves (covers : Covers R program moves seeded top) {x : Expr} {S S' : Finset Expr}
    (at_ : AtSet R program x S)
    (run : Relation.ReflTransGen (SetStep R {ρ | ρ ∈ composedRules program seeded top}) S S') :
    ∃ z, Relation.ReflTransGen (Moves R program moves) x z ∧ AtSet R program z S' := by
  induction run with
  | refl => exact ⟨x, .refl, at_⟩
  | tail _ stepped reached =>
      obtain ⟨z, moved, atZ⟩ := reached
      rcases setStep_at covers atZ stepped with atNext | ⟨w, step, atW⟩
      · exact ⟨z, moved, atNext⟩
      · exact ⟨w, moved.tail step, atW⟩

/-- **Runs stop**: from a set at a term of `terms` with no infinite run, within the closures at the images of `terms`,
every run of the set store stops. -/
theorem runs_stop {terms : Expr → Prop} (covers : Covers R program moves seeded top)
    (closedTerms : ∀ x y, terms x → Moves R program moves x y → terms y)
    (saturates : Saturates R terms (composedRules program seeded top)) {x : Expr} (inTerms : terms x)
    (finiteRuns : Acc (fun after before => Moves R program moves before after) x) {S : Finset Expr}
    (at_ : AtSet R program x S) (within : WithinClosures R (composedRules program seeded top) terms S) :
    Acc (fun next state => SetStep R {ρ | ρ ∈ composedRules program seeded top} state next) S :=
  (setWeak R program covers closedTerms saturates).acc_of_acc finiteRuns ⟨inTerms, at_, within⟩

/-- **A set at a term with no firing is at a normal form**, with no hypothesis on closures: a set with no firing holds
its closure, and from there every move is one firing. -/
theorem terminal_normal (covers : Covers R program moves seeded top) {x : Expr} {S : Finset Expr}
    (at_ : AtSet R program x S) (terminal : ∀ S', ¬ SetStep R {ρ | ρ ∈ composedRules program seeded top} S S')
    (y : Expr) :
    ¬ Moves R program moves x y := by
  intro moved
  obtain ⟨S', stepped, -⟩ := closed_fires covers at_ (closed_of_terminal terminal) moved
  exact terminal _ stepped

/-- **A set at a term with no firing holds the least model's answers to its demands.** -/
theorem terminal_answers {x : Expr} {S : Finset Expr} (at_ : AtSet R program x S)
    (terminal : ∀ S', ¬ SetStep R {ρ | ρ ∈ composedRules program seeded top} S S') {relation : ℕ} {z : Expr}
    (demanded : demand relation z ∈ S) {w : Expr} : answer relation z w ∈ S ↔ Derives R program relation z w := by
  obtain ⟨rest, -, -, sound⟩ := at_
  constructor
  · intro inside
    exact (sound _ inside).1 relation z w rfl
  · intro derived
    have holds := (DemandSaturation.answer_mem_closure_iff (bag := S.val) sound demanded).mpr derived
    rw [Finset.val_toFinset] at holds
    have inComposed := closure_mono_rules (rules' := composedRules program seeded top)
      (fun ρ inside => run_mem (seeded := seeded) (top := top) (by
        simp only [runRules]
        exact List.mem_append_right _ inside)) S holds
    rw [closure_of_closed (closed_of_terminal terminal)] at inComposed
    exact inComposed

end Consequences

/-! ## The hypothesis is necessary -/

section Necessary

variable {R : Relations} {rules : List (RuleWithCondition ℕ Tm)}

/-- **From a set whose closure is infinite, the set store runs for ever**: no set between it and its closure is
closed, so some instance always adds an atom. -/
theorem diverges {S : Finset Expr} (infinite : (closure R rules S).Infinite) :
    ∃ run : ℕ → Finset Expr, run 0 = S ∧ ∀ n, SetStep R {ρ | ρ ∈ rules} (run n) (run (n + 1)) := by
  classical
  have next : ∀ T : Finset Expr, S ⊆ T → (T : Set Expr) ⊆ closure R rules S →
      ∃ T', SetStep R {ρ | ρ ∈ rules} T T' ∧ S ⊆ T' ∧ (T' : Set Expr) ⊆ closure R rules S := by
    intro T sub inside
    have notClosed : ¬ ∀ g : Ground R rules, (consequence R rules g).read ⊆ T → (consequence R rules g).made ⊆ T := by
      intro closed
      apply infinite
      exact T.finite_toSet.subset (closure_le (fun _ member => Finset.mem_coe.mpr (sub member))
        fun g enabled _ made => closed g (Finset.coe_subset.mp enabled) made)
    obtain ⟨g, opened⟩ := not_forall.mp notClosed
    obtain ⟨enabled, outside⟩ := not_imp.mp opened
    refine ⟨T ∪ (consequence R rules g).made,
      ground_step g enabled (fun same => outside (same ▸ Finset.subset_union_right)),
      sub.trans Finset.subset_union_left, ?_⟩
    rw [Finset.coe_union]
    exact Set.union_subset inside (closure_closed g fun _ inRead => inside (enabled inRead))
  let Stage := {T : Finset Expr // S ⊆ T ∧ (T : Set Expr) ⊆ closure R rules S}
  let advance : Stage → Stage := fun T =>
    ⟨Classical.choose (next T.1 T.2.1 T.2.2), (Classical.choose_spec (next T.1 T.2.1 T.2.2)).2⟩
  let stages : ℕ → Stage := fun n => advance^[n] ⟨S, subset_rfl, subset_closure S⟩
  refine ⟨fun n => (stages n).1, rfl, fun n => ?_⟩
  show SetStep R {ρ | ρ ∈ rules} (stages n).1 (stages (n + 1)).1
  have succ : stages (n + 1) = advance (stages n) := Function.iterate_succ_apply' advance n _
  rw [succ]
  exact (Classical.choose_spec (next (stages n).1 (stages n).2.1 (stages n).2.2)).1

/-- **A finite closure is necessary**: a weak correspondence into the set store relates a source term with no infinite
run only to sets whose closure is finite. -/
theorem finite_of_weak {source : GSLT} (C : WeakCorrespondence source (setEvaluation R {ρ | ρ ∈ rules}))
    {a : source.Term}
    (accessible : Acc (fun after before => source.Step before after) a) {S : Finset Expr} (related : C.related a S) :
    (closure R rules S).Finite := by
  by_contra infinite
  obtain ⟨run, starts, steps⟩ := diverges infinite
  obtain ⟨sourceRun, sourceStarts, sourceSteps⟩ := C.infinite_run_reflected related run starts steps
  exact not_acc_iff_exists_descending_chain.mpr ⟨sourceRun, sourceStarts, sourceSteps⟩ accessible

/-- **The finite closures are necessary on the set-store step too**: a weak correspondence into the set-store step, at
the point where a firing that takes an atom and whose result is the state is a step, relates a source term with no
infinite run only to the encodings of sets whose closure is finite. -/
theorem finite_of_setStoreWeak (noCollect : ∀ ρ ∈ rules, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ rules, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ rules, ρ.RangeRestrictedWith)
    {source : GSLT} (C : WeakCorrespondence source (setStoreSystem R {ρ | ρ ∈ rules} .taking)) {a : source.Term}
    (accessible : Acc (fun after before => source.Step before after) a) {S : Finset Expr}
    (related : C.related a (S.image toTerm)) : (closure R rules S).Finite := by
  by_contra infinite
  obtain ⟨run, starts, steps⟩ := diverges infinite
  obtain ⟨sourceRun, sourceStarts, sourceSteps⟩ := C.infinite_run_reflected related (fun n => (run n).image toTerm)
    (congrArg (fun T : Finset Expr => T.image toTerm) starts)
    (fun n => (disciplinedStepWith_taking_iff noCollect guards restricted).mpr ⟨_, steps n, rfl⟩)
  exact not_acc_iff_exists_descending_chain.mpr ⟨sourceRun, sourceStarts, sourceSteps⟩ accessible

/-- **The composed run hosts terms with no infinite run at their images exactly when the rules saturate there**: the
correspondence `setWeak` relates every term to its image, and every weak correspondence that does needs a finite
closure at each image (`finite_of_weak`). -/
theorem hosted_iff_saturates {program : List Clause} {moves seeded top : List ℕ}
    (covers : Covers R program moves seeded top) {terms : Expr → Prop}
    (closedTerms : ∀ x y, terms x → Moves R program moves x y → terms y)
    (finiteRuns : ∀ x, terms x → Acc (fun after before => Moves R program moves before after) x) :
    (∃ C : WeakCorrespondence (equalityGSLT Expr (Moves R program moves))
        (setEvaluation R {ρ | ρ ∈ composedRules program seeded top}),
        ∀ x, terms x → C.related x ({current x} : Finset Expr)) ↔
      Saturates R terms (composedRules program seeded top) := by
  constructor
  · rintro ⟨C, images⟩ x inTerms
    exact finite_of_weak C (finiteRuns x inTerms) (images x inTerms)
  · intro saturates
    exact ⟨setWeak R program covers closedTerms saturates, fun x inTerms =>
      ⟨inTerms, atSet_single x, within_image inTerms⟩⟩

end Necessary

/-! ## Compiled presentations -/

section Sorted

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open DemandRules (premiseRelations)
open QueryPremises (DataRows)
open TypedEquations (ObjectMove)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Compiler (perRuleProgram hostedIndices perRuleRules perRule_covers
  perRule_moves perRule_moded)

variable {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
  {policy : ApplicationPolicy} {out : ModuleProgram.Output type}

/-- **Every accepted presentation whose rules saturate at the images of its sorted terms is hosted by its run rule by
rule on the set store**, in every context with no variable of a collection type. A set is related to a term exactly
when it is at the term at its place (its one current atom is the term, and every atom states what it says) and each of
its atoms lies in the closure of the image of a sorted term. -/
theorem compileAt_perRule_set (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (saturates : Saturates (premiseRelations env out.entry.language.eraseBinderMetadata)
      (fun x => ∃ s : ObjectTerm out.entry.language.eraseBinderMetadata bound type,
        x = EquationRules.placeRow bound type s.1)
      (perRuleRules out.entry.language.eraseBinderMetadata out.clauses)) :
    ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
          (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
        (setEvaluation (premiseRelations env out.entry.language.eraseBinderMetadata)
          {ρ | ρ ∈ perRuleRules out.entry.language.eraseBinderMetadata out.clauses}),
      ∀ s S, C.related s S ↔ AtSet (premiseRelations env out.entry.language.eraseBinderMetadata)
          (perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) (EquationRules.placeRow bound type s.1) S ∧
        WithinClosures (premiseRelations env out.entry.language.eraseBinderMetadata)
          (perRuleRules out.entry.language.eraseBinderMetadata out.clauses)
          (fun x => ∃ s : ObjectTerm out.entry.language.eraseBinderMetadata bound type,
            x = EquationRules.placeRow bound type s.1) S := by
  have computed := ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2
  have injective : Function.Injective fun s : ObjectTerm out.entry.language.eraseBinderMetadata bound type =>
      EquationRules.placeRow bound type s.1 :=
    fun _ _ same => Subtype.ext (EquationRules.placeRow_inj same).2.2
  have movesIff : ∀ (a : ObjectTerm out.entry.language.eraseBinderMetadata bound type) (w : Expr),
      Moves (premiseRelations env out.entry.language.eraseBinderMetadata)
          (perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) EquationRules.moves
          (EquationRules.placeRow bound type a.1) w ↔
        ∃ b : ObjectTerm out.entry.language.eraseBinderMetadata bound type,
          w = EquationRules.placeRow bound type b.1 ∧
            ObjectMove env out.entry.language.eraseBinderMetadata bound type a b :=
    fun a w => (perRule_moves computed).trans (by
      obtain ⟨⟨program, computed', -, runs⟩, -⟩ := ModuleProgram.correct emitted env envRows data
      obtain rfl := Except.ok.inj (computed'.symm.trans computed)
      exact (runs legal).1 a w)
  let C := setWeak (premiseRelations env out.entry.language.eraseBinderMetadata)
    (perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) (perRule_covers computed)
    (fun x y inTerms moved => by
      obtain ⟨s, rfl⟩ := inTerms
      obtain ⟨b, rfl, -⟩ := (movesIff s y).mp moved
      exact ⟨b, rfl⟩)
    saturates
  refine ⟨SourceSemantics.restrictWeak C (fun s => EquationRules.placeRow bound type s.1) injective
      (fun a b => ⟨fun moved => (movesIff a _).mpr ⟨b, rfl, moved⟩, fun moved => by
        obtain ⟨b', same, moved'⟩ := (movesIff a _).mp moved
        obtain rfl := injective same
        exact moved'⟩)
      (fun a y moved => by
        obtain ⟨b, rfl, -⟩ := (movesIff a y).mp moved
        exact ⟨b, rfl⟩), fun s S => ⟨fun related => related.2, fun held => ⟨⟨s, rfl⟩, held⟩⟩⟩

/-- **The same presentations are hosted on the set-store step of their program at one frame**, at the point of the
stuttering axis where a firing that takes an atom and whose result is the state is a step. A state is related to a term
exactly when it holds the encodings of a set related to the term on the set store. -/
theorem compileAt_perRule_setStore (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (saturates : Saturates (premiseRelations env out.entry.language.eraseBinderMetadata)
      (fun x => ∃ s : ObjectTerm out.entry.language.eraseBinderMetadata bound type,
        x = EquationRules.placeRow bound type s.1)
      (perRuleRules out.entry.language.eraseBinderMetadata out.clauses)) :
    ∃ C : WeakCorrespondence
        (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
          (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
        (setStoreSystem (premiseRelations env out.entry.language.eraseBinderMetadata)
          {ρ | ρ ∈ perRuleRules out.entry.language.eraseBinderMetadata out.clauses} .taking),
      ∀ s T, C.related s T ↔ ∃ S, (AtSet (premiseRelations env out.entry.language.eraseBinderMetadata)
          (perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) (EquationRules.placeRow bound type s.1) S ∧
        WithinClosures (premiseRelations env out.entry.language.eraseBinderMetadata)
          (perRuleRules out.entry.language.eraseBinderMetadata out.clauses)
          (fun x => ∃ s : ObjectTerm out.entry.language.eraseBinderMetadata bound type,
            x = EquationRules.placeRow bound type s.1) S) ∧
          T = S.image toTerm := by
  have computed := ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2
  obtain ⟨C, relatedIff⟩ := compileAt_perRule_set emitted env envRows data legal saturates
  have plain := PerRule.composedRules_plain
    (program := perRuleProgram out.entry.language.eraseBinderMetadata out.clauses) []
    (hostedIndices out.entry.language.eraseBinderMetadata out.clauses)
  exact ⟨liftSetWeak (fun ρ inside => (plain ρ inside).1) (fun ρ inside => by rw [(plain ρ inside).2]; rfl)
      (PerRule.composedRules_restricted (perRule_moded computed) [] _) C,
    fun s T => exists_congr fun S => (relatedIff s S).and Iff.rfl⟩

end Sorted

/-! ## Controls -/

namespace Controls

/-- `a ⇝ b`, a clause that asks nothing. -/
def ab : Clause := { relation := 0, input := symTerm 20, output := symTerm 21, body := [] }

/-- `c ⇝ y if a ⇝ y`, a clause that asks a question. -/
def ca : Clause :=
  { relation := 0, input := symTerm 23, output := .var 0, body := [.ask 0 (symTerm 20) (.var 0)] }

/-- The two clauses, moving along relation `0`. -/
def askA : List Clause := [ab, ca]

/-- Hosting both clauses, with no seed, covers the moves along relation `0`. -/
theorem covers (R : Relations) : Covers R askA [0] [] [0, 1] := by
  refine covers_every (fun index c found _ => ?_) (fun index _ c found => ?_)
  · rcases index with _ | _ | index
    · simp
    · simp
    · simp [askA] at found
  · have member := List.mem_of_getElem? found
    simp only [askA, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [ab, ca]

theorem from_a {R : Relations} {relation : ℕ} {y : Expr} (derived : Derives R askA relation (.sym 20) y) :
    y = .sym 21 := by
  obtain ⟨c, member, -, θ, inputIs, outputIs, -⟩ := derives_cases derived
  simp only [askA, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact outputIs.symm
  · exact absurd inputIs (by simp [ca])

/-- **The least model of the two clauses**: `a ⇝ b` and `c ⇝ b`. -/
theorem derives_iff {R : Relations} {relation : ℕ} {x y : Expr} :
    Derives R askA relation x y ↔ relation = 0 ∧ (x = .sym 20 ∨ x = .sym 23) ∧ y = .sym 21 := by
  constructor
  · intro derived
    obtain ⟨c, member, relationIs, θ, inputIs, outputIs, goals⟩ := derives_cases derived
    simp only [askA, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨relationIs.symm, .inl inputIs.symm, outputIs.symm⟩
    · refine ⟨relationIs.symm, .inr inputIs.symm, ?_⟩
      rw [← outputIs]
      exact from_a (goals _ (List.mem_singleton_self _))
  · rintro ⟨rfl, inputIs, rfl⟩
    have fromA : Derives R askA 0 (.sym 20) (.sym 21) :=
      derives_of_clause (c := ab) List.mem_cons_self (fun _ => .sym 0) fun _ inside => absurd inside List.not_mem_nil
    rcases inputIs with rfl | rfl
    · exact fromA
    · exact derives_of_clause (c := ca) (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => .sym 21)
        fun g inside => by
          simp only [ca, List.mem_singleton] at inside
          subst inside
          exact fromA

theorem b_normal (R : Relations) (y : Expr) : ¬ Moves R askA [0] (.sym 21) y := by
  rintro ⟨relation, -, derived⟩
  obtain ⟨-, inputIs, -⟩ := derives_iff.mp derived
  rcases inputIs with same | same <;> simp at same

theorem c_terminates (R : Relations) : Acc (fun after before => Moves R askA [0] before after) (.sym 23) :=
  ⟨_, fun y ⟨_, _, derived⟩ => by
    obtain ⟨-, -, rfl⟩ := derives_iff.mp derived
    exact ⟨_, fun z moved => absurd moved (b_normal R z)⟩⟩

theorem reached_from_c {R : Relations} {z : Expr} (moved : Relation.ReflTransGen (Moves R askA [0]) (.sym 23) z) :
    z = .sym 23 ∨ z = .sym 21 := by
  induction moved with
  | refl => exact .inl rfl
  | tail _ step reached =>
      rcases reached with rfl | rfl
      · obtain ⟨_, _, derived⟩ := step
        exact .inr (derives_iff.mp derived).2.2
      · exact absurd step (b_normal R _)

/-- The rules of the composed run of the two clauses, hosted with no seed. -/
theorem rules_eq : composedRules askA [] [0, 1] =
    [directRule ab [], startRule 1 ca, finishRule 1 ca, entryRule 0 ab, exitRule 0 ab, entryRule 1 ca,
      readRule [supplementaryRow 1 0 (valuesTerm (boundAt ca 0))] [demandRow 0 (symTerm 20)] [],
      readRule [supplementaryRow 1 0 (valuesTerm (boundAt ca 0)), answerRow 0 (symTerm 20) (.var 0)]
        [supplementaryRow 1 1 (valuesTerm (boundAt ca 1))] [],
      exitRule 1 ca] := rfl

/-- The atoms that the rules that take nothing can add to a set at a term. -/
def added : Finset Expr :=
  {supplementary (Nat.pair 0 0) (.sym 0), supplementary (Nat.pair 1 0) (.sym 0),
    supplementary (Nat.pair 1 1) (.app (.sym 21) (.sym 0)), demand 0 (.sym 20), answer 0 (.sym 20) (.sym 21),
    answer 0 (.sym 23) (.sym 21)}

/-- **The two clauses saturate at the image of every term**: a closure adds atoms of `added` only, since every answer
and every instance that has passed the question states `b`. -/
theorem saturates (R : Relations) : Saturates R (fun _ => True) (composedRules askA [] [0, 1]) := by
  intro x _
  have at_ : AtSet R askA x {current x} := atSet_single x
  generalize ({current x} : Finset Expr) = S at at_ ⊢
  obtain ⟨rest, -, -, sound⟩ := at_
  have soundIn : ∀ atom ∈ S, RowSound R askA atom := fun atom inside => sound atom inside
  have answered : ∀ {y : Expr}, answer 0 (.sym 20) y ∈ S → y = .sym 21 := fun inside =>
    from_a ((soundIn _ inside).1 0 _ _ rfl)
  have finished : ∀ {v : Expr}, supplementary (Nat.pair 1 1) (.app v (.sym 0)) ∈ S → v = .sym 21 := by
    intro v inside
    obtain ⟨index, passed, c, key, found, -, θ, valuesIs, goals⟩ := (soundIn _ inside).2 _ _ rfl
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp key.symm
    have cIs : ca = c := by simpa [askA] using found
    subst cIs
    have values : Expr.app v (.sym 0) = .app (θ 0) (.sym 0) := valuesIs
    rw [(Expr.app.inj values).1]
    exact from_a (goals _ (List.mem_singleton_self _))
  refine (S ∪ added).finite_toSet.subset
    (closure_le (fun _ inside => Finset.mem_coe.mpr (Finset.mem_union_left _ inside)) ?_)
  rintro ⟨ρ, member, takes, θ, _, _⟩ enabled
  have reads : ∀ atom ∈ ρ.rule.body.read.map (inst θ), atom ∈ S ∨ atom ∈ added := fun atom inside =>
    Finset.mem_union.mp (Finset.mem_coe.mp (enabled (Finset.mem_coe.mpr (List.mem_toFinset.mpr inside))))
  suffices made : ∀ atom ∈ ρ.rule.body.produce.map (inst θ), atom ∈ added by
    intro atom inside
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (made atom (List.mem_toFinset.mp (Finset.mem_coe.mp inside))))
  rw [rules_eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd takes (List.cons_ne_nil _ _)
  · intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show supplementary (Nat.pair 1 0) (.sym 0) ∈ added
    simp [added]
  · exact absurd takes (List.cons_ne_nil _ _)
  · intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show supplementary (Nat.pair 0 0) (.sym 0) ∈ added
    simp [added]
  · intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show answer 0 (.sym 20) (.sym 21) ∈ added
    simp [added]
  · intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show supplementary (Nat.pair 1 0) (.sym 0) ∈ added
    simp [added]
  · intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show demand 0 (.sym 20) ∈ added
    simp [added]
  · have bIs : θ 0 = .sym 21 := by
      rcases reads (answer 0 (.sym 20) (θ 0)) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) with
        inS | inAdded
      · exact answered inS
      · simpa [added, answer, supplementary, demand] using inAdded
    intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show supplementary (Nat.pair 1 1) (.app (θ 0) (.sym 0)) ∈ added
    rw [bIs]
    simp [added]
  · have bIs : θ 0 = .sym 21 := by
      rcases reads (supplementary (Nat.pair 1 1) (.app (θ 0) (.sym 0))) (List.mem_singleton_self _) with
        inS | inAdded
      · exact finished inS
      · simpa [added, answer, supplementary, demand, Nat.pair_eq_pair] using inAdded
    intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show answer 0 (.sym 23) (θ 0) ∈ added
    rw [bIs]
    simp [added]

/-- **Positive: from the image of `c`, every run of the set store stops.** -/
theorem c_runs_stop (R : Relations) :
    Acc (fun next state => SetStep R {ρ | ρ ∈ composedRules askA [] [0, 1]} state next) {current (.sym 23)} :=
  runs_stop (covers R) (fun _ _ _ _ => trivial) (saturates R) trivial (c_terminates R) (atSet_single _)
    (within_image trivial)

/-- **Positive: a run from the image of `c` stops only at `b`**, the answer of the question `c` asks. -/
theorem c_stops_at_b (R : Relations) {T : Finset Expr}
    (run : Relation.ReflTransGen (SetStep R {ρ | ρ ∈ composedRules askA [] [0, 1]}) {current (.sym 23)} T)
    (terminal : ∀ T', ¬ SetStep R {ρ | ρ ∈ composedRules askA [] [0, 1]} T T') : AtSet R askA (.sym 21) T := by
  obtain ⟨z, moved, atZ⟩ := reached_moves (covers R) (atSet_single _) run
  rcases reached_from_c moved with rfl | rfl
  · exact absurd ⟨0, List.mem_singleton_self 0, derives_iff.mpr ⟨rfl, .inr rfl, rfl⟩⟩
      (terminal_normal (covers R) atZ terminal (.sym 21))
  · exact atZ

/-- **Positive: some run from the image of `c` stops at `b`.** -/
theorem c_reaches_b (R : Relations) :
    ∃ T, Relation.ReflTransGen (SetStep R {ρ | ρ ∈ composedRules askA [] [0, 1]}) {current (.sym 23)} T ∧
      (∀ T', ¬ SetStep R {ρ | ρ ∈ composedRules askA [] [0, 1]} T T') ∧ AtSet R askA (.sym 21) T := by
  obtain ⟨T, run, terminal⟩ := Mettapedia.Logic.Relation.exists_normalForm_of_acc (c_runs_stop R)
  exact ⟨T, run, terminal, c_stops_at_b R run terminal⟩

/-- **Negative on the bag store: the run from the image of `c` never stops**: the start of `c` fires again and again,
each time adding a copy of the same instance. -/
theorem bag_runs_forever (R : Relations) :
    ∃ run : ℕ → Multiset Expr, run 0 = {current (.sym 23)} ∧
      ∀ n, (bagSystem R (composedRules askA [] [0, 1])).Step (run n) (run (n + 1)) := by
  refine ⟨fun n => Multiset.replicate n (supplementary (Nat.pair 1 0) (.sym 0)) + {current (.sym 23)}, by simp,
    fun n => ⟨startRule 1 ca, start_mem (List.mem_cons_of_mem _ (List.mem_singleton_self 1)) rfl rfl, ?_⟩⟩
  have fired := readRule_fires (R := R) (θ := fun _ => .sym 23)
    (bag := Multiset.replicate n (supplementary (Nat.pair 1 0) (.sym 0)) + {current (.sym 23)})
    (read := [currentRow ca.input]) (produce := [supplementaryRow 1 0 (valuesTerm (boundAt ca 0))])
    (conditions := []) (fun q inside => by
      rw [List.mem_singleton.mp inside]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))
    (fun _ inside => absurd inside List.not_mem_nil)
  have next : Multiset.replicate (n + 1) (supplementary (Nat.pair 1 0) (.sym 0)) + {current (.sym 23)} =
      (([supplementary (Nat.pair 1 0) (.sym 0)] : List Expr) : Multiset Expr) +
        (Multiset.replicate n (supplementary (Nat.pair 1 0) (.sym 0)) + {current (.sym 23)}) := by
    rw [Multiset.coe_singleton, Multiset.singleton_add, Multiset.replicate_succ, Multiset.cons_add]
  show RelationStep R (startRule 1 ca) (Multiset.replicate n (supplementary (Nat.pair 1 0) (.sym 0)) + _)
    (Multiset.replicate (n + 1) (supplementary (Nat.pair 1 0) (.sym 0)) + _)
  rw [next]
  exact fired

/-- `x ⇝ y if s(x) ⇝ y`: every instance asks a question about a larger term. -/
def up : Clause :=
  { relation := 0, input := .var 0, output := .var 1, body := [.ask 0 (appTerm (symTerm 5) (.var 0)) (.var 1)] }

/-- The one clause. -/
def grow : List Clause := [up]

theorem grow_covers (R : Relations) : Covers R grow [0] [] [0] := by
  refine covers_every (fun index c found _ => ?_) (fun index _ c found => ?_)
  · rcases index with _ | index
    · simp
    · simp [grow] at found
  · have member := List.mem_of_getElem? found
    simp only [grow, List.mem_singleton] at member
    subst member
    simp [up]

/-- No derivation of the one clause ends. -/
theorem grow_derives_nothing {R : Relations} {relation : ℕ} {x y : Expr} : ¬ Derives R grow relation x y := by
  rintro ⟨depth, derived⟩
  induction depth generalizing relation x y with
  | zero => exact derived
  | succ depth ih =>
      obtain ⟨c, member, -, θ, -, -, goals⟩ := derived
      simp only [grow, List.mem_singleton] at member
      subst member
      exact ih (goals _ (List.mem_singleton_self _))

theorem grow_normal (R : Relations) (y : Expr) : ¬ Moves R grow [0] (.sym 20) y :=
  fun ⟨_, _, derived⟩ => grow_derives_nothing derived

/-- `sⁿ(a)`. -/
def tower (n : ℕ) : Expr := (Expr.app (.sym 5))^[n] (.sym 20)

theorem tower_succ (n : ℕ) : tower (n + 1) = .app (.sym 5) (tower n) :=
  Function.iterate_succ_apply' _ _ _

theorem tower_injective : Function.Injective tower := by
  have grows : StrictMono fun n => sizeOf (tower n) := strictMono_nat_of_lt_succ fun n => by
    show sizeOf (tower n) < sizeOf (tower (n + 1))
    rw [tower_succ, Expr.app.sizeOf_spec]
    omega
  exact fun _ _ same => grows.injective (congrArg sizeOf same)

/-- The instance of the clause at `sⁿ(a)` is in the closure of the image of `a`: the instance at `x` asks about `s(x)`,
and the demand starts the instance at `s(x)`. -/
theorem tower_in_closure (R : Relations) (n : ℕ) :
    supplementary (Nat.pair 0 0) (.app (tower n) (.sym 0)) ∈
      closure R (composedRules grow [] [0]) {current (.sym 20)} := by
  induction n with
  | zero =>
      refine mem_closure_of_reads ⟨startRule 0 up, start_mem (List.mem_singleton_self 0) rfl rfl, rfl,
          fun _ => .sym 20, by simp [startRule, readRule, equationsOf], by simp [startRule, readRule]⟩
        (fun atom inside => ?_) (List.mem_singleton_self _)
      obtain rfl := List.mem_singleton.mp inside
      exact subset_closure _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
  | succ n ih =>
      have demanded : demand 0 (.app (.sym 5) (tower n)) ∈
          closure R (composedRules grow [] [0]) {current (.sym 20)} :=
        mem_closure_of_reads ⟨readRule [supplementaryRow 0 0 (valuesTerm (boundAt up 0))]
              [demandRow 0 (appTerm (symTerm 5) (.var 0))] [],
            run_mem (by
              simp only [runRules]
              exact List.mem_append_right _ (goalRules_mem (rfl : grow[0]? = some up) (rfl : up.body[0]? = some _)
                List.mem_cons_self)),
            rfl, fun _ => tower n, by simp [readRule, equationsOf], by simp [readRule]⟩
          (fun atom inside => by
            obtain rfl := List.mem_singleton.mp inside
            exact ih)
          (List.mem_singleton_self _)
      rw [tower_succ]
      exact mem_closure_of_reads ⟨entryRule 0 up,
          run_mem (by
            simp only [runRules]
            exact List.mem_append_right _ (entryRule_mem (rfl : grow[0]? = some up))),
          rfl, fun _ => .app (.sym 5) (tower n), by simp [entryRule, readRule, equationsOf],
          by simp [entryRule, readRule]⟩
        (fun atom inside => by
          obtain rfl := List.mem_singleton.mp inside
          exact demanded)
        (List.mem_singleton_self _)

theorem grow_infinite (R : Relations) : (closure R (composedRules grow [] [0]) {current (.sym 20)}).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n => supplementary (Nat.pair 0 0) (.app (tower n) (.sym 0)))
    (fun _ _ same => tower_injective (by simpa using same)) (tower_in_closure R)

/-- **Negative: the clause does not saturate** at the image of `a`, a normal form. -/
theorem grow_not_saturates (R : Relations) : ¬ Saturates R (fun _ => True) (composedRules grow [] [0]) :=
  fun saturates => grow_infinite R (saturates _ trivial)

/-- **Negative: from the image of the normal form `a` the set store runs for ever**, and no weak correspondence into
the set store relates `a` to its image. -/
theorem grow_diverges (R : Relations) :
    (∃ run : ℕ → Finset Expr, run 0 = {current (.sym 20)} ∧
        ∀ n, SetStep R {ρ | ρ ∈ composedRules grow [] [0]} (run n) (run (n + 1))) ∧
      ∀ C : WeakCorrespondence (equalityGSLT Expr (Moves R grow [0]))
          (setEvaluation R {ρ | ρ ∈ composedRules grow [] [0]}),
        ¬ C.related (.sym 20) ({current (.sym 20)} : Finset Expr) :=
  ⟨diverges (grow_infinite R), fun C related => grow_infinite R
    (finite_of_weak C ⟨_, fun y moved => absurd moved (grow_normal R y)⟩ related)⟩

/-- `a ⇝ a`: a clause that asks nothing and moves a term to itself. -/
def loop : Clause := { relation := 0, input := symTerm 20, output := symTerm 20, body := [] }

/-- The one clause. -/
def cycle : List Clause := [loop]

theorem cycle_covers (R : Relations) : Covers R cycle [0] [] [0] := by
  refine covers_every (fun index c found _ => ?_) (fun index _ c found => ?_)
  · rcases index with _ | index
    · simp
    · simp [cycle] at found
  · have member := List.mem_of_getElem? found
    simp only [cycle, List.mem_singleton] at member
    subst member
    simp [loop]

theorem cycle_moded : ∀ c ∈ cycle, Moded c := by
  intro c inside
  obtain rfl := List.mem_singleton.mp inside
  exact moded_of_check rfl

/-- `a` moves to itself. -/
theorem a_loops (R : Relations) : Moves R cycle [0] (.sym 20) (.sym 20) :=
  ⟨0, List.mem_singleton_self 0, derives_of_clause (c := loop) (List.mem_singleton_self _) (fun _ => .sym 0)
    fun _ inside => absurd inside List.not_mem_nil⟩

/-- The rules of the composed run of the clause, hosted with no seed. -/
theorem cycle_rules : composedRules cycle [] [0] = [directRule loop [], entryRule 0 loop, exitRule 0 loop] := rfl

/-- The atoms that the rules that take nothing can add to a set at a term: the instance of the clause and its answer. -/
def cycleAdded : Finset Expr := {supplementary (Nat.pair 0 0) (.sym 0), answer 0 (.sym 20) (.sym 20)}

/-- **The clause saturates at the image of every term.** -/
theorem cycle_saturates (R : Relations) : Saturates R (fun _ => True) (composedRules cycle [] [0]) := by
  intro x _
  generalize ({current x} : Finset Expr) = S
  refine (S ∪ cycleAdded).finite_toSet.subset
    (closure_le (fun _ inside => Finset.mem_coe.mpr (Finset.mem_union_left _ inside)) ?_)
  rintro ⟨ρ, member, takes, θ, _, _⟩ -
  suffices made : ∀ atom ∈ ρ.rule.body.produce.map (inst θ), atom ∈ cycleAdded by
    intro atom inside
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (made atom (List.mem_toFinset.mp (Finset.mem_coe.mp inside))))
  rw [cycle_rules] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact absurd takes (List.cons_ne_nil _ _)
  · intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show supplementary (Nat.pair 0 0) (.sym 0) ∈ cycleAdded
    simp [cycleAdded]
  · intro atom inside
    obtain rfl := List.mem_singleton.mp inside
    show answer 0 (.sym 20) (.sym 20) ∈ cycleAdded
    simp [cycleAdded]

/-- **From the image of `a` every firing returns the image**: the clause fires directly and makes the atom it takes,
and the start and the end of its instance read atoms that the image lacks. -/
theorem cycle_step_eq {R : Relations} {S' : Finset Expr}
    (stepped : SetStep R {ρ | ρ ∈ composedRules cycle [] [0]} {current (.sym 20)} S') :
    S' = {current (.sym 20)} := by
  obtain ⟨ρ, inRules, next, fired, rfl, -⟩ := stepped
  have inList : ρ ∈ [directRule loop [], entryRule 0 loop, exitRule 0 loop] := inRules
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
  rcases inList with rfl | rfl | rfl
  · obtain ⟨θ, rest, bagIs, -, rfl⟩ := directRule_fired fired
    rw [Finset.singleton_val] at bagIs
    obtain ⟨-, rfl⟩ := (Multiset.singleton_eq_cons_iff _).mp bagIs
    show (current (.sym 20) ::ₘ 0).toFinset = {current (.sym 20)}
    simp
  · obtain ⟨θ, rest, split, reads, -, -, rfl⟩ := fired
    have same : rest = ({current (.sym 20)} : Finset Expr).val := by simpa [entryRule, readRule] using split
    have inBag := reads _ (List.mem_singleton_self _)
    rw [same] at inBag
    simp at inBag
  · obtain ⟨θ, rest, split, reads, -, -, rfl⟩ := fired
    have same : rest = ({current (.sym 20)} : Finset Expr).val := by simpa [exitRule, readRule] using split
    have inBag := reads _ (List.mem_singleton_self _)
    rw [same] at inBag
    simp at inBag

/-- **Positive: at the point where a stuttering firing that takes is a step, the set store at one frame hosts the
clause**, relating `a` to its image. -/
theorem cycle_hosted (R : Relations) :
    ∃ C : WeakCorrespondence (equalityGSLT Expr (Moves R cycle [0]))
        (setStoreSystem R {ρ | ρ ∈ composedRules cycle [] [0]} .taking),
      C.related (.sym 20) (({current (.sym 20)} : Finset Expr).image toTerm) :=
  ⟨liftSetWeak (fun ρ inside => (composedRules_plain (program := cycle) [] [0] ρ inside).1)
      (fun ρ inside => by rw [(composedRules_plain (program := cycle) [] [0] ρ inside).2]; rfl)
      (composedRules_restricted cycle_moded [] [0])
      (setWeak R cycle (cycle_covers R) (fun _ _ _ _ => trivial) (cycle_saturates R)),
    {current (.sym 20)}, ⟨trivial, atSet_single _, within_image trivial⟩, rfl⟩

/-- **Negative: at the point where no stuttering firing is a step, the image of `a` has no step**, so no weak
correspondence into the set store at one frame relates `a`, which moves, to its image. -/
theorem cycle_stuck (R : Relations) :
    (∀ T, ¬ SetStoreSyntax.DisciplinedStep .one .afterTells
        (specialized rows (relationGraph R) {ρ | ρ ∈ composedRules cycle [] [0]})
        (({current (.sym 20)} : Finset Expr).image toTerm) T) ∧
      ∀ C : WeakCorrespondence (equalityGSLT Expr (Moves R cycle [0]))
          (setStoreSystem R {ρ | ρ ∈ composedRules cycle [] [0]} .none),
        ¬ C.related (.sym 20) (({current (.sym 20)} : Finset Expr).image toTerm) := by
  have stuck : ∀ T, ¬ SetStoreSyntax.DisciplinedStep .one .afterTells
      (specialized rows (relationGraph R) {ρ | ρ ∈ composedRules cycle [] [0]})
      (({current (.sym 20)} : Finset Expr).image toTerm) T := by
    intro T stepped
    obtain ⟨S', setStep, differs, -⟩ :=
      (disciplinedStep_iff (fun ρ inside => (composedRules_plain (program := cycle) [] [0] ρ inside).1)
        (fun ρ inside => by rw [(composedRules_plain (program := cycle) [] [0] ρ inside).2]; rfl)
        (composedRules_restricted cycle_moded [] [0])).mp stepped
    exact differs (cycle_step_eq setStep)
  refine ⟨stuck, fun C related => ?_⟩
  obtain ⟨T₁, T₂, path, stepped, -, -⟩ := C.forward related (a_loops R)
  rcases path.cases_head with same | ⟨U, silent, -⟩
  · subst same
    exact stuck _ stepped
  · exact stuck _ silent.1

end Controls

end Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation

#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.setStep_iff_closureStep
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.atSet_holdsResidue
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.closed_fires
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.closures_closed
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.closure_finite
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.passes_in_closure
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.setWeak
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.runs_stop
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.terminal_normal
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.terminal_answers
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.diverges
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.finite_of_weak
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.finite_of_setStoreWeak
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.hosted_iff_saturates
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.compileAt_perRule_set
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.compileAt_perRule_setStore
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls.saturates
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls.c_reaches_b
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls.bag_runs_forever
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls.grow_diverges
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls.cycle_hosted
#print axioms Mettapedia.GSLT.Compilation.Hosting.Premises.Saturation.Controls.cycle_stuck
