module

public import Mettapedia.Logic.Relation.NormalFormDecision
public import Mettapedia.Logic.Relation.ObservationTransport

/-!
# Strategies of a step, and when one is needed

The reference is the unrestricted step. It is nondeterministic, and its choice points are
explicit: which redex contracts, which rule occurrence fires, which of two independent moves
comes first. A **strategy** decides some of these choices and adds no move of its own: it is a
sub-relation of the step (`IsStrategy`). Every run of a strategy is a run of the step.

What a strategy changes is read by an **observer**, declared separately from the strategy: the
normal forms a start reaches (`results`), whether every run from a start is finite
(`Terminates`), or a may or must observation of a claim (`ObservationTransport.MayReach`,
`ObservationTransport.MustReach`).

* A strategy is **needed** for an observer when some start is observed differently under the
  strategy and under the step (`Needed`).
* Otherwise the strategy is an **efficiency choice** for that observer, and the statement that the
  observations agree is its adequacy theorem (`EfficiencyOnly`). The two are complementary
  (`needed_iff_not_efficiencyOnly`).

**Which way a strategy moves an observation.**
* It can only lose may-observations (`IsStrategy.mayReach`) and only gain must-observations
  (`IsStrategy.mustReach`, `IsStrategy.terminates`).
* Normal forms can move both ways. A strategy loses one when it diverges where the step can finish,
  and creates one when it stops where the step still moves. A complete strategy, one that stops
  only where the step stops (`Complete`), creates none (`IsStrategy.results_subset`).

**The efficiency licence.**
* On a confluent step, a complete strategy that terminates from a start reaches exactly the step's
  normal forms of that start (`results_eq_of_confluent`).
* When the step terminates everywhere, every complete strategy is efficiency only for normal forms
  (`efficiencyOnly_results`), and comparing its normal forms decides the step's conversion
  (`conv_iff_eq_of_strategy`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Logic.Relation.StrategyNeed

open _root_.Relation
open Mettapedia.Logic.Relation (IsNormal Confluent IsNormalFormOf StepClosed
  conv_iff_normalForm_eq_of_confluent exists_normalForm_of_acc)
open Mettapedia.Logic.Relation.ObservationTransport (MayReach MustReach mayReach_growsWithSteps)

universe u v

section General

variable {α : Type u}

/-! ## Strategies and observers -/

/-- **A strategy of a step** is a sub-relation of it (`Subrelation`): it decides some of the
step's choices and adds no move of its own. -/
abbrev IsStrategy (strategy step : α → α → Prop) : Prop :=
  Subrelation strategy step

/-- The normal forms a start reaches. -/
def results (R : α → α → Prop) (a : α) : Set α :=
  {n | IsNormalFormOf R a n}

/-- Every run from the start is finite. -/
def Terminates (R : α → α → Prop) (a : α) : Prop :=
  Acc (fun b a => R a b) a

/-- A strategy is **complete** when it stops only where the step stops. -/
def Complete (strategy step : α → α → Prop) : Prop :=
  ∀ a, IsNormal strategy a → IsNormal step a

/-- **A strategy is needed for an observer** when some start is observed differently under the
strategy and under the step. -/
def Needed {O : Sort v} (observe : (α → α → Prop) → α → O) (strategy step : α → α → Prop) :
    Prop :=
  ∃ a, observe strategy a ≠ observe step a

/-- **A strategy is an efficiency choice for an observer** when every start is observed the same
under the strategy and under the step. A proof of this is the strategy's adequacy theorem. -/
def EfficiencyOnly {O : Sort v} (observe : (α → α → Prop) → α → O)
    (strategy step : α → α → Prop) : Prop :=
  ∀ a, observe strategy a = observe step a

/-- Needed and efficiency only are complementary, for each observer. -/
theorem needed_iff_not_efficiencyOnly {O : Sort v} (observe : (α → α → Prop) → α → O)
    (strategy step : α → α → Prop) :
    Needed observe strategy step ↔ ¬ EfficiencyOnly observe strategy step :=
  not_forall.symm

namespace IsStrategy

variable {strategy step : α → α → Prop}

/-- The step is a strategy of itself: it decides nothing. -/
theorem refl (step : α → α → Prop) : IsStrategy step step :=
  fun moves => moves

/-- A strategy of a strategy of the step is a strategy of the step. -/
theorem trans {middle : α → α → Prop} (first : IsStrategy strategy middle)
    (second : IsStrategy middle step) : IsStrategy strategy step :=
  fun moves => second (first moves)

/-- Every run of a strategy is a run of the step. -/
theorem reflTransGen (sub : IsStrategy strategy step) {a b : α} (run : ReflTransGen strategy a b) :
    ReflTransGen step a b :=
  ReflTransGen.mono (fun _ _ moves => sub moves) a b run

/-- Where every run of the step is finite, so is every run of a strategy. -/
theorem terminates (sub : IsStrategy strategy step) {a : α} (finite : Terminates step a) :
    Terminates strategy a :=
  Subrelation.accessible (fun moves => sub moves) finite

/-- A complete strategy reaches only normal forms of the step. -/
theorem results_subset (sub : IsStrategy strategy step) (complete : Complete strategy step) (a : α) :
    results strategy a ⊆ results step a :=
  fun _ reached => ⟨sub.reflTransGen reached.1, complete _ reached.2⟩

end IsStrategy

/-! ## The efficiency licence -/

/-- **The efficiency licence.** On a confluent step, a complete strategy that terminates from a
start reaches exactly the step's normal forms of that start. -/
theorem results_eq_of_confluent {strategy step : α → α → Prop} (sub : IsStrategy strategy step)
    (complete : Complete strategy step) (confluent : Confluent step) {a : α}
    (finite : Terminates strategy a) : results strategy a = results step a := by
  refine Set.Subset.antisymm (sub.results_subset complete a) fun n reached => ?_
  obtain ⟨m, run, normal⟩ := exists_normalForm_of_acc finite
  have same : n = m :=
    (conv_iff_normalForm_eq_of_confluent confluent reached
      ⟨sub.reflTransGen run, complete m normal⟩).mp (EqvGen.refl a)
  subst same
  exact ⟨run, normal⟩

/-- **On a confluent, terminating step every complete strategy is efficiency only** for the normal
forms it reaches. -/
theorem efficiencyOnly_results {strategy step : α → α → Prop} (sub : IsStrategy strategy step)
    (complete : Complete strategy step) (confluent : Confluent step)
    (terminating : ∀ a, Terminates step a) : EfficiencyOnly results strategy step :=
  fun _ => results_eq_of_confluent sub complete confluent (sub.terminates (terminating _))

/-- **Conversion decided by a strategy.** On a confluent step, two starts are convertible exactly
when normal forms that a complete strategy reaches from them are equal. -/
theorem conv_iff_eq_of_strategy {strategy step : α → α → Prop} (sub : IsStrategy strategy step)
    (complete : Complete strategy step) (confluent : Confluent step) {a b n m : α}
    (normalA : IsNormalFormOf strategy a n) (normalB : IsNormalFormOf strategy b m) :
    EqvGen step a b ↔ n = m :=
  conv_iff_normalForm_eq_of_confluent confluent ⟨sub.reflTransGen normalA.1, complete n normalA.2⟩
    ⟨sub.reflTransGen normalB.1, complete m normalB.2⟩

/-! ## Computing observations -/

/-- The normal forms reached from a start lie in every step-closed set that contains it. -/
theorem results_subset_of_stepClosed {R : α → α → Prop} {S : Set α} (closed : StepClosed R S)
    {a : α} (start : a ∈ S) : results R a ⊆ S :=
  fun _ reached => closed.reflTransGen start reached.1

/-- A start whose step-closed set holds no normal element reaches no normal form. -/
theorem results_eq_empty_of_stepClosed {R : α → α → Prop} {S : Set α} (closed : StepClosed R S)
    (moving : ∀ x ∈ S, ¬ IsNormal R x) {a : α} (start : a ∈ S) : results R a = ∅ :=
  Set.eq_empty_of_forall_notMem fun n reached =>
    moving n (results_subset_of_stepClosed closed start reached) reached.2

/-- A start whose step-closed set holds exactly one normal element reaches exactly that one, when
it reaches it. -/
theorem results_eq_singleton_of_stepClosed {R : α → α → Prop} {S : Set α} (closed : StepClosed R S)
    {a n : α} (start : a ∈ S) (only : ∀ x ∈ S, IsNormal R x → x = n) (run : ReflTransGen R a n)
    (normal : IsNormal R n) : results R a = {n} :=
  Set.Subset.antisymm
    (fun x reached => only x (results_subset_of_stepClosed closed start reached) reached.2)
    (Set.singleton_subset_iff.mpr ⟨run, normal⟩)

/-- A start that steps to itself has a run that never ends. -/
theorem not_terminates_of_loop {R : α → α → Prop} {a : α} (loop : R a a) : ¬ Terminates R a := by
  intro finite
  have never : ∀ x, Acc (fun b a => R a b) x → x ≠ a := by
    intro x accessible
    induction accessible with
    | intro x _ ih =>
        intro same
        subst same
        exact ih x loop rfl
  exact never a finite rfl

/-- A start every successor of which is normal terminates. -/
theorem terminates_of_successors_normal {R : α → α → Prop} {a : α}
    (next : ∀ b, R a b → IsNormal R b) : Terminates R a :=
  Acc.intro a fun b moves => Acc.intro b fun c moved => (next b moves c moved).elim

/-- A normal start terminates. -/
theorem terminates_of_normal {R : α → α → Prop} {a : α} (normal : IsNormal R a) : Terminates R a :=
  Acc.intro a fun b moves => (normal b moves).elim

end General

/-! ## Small shapes of moves

A start whose moves go to one normal form, back to itself, or both: what it reaches, and whether it
terminates. -/

section Shapes

variable {α : Type} {R strategy step : α → α → Prop} {t v : α}

theorem mem_pair {x a n : α} : x ∈ ({a, n} : Set α) ↔ x = a ∨ x = n := by
  simp

/-- A normal start reaches exactly itself. -/
theorem results_of_normal (normal : IsNormal R t) : results R t = {t} :=
  results_eq_singleton_of_stepClosed (S := {t})
    (fun x y member next => by
      rw [Set.mem_singleton_iff] at member
      subst member
      exact (normal _ next).elim)
    (Set.mem_singleton t) (fun x member _ => member) .refl normal

/-- A start whose moves go to a normal form `v` or back to itself reaches exactly `v`. -/
theorem results_of_moves (moves : ∀ {u}, R t u ↔ u = v ∨ u = t) (normal : IsNormal R v) :
    results R t = {v} :=
  results_eq_singleton_of_stepClosed (S := {t, v})
    (fun x y member next => by
      rcases mem_pair.mp member with rfl | rfl
      · rcases moves.mp next with rfl | rfl
        · exact mem_pair.mpr (.inr rfl)
        · exact mem_pair.mpr (.inl rfl)
      · exact (normal _ next).elim)
    (mem_pair.mpr (.inl rfl))
    (fun x member stuck => by
      rcases mem_pair.mp member with rfl | rfl
      · exact (stuck _ (moves.mpr (.inl rfl))).elim
      · rfl)
    (.single (moves.mpr (.inl rfl))) normal

/-- A start that can move back to itself has a run that never ends. -/
theorem not_terminates_of_moves (moves : ∀ {u}, R t u ↔ u = v ∨ u = t) : ¬ Terminates R t :=
  not_terminates_of_loop (moves.mpr (.inr rfl))

/-- A start whose only move is back to itself reaches no normal form. -/
theorem results_of_stuck (stuck : ∀ {u}, R t u ↔ u = t) : results R t = ∅ :=
  results_eq_empty_of_stepClosed (S := {t})
    (fun x y member next => by
      rw [Set.mem_singleton_iff] at member ⊢
      subst member
      exact stuck.mp next)
    (fun x member normal => by
      rw [Set.mem_singleton_iff] at member
      subst member
      exact normal _ (stuck.mpr rfl))
    (Set.mem_singleton t)

/-- A start whose only move is to a normal form `v` reaches exactly `v`. -/
theorem results_of_move (move : ∀ {u}, R t u ↔ u = v) (normal : IsNormal R v) :
    results R t = {v} :=
  results_eq_singleton_of_stepClosed (S := {t, v})
    (fun x y member next => by
      rcases mem_pair.mp member with rfl | rfl
      · exact mem_pair.mpr (.inr (move.mp next))
      · exact (normal _ next).elim)
    (mem_pair.mpr (.inl rfl))
    (fun x member stuck => by
      rcases mem_pair.mp member with rfl | rfl
      · exact (stuck _ (move.mpr rfl)).elim
      · rfl)
    (.single (move.mpr rfl)) normal

/-- A start whose only move is to a normal form terminates. -/
theorem terminates_of_move (move : ∀ {u}, R t u ↔ u = v) (normal : IsNormal R v) : Terminates R t :=
  terminates_of_successors_normal fun u next => by
    rw [move.mp next]
    exact normal

/-- **A strategy that keeps only the loop is needed**: the step reaches a normal form that the
strategy cannot reach. -/
theorem needed_of_stuck (stuck : ∀ {u}, strategy t u ↔ u = t)
    (moves : ∀ {u}, step t u ↔ u = v ∨ u = t) (normal : IsNormal step v) :
    Needed results strategy step :=
  ⟨t, by
    rw [results_of_stuck stuck, results_of_moves moves normal]
    exact (Set.singleton_ne_empty v).symm⟩

/-- **A strategy that keeps only the contraction is needed for termination**: all its runs end,
and the step has one that never ends. -/
theorem needed_for_termination_of_move (move : ∀ {u}, strategy t u ↔ u = v)
    (normal : IsNormal strategy v) (moves : ∀ {u}, step t u ↔ u = v ∨ u = t) :
    Needed Terminates strategy step :=
  ⟨t, fun same => not_terminates_of_moves moves (cast same (terminates_of_move move normal))⟩

/-- A strategy that keeps only the contraction reaches what the step reaches. -/
theorem results_agree_of_move (move : ∀ {u}, strategy t u ↔ u = v)
    (normal : IsNormal strategy v) (moves : ∀ {u}, step t u ↔ u = v ∨ u = t)
    (normal' : IsNormal step v) : results strategy t = results step t := by
  rw [results_of_move move normal, results_of_moves moves normal']

end Shapes

/-! ## May and must observations of a claim -/

section Claims

variable {β : Type} {strategy step : β → β → Prop}

/-- **A strategy only loses may-observations**: a claim it can reach, the step can reach. -/
theorem IsStrategy.mayReach (sub : IsStrategy strategy step) {claim : β → Prop} {a : β}
    (seen : MayReach strategy claim a) : MayReach step claim a :=
  mayReach_growsWithSteps (fun _ _ moves => sub moves) claim a seen

/-- **A strategy only gains must-observations**: a claim that holds along every run of the step
holds along every run of the strategy. -/
theorem IsStrategy.mustReach (sub : IsStrategy strategy step) {claim : β → Prop} {a : β}
    (always : MustReach step claim a) : MustReach strategy claim a :=
  fun reduct run => always reduct (sub.reflTransGen run)

end Claims

/-! ## Observations along exact embeddings

An exact embedding identifies the successors of an embedded element with the images of its
successors (`ObservationTransport.ExactEmbedding`). It carries both observers, so whether a strategy
is needed does not depend on the representation the step runs on. -/

section Embeddings

open Mettapedia.Logic.Relation.ObservationTransport (ExactEmbedding isNormal_transport)

variable {β β' : Type} {step : β → β → Prop} {step' : β' → β' → Prop}

/-- The normal forms an embedded start reaches are the images of those the start reaches. -/
theorem results_embed (e : ExactEmbedding step step') (a : β) :
    results step' (e.embed a) = e.embed '' results step a := by
  ext n'
  constructor
  · rintro ⟨reaches, normal⟩
    obtain ⟨n, reachesN, rfl⟩ := (e.reach_iff a n').mp reaches
    exact ⟨n, ⟨reachesN, (isNormal_transport e n).mp normal⟩, rfl⟩
  · rintro ⟨n, ⟨reachesN, normal⟩, rfl⟩
    exact ⟨(e.reach_iff a _).mpr ⟨n, reachesN, rfl⟩, (isNormal_transport e n).mpr normal⟩

/-- An embedded start terminates exactly when the start does. -/
theorem terminates_embed (e : ExactEmbedding step step') (a : β) :
    Terminates step' (e.embed a) ↔ Terminates step a := by
  constructor
  · intro finite
    have pulled : ∀ x', Acc (fun b a => step' a b) x' → ∀ x, e.embed x = x' →
        Acc (fun b a => step a b) x := by
      intro x' accessible
      induction accessible with
      | intro x' _ ih =>
          intro x same
          subst same
          exact Acc.intro x fun y moves => ih (e.embed y) ((e.exact x _).mpr ⟨y, moves, rfl⟩) y rfl
    exact pulled _ finite a rfl
  · intro finite
    induction finite with
    | intro x _ ih =>
        refine Acc.intro _ fun y' moves => ?_
        obtain ⟨y, stepped, rfl⟩ := (e.exact x y').mp moves
        exact ih y stepped

variable {strategy : β → β → Prop} {strategy' : β' → β' → Prop}

/-- **Need for normal forms is carried by an embedding** that embeds the strategy and the step the
same way. -/
theorem needed_results_embed (es : ExactEmbedding strategy strategy') (e : ExactEmbedding step step')
    (same : es.embed = e.embed) (needed : Needed results strategy step) : Needed results strategy' step' := by
  obtain ⟨a, differ⟩ := needed
  refine ⟨es.embed a, fun observed => differ ?_⟩
  rw [results_embed es, show es.embed a = e.embed a from congrFun same a, results_embed e, ← same] at observed
  exact (Set.image_injective.mpr es.injective) observed

/-- **Need for termination is carried by an embedding** that embeds the strategy and the step the
same way. -/
theorem needed_terminates_embed (es : ExactEmbedding strategy strategy') (e : ExactEmbedding step step')
    (same : es.embed = e.embed) (needed : Needed Terminates strategy step) :
    Needed Terminates strategy' step' := by
  obtain ⟨a, differ⟩ := needed
  refine ⟨es.embed a, fun observed => differ ?_⟩
  rw [show Terminates strategy' (es.embed a) = Terminates strategy a from propext (terminates_embed es a),
    show es.embed a = e.embed a from congrFun same a,
    show Terminates step' (e.embed a) = Terminates step a from propext (terminates_embed e a)] at observed
  exact observed

end Embeddings

/-! ## Axiom audit -/

#print axioms needed_iff_not_efficiencyOnly
#print axioms IsStrategy.reflTransGen
#print axioms IsStrategy.terminates
#print axioms IsStrategy.results_subset
#print axioms results_eq_of_confluent
#print axioms efficiencyOnly_results
#print axioms conv_iff_eq_of_strategy
#print axioms IsStrategy.mayReach
#print axioms IsStrategy.mustReach
#print axioms not_terminates_of_loop
#print axioms terminates_of_successors_normal
#print axioms results_embed
#print axioms terminates_embed
#print axioms needed_results_embed
#print axioms needed_terminates_embed

end Mettapedia.Logic.Relation.StrategyNeed
