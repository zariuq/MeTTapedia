module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.GraphRelations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting

/-!
# Weak correspondences to the evaluation of relation conditions, on the step

`relationCorrespondence` relates the evaluation of rules with relation conditions on bags of rows
(`relationEvaluation`) to the step of their program at the graph of the relations, at one frame, by reading a state as
a bag. Its read-back keeps each firing's rewrite. So a weak correspondence into the evaluation on bags is one into the
step (`liftWeak`): a state is related to a source term when the bag it reads as is, every firing is the rewrite of that
bag, with the potential and the observation of the bag it reads as (`liftWeak_potential`).

This is `Machines.Branching.liftWeak` for rules with relation conditions: range-restricted, with guards for checks and
no collected rows.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open NamesOnTheStep (Expr)
open Presentation.Schematic (Tm SState isGuard readsAs_unique)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines (ReadsBag)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)

universe uS

section Lift

variable {O : Type}

/-- **The bag a state reads as**, when it reads as one. -/
noncomputable def bagRead (s : SState O) : Multiset Expr := by
  classical
  exact if h : ∃ M, ReadsBag s M then Classical.choose h else 0

theorem bagRead_eq {s : SState O} {M : Multiset Expr} (reads : ReadsBag s M) : bagRead s = M := by
  classical
  unfold bagRead
  rw [dite_eq_left ⟨M, reads⟩]
  have chosen := Classical.choose_spec (⟨M, reads⟩ : ∃ M, ReadsBag s M)
  exact readsAs_unique (ReadsBag.readsAs chosen).1 (ReadsBag.readsAs chosen).2 (ReadsBag.readsAs reads).2

variable [DecidableEq O] {source : GSLT.{uS}} {R : Relations} {P : Set (RuleWithCondition ℕ Tm)}

/-- A firing from a state that reads as a bag is a rewrite of the bag, to the bag its result reads as. -/
theorem relationStep_of_fires (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    {x y : SState O} (stepped : (programSystem O (specialized rows (relationGraph R) P)).Step x y)
    {X : Multiset Expr} (reads : ReadsBag x X) :
    ∃ Y, (relationEvaluation R P).Step X Y ∧ ReadsBag y Y := by
  obtain ⟨g, admitted, rfl⟩ := stepped
  obtain ⟨Y, rewrites, reads'⟩ := readsBag_backward_determined reads g admitted
    (makesDetermined_of_writes (relations_fragment noCollect guards restricted g.rule g.member).2.2)
  exact ⟨Y, rewritesBy_relations_iff.mp ⟨g.rule, g.member, rewrites⟩, reads'⟩

variable [Infinite O]

/-- A rewrite of a bag by the rules is a firing from every state that reads as the bag, to a state that reads as the
rewritten bag. -/
theorem fires_of_relationStep (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    {X Y : Multiset Expr} (stepped : (relationEvaluation R P).Step X Y) {x : SState O} (reads : ReadsBag x X) :
    ∃ y, (programSystem O (specialized rows (relationGraph R) P)).Step x y ∧ ReadsBag y Y := by
  obtain ⟨r, member, single⟩ := rewritesBy_relations_iff.mpr stepped
  obtain ⟨g, admitted, -, reads'⟩ :=
    readsBag_forward_determined member (relations_fragment noCollect guards restricted r member) reads single
  exact ⟨_, ⟨g, admitted, rfl⟩, reads'⟩

/-- **A weak correspondence to the evaluation on bags is one to the step of the program**, reading a state as the bag
it reads as: one firing for one rewrite, the same potential, the same observation. -/
noncomputable def liftWeak (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    (C : WeakCorrespondence source (relationEvaluation R P)) :
    WeakCorrespondence source (programSystem O (specialized rows (relationGraph R) P)) where
  related a s := ∃ M, C.related a M ∧ ReadsBag s M
  shows a s := ∃ M, C.shows a M ∧ ReadsBag s M
  shows_unique := by
    rintro a b s ⟨M, shownA, readsA⟩ ⟨M', shownB, readsB⟩
    have same : M = M' :=
      readsAs_unique (ReadsBag.readsAs readsA).1 (ReadsBag.readsAs readsA).2 (ReadsBag.readsAs readsB).2
    subst same
    exact C.shows_unique shownA shownB
  potential a s := C.potential a (bagRead s)
  readStep := by
    rintro a s s' ⟨M, related, reads⟩ stepped
    obtain ⟨M', rewritten, reads'⟩ := relationStep_of_fires noCollect guards restricted stepped reads
    rcases C.readStep related rewritten with ⟨related', lower⟩ | ⟨b, sourceStep, related', shown⟩
    · refine Or.inl ⟨⟨M', related', reads'⟩, ?_⟩
      show C.potential a (bagRead s') < C.potential a (bagRead s)
      rw [bagRead_eq reads', bagRead_eq reads]
      exact lower
    · exact Or.inr ⟨b, sourceStep, ⟨M', related', reads'⟩, ⟨M', shown, reads'⟩⟩
  forward := by
    rintro a b s ⟨M, related, reads⟩ sourceStep
    obtain ⟨M₁, M₂, silentPath, stepped, related₂, shown₂⟩ := C.forward related sourceStep
    have lifted : ∀ {X Y : Multiset Expr},
        Relation.ReflTransGen (SilentStep (relationEvaluation R P) C.related C.potential a) X Y →
        ∀ {x : SState O}, ReadsBag x X → ∃ y, Relation.ReflTransGen (SilentStep
          (programSystem O (specialized rows (relationGraph R) P))
          (fun a s => ∃ M, C.related a M ∧ ReadsBag s M) (fun a s => C.potential a (bagRead s)) a) x y ∧
          ReadsBag y Y := by
      intro X Y path
      induction path with
      | refl => exact fun {x} readsX => ⟨x, .refl, readsX⟩
      | tail _ silent reached =>
          intro x readsX
          obtain ⟨y₁, path₁, reads₁⟩ := reached readsX
          obtain ⟨y₂, stepped₂, reads₂⟩ := fires_of_relationStep noCollect guards restricted silent.1 reads₁
          refine ⟨y₂, path₁.tail ⟨stepped₂, ⟨_, silent.2.1, reads₂⟩, ?_⟩, reads₂⟩
          show C.potential a (bagRead y₂) < C.potential a (bagRead y₁)
          rw [bagRead_eq reads₂, bagRead_eq reads₁]
          exact silent.2.2
    obtain ⟨y₁, path, reads₁⟩ := lifted silentPath reads
    obtain ⟨y₂, stepped₂, reads₂⟩ := fires_of_relationStep noCollect guards restricted stepped reads₁
    exact ⟨y₁, y₂, path, stepped₂, ⟨M₂, related₂, reads₂⟩, ⟨M₂, shown₂, reads₂⟩⟩

/-- **The lifted potential is the potential of the bag a state reads as.** -/
theorem liftWeak_potential {noCollect : ∀ ρ ∈ P, ρ.rule.collect = []}
    {guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true} {restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith}
    {C : WeakCorrespondence source (relationEvaluation R P)} {a : source.Term} {s : SState O} {M : Multiset Expr}
    (reads : ReadsBag s M) : (liftWeak (O := O) noCollect guards restricted C).potential a s = C.potential a M := by
  show C.potential a (bagRead s) = C.potential a M
  rw [bagRead_eq reads]

end Lift

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.liftWeak
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.liftWeak_potential
