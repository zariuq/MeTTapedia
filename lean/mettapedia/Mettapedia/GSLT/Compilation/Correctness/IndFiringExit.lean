module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringCoverage

/-!
# A forced exit from an equation class

The rule check inspects all resolutions of each output. A selected
head is stable under conversion and absent from every such output.
Thus no movement can return to a point with that head, even when the
assignment or its supporting judgments are unknown before the firing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.IndexedOperational
open OperationalColimits (inject stage_relation_same_route_iff reduction_iff_has_stage_reduction)
open Mettapedia.CategoryTheory (IndDiagram)
open _root_.CategoryTheory
open ScopedPatterns (emit build lowerAt)
open ScopedPremiseCorrespondence
open HeadSeparation (observes)

variable {n : Nat} {A : SharedStage n}

/-- Every resolved right side must have a known, unmarked constructor.
The formation filter can only remove alternatives from this test. -/
def exits (A : SharedStage n) (mark : String → Bool) : Bool :=
  let base := A.reading.entry.literals
  let l := A.program.signature
  HeadSeparation.check mark base l && l.rewrites.all fun rule =>
    (CollectionViews.choices base (ResolvedCollections.body rule)).all fun cs =>
      match ResolvedCollections.resolve base l rule cs with
      | .error _ => true
      | .ok row => match row.right with
        | .apply f _ => !mark f
        | _ => false

theorem exit_at {mark : String → Bool} (ok : A.exits mark) (v : A.program.Visit) :
    ∃ f xs, v.result.source.right = .apply f xs ∧ mark f = false := by
  have site := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
    (List.get_mem A.program.signature.rewrites v.offer.position)
  have here := List.all_eq_true.mp site _ v.reading.offered
  obtain ⟨raw,selected,_,projection,_⟩ := v.choices
  rw [selected] at here
  rw [(ResolvedCollections.projected projection).shape.2.2.2]
  cases h : raw.source.right <;> simp [h] at here
  exact ⟨_,_,rfl,here⟩

/-- The template has this head for every binding policy, including
computed and contextual arguments. -/
theorem emitting {r : RewriteRule} {bs t f xs} (mark : String → Bool)
    (head : r.right = .apply f xs)
    (out : emit (RequestInputs.result .schematic r) bs = some t) : observes mark t = mark f := by
  unfold RequestInputs.result at out
  cases opt : r.bindings with
  | none =>
    simp only [opt,head,emit,lowerAt,build,Option.map_eq_some_iff] at out
    obtain ⟨_,_,rfl⟩ := out
    rfl
  | some spec =>
    cases comp : computedResult r spec <;>
      simp only [opt,comp,head,ite_true,Bool.false_eq_true,ite_false,emit,lowerAt,build,
        Option.map_eq_some_iff] at out <;>
      obtain ⟨_,_,rfl⟩ := out <;> rfl

theorem exit_step {mark : String → Bool} (ok : A.exits mark) {x y : A.State}
    (step : A.Step x y) : observes mark y.term = false := by
  have outputs {env judge Γ a b s w t vs}
      (fire : TypedFirings.Fires (TypedFirings.compile env A.program.sites) judge Γ a b s w t vs) :
      observes mark t = false := by
    cases fire with
    | rule i _ _ _ _ made _ =>
      obtain ⟨f,xs,head,off⟩ := exit_at ok i
      exact (emitting mark head made).trans off
  obtain ⟨m,ends⟩ := (Movement.covers x y).mpr step
  obtain ⟨_,_,fire⟩ := m.firing.issued
  obtain ⟨_,_,_,_,after⟩ := m.after
  have same := HeadSeparation.invariant mark (Bool.and_eq_true_iff.mp ok).1 after
  rw [(Prod.mk.inj ends).2,outputs fire] at same
  exact same.symm

/-- Only stages reached from the chosen origin need the head test.
They need not use the same test. -/
theorem no_return_at (X : IndDiagram (SharedStage n)) {i : X.I} (x : (X.F.obj i).State)
    (later : ∀ j (a : i ⟶ j), ∃ mark, (X.F.obj j).exits mark ∧
      observes mark ((X.F.map a).mapState x).term) :
    ¬ (indAmbient X).Step (Movement.point X i x) (Movement.point X i x) := by
  let D := X.F ⋙ sharedOperational n
  intro loop
  obtain ⟨j,a,step⟩ := (stage_relation_same_route_iff D
    (fun k => (D.obj k).theory.Step) (fun {_ _} a {_ _} => (D.map a).mapStep)
    (i := i) x x).mp ((reduction_iff_has_stage_reduction D).mp loop)
  obtain ⟨mark,ok,seen⟩ := later j a
  exact Bool.noConfusion (seen.symm.trans (exit_step ok step))

/-- The complement of the starting equation class. -/
def elsewhere (T : GSLT) (x : T.Term) : EquationPredicate T :=
  ⟨fun y => ¬ T.Equiv y x,fun {_ _} e =>
    not_congr ⟨T.equations.iseqv.trans (T.equations.iseqv.symm e),T.equations.iseqv.trans e⟩⟩

/-- A new enabled exit separates both reachability observations. The
outgoing universal test alone also holds at the old, blocked state. -/
theorem forced_exit {S T : GSLT.{0}} (f : OperationalTranslation S T) {x : S.Term} {y : T.Term}
    (stuck : ∀ z, ¬ S.Step x z) (moves : T.Step (f.mapTerm x) y)
    (leaves : ¬ T.Step (f.mapTerm x) (f.mapTerm x)) :
    let P := elsewhere T (f.mapTerm x)
    let Q := f.equationMap.pullback P
    allNext P (f.mapTerm x) ∧ allNext Q x ∧
    semanticReach T P (f.mapTerm x) ∧ ¬ semanticReach S Q x ∧
    mustReach P (f.mapTerm x) ∧ ¬ mustReach Q x := by
  intro P Q
  have all : allNext P (f.mapTerm x) :=
    fun _ edge same => leaves (T.rewrites_resp_right edge same)
  have missing : ¬ Q x := fun hit => hit (T.equations.iseqv.refl _)
  refine ⟨all,fun z edge => (stuck z edge).elim,⟨y,.step moves (.refl _),all y moves⟩,?_,
    .progress ⟨y,moves⟩ (fun z edge => .hit (all z edge)),?_⟩
  · rintro ⟨z,path,goal⟩
    cases path with
    | refl => exact missing goal
    | step edge _ => exact stuck _ edge
  · intro h
    cases h with
    | hit yes => exact missing yes
    | progress enabled _ => exact enabled.elim stuck

#print axioms exit_step
#print axioms no_return_at
#print axioms forced_exit

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage
