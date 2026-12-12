module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.WeakLift
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreStuttering

/-!
# Rules with relation conditions on sets of rows, and on the set-store step

`SetStep R P` fires a rule with relation conditions (`RelationStep`) on the bag that holds each row of a set once, and
reads the result as a set. A firing that takes nothing is a step only when it adds a row, so a rule that only reads
and makes fires once for each instance; a firing that takes is a step whatever its result. `setEvaluation R P` is
this step as a system: `relationEvaluation` on sets.

Its target at one frame is the set-store step of the program at the graph of the relations
(`specialized rows (relationGraph R) P`), with one member per firing and checks after tells. A stuttering firing is one
whose result is the state; the set store has an axis for which of them are steps (`SetStore.Stuttering`):
* With stuttering firings that take as steps (`setStoreSystem R P .taking`), the step from the encodings of a set is
  `SetStep` (`disciplinedStepWith_taking_iff`). A one-member firing from the state that holds the encodings of a set
  settles to a rewrite of the set's bag by one rule (`fired_of_candidate`); its result holds the encodings of the
  rewritten bag; it takes a row exactly when its rule does. Conversely every rewrite is such a firing
  (`candidate_of_fired`).
* With no stuttering firing as a step (`setStoreSystem R P .none`, whose step is `SetStoreSyntax.DisciplinedStep`), it
  is `SetStep` restricted to steps that change the set (`disciplinedStep_iff`).
* **The lift** (`liftSetWeak`): a weak correspondence into `setEvaluation R P` is one into `setStoreSystem R P .taking`.
  It relates a source term to the encodings of a set related to it, has the same potential and the same observation.

The hypotheses are those of `relations_fragment`: rules collect nothing, checks are guards, and rules are
range-restricted.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions

open Mettapedia.Logic.LP
open Mettapedia.GSLT
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open NamesOnTheStep (Expr)
open OneFrame (Terms)
open JointFirings
open Presentation.Schematic
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines (Reads ReadsBag reads_of_ground)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)

universe uS

/-! ## Sets of rows -/

section Sets

variable (R : Relations) (P : Set (RuleWithCondition ℕ Tm))

/-- **One firing on a set of rows**: a rule with relation conditions fires on the bag that holds each row of the set
once, and the result is read as a set. A firing that takes nothing is a step only when it adds a row. -/
def SetStep (S S' : Finset Expr) : Prop :=
  ∃ ρ ∈ P, ∃ next : Multiset Expr, RelationStep R ρ S.val next ∧ S' = next.toFinset ∧
    (ρ.rule.body.take = [] → S' ≠ S)

/-- **The evaluation of rules with relation conditions on sets of rows.** -/
def setEvaluation : GSLT := equalityGSLT (Finset Expr) (SetStep R P)

/-- **The set-store step of the program at the graph of the relations**, at one frame and at a point of the stuttering
axis: one member per firing, and checks after tells. -/
abbrev setStoreSystem (stuttering : SetStore.Stuttering) : GSLT :=
  equalityGSLT (Finset Tm)
    (SetStoreSyntax.DisciplinedStepWith stuttering .one .afterTells (specialized rows (relationGraph R) P))

end Sets

/-! ## The state that holds a set -/

/-- **The state that holds the encodings of a set of rows reads as the set's bag.** -/
theorem represent_readsBag (S : Finset Expr) : ReadsBag (SetStore.represent (S.image toTerm)) S.val := by
  classical
  have : Nonempty Expr := ⟨.sym 0⟩
  refine ⟨fun o => Function.invFun toTerm o.1, reads_of_ground (fun o present => ?_) (fun e inside => ?_), ?_⟩
  · obtain ⟨value, inImage, rfl⟩ := Finset.mem_image.mp present
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp inImage
    exact (congrArg toTerm (Function.leftInverse_invFun toTerm_injective e)).symm
  · exact absurd inside List.not_mem_nil
  · have pairs : Set.InjOn (fun value : Tm => (value, (0 : ℕ))) ↑(S.image toTerm) :=
      fun _ _ _ _ same => congrArg Prod.fst same
    show (((S.image toTerm).image fun value : Tm => (value, (0 : ℕ))).val.map
      fun o => Function.invFun toTerm o.1) = S.val
    rw [Finset.image_val_of_injOn pairs, Finset.image_val_of_injOn toTerm_injective.injOn, Multiset.map_map,
      Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id S.val]
    exact Multiset.map_congr rfl fun e _ => Function.leftInverse_invFun toTerm_injective e

/-- **The set a set of encodings reads back as.** -/
noncomputable def setRead (T : Finset Tm) : Finset Expr := T.preimage toTerm toTerm_injective.injOn

theorem setRead_image (S : Finset Expr) : setRead (S.image toTerm) = S := by
  ext e
  simp [setRead, toTerm_injective.mem_finset_image]

/-- **Encodings of two sets that are the same up to the names of unknowns are equal**, and so are the sets. -/
theorem sameRows_image_eq {S S' : Finset Expr}
    (same : SetStore.SameRows (S.image toTerm) (S'.image toTerm)) : S' = S := by
  obtain ⟨names, renamed⟩ := same
  have fixed : (S.image toTerm).image (UnificationRenaming.rename names) = S.image toTerm := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro e _
    exact applyTerm_toTerm (fun v => .var (names v)) e
  rw [fixed] at renamed
  exact Finset.image_injective toTerm_injective renamed

/-! ## One firing of the set store is one rewrite of the set -/

section Firing

variable {R : Relations} {P : Set (RuleWithCondition ℕ Tm)}

/-- **A one-member firing of the set store from the encodings of a set is a rewrite of the set's bag** by a rule with
relation conditions: its result holds the encodings of the rewritten bag, and it takes a row exactly when the rule
does. -/
theorem fired_of_candidate (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    {S : Finset Expr} {candidate : SetStore.Candidate (specialized rows (relationGraph R) P)}
    (one : candidate.members.length = 1) (yes : candidate.Admits X (SetStore.represent (S.image toTerm)))
    {answer : Subst rowSig}
    (accepted : unifyTotal (candidate.information X (SetStore.represent (S.image toTerm))) = some answer) :
    ∃ ρ ∈ P, ∃ next : Multiset Expr, RelationStep R ρ S.val next ∧
      SetStore.setResult (S.image toTerm) candidate answer = next.toFinset.image toTerm ∧
      (candidate.selection.taken = [] ↔ ρ.rule.body.take = []) := by
  have setIs := SetStore.setResult_eq_occurrence_support (S.image toTerm) candidate yes answer
  have solved : A.Models answer (candidate.result X (SetStore.represent (S.image toTerm))).knowledge :=
    unifyTotal_sound _ _ accepted
  obtain ⟨x, members⟩ := candidate
  obtain ⟨m, rfl⟩ : ∃ m, members = [m] := List.length_eq_one_iff.mp one
  have fires : m.firing.Admits X (SetStore.represent (S.image toTerm)) := (Bag.admits_single X _ m).mp yes
  obtain ⟨ρ, inP, points, lengths, onGraph, ruleIs⟩ := mem_specialized.mp m.member
  obtain ⟨next, rewrites, readsNext⟩ := readsBag_backward_determined (represent_readsBag S) m.firing fires
    (makesDetermined_of_writes (relations_fragment noCollect guards restricted m.rule m.member).2.2)
  have rewrites' : Machines.Rewrites [ρ.at rows points] S.val next := by
    rw [← ruleIs]
    exact rewrites
  have resultIs := Bag.result_single X (SetStore.represent (S.image toTerm)) m
  rw [resultIs] at solved
  obtain ⟨rowsF, readsF, bagIs⟩ := readsNext
  refine ⟨ρ, inP, next, (relationStep_iff R ρ _ _).mpr ⟨points, lengths, onGraph, rewrites'⟩, ?_, ?_⟩
  · rw [setIs, resultIs, ← bagIs]
    show (m.firing.result X _).present.image (fun o => answer.applyTerm ((m.firing.result X _).label o)) = _
    rw [Finset.image_congr (by intro o present; exact readsF.reads answer solved o present)]
    exact Finset.image_image.symm
  · have lengthIs : m.rule.body.take.length = m.selection.taken.length :=
      (yes.1.2.2.2 m (List.mem_singleton_self m)).1
    have takeIs : m.rule.body.take = ρ.rule.body.take := by
      rw [ruleIs, RuleWithCondition.at_take]
    have takenIs : (⟨x, [m]⟩ : SetStore.Candidate (specialized rows (relationGraph R) P)).selection.taken =
        m.selection.taken := congrArg (·.taken) (Bag.selection_single m)
    rw [takenIs, ← takeIs]
    constructor
    · intro none
      rw [none, List.length_nil] at lengthIs
      exact List.eq_nil_of_length_eq_zero lengthIs
    · intro none
      rw [none, List.length_nil] at lengthIs
      exact List.eq_nil_of_length_eq_zero lengthIs.symm

/-- **A rewrite of a set's bag by a rule with relation conditions is a one-member firing of the set store** from the
encodings of the set, whose result holds the encodings of the rewritten bag and which takes a row exactly when the
rule does. -/
theorem candidate_of_fired (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    {S : Finset Expr} {ρ : RuleWithCondition ℕ Tm} (inP : ρ ∈ P) {next : Multiset Expr}
    (fired : RelationStep R ρ S.val next) :
    ∃ candidate : SetStore.Candidate (specialized rows (relationGraph R) P), candidate.members.length = 1 ∧
      candidate.Admits X (SetStore.represent (S.image toTerm)) ∧ ∃ answer : Subst rowSig,
        unifyTotal (candidate.information X (SetStore.represent (S.image toTerm))) = some answer ∧
        SetStore.setResult (S.image toTerm) candidate answer = next.toFinset.image toTerm ∧
        (candidate.selection.taken = [] ↔ ρ.rule.body.take = []) := by
  have : Infinite (Tm × ℕ) := Infinite.of_injective (fun n : ℕ => ((Term.var n : Tm), n))
    fun _ _ same => congrArg Prod.snd same
  obtain ⟨points, lengths, onGraph, rewrites⟩ := (relationStep_iff R ρ _ _).mp fired
  have member : ρ.at rows points ∈ specialized rows (relationGraph R) P := at_mem_specialized inP lengths onGraph
  obtain ⟨g, admitted, isRule, readsNext⟩ := readsBag_forward_determined member
    (relations_fragment noCollect guards restricted _ member) (represent_readsBag S) rewrites
  have yes : (Bag.single g).Admits X (SetStore.represent (S.image toTerm)) :=
    (Bag.single_admits_iff X _ g).mpr admitted
  have resultIs := Bag.single_result X (SetStore.represent (S.image toTerm)) g
  obtain ⟨rowsF, readsF, bagIs⟩ := readsNext
  have consistent : A.Consistent ((Bag.single g).information X (SetStore.represent (S.image toTerm))) := by
    have solvable := readsF.solvable
    rw [← resultIs] at solvable
    exact solvable
  obtain ⟨answer, accepted⟩ := (FirstOrder.accepted_iff_consistent
    ((Bag.single g).information X (SetStore.represent (S.image toTerm)))).mpr consistent
  refine ⟨Bag.single g, rfl, yes, answer, accepted, ?_, ?_⟩
  · have solved : A.Models answer (g.result X (SetStore.represent (S.image toTerm))).knowledge := by
      have models : A.Models answer ((Bag.single g).result X (SetStore.represent (S.image toTerm))).knowledge :=
        unifyTotal_sound _ _ accepted
      rw [resultIs] at models
      exact models
    rw [SetStore.setResult_eq_occurrence_support _ _ yes answer, resultIs, ← bagIs]
    show (g.result X _).present.image (fun o => answer.applyTerm ((g.result X _).label o)) = _
    rw [Finset.image_congr (by intro o present; exact readsF.reads answer solved o present)]
    exact Finset.image_image.symm
  · have lengthIs : g.rule.body.take.length = g.selection.taken.length :=
      (yes.1.2.2.2 (Member.ofFiring g) (List.mem_singleton_self _)).1
    have takeIs : g.rule.body.take = ρ.rule.body.take := by
      rw [isRule, RuleWithCondition.at_take]
    have takenIs : (Bag.single g).selection.taken = g.selection.taken :=
      congrArg (·.taken) (Bag.selection_single (Member.ofFiring g))
    rw [takenIs, ← takeIs]
    constructor
    · intro none
      rw [none, List.length_nil] at lengthIs
      exact List.eq_nil_of_length_eq_zero lengthIs
    · intro none
      rw [none, List.length_nil] at lengthIs
      exact List.eq_nil_of_length_eq_zero lengthIs.symm

/-- **With stuttering firings that take as steps, the set-store step from the encodings of a set is the step on
sets.** -/
theorem disciplinedStepWith_taking_iff (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    {S : Finset Expr} {after : Finset Tm} :
    SetStoreSyntax.DisciplinedStepWith .taking .one .afterTells (specialized rows (relationGraph R) P)
        (S.image toTerm) after ↔ ∃ S', SetStep R P S S' ∧ after = S'.image toTerm := by
  constructor
  · rintro ⟨candidate, -, yes, one, answer, accepted, result, counts⟩
    obtain ⟨ρ, inP, next, fired, setIs, takes⟩ := fired_of_candidate noCollect guards restricted one yes accepted
    refine ⟨next.toFinset, ⟨ρ, inP, next, fired, rfl, fun none same => ?_⟩, result.trans setIs⟩
    apply counts (takes.mpr none)
    rw [result, setIs, same]
    exact SetStore.sameRows_refl _
  · rintro ⟨S', ⟨ρ, inP, next, fired, rfl, progress⟩, rfl⟩
    obtain ⟨candidate, one, yes, answer, accepted, setIs, takes⟩ :=
      candidate_of_fired noCollect guards restricted inP fired
    exact ⟨candidate, fun empty => by simp [empty] at one, yes, one, answer, accepted, setIs.symm,
      fun none same => progress (takes.mp none) (sameRows_image_eq same)⟩

/-- **With no stuttering firing as a step, the set-store step from the encodings of a set is the step on sets that
changes the set.** -/
theorem disciplinedStep_iff (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    {S : Finset Expr} {after : Finset Tm} :
    SetStoreSyntax.DisciplinedStep .one .afterTells (specialized rows (relationGraph R) P) (S.image toTerm) after ↔
      ∃ S', SetStep R P S S' ∧ S' ≠ S ∧ after = S'.image toTerm := by
  constructor
  · rintro ⟨candidate, -, yes, one, answer, accepted, result, changed⟩
    obtain ⟨ρ, inP, next, fired, setIs, -⟩ := fired_of_candidate noCollect guards restricted one yes accepted
    have differs : next.toFinset ≠ S := fun same => changed (by
      rw [result, setIs, same]
      exact SetStore.sameRows_refl _)
    exact ⟨next.toFinset, ⟨ρ, inP, next, fired, rfl, fun _ => differs⟩, differs, result.trans setIs⟩
  · rintro ⟨S', ⟨ρ, inP, next, fired, rfl, -⟩, differs, rfl⟩
    obtain ⟨candidate, one, yes, answer, accepted, setIs, -⟩ := candidate_of_fired noCollect guards restricted inP fired
    exact ⟨candidate, fun empty => by simp [empty] at one, yes, one, answer, accepted, setIs.symm,
      fun same => differs (sameRows_image_eq same)⟩

end Firing

/-! ## The lift -/

section Lift

variable {source : GSLT.{uS}} {R : Relations} {P : Set (RuleWithCondition ℕ Tm)}

/-- **A weak correspondence to the evaluation on sets is one to the set-store step of the program**, relating a source
term to the encodings of a set related to it: one firing for one step, the same potential, the same observation. -/
noncomputable def liftSetWeak (noCollect : ∀ ρ ∈ P, ρ.rule.collect = [])
    (guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true) (restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith)
    (C : WeakCorrespondence source (setEvaluation R P)) : WeakCorrespondence source (setStoreSystem R P .taking) where
  related a T := ∃ S : Finset Expr, C.related a S ∧ T = S.image toTerm
  shows a T := ∃ S : Finset Expr, C.shows a S ∧ T = S.image toTerm
  shows_unique := by
    rintro a b T ⟨S, shownA, rfl⟩ ⟨S', shownB, same⟩
    obtain rfl := Finset.image_injective toTerm_injective same
    exact C.shows_unique shownA shownB
  potential a T := C.potential a (setRead T)
  readStep := by
    rintro a T T' ⟨S, related, rfl⟩ stepped
    obtain ⟨S', setStep, rfl⟩ := (disciplinedStepWith_taking_iff noCollect guards restricted).mp stepped
    rcases C.readStep related setStep with ⟨related', lower⟩ | ⟨b, sourceStep, related', shown⟩
    · refine .inl ⟨⟨S', related', rfl⟩, ?_⟩
      show C.potential a (setRead (S'.image toTerm)) < C.potential a (setRead (S.image toTerm))
      rw [setRead_image S', setRead_image S]
      exact lower
    · exact .inr ⟨b, sourceStep, ⟨S', related', rfl⟩, ⟨S', shown, rfl⟩⟩
  forward := by
    rintro a b T ⟨S, related, rfl⟩ sourceStep
    obtain ⟨S₁, S₂, silentPath, stepped, related₂, shown₂⟩ := C.forward related sourceStep
    have lifted : ∀ {U V : Finset Expr},
        Relation.ReflTransGen (SilentStep (setEvaluation R P) C.related C.potential a) U V →
        Relation.ReflTransGen (SilentStep (setStoreSystem R P .taking)
          (fun a T => ∃ S : Finset Expr, C.related a S ∧ T = S.image toTerm)
          (fun a T => C.potential a (setRead T)) a) (U.image toTerm) (V.image toTerm) := by
      intro U V path
      induction path with
      | refl => exact .refl
      | @tail U' V' _ silent reached =>
          refine reached.tail ⟨(disciplinedStepWith_taking_iff noCollect guards restricted).mpr ⟨V', silent.1, rfl⟩,
            ⟨V', silent.2.1, rfl⟩, ?_⟩
          show C.potential a (setRead (Finset.image toTerm V')) < C.potential a (setRead (Finset.image toTerm U'))
          rw [setRead_image V', setRead_image U']
          exact silent.2.2
    exact ⟨S₁.image toTerm, S₂.image toTerm, lifted silentPath,
      (disciplinedStepWith_taking_iff noCollect guards restricted).mpr ⟨S₂, stepped, rfl⟩, ⟨S₂, related₂, rfl⟩,
      ⟨S₂, shown₂, rfl⟩⟩

/-- **The lifted potential is the potential of the set the state reads back as.** -/
theorem liftSetWeak_potential {noCollect : ∀ ρ ∈ P, ρ.rule.collect = []}
    {guards : ∀ ρ ∈ P, ρ.rule.body.checks.all isGuard = true} {restricted : ∀ ρ ∈ P, ρ.RangeRestrictedWith}
    {C : WeakCorrespondence source (setEvaluation R P)} {a : source.Term} {S : Finset Expr} :
    (liftSetWeak noCollect guards restricted C).potential a (S.image toTerm) = C.potential a S := by
  show C.potential a (setRead (S.image toTerm)) = C.potential a S
  rw [setRead_image]

end Lift

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.represent_readsBag
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.fired_of_candidate
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.candidate_of_fired
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.disciplinedStepWith_taking_iff
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.disciplinedStep_iff
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.liftSetWeak
