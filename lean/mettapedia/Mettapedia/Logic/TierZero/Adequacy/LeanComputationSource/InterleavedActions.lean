module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleInterleaving
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryContinuation

/-!
# Independent publications with provisional questions

An ordinary assumption or definition may be checked between
publications without reserving a new name. Such a question
persists under growth. The order of the two branches can therefore
be chosen at every step including between dependent publications.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event)
open LeanDeclarations.Revised (Admits)
open IndependentFamilies (Sequence)

namespace IndependentArticles

open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open BranchSchedule (Verified)
open MixedArticleAgreement (Action Question publications questions)

variable {a : Action} {e : Event} {t u : Theory} {xs ys zs : List Action}

def OrdinaryQuestions (xs : List Action) :=
  ∀ e, Action.ask e ∈ xs → ∃ ci, e = .constant ci

theorem OrdinaryQuestions.tail (all : OrdinaryQuestions (a::xs)) : OrdinaryQuestions xs :=
  fun e here => all e (.tail _ here)

theorem provisional :
    Verified t (.ask e :: xs) ↔ Question .standard t e ∧ Verified t xs := by
  rw [Verified,publications,questions,List.forall_mem_cons]
  exact and_left_comm

theorem published :
    Verified t (.publish e :: xs) ↔ Admits .standard t e ∧ Verified (e.commit t) xs := by
  constructor
  · rintro ⟨declarations,queries⟩
    cases declarations with | next step later => exact ⟨step,later,queries⟩
  · exact fun h => ⟨.next h.1 h.2.1,h.2.2⟩

theorem questions_later (yes : Verified t xs) (ordinary : OrdinaryQuestions xs)
    (more : Grows t u) (issued : Sequence .standard u (publications xs)) :
    Verified u xs := by
  induction xs generalizing t u with
  | nil => exact ⟨.empty,by nofun⟩
  | cons a xs ih =>
    cases a with
    | ask e =>
      obtain ⟨ci,rfl⟩ := ordinary e List.mem_cons_self
      obtain ⟨here,later⟩ := provisional.mp yes
      exact provisional.mpr ⟨⟨here.1,DeclarationGrowth.single more here.1 here.2⟩,
        ih later ordinary.tail more issued⟩
    | publish e =>
      obtain ⟨here,later⟩ := published.mp yes
      cases issued with
      | next current rest =>
        exact published.mpr ⟨current,ih later ordinary.tail (PublicationOrder.commit more here) rest⟩

theorem actions (valid : t.Valid) (left : Verified t xs) (right : Verified t ys)
    (one : OrdinaryQuestions xs) (two : OrdinaryQuestions ys)
    (apart : List.Disjoint (IndependentFamilies.names t (publications xs))
      (IndependentFamilies.names t (publications ys)))
    (order : Shuffle xs ys zs) : Verified t zs := by
  induction order generalizing t with
  | nil => exact ⟨.empty,by nofun⟩
  | @left a _ _ _ _ ih =>
    cases a with
    | ask e =>
      obtain ⟨here,later⟩ := provisional.mp left
      exact provisional.mpr ⟨here,ih valid later right one.tail two apart⟩
    | publish e =>
      obtain ⟨step,later⟩ := published.mp left
      obtain ⟨more,next⟩ := step.step.preserves valid
      obtain ⟨issued,separate⟩ := step_across valid step right.1 apart
      exact published.mpr ⟨step,ih next later (questions_later right two more issued)
        one.tail two separate⟩
  | @right a _ _ _ _ ih =>
    cases a with
    | ask e =>
      obtain ⟨here,later⟩ := provisional.mp right
      exact provisional.mpr ⟨here,ih valid left later one two.tail apart⟩
    | publish e =>
      obtain ⟨step,later⟩ := published.mp right
      obtain ⟨more,next⟩ := step.step.preserves valid
      obtain ⟨issued,separate⟩ := step_across valid step left.1 apart.symm
      exact published.mpr ⟨step,ih next (questions_later left one more issued) later
        one two.tail separate.symm⟩

theorem project (order : Shuffle xs ys zs) :
    Shuffle (publications xs) (publications ys) (publications zs) := by
  induction order with
  | nil => exact .nil
  | @left a _ _ _ _ ih => cases a with | ask => exact ih | publish => exact .left ih
  | @right a _ _ _ _ ih => cases a with | ask => exact ih | publish => exact .right ih

theorem actions_iff (valid : t.Valid) (left : Verified t xs) (right : Verified t ys)
    (one : OrdinaryQuestions xs) (two : OrdinaryQuestions ys)
    (order : Shuffle xs ys zs) : Verified t zs ↔
      List.Disjoint (IndependentFamilies.names t (publications xs))
        (IndependentFamilies.names t (publications ys)) := by
  refine ⟨?_,fun apart => actions valid left right one two apart order⟩
  intro full
  have move := ((project order).perm_append.flatMap_right (LeanDeclarations.Revised.records t)).map ConstInfo.name
  have distinct := move.nodup_iff.mp (full.1.distinct valid).1
  change (IndependentFamilies.names t (publications xs ++ publications ys)).Nodup at distinct
  rw [emissions,List.nodup_append] at distinct
  exact fun n l r => distinct.2.2 n l n r rfl

theorem all_actions (valid : t.Valid) (one : OrdinaryQuestions xs) (two : OrdinaryQuestions ys) :
    (∀ zs, Shuffle xs ys zs → Verified t zs) ↔
      Verified t xs ∧ Verified t ys ∧
        List.Disjoint (IndependentFamilies.names t (publications xs))
          (IndependentFamilies.names t (publications ys)) := by
  constructor
  · intro every
    have serial := every _ (.append xs ys)
    have left := (Verified.append.mp serial).1
    have right := (Verified.append.mp (every _ (.append_commuted xs ys))).1
    exact ⟨left,right,(actions_iff valid left right one two (.append xs ys)).mp serial⟩
  · rintro ⟨left,right,apart⟩ _
    exact actions valid left right one two apart

end IndependentArticles
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
