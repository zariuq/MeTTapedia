module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleOrder
import Mathlib.Data.List.Nodup

/-!
# Acceptance of a schedule

Any ordering that passes the dependency and freshness test has
space for all of its reference records, and has no further term
questions. The result holds for every external alphabet containing
the eight distinct addresses and for both natural eliminators.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open DeclarationOrder (Library)
open MixedArticleAgreement (Action publications questions Question)
open RawPublications (MayAsk Fits)
open LeanDeclarations.Revised (Builds collect)
open SelectedSpine (Host)
open Execution (Checks)

namespace CanonicalSchedule

noncomputable section

def published : List Command → List Item
  | [] => []
  | .publish i :: rest => i :: published rest
  | .ask _ _ :: rest => published rest

theorem records (t : Theory) (large : Bool) (xs : List Command) :
    IndependentFamilies.names t (publications (actions large xs)) = (published xs).flatMap exports := by
  induction xs with
  | nil => rfl
  | cons step xs ih =>
    cases step with
    | ask => exact ih
    | publish i =>
      rw [actions,publications,IndependentFamilies.cons,exported,ih,published,List.flatMap_cons]

theorem fresh {past : List Item} {xs : List Command} (ready : ordered past xs = true) :
    (published xs).Nodup ∧ ∀ i ∈ published xs, i ∉ past := by
  induction xs generalizing past with
  | nil => simp [published]
  | cons step xs ih =>
    cases step with
    | ask i => exact ih (Bool.and_eq_true_iff.mp ready).2
    | publish i =>
      simp only [ordered,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at ready
      obtain ⟨unique,unused⟩ := ih ready.2
      rw [published,List.nodup_cons,List.forall_mem_cons]
      refine ⟨⟨fun hit => unused i hit List.mem_cons_self,unique⟩,ready.1.1,?_⟩
      exact fun j later earlier => unused j later (.tail _ earlier)

theorem vacant_questions (t : Theory) (large : Bool) (xs : List Command) :
    ∀ q ∈ questions t (actions large xs), MayAsk q.1 q.2 := by
  induction xs generalizing t with
  | nil => simp [actions,questions]
  | cons step xs ih =>
    cases step with
    | publish i => exact ih (event large i |>.commit t)
    | ask i role =>
      rw [actions,questions,List.forall_mem_cons]
      refine ⟨.inl ?_,ih t⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at role
      rcases role with rfl | rfl | rfl <;> exact ⟨_,rfl⟩

theorem space (large : Bool) {xs : List Command} (ready : ordered [] xs = true) :
    Fits .empty (actions large xs) := by
  refine ⟨RawPublications.Space.start.mpr ?_,vacant_questions _ _ _⟩
  rw [records,List.nodup_flatMap]
  exact ⟨fun i _ => distinct i,(fresh ready).1.imp (fun h => apart _ _ h)⟩

theorem no_terms (large : Bool) (i : Item) : RawArticle.terms (event large i) = [] := by
  cases i <;> rfl

theorem no_questions (t : Theory) (large : Bool) (xs : List Command) :
    RawArticle.pending t (actions large xs) = [] := by
  induction xs generalizing t with
  | nil => rfl
  | cons step xs ih =>
    cases step <;> rw [actions,RawArticle.pending,no_terms,List.map_nil,List.nil_append,ih]

variable {N : Type} [DecidableEq N] {f : Item → N} (M : Places N)
    (one : Function.Injective f) (large : Bool)

include one

theorem assigned {label : N → _root_.Lean.Name} (names : ∀ i, label (f i) = owner i)
    (old : Library N) (t : Theory) (xs : List Command) :
    RawArticle.File M (alphabet f) label .standard .open old t
      (article f large xs) (actions large xs) := by
  induction xs generalizing old t with
  | nil => exact .empty
  | cons step xs ih =>
    cases step with
    | publish i =>
      refine .publish ?_ (reserved one large i) (ih _ _)
      rw [names]
      exact submission large i
    | ask i => exact .ask (submission large i) (ih _ _)

theorem file (old : Library N) (t : Theory) (xs : List Command) :
    RawArticle.File M (alphabet f) (refer f) .standard .open old t
      (article f large xs) (actions large xs) :=
  assigned M one large (fun i => by rw [refer,Function.leftInverse_invFun one i]) old t xs

include M

theorem accepted {xs : List Command} (ready : ordered [] xs = true) :
    (∀ F : Host N, Checks F .open [] (article f large xs)) ∧
    Builds .standard (result .empty (publications (actions large xs)))
      (collect .empty .empty (publications (actions large xs))) ∧
    ∀ q ∈ questions .empty (actions large xs), Question .standard q.1 q.2 := by
  apply (file M one large [] .empty xs).both rfl (space large ready) ((scope_iff one large [] xs).mpr ready)
  rw [no_questions]
  intro _ bad
  cases bad

theorem criterion (F : Host N) (xs : List Command) :
    Checks F .open [] (article f large xs) ↔ ordered [] xs = true :=
  ⟨fun run => (scope_iff one large [] xs).mp (DeclarationOrder.scoped_steps run),
    fun ready => (accepted M one large ready).1 F⟩

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
