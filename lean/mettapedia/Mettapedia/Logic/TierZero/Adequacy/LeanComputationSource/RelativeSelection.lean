module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Independent
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleEncoding
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Composing proof articles after a populated prefix

A worker may see a version of the supporting library with hidden proof bodies. The terms of the worker's own file are still checked in full. Different program interpretations can handle successive pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RelativeSelection

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open Files (Names)
open Articles (Policy publishing)
open Execution (Checks)
open OriginalArticle (Steps)
open DeclarationOrder (Library after tasks Ready Allows)
open UnseenValues (AlikeLists Alike)

variable {N : Type} {old short now : Library N} {p : Policy}
    {F G : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    (M : Places N) (C : GuardedPremises.Interpretation (Names N))

theorem same (old : Library N) : AlikeLists old old := by
  induction old with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl,.same _⟩ ih

variable [DecidableEq N] {xs ys : Steps N p}

theorem changed (like : AlikeLists old short) :
    Ready C p (tasks old xs) ↔ Ready C p (tasks short xs) := by
  induction xs generalizing old short with
  | nil => rfl
  | cons step xs ih =>
    cases step with
    | «lemma» => exact ih like
    | require s =>
      rw [tasks,tasks,Ready,Ready,List.forall_mem_cons,List.forall_mem_cons]
      exact and_congr (UnseenValues.admitted_iff like) (ih like)
    | publish i s =>
      rw [tasks,tasks,Ready,Ready,List.forall_mem_cons,List.forall_mem_cons]
      exact and_congr (UnseenValues.admitted_iff like)
        (ih (old := (i,s)::old) (short := (i,s)::short) (.cons ⟨rfl,.same s⟩ like))

include M in
/-- The receiving program may start at a nonempty library containing
shortened bodies. All questions in the new article still have their
original meaning over the full earlier declarations. -/
theorem selections (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (ordered : (old.map Prod.fst).Nodup) (like : AlikeLists old short) :
    Checks F p short xs ↔
      (publishing N p).Scoped (old.map Prod.fst) xs ∧ Ready C p (tasks old xs) := by
  constructor
  · intro run
    have ids := like.names
    have scope := DeclarationOrder.scoped_steps run
    rw [← ids] at scope
    exact ⟨scope,(DeclarationOrder.steps_iff C scope).mp
      (UnseenValues.session_accepts_short (C := F) M C like (ids ▸ ordered) (run.short F))⟩
  · rintro ⟨scope,ready⟩
    exact ProgramSelection.assemble M C F (like.names ▸ scope) ((changed C like).mp ready)

include M in
theorem at_prefix (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (ordered : (old.map Prod.fst).Nodup) :
    Checks F p old xs ↔
      (publishing N p).Scoped (old.map Prod.fst) xs ∧ Ready C p (tasks old xs) :=
  selections M C F ordered (same old)

include M in
theorem move (ordered : (old.map Prod.fst).Nodup) (like : AlikeLists old short)
    (run : Checks F p short xs) : Checks G p old xs := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  exact (at_prefix M I G ordered).mpr ((selections M I F ordered like).mp run)

theorem ordered_after (ordered : (old.map Prod.fst).Nodup) (run : Checks F p old xs) :
    ((after old xs).map Prod.fst).Nodup := by
  exact HeaderFacts.prefix_names (old := old) (xs := xs) (ys := []) ordered
    (by rw [List.append_nil]; exact DeclarationOrder.scoped_steps run)

theorem scope_append :
    (publishing N p).Scoped (old.map Prod.fst) (xs ++ ys) ↔
      (publishing N p).Scoped (old.map Prod.fst) xs ∧
        (publishing N p).Scoped ((after old xs).map Prod.fst) ys := by
  induction xs generalizing old with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | cons a xs ih =>
    cases a with
    | «lemma» => exact ⟨False.elim,fun h => False.elim h.1⟩
    | require s =>
      rw [List.cons_append,Page.Publishing.Scoped,Page.Publishing.Scoped,after]
      exact (and_congr_right (fun _ => ih (old := old))).trans and_assoc.symm
    | publish i s =>
      rw [List.cons_append,Page.Publishing.Scoped,Page.Publishing.Scoped,after]
      exact (and_congr_right (fun _ => ih (old := (i,s)::old))).trans and_assoc.symm

include M in
theorem splice (ordered : (old.map Prod.fst).Nodup)
    (priorRun : Checks F p old xs) (tail : Checks G p (after old xs) ys) :
    Checks F p old (xs ++ ys) := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  obtain ⟨scope,left⟩ := (at_prefix M I F ordered).mp priorRun
  obtain ⟨other,right⟩ := (at_prefix M I G (ordered_after ordered priorRun)).mp tail
  refine (at_prefix M I F ordered).mpr ⟨scope_append.mpr ⟨scope,other⟩,?_⟩
  rw [DeclarationOrder.tasks_append]
  exact List.forall_mem_append.mpr ⟨left,right⟩

include M in
theorem split (ordered : (old.map Prod.fst).Nodup)
    (all : Checks F p old (xs ++ ys)) :
    Checks F p old xs ∧ Checks F p (after old xs) ys := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  obtain ⟨scope,work⟩ := (at_prefix M I F ordered).mp all
  rw [DeclarationOrder.tasks_append] at work
  obtain ⟨before,rest⟩ := scope_append.mp scope
  obtain ⟨first,last⟩ := List.forall_mem_append.mp work
  exact ⟨ProgramSelection.assemble M I F before first,ProgramSelection.assemble M I F rest last⟩

include M in
theorem depends (ordered : (old.map Prod.fst).Nodup) (priorRun : Checks F p old xs)
    (like : AlikeLists (after old xs) short) :
    Checks F p old (xs ++ ys) ↔ Checks G p short ys := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have prior := ordered_after ordered priorRun
  exact ⟨fun full => (selections M I G prior like).mpr
    ((at_prefix M I F prior).mp (split M ordered full).2),
    fun tail => splice M ordered priorRun (move M (G := F) prior like tail)⟩

end RelativeSelection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
