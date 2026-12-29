module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleReference
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DependentOrders

/-!
# Changing the order of the stored declarations

Queries do not contribute entries. Permuting publications preserves
the source questions available afterwards. For two legal orders, the
reference theory is equal and the stored records and laws have the
same multiplicities.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open DeclarationOrder (Library after)
open MixedArticleAgreement (publications)
open LeanDeclarations.Revised (collect)
open SelectedSpine (Host)
open Execution (Checks)
open GuardedPremises (Query)
open Articles (Judged)
open Files (Names Issued)

namespace CanonicalSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {f : Item → N} {xs ys : List Command}

theorem posted (large : Bool) (xs : List Command) :
    publications (actions large xs) = (published xs).map (event large) := by
  induction xs with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd with
    | ask => exact ih
    | publish i => exact congrArg (List.cons (event large i)) ih

theorem stored (f : Item → N) (large : Bool) (old : Library N) (xs : List Command) :
    after old (article f large xs) =
      ((published xs).reverse.map (fun i => (f i,line f large i))) ++ old := by
  induction xs generalizing old with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd with
    | ask => exact ih _
    | publish i =>
      change after ((f i,line f large i)::old) (article f large rest) = _
      rw [ih,published,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        List.append_assoc,List.singleton_append]

theorem stored_perm (f : Item → N) (large : Bool) (old : Library N)
    (perm : (published xs).Perm (published ys)) :
    (after old (article f large xs)).Perm (after old (article f large ys)) := by
  rw [stored,stored]
  have backward := (List.reverse_perm _).trans (perm.trans (List.reverse_perm _).symm)
  exact (backward.map _).append_right _

theorem issued_same (f : Item → N) (large : Bool) (old : Library N)
    (perm : (published xs).Perm (published ys)) :
    Issued (after old (article f large xs)) = Issued (after old (article f large ys)) := by
  funext j
  exact propext (exists_congr fun e => and_congr_left' (stored_perm f large old perm).mem_iff)

theorem later (large : Bool) (F : Host N) (old : Library N) (q : Query Judged (Names N))
    (perm : (published xs).Perm (published ys)) :
    ContextualAnswer.Selected F (Issued (after old (article f large xs))) q ↔
      ContextualAnswer.Selected F (Issued (after old (article f large ys))) q := by
  rw [issued_same f large old perm]

theorem same_outcome (M : Places N) (one : Function.Injective f) (large : Bool)
    (F G : Host N) (left : ordered [] xs = true) (right : ordered [] ys = true)
    (perm : (published xs).Perm (published ys)) :
    Checks F .open [] (article f large xs) ∧ Checks G .open [] (article f large ys) ∧
    result .empty (publications (actions large xs)) = result .empty (publications (actions large ys)) ∧
    ∀ l, PublicationPermutation.Same (collect .empty l (publications (actions large xs)))
      (collect .empty l (publications (actions large ys))) := by
  have a := (criterion M one large F xs).mpr left
  have b := (criterion M one large G ys).mpr right
  refine ⟨a,b,PublicationPermutation.reorder Theory.init ((agreement M one large F xs).mp a).1
    ((agreement M one large G ys).mp b).1 ?_⟩
  rw [posted,posted]
  exact perm.map _

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
