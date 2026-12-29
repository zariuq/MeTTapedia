module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleDirectory

/-!
# Every published address survives the rest of the schedule

Separation is needed only on the finite set of keys in the article
and the reserved standard topics. Repeated questions neither add to
the directory nor require extra addresses.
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
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Layout (Request)
open Revision.Core (Event result)
open Revision
open CanonicalFamilies (Group)
open MutualBranches (Graph canonical options)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open DeclarationOrder (after)

variable {N : Type} [DecidableEq N] {f : Key → N} {large : Bool} {e : Entry} {g : Subject}
    {xs : List Command} {es : List Entry} {D : Index N} {a : N}

theorem Found.keep {e' : Entry} (seen : Found D a large e)
    (different : a ≠ f (key e')) (other : key e ≠ key e') :
    Found (put f large e' D) a large e where
  publication := by simp only [put,ite_eq_right different,seen.publication]
  primary := by
    have ne : owner (key e) ≠ owner (key e') := fun h =>
      other (exclusive (a := e') (h.symm ▸ included e'))
    simp only [put,ite_eq_right ne,seen.primary]
  position c hit := by
    have fresh : c ∉ exports e' := apart (a := e) (b := e') other hit
    simp only [put,ite_eq_right fresh,seen.position c hit]

theorem table_entry (large : Bool) (D : Index N) (unique : (es.map (f ∘ key)).Nodup)
    (used : e ∈ es) :
    Found (table f large es D) (f (key e)) large e := by
  induction es with
  | nil => cases used
  | cons h es ih =>
    rw [table,List.foldr_cons]
    obtain ⟨unused,distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp used with rfl | earlier
    · constructor <;> simp [put]
      intro c member
      exact fun bad => (bad member).elim
    · have diff : f (key e) ≠ f (key h) := fun eq => unused
        (List.mem_map.mpr ⟨e,earlier,eq⟩)
      exact (ih distinct earlier).keep diff (fun eq => diff (congrArg f eq))

omit [DecidableEq N] in
theorem addresses (one : Distinct f xs) (ready : ordered [] xs = true) :
    ((published xs).map (f ∘ key)).Nodup := by
  rw [← List.map_map]
  exact (fresh ready).1.map_on fun a first b second =>
    one a (List.mem_append_left _ first) b (List.mem_append_left _ second)

def directory (f : Key → N) (large : Bool) (xs : List Command) (D : Index N) :=
  table f large (published xs) D

theorem registered (large : Bool) (D : Index N) (one : Distinct f xs)
    (ready : ordered [] xs = true) (used : e ∈ published xs) (family : subject large e = some g) :
    Registered (directory f large xs D).book (f (key e)) g.request.d (Recursors.declared g.features) :=
  (table_entry large D (addresses one ready) used).found family

theorem library_lines (old : Library N) (f : Key → N) (large : Bool) (xs : List Command) :
    after old (article f large xs) =
      (published xs).reverse.map (fun e => (f (key e),line f large e)) ++ old := by
  induction xs generalizing old with
  | nil => rfl
  | cons c _ ih =>
    cases c with
    | ask => exact ih old
    | publish e =>
      rw [published,List.reverse_cons,List.map_append,List.append_assoc]
      exact ih ((f (key e),line f large e) :: old)

theorem present_line (old : Library N) (f : Key → N) (large : Bool) (used : e ∈ published xs) :
    (f (key e),line f large e) ∈ after old (article f large xs) := by
  rw [library_lines]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨e,List.mem_reverse.mpr used,rfl⟩)

theorem ordered_lines (large : Bool) (one : Distinct f xs) (ready : ordered [] xs = true) :
    ((after [] (article f large xs)).map Prod.fst).Nodup := by
  rw [library_lines,List.append_nil,List.map_map,List.map_reverse]
  exact List.nodup_reverse.mpr (addresses one ready)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
