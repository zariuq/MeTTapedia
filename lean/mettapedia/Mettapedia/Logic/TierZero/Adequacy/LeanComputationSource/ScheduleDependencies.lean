module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleReception

/-!
# Reading dependencies in the final dictionary

An ordered publication refers only to the initial prefix or to
another published entry. At the end every such entry has both
its original line and its own address in the directory.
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

open CanonicalSchedule (Item dependencies)
open DeclarationOrder (after)

variable {past : List Key} {xs : List Command} {i j : Item} {e : Entry}

theorem dependency (good : ordered past xs = true) (used : Entry.standard i ∈ published xs)
    (needs : j ∈ dependencies i) : Entry.standard j ∈ published xs ∨ Sum.inl j ∈ past := by
  induction xs generalizing past with
  | nil => cases used
  | cons cmd rest ih =>
    cases cmd with
    | ask => exact ih (Bool.and_eq_true_iff.mp good).2 used
    | publish item =>
      rw [ordered,Bool.and_eq_true,Bool.and_eq_true] at good
      rw [published,List.mem_cons] at used ⊢
      rcases used with rfl | later
      · have early := List.all_eq_true.mp
          (show (dependencies i).all (standards past).contains = true from good.1.2) j needs
        exact .inr ((present j past).mp (List.contains_iff_mem.mp early))
      rcases ih good.2 later with seen | seen
      · exact .inl (.inr seen)
      rcases List.mem_cons.mp seen with here | before
      · cases item with
        | family => cases here
        | standard => cases here; exact .inl (.inl rfl)
      · exact .inr before

theorem required (good : ordered [] xs = true) (used : Entry.standard i ∈ published xs)
    (needs : j ∈ dependencies i) : Entry.standard j ∈ published xs :=
  (dependency good used needs).resolve_right (by simp)

variable {N : Type} {f : Key → N} {large : Bool} {D : Index N} {old : Library N}

/-- The public address and issued statement are tracked separately.
An unrelated statement under the same name cannot supply the line. -/
structure Listed (f : Key → N) (D : Index N) (old : Library N) (large : Bool) (e : Entry) : Prop where
  found : Found D (f (key e)) large e
  present : (f (key e),line f large e) ∈ old

variable [DecidableEq N]

theorem listed (large : Bool) (D : Index N) (old : Library N)
    (one : Distinct f xs) (good : ordered [] xs = true) (used : e ∈ published xs) :
    Listed f (directory f large xs D) (after old (article f large xs)) large e :=
  ⟨table_entry large D (addresses one good) used,present_line old f large used⟩

theorem numbers {es : List Entry} (f : Key → N) (D : Index N) (large : Bool)
    (used : Entry.standard .natural ∈ es) :
    (table f large es D).route.numbers = f (.inl .natural) := by
  induction es with
  | nil => cases used
  | cons e es ih =>
    rw [table,List.foldr_cons]
    by_cases natural : key e = .inl .natural
    · simp [put,natural]
    · have other : Entry.standard .natural ≠ e := fun eq => natural (eq ▸ rfl)
      exact (ite_eq_right natural).trans (ih ((List.mem_cons.mp used).resolve_left other))

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
