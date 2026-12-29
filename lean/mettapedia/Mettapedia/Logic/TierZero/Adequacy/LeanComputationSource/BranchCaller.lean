module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchEffects
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerReception

/-!
# All recursor uses of mutually branching groups

A graph is independent of every external address. Its recursive
fields retain the target member and the dependent child index.
Consequently any library containing the published line can use all
its recursors, under any fresh choice of caller universes.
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
open CallerLevels (Internal InternalFamily UsesField)

namespace MutualBranches

noncomputable section

theorem internal_children (key : Nat) (levels : Levels) (i k : Nat) (js : List Nat) :
    ∀ f ∈ children key levels i k js, UsesField {x | Internal x} f := by
  induction js generalizing k with
  | nil => exact fun _ h => nomatch h
  | cons j js ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih _⟩
    exact ⟨List.forall_mem_singleton.mpr (Internal.bvar _),List.forall_mem_singleton.mpr (Internal.bvar _)⟩

theorem canonical_display (g : Graph) (levels : Levels) : DisplayedRecursor.Canonical (group g levels) :=
  DisplayedRecursor.criterion.mpr (FamilyReading.actual_display (patterns g levels))

theorem internal_family (g : Graph) (levels : Levels) : InternalFamily (group g levels) where
  plain := public_only g levels
  parameters := List.forall_mem_singleton.mpr (.sort _)
  formers := by
    intro ty mem
    obtain ⟨i,_,rfl⟩ := member mem
    exact .forallE (.bvar _) (.sort _)
  constructors := by
    rw [DisplayedRecursor.fixed (canonical_display g levels)]
    rintro ⟨i,c⟩ mem
    obtain ⟨_,rfl | rfl⟩ := row_iff.mp mem
    · exact ⟨List.forall_mem_singleton.mpr (Internal.bvar _),List.forall_mem_singleton.mpr (Internal.bvar _)⟩
    · exact ⟨List.forall_mem_cons.mpr ⟨Internal.bvar _,internal_children _ _ _ _ _⟩,
        List.forall_mem_singleton.mpr (Internal.bvar _)⟩

abbrev releaseTheory (g : Graph) := Revision.addFamily .empty (request g canonical)

theorem release (g : Graph) :
    RecursorDeployment.Extension .standard (request g canonical) .v438
      (FamilyReading.stage .empty (request g canonical)) (releaseTheory g) :=
  .revised Theory.init ((FamilyAdmission.admissible Theory.init).mp (reference g .standard))

variable {N : Type} {a : N} {D : Book N} {old : Library N} {t : Theory}

theorem caller (M : Places N) (g : Graph) (f : Symbol → N)
    (book : Registered D a (group g canonical) (Recursors.declared options))
    (present : (a,NameTransport.move f (statement g)) ∈ old) (ordered : (old.map Prod.fst).Nodup)
    (more : Grows (releaseTheory g) t) (valid : t.Valid) :
    Receives M D old t (request g canonical) := by
  obtain ⟨page,line,flags,_⟩ := presentation g
  have policy : page.policy = Recursors.declared options := congrArg Recursors.declared flags
  rw [← policy] at book
  rw [← line] at present
  exact CallerLevels.moved_reception f (page := page) book (internal_family g canonical) present
    ordered ⟨public_only g canonical,stated g canonical,patterns g canonical⟩ (release g) rfl more valid.hidden

end
end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
