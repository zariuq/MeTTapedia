module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardScope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardAssumptions

/-!
# Standard assumptions under the common open policy

Within an article the earlier names of each standard statement
are checked by the ordinary scope test. The test identifies exactly
the records required by the special policy. Their independently
derived formations supply the additional open-policy proof.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.Lean.Spec
open CodedDerivations
open Revision (Theory)
open ThreeFamilies (Symbol Host Base)
open LibraryRenaming (Includes Scoped)
open Files (Names)
open Articles (Policy)
open DeclarationOrder (Library Allows)

namespace StandardDirectory

noncomputable section

abbrev eqQuot : Library Symbol := (3,StandardQuestions.quotient .v438) :: eqOnly

variable {N : Type} {t : Theory} {f : Symbol → N} {old : Library N}
    {p : Policy} {ci : ConstInfo} {S : Files.Says N} {α : AxiomPolicy}

theorem open_from (C : GuardedPremises.Interpretation (Names N))
    {before : Library Symbol} {line : Files.Says Symbol}
    (ordered : (before.map Prod.fst).Nodup) (inputs : Includes f before old)
    (uses : ∀ F : Host, Execution.Uses F .open before line) :
    Allows C .open old (NameTransport.move f line) := by
  obtain ⟨D⟩ := exists_interpretation Base
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices Base)
  exact LibraryRenaming.transport inputs D C
    ((ProgramSelection.admission_iff ThreeFamilies.M D F ordered).mp (uses F))

variable (ok : Directory f old t)
include ok

theorem Statement.open_formation (C : GuardedPremises.Interpretation (Names N))
    (request : Statement f p ci S) (used : References f (old.map Prod.fst) p) :
    Allows C .open old S := by
  cases request with
  | propositions =>
    cases used with
    | propositions eq iff =>
      refine open_from C (before := logical) (by change ([1,0] : List Symbol).Nodup; decide) ?_
        (fun F => StandardAssumptions.propext_open F (v := .v438) (.tail _ List.mem_cons_self) List.mem_cons_self)
      intro i s member
      rcases List.mem_cons.mp member with hit | other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
        exact ok.iff.line iff
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp other)
        exact ok.eq.line eq
  | choice =>
    cases used with
    | choice ne =>
      refine open_from C (before := neOnly) (List.nodup_singleton _) ?_
        (fun F => StandardAssumptions.choice_open F (v := .v438) List.mem_cons_self)
      intro i s member
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
      exact ok.nonempty.line ne
  | classes =>
    cases used with
    | classes eq quot =>
      refine open_from C (f := f) (before := eqQuot) (by change ([3,0] : List Symbol).Nodup; decide) ?_
        (fun F => StandardAssumptions.sound_open F (v := .v438) (.tail _ List.mem_cons_self) List.mem_cons_self)
      intro i s member
      rcases List.mem_cons.mp member with hit | other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
        exact ok.quot.line quot
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp other)
        exact ok.eq.line eq

variable [DecidableEq N] (M : Places N) (C : GuardedPremises.Interpretation (Names N))
include M

theorem Statement.needs (request : Statement f p ci S) (ordered : (old.map Prod.fst).Nodup) :
    Allows C p old S ↔ References f (old.map Prod.fst) p := by
  cases request with
  | propositions =>
    rw [StandardDirectory.propositions M C ok]
    constructor
    · rintro ⟨eq,iff⟩
      exact .propositions (List.mem_map_of_mem (ok.eq_line eq)) (List.mem_map_of_mem (ok.iff_line iff))
    · intro required
      cases required with
      | propositions eq iff =>
        exact ⟨(ok.equality_at eq).eqInstalled,iff_records (ok.iff.from_source (ok.iff.line iff))⟩
  | choice =>
    rw [StandardDirectory.choice M C ok]
    constructor
    · exact fun present => .choice (List.mem_map_of_mem (ok.ne_line present))
    · intro required
      cases required with
      | choice ne => exact ne_records (ok.nonempty.from_source (ok.nonempty.line ne))
  | classes =>
    rw [StandardDirectory.classes M C ok ordered]
    constructor
    · intro installed
      exact .classes (List.mem_map_of_mem (ok.eq_line installed.2.1))
        (List.mem_map_of_mem (ok.quot_line installed))
    · intro required
      cases required with
      | classes _ quot => exact (ok.quotient_at (ok.quot.line quot)).2

theorem Statement.open_iff (request : Statement f p ci S) (ordered : (old.map Prod.fst).Nodup) :
    Scoped .open (old.map Prod.fst) S ∧ Allows C .open old S ↔ Allows C p old S := by
  rw [request.needs ok M C ordered,request.scope .open]
  exact ⟨And.left,fun used => ⟨used,request.open_formation ok C used⟩⟩

theorem Statement.in_article (request : Statement f p ci S) (valid : t.Valid)
    (ordered : (old.map Prod.fst).Nodup) (pinned : α.allowedAxioms.isSome = true)
    (permitted : axiomAllowed α ci.name false) :
    Scoped .open (old.map Prod.fst) S ∧ Allows C .open old S ↔ Revision.Single α t ci :=
  (request.open_iff ok M C ordered).trans (request.agreement ok M C valid ordered pinned permitted)

end
end StandardDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
