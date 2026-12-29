module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicMethod
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicIndices
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineHistory

/-!
# An exact admission test for public inductive groups

The earlier library supplies conversion in open contexts. The new
group supplies written parameter, family, constructor and feature
data. Its formation comparisons are necessary and sufficient for
admission. The comparison holds for arbitrary index expressions
and requires no prior assignment to the field universes.
A separate theorem gives the resulting reference library, preserving
its public records even when the inferred field universes differ.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open Revision (Theory History)
open Revision.Layout (Request)
open FamilyDomains (InhabitedSort)
open LeanDeclarations.Revised (Builds Library)
open CoreReadback (Book)
open Files (Names)
open Ordinary (params)
open MixedReadback (Correspondence)
open InductiveFiles (Family)
open FormationSpine (Header)
open RowPermissions (marker)
open DeclarationOrder (Allows)
open SelectedSpine (Host)
open PublicationOrder (Vacant)
open _root_.Lean (Name)

namespace FamilyReading

noncomputable section

structure Prefix (t : Theory) : Prop where
  valid : t.Valid
  names : NameCoverage.Bound t
  products : RevisionProducts.Signature t .safe
  spines : TypedSpine.Signature t .safe

theorem Prefix.of_history {t : Theory} {α : AxiomPolicy}
    (run : History α t) (pinned : α.allowUnsafe = false) (stable : ProjectionUniverses.Stable t) :
    Prefix t :=
  ⟨run.valid,NameCoverage.safe run pinned,(TypeFormation.safe_projected run stable pinned).products,
    TypedSpine.projected run stable⟩

variable {N : Type} {r : Request} {a : Features} {flags : List Features}
    {R : Book N r.d.uvars} {D : ReadbackScope.Reader N r.d.uvars R.names}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)} {α : AxiomPolicy} {lib : Library}
    {p : Articles.Policy}

variable (display : Display R r.d (marker r) h ms) (book : Correspondence R D)
    (safe : R.safety = .safe) (valid : R.theory.Valid) (names : NameCoverage.Bound R.theory)
include display book safe valid names

theorem unavailable {hidden : List Name} (empty : ∀ n ∈ hidden, R.theory.env.lookup n = none)
    (future : ¬ DisplayBlock.External hidden r.d) (F : Host N) (a : Features) :
    ¬ Execution.Uses F p R.old (line r R a h ms) := by
  intro used
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have yes := (ProgramSelection.admission_iff R.places C F book.ordered).mp used
  have q := ((display.allows book valid.hidden a (RecursorAdmission.marking r.d) C p).mp yes).1
  exact future (q.external safe valid names empty)

variable (fmt : Format r a flags) (vacant : Vacant R.theory (.family r))
include fmt

omit safe names valid in
theorem external (closed : EnvClosed R.theory.visible R.theory.equations)
    (clear : DisplayBlock.External (Revision.BlockNames.names r.d) r.d)
    (C : GuardedPremises.Interpretation (Names N)) :
    Allows C p R.old (line r R a h ms) ↔ Questions R r.d (marker r) a := by
  have criterion := display.allows book closed a (RecursorAdmission.marking r.d) C p
  exact criterion.trans ⟨And.left,fun q => ⟨q,elimination display fmt book,method display fmt book clear⟩⟩

include vacant

omit book in
theorem issue (source : MixedReadback.Forward R) (C : GuardedPremises.Interpretation (Names N))
    (q : Questions R r.d (marker r) a) : Allows C p R.old (line r R a h ms) := by
  have clear : DisplayBlock.External (Revision.BlockNames.names r.d) r.d := by
    rw [fmt.names display.plain]
    apply q.external safe valid names
    intro n member
    obtain ⟨c,hit,rfl⟩ := List.mem_map.mp member
    exact vacant.1 c hit
  exact (TelescopePublication.allows C _).mpr ((InductiveFiles.allows_iff C _ _ _ _).mpr
    ⟨display.issue source valid.hidden a q,write_elimination display fmt source,
      write_method display fmt source clear⟩)

theorem admission (C : GuardedPremises.Interpretation (Names N)) :
    Allows C p R.old (line r R a h ms) ↔ Questions R r.d (marker r) a := by
  have criterion := display.allows book valid.hidden a (RecursorAdmission.marking r.d) C p
  exact ⟨fun used => (criterion.mp used).1,issue display safe valid names fmt vacant book.forward C⟩

theorem selection (F : Host N) :
    Execution.Uses F p R.old (line r R a h ms) ↔ Questions R r.d (marker r) a := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact (ProgramSelection.admission_iff R.places C F book.ordered).trans
    (admission display book safe valid names fmt vacant C)

omit valid names
variable (prior : Prefix R.theory)
    (seed : 1 < r.d.norig → InhabitedSort R.theory .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (index : Indexing R.theory r.d)
include prior seed index

theorem recover (q : Questions R r.d (marker r) a) (α : AxiomPolicy) :
    ∃ pick : FieldUniverses.Assignment, FamilyBasis.Basis α R.theory
      (FamilyRecords.annotateRequest pick r) := by
  obtain ⟨header,free⟩ := prepare display fmt book safe prior.valid prior.names prior.products
    seed vacant q
  have args := q.indices safe rfl header prior.spines free fmt.direct index
  exact reconstruct fmt safe vacant args header free q α

theorem both (installed : Builds α R.theory lib) (q : Questions R r.d (marker r) a) :
    (∀ (F : Host N) (p : Articles.Policy), Execution.Uses F p R.old (line r R a h ms)) ∧
      Builds α (Revision.addFamily R.theory r) (lib.publish R.theory (.family r)) := by
  obtain ⟨_,basis⟩ := recover display book safe fmt vacant prior seed index q α
  exact ⟨fun F _ => (selection display book safe prior.valid prior.names fmt vacant F).mpr q,
    FamilyAdmission.extend installed basis⟩

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
