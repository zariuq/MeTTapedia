module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedSchedule

/-!
# Conversion data after ordinary publication

Every older primitive equation retains the sublibrary supporting
its premises. A visible value in a new direct declaration comes
from its own telescope. No ordinary declaration can supply an
inductive natural header or activate a new projection.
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
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Ordinary (context)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {old : Library N} {t : Theory} {i : N} {S : Files.Says N}
    {ci : ConstInfo} {n : Name}

open ConversionLibrary (Entries)
open IndependentWitnesses (Entry)
open ProofFields (LibraryData Origin)

namespace Continued

variable (prior : Continued M D f large xs old t)
include prior

theorem numbers (hit : t.visible.lookup natName = some natInductInfo) :
    (finalTheory large xs).visible.lookup natName = some natInductInfo := by
  rcases prior.records hit with earlier | ⟨_,_,ci,_,⟨_,_,raw⟩,_,eq⟩
  · exact earlier
  cases raw <;> cases eq

theorem entries (U : Nat) :
    Entries M old t U .safe ((directory f large xs D).book.scope M U) := by
  have original := BranchSchedule.entries M D prior.assigned.distinct prior.order large U
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro n ls ms ci entry
    rcases prior.records entry.seen with earlier | ⟨i,S,c,member,binding,rfl,rfl⟩
    · exact (original.signatures {entry with seen := earlier}).grow prior.retains
    exact OrdinaryAgreement.signature (binding.specializes _) prior.unique member
      (binding.link entry.seen old U) entry
  · intro n ls ci v entry body wf
    rcases prior.records entry.seen with earlier | ⟨i,S,c,member,binding,rfl,rfl⟩
    · exact (original.bodies {entry with seen := earlier} body wf).grow prior.retains
    exact OrdinaryAgreement.unfolding (binding.specializes _) prior.unique member
      (binding.link entry.seen old U) entry body
  · intro df ls active safe left right type wf count
    exact (original.equations (prior.laws active) safe left right type wf count).grow prior.retains
  · intro hit
    obtain ⟨h,given⟩ := original.numbers (prior.numbers hit)
    exact ⟨h,given.grow prior.retains⟩
  · intro earlier
    cases prior.history.valid.revision.symm.trans earlier

theorem structure_owner (grant : t.allow Features.projections n = true ∨ t.allow Features.eta n = true) :
    Entry.standard .equivalence ∈ published xs ∧ n = iffName :=
  fields large prior.order (grant.imp (fun h => prior.flags h) (fun h => prior.flags h))

theorem library_data
    (values : ∀ ⦃n ci v⦄ ⦃us : List VLevel⦄, t.visible.lookup n = some ci →
      constAllowed .safe ci → ci.deltaValue? = some v → (∀ l ∈ us, l.WF U) → us.length = ci.uvars →
      Origin old ((directory f large xs D).book.scope M U) (context N U) []
        (v.instL us) (ci.type.instL us)) :
    LibraryData M old t U ((directory f large xs D).book.scope M U) where
  entries := prior.entries U
  closed := prior.history.valid.hidden
  revision := prior.history.valid.revision
  definitions := values
  laws := by
    intro df active
    obtain ⟨⟨_,_,left⟩,_,_,right⟩ := TypedSpine.abstracted prior.history active
    rw [left,right]
    exact ⟨⟨by nofun,by nofun⟩,⟨by nofun,by nofun⟩⟩
  records := by
    intro Ω env hs Γ path
    refine EquivalenceRecord.records (f := f) (large := large)
      prior.history.valid.revision prior.unique ?_ path
    intro n grant
    obtain ⟨used,rfl⟩ := prior.structure_owner grant
    have old := listed large D [] prior.assigned.distinct prior.order used
    exact ⟨rfl,prior.iff_header used,old.found,prior.retains old.present⟩

end Continued

/-- Only the reference declarations and their written names are
carried at a step. An ordinary body is not required to avoid
projections or references to a generated constant. -/
inductive Published (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (xs : List Command) : Library N → Theory → Prop where
  | start : Labels D f xs → ordered [] xs = true →
      Published M D f large xs (after [] (article f large xs)) (finalTheory large xs)
  | add {old : Library N} {t : Theory} {i : N} {S : Files.Says N} {ci : ConstInfo} :
      Published M D f large xs old t →
      Binding M (directory f large xs D) (Active t) i S ci →
      Admits .standard t (.constant ci) →
      Published M D f large xs ((i,S)::old) (t.append [ci])

theorem Published.state (run : Published M D f large xs old t) : Continued M D f large xs old t := by
  induction run with
  | start labels order => exact .initial M labels order large
  | add _ line admitted prior => exact prior.extend line admitted

theorem Published.library_data (run : Published M D f large xs old t) (U : Nat) :
    LibraryData M old t U ((directory f large xs D).book.scope M U) := by
  induction run with
  | start labels good => exact BranchSchedule.library_data large good M D labels.distinct U
  | @add old t i S ci before line admitted previous =>
    have prior := before.state
    have larger := prior.extend line admitted
    apply larger.library_data
    intro n info v us hit legal value wf length
    have start : OpenContributions.Extension ((directory f large xs D).book.scope M U)
        ((directory f large xs D).book.scope M U) (context N U) [] := .start (fun _ => rfl)
    have keep : old ⊆ (i,S)::old := fun _ h => .tail _ h
    rcases PrintedNames.original prior.history.valid hit with ⟨rfl,rfl⟩ | priorHit
    · have step := line.definition (LeanDeclarations.Revised.constant_iff.mp admitted).2.2 value
      have specialized := prior.stable.specialize prior.history.valid.revision wf step
      have ready := ProofFields.contextual previous start (P := Active t) .initial
      exact (ProofFields.conversion previous specialized ready).left.reuse keep start
    · exact (previous.definitions priorHit legal value wf length).reuse keep start

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
