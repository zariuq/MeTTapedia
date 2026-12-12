module

public import Mettapedia.Languages.MeTTa.HE.EntryClassification
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort

/-!
# Checked interpreted, cast, and delivery entry on the scoped HE machine

The materialized value classifies the request. Every action supplies its
finite catalogue to the same typed Transform rules. A failed checker is
a refusal to offer a catalogue, never an alternative HE result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedAtomPort

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open CheckedInvocationSelection (Profile)
open HEAtomCatalogue (Catalogue entry resumed)
open HEAtomEntry (Request Reply)
open HECoherentEquationReplay (nameFence keeps_interface postcompose_history)
open HECoherentTraceNames (Batches)
open HEFocused (Focus Parent restore)
open HEWorldStepRenaming (configuration renameFocus renameFocus_refl)
open HENativeOnTransform (Presentation)
open RecursiveTasks.Contextual (Continuation)
open ScopedInvocationSupport (boundedLookup)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

inductive Prepared (retained : List String) (profile : Profile) (space : Space) (p : Policy) (request : Request) where
  | delivery (checked : Catalogue profile.service space p request scopedLookup .deliver)
  | casting (checked : Catalogue profile.service space p request
      (boundedLookup (HEScopedCastPort.castAlphabet retained space p request)) .cast)
  | application (checked : Catalogue profile.service space p request
      (boundedLookup (HEScopedApplicationPort.invocationAlphabet retained space p request)))

def Prepared.replies {retained : List String} {profile : Profile} {space : Space} {p : Policy} {request : Request} :
    Prepared retained profile space p request → List Reply
  | .delivery ready => ready.replies
  | .casting ready => ready.replies
  | .application ready => ready.replies

def prepare (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) : Option (Prepared retained profile space p request) :=
  let seen := request.read p
  match EntryClassification.classify p.reentry seen.status seen.erase request.expected with
  | ⟨.deliver, active⟩ =>
    some (.delivery (HEAtomCatalogue.delivery profile.service space scopedLookup p request active))
  | ⟨.cast, _⟩ =>
    (HEScopedCastPort.compileExact retained profile.service space p request allowance).map Prepared.casting
  | ⟨.interpret, _⟩ =>
    (HEScopedApplicationPort.compileExact retained profile space p request allowance).map Prepared.application

/-- The delivery branch is total, independently of the lookup catalogue or
the allowance for contextual comparison. -/
theorem prepares_delivery (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) (active : request.action p .deliver) :
    prepare retained profile space p request allowance =
      some (.delivery (HEAtomCatalogue.delivery profile.service space scopedLookup p request active)) := by
  have tag : EntryClassification.classify p.reentry (request.read p).status (request.read p).erase
      request.expected = ⟨.deliver, active⟩ := Subtype.ext
    ((EntryClassification.classify_exact p.reentry (request.read p).status (request.read p).erase
      request.expected .deliver).mpr active)
  simp only [prepare, tag]

variable {Context World : Type}

def offers (code : Presentation Context World) (env : WorldEnvironment Context World) (profile : Profile)
    (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (request : Request) (world : World) (scope : Context) {retained : List String}
    (checked : Prepared retained profile (env.view world scope) p request) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  match checked with
  | .delivery catalogue =>
    HEAtomCatalogue.Catalogue.offers code env p request world scope lookup (choice.symm ▸ catalogue)
  | .casting catalogue =>
    HEScopedCastPort.offers code env lookup p request world scope (choice.symm ▸ catalogue)
  | .application catalogue =>
    HEScopedApplicationPort.offers code env profile choice lookup p request world scope (choice.symm ▸ catalogue)

/-- Every covered scoped atom move has a machine firing for its entire
reached focus. The incoming focus and all past batches are retained under
one extension of the current name convention. -/
theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (profile : Profile) (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (past : Trace Result) (visible : List String)
    (checked : Prepared (nameFence (entry world scope request stack parents emitted) past visible)
      profile (env.view world scope) p request)
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier past)
    {after : Focus Context World}
    (source : HEExecutablePorts.Move env p (entry world scope request stack parents emitted) after)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEControlOnTransform.encodeFocus code (entry world scope request stack parents emitted)}) :
    let entered := entry world scope request stack parents emitted
    ∃ adjust : Equiv.Perm String, Fixes (nameFence entered past visible) adjust ∧
      configuration adjust (Equiv.refl World) (restore entered) = restore entered ∧
      Batches (adjust * prior) earlier past ∧
      (∃ reply ∈ checked.replies, resumed world scope p request reply stack parents emitted =
        renameFocus adjust (Equiv.refl World) after) ∧
      HEExecutablePorts.EncodedFiring code (offers code env profile choice lookup p request world scope checked)
        current (renameFocus adjust (Equiv.refl World) after) := by
  have requestEncoded : Rows.bagOf current = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted} := by
    simpa only [entry, HEControlOnTransform.encode_atom] using encoded
  cases checked with
  | delivery catalogue =>
    let entered := entry world scope request stack parents emitted
    let names := Equiv.refl String
    have fixed : Fixes (nameFence entered past visible) names := fun _ _ => rfl
    obtain ⟨_, stays, keeps⟩ := keeps_interface entered past visible fixed
    have shared := postcompose_history names prior linked
    rw [keeps] at shared
    obtain ⟨reply, licensed, reached⟩ :=
      (HEAtomEntry.step_iff env p request world scope stack parents emitted after).mp source
    have listed : reply ∈ catalogue.replies := (catalogue.exact _).mpr (choice ▸ (lookup ▸ licensed))
    refine ⟨names, fixed, stays, shared, ⟨reply, listed, ?_⟩, ?_⟩
    · rw [renameFocus_refl, reached]; rfl
    · rw [renameFocus_refl]
      exact (HEAtomCatalogue.Catalogue.step_iff code env p request world scope lookup (choice.symm ▸ catalogue)
        stack parents emitted ready encoded after).mpr source
  | casting catalogue =>
    simpa only [offers, Prepared.replies, Catalogue.replies_change_service] using
      HEScopedCastPort.realizes_move code env lookup p request world scope stack parents emitted
        past visible (choice.symm ▸ catalogue) linked source ready requestEncoded
  | application catalogue =>
    simpa only [offers, Prepared.replies, Catalogue.replies_change_service] using
      HEScopedApplicationPort.realizes_move code env profile choice lookup p request world scope stack parents emitted
        past visible (choice.symm ▸ catalogue) linked source ready requestEncoded

end Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedAtomPort
