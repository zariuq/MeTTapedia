module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HeadSealing
public import Mettapedia.Tools.KernelReflexivity

import all Mettapedia.Languages.MeTTa.SpaceTheory.HeadSealing
import all Mettapedia.Tools.KernelReflexivity
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# A snapshot licence for a closed PeTTa region

The licence transports independently established runner correctness.
It preserves the real interpreter's bounded outcome, not just its answer
support. It concerns a fixed resolved instance and its complete set of
reachable declaration heads. Replacing an import or changing a visible
alias requires a new argument about the resolved program.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadFootprintLicence

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.Seal (Brand Rights Config Policy Reach anyCap_of_reach)
open PeTTaExecution (programAt)
open Eval (Configuration Outcome configurationWithin ProgramClosed ProgramAgreementOn)
open HeadSealing (projection Address Registry Spaces Edit OffersWrite LocalWrite)

theorem agreement_of_projections {allow : String → Bool} {entry live : List Atom}
    (same : ∀ h, allow h = true → projection h entry = projection h live) :
    ProgramAgreementOn allow (programAt entry) (programAt live) := by
  constructor
  · intro h supported
    exact (HeadSealing.petta_agreement_of_projection (same h supported)).dispatch h (by simp)
  · intro h index supported
    exact (HeadSealing.petta_agreement_of_projection (same h supported)).demand h index (by simp)
  · intro h values supported
    exact (HeadSealing.petta_agreement_of_projection (same h supported)).bodies h values (by simp)

theorem advance_eq_of_agreement {allow : String → Bool} {first second : SpaceSemantics.Program}
    (closed : ProgramClosed allow first) (same : ProgramAgreementOn allow first second)
    (fuel : Nat) (source : Configuration) (inside : configurationWithin allow source) :
    ProgramReplay.advance first fuel source = ProgramReplay.advance second fuel source := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    have step := Eval.step_eq_of_program_agreement (Eval.configuration_agreement_on same inside)
    simp only [ProgramReplay.advance, ← step]
    split
    · rfl
    · rename_i next edge
      exact ih next (Eval.transition_within closed (Eval.step_transition edge) inside)

private theorem zero_fuel_ignores_program (p q : SpaceSemantics.Program) (c : Configuration) :
    Eval.run p 0 c = Eval.run q 0 c := by
  cases c with
  | mk state control frames input output => cases control <;> cases frames <;> rfl

/-- Closure includes calls made by the selected bodies, not just the
requested head. Both runs use the same live input configuration. -/
theorem interpreter_at_footprint {allow : String → Bool} {entry live : List Atom}
    (closed : ProgramClosed allow (programAt entry))
    (same : ∀ h, allow h = true → projection h entry = projection h live)
    (fuel : Nat) (source : Configuration) (inside : configurationWithin allow source) :
    Eval.run (programAt entry) fuel source = Eval.run (programAt live) fuel source := by
  rw [← ProgramReplay.run_advance (programAt entry) fuel source,
    ← ProgramReplay.run_advance (programAt live) fuel source,
    advance_eq_of_agreement closed (agreement_of_projections same) fuel source inside]
  exact zero_fuel_ignores_program ..

/-- A runner already proved exact on the entry program remains exact.
This theorem supplies no compiler correctness proof and does not freeze
the configuration, payloads, or effects observed by the runner. -/
theorem admitted_runner_at_footprint {allow : String → Bool} {entry live : List Atom}
    (runner : Nat → Configuration → Outcome)
    (atEntry : ∀ fuel source, configurationWithin allow source →
      runner fuel source = Eval.run (programAt entry) fuel source)
    (closed : ProgramClosed allow (programAt entry))
    (same : ∀ h, allow h = true → projection h entry = projection h live)
    (fuel : Nat) (source : Configuration) (inside : configurationWithin allow source) :
    runner fuel source = Eval.run (programAt live) fuel source :=
  (atEntry fuel source inside).trans (interpreter_at_footprint closed same fuel source inside)

/-- Edits may use any authority reachable from the original holder
configuration. The registry is fixed along this path. -/
def AuthorisedEdit {Instance : Type*} [DecidableEq Instance] (seals : Registry Instance)
    (policy : Policy Atom) (origin : Config Atom) (before after : Spaces Instance) : Prop :=
  ∃ (authority : Config Atom) (caller : Nat) (offered : List Nat) (edit : Edit Instance),
    Reach policy origin authority ∧ LocalWrite seals authority caller offered edit before after

theorem retired_facet_preserves_projection {Instance : Type*} [DecidableEq Instance]
    {seals : Registry Instance} {policy : Policy Atom} {origin : Config Atom}
    {address : Address Instance} {brand : Brand} {entry live : Spaces Instance}
    (sealed : seals.brand address = some brand) (issued : brand < origin.nextBrand)
    (retired : ¬origin.anyCap brand Rights.sealRight)
    (path : Relation.ReflTransGen (AuthorisedEdit seals policy origin) entry live) :
    projection address.head (entry address.instanceId) =
      projection address.head (live address.instanceId) := by
  apply HeadSealing.no_facet_path_keeps_projection sealed
  refine Relation.ReflTransGen.mono ?_ _ _ path
  intro before after edge
  obtain ⟨authority, caller, offered, edit, reach, writes⟩ := edge
  have absent : ¬OffersWrite authority caller offered brand := fun offer =>
    retired (anyCap_of_reach .sealing reach issued (HeadSealing.offered_cap offer))
  exact ⟨authority, caller, offered, edit, absent, writes⟩

/-- This release from revalidation needs the already-issued write facet
absent from *all* holders for every protected head. The seal alone
allows authorised edits and does not imply this theorem's premise. -/
theorem admitted_runner_after_retirement {Instance : Type*} [DecidableEq Instance]
    {seals : Registry Instance} {policy : Policy Atom} {origin : Config Atom}
    {instanceId : Instance} {allow : String → Bool} {entry live : Spaces Instance}
    (runner : Nat → Configuration → Outcome)
    (atEntry : ∀ fuel source, configurationWithin allow source →
      runner fuel source = Eval.run (programAt (entry instanceId)) fuel source)
    (closed : ProgramClosed allow (programAt (entry instanceId)))
    (frozen : ∀ h, allow h = true → ∃ brand,
      seals.brand ⟨instanceId, h⟩ = some brand ∧ brand < origin.nextBrand ∧
      ¬origin.anyCap brand Rights.sealRight)
    (path : Relation.ReflTransGen (AuthorisedEdit seals policy origin) entry live)
    (fuel : Nat) (source : Configuration) (inside : configurationWithin allow source) :
    runner fuel source = Eval.run (programAt (live instanceId)) fuel source := by
  apply admitted_runner_at_footprint runner atEntry closed _ fuel source inside
  intro h used
  obtain ⟨brand, sealed, issued, retired⟩ := frozen h used
  exact retired_facet_preserves_projection sealed issued retired path

section Controls

def call (head : String) : Atom := .expression [.symbol head]

def equation (head : String) (body : Atom) : Atom :=
  .expression [.symbol "=", call head, body]

def entry : List Atom := [equation "predict" (call "evidence"),
  equation "evidence" (.symbol "warm")]

def unrelated : List Atom := entry ++ [equation "unrelated" (.symbol "other")]

def changed : List Atom := [equation "predict" (call "evidence"),
  equation "evidence" (.symbol "cold")]

def prediction (atoms : List Atom) : Outcome :=
  Eval.evaluate (programAt atoms) 16 Effects.empty (call "predict")

theorem unrelated_definition_preserves_this_run : prediction unrelated = prediction entry := by
  kernel_reflexivity

theorem requested_head_alone_is_not_the_footprint :
    projection "predict" entry = projection "predict" changed ∧
      prediction entry = .complete Effects.empty [.symbol "warm"] [] [] ∧
      prediction changed = .complete Effects.empty [.symbol "cold"] [] [] := by
  refine ⟨rfl, ?_, ?_⟩ <;> kernel_reflexivity

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadFootprintLicence

end
