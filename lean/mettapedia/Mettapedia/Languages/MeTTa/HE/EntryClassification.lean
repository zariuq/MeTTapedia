module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance

public meta import Mettapedia.Languages.MeTTa.HE.Spec.Eval
import all Mettapedia.Languages.MeTTa.HE.Spec.Eval
public meta import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
import all Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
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
public section

/-! The executable classification of an entered, materialized HE atom. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.EntryClassification

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Type Entry

private local instance (value : Atom) : Decidable (IsEmptyOrErrorRel value) :=
  decidable_of_iff _ (Conformance.isEmptyOrErrorRel_iff_isEmptyOrError value).symm

@[expose] abbrev RawDemand (value expected : Atom) :=
  expected = Atom.atomType ∨ expected = getMetaType value ∨ getMetaType value = Atom.variableType

private theorem eligible {policy : ReentryPolicy} {status : Status}
    (notHeld : ¬(policy = .reuse ∧ status = .held)) :
    policy = .reinterpret ∨ status = .active := by
  cases policy <;> cases status <;> simp_all

protected def inspect (policy : ReentryPolicy) (status : Status) (expected : Atom) :
    (value : Atom) → ¬IsEmptyOrErrorRel value → ¬RawDemand value expected →
      {action : Action // Rel policy status value expected action}
  | .symbol name, clean, typed =>
    ⟨.cast, .cast clean (.symbol name) typed (Or.inl ⟨name, rfl⟩) (fun empty => by cases empty)⟩
  | .grounded ground, clean, typed =>
    ⟨.cast, .cast clean (.grounded ground) typed (Or.inr (Or.inl ⟨ground, rfl⟩)) (fun empty => by cases empty)⟩
  | .var _, _, typed => (typed (.inr (.inr rfl))).elim
  | .expression fields, clean, typed =>
    if held : policy = .reuse ∧ status = .held then
      ⟨.deliver, .held clean typed held.1 held.2⟩
    else
      match fields with
      | [] => ⟨.cast, .cast clean (.expression []) typed (.inr (.inr rfl)) (fun _ => eligible held)⟩
      | _ :: _ => ⟨.interpret, .expression clean typed (eligible held)⟩

def classify (policy : ReentryPolicy) (status : Status) (value expected : Atom) :
    {action : Action // Rel policy status value expected action} :=
  if stopped : IsEmptyOrErrorRel value then
    ⟨.deliver, .stopped stopped⟩
  else if raw : RawDemand value expected then
    ⟨.deliver, .pass stopped ((metaTypeRel_iff).mpr rfl) raw⟩
  else EntryClassification.inspect policy status expected value stopped raw

theorem classify_exact (policy : ReentryPolicy) (status : Status) (value expected : Atom) (action : Action) :
    (classify policy status value expected).val = action ↔ Rel policy status value expected action := by
  let step := classify policy status value expected
  exact ⟨fun same => same ▸ step.property, fun ready => functional step.property ready⟩

end Mettapedia.Languages.MeTTa.HE.EntryClassification

end
