module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mathlib.Data.String.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Presentation of an annotated activation

The annotated environment determines the exact readout. The constraint
record additionally exposes its full support to future freshening. A
canonical record for this observation keeps both, including names that
occur only in tautologies. The canonical record is not substituted for
an argument to a host that can inspect physical binding records.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.FramePresentation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.Presentation.BindingTheory (ReadoutCertificate)
open Spec.Type.Presentation.Theory
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open Spec.Bindings.ScopeObservation (specBindingVars)

structure Agrees (first second : Frame) : Prop where
  environment : first.environment = second.environment
  bindings : BindingSourceAgreement first.bindings second.bindings

namespace Agrees

theorem refl (frame : Frame) : Agrees frame frame := ⟨rfl, .refl _⟩

theorem symm {a b : Frame} (same : Agrees a b) : Agrees b a :=
  ⟨same.environment.symm, same.bindings.symm⟩

theorem trans {a b c : Frame} (left : Agrees a b) (right : Agrees b c) : Agrees a c :=
  ⟨left.environment.trans right.environment, left.bindings.trans right.bindings⟩

theorem represent {first second : Frame} (same : Agrees first second) :
    first.represent second.bindings same.bindings = second := by
  cases first; cases second
  cases same.environment
  rfl

theorem read {first second : Frame} (same : Agrees first second) (p : Policy) (value : Entry.Value) :
    first.read p value = second.read p value := by
  simp only [Frame.read, same.environment]

theorem argumentDemand {first second : Frame} (same : Agrees first second) (p : Policy) (formal : Atom) :
    first.argumentDemand p formal = second.argumentDemand p formal := by
  rw [← same.represent, Frame.argumentDemand_represent]

theorem rename {first second : Frame} (same : Agrees first second) (p : Equiv.Perm String) :
    Agrees (first.rename p) (second.rename p) :=
  ⟨congrArg (Entry.Value.renameEnvironment p) same.environment, same.bindings.rename p⟩

end Agrees

/-- This is the full protected support, not only the keys assigned by the readout. -/
def supportKey (bindings : Bindings) : List String := (specBindingVars bindings).toFinset.sort (· ≤ ·)

@[simp] theorem mem_supportKey (bindings : Bindings) (name : String) :
    name ∈ supportKey bindings ↔ name ∈ specBindingVars bindings := by simp [supportKey]

theorem supportKey_eq {first second : Bindings} (same : BindingSourceAgreement first second) :
    supportKey first = supportKey second := by
  have names : (specBindingVars first).toFinset = (specBindingVars second).toFinset := by
    ext name
    simpa only [List.mem_toFinset] using same.support name
  simp only [supportKey, names]

/-- The sources protected by a readout include its assignment keys and
every variable appearing in an assigned value. -/
theorem table_support {bindings : Bindings} {table : TypeSubst} (certificate : ReadoutCertificate bindings table)
    {name : String} (present : name ∈ specBindingVars ⟨table, []⟩) : name ∈ specBindingVars bindings := by
  simp only [specBindingVars, List.flatMap_nil, List.append_nil, List.mem_flatMap] at present
  obtain ⟨⟨key, value⟩, member, seen⟩ := present
  have keyIn : key ∈ specBindingVars bindings := by
    by_contra absent
    exact (TypeSubst.not_mem_keys_of_lookup_eq_none (certificate.lookup_none_of_outside absent))
      (List.mem_map_of_mem member)
  rcases List.mem_cons.mp seen with rfl | used
  · exact keyIn
  · by_contra absent
    have distinct : name ≠ key := fun same => absent (same ▸ keyIn)
    have avoids := certificate.avoids_outside absent (.var key) (by simpa [TypeSubst.typeVars] using distinct)
    have read := normal_presentedValuation_satisfied certificate.normal key value member
    rw [applyTypeValuation_presented_eq_apply, TypeSubst.apply_eq_self_of_variables_not_keys table value
      (certificate.normal.2 key value member)] at read
    change table.apply (.var key) = value at read
    rw [read] at avoids
    exact avoids used

def record (frame : Frame) : Bindings :=
  ⟨Entry.Value.eraseEnvironment frame.environment, (supportKey frame.bindings).map fun name => (name, name)⟩

theorem record_agrees (frame : Frame) : BindingSourceAgreement frame.bindings (record frame) := by
  constructor
  · intro valuation
    rw [← frame.certified.theory valuation]
    constructor
    · intro holds
      refine ⟨holds, ?_⟩
      intro left right member
      obtain ⟨name, _, same⟩ := List.mem_map.mp member
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      rfl
    · exact fun holds => holds.1
  · intro name
    have splitRecord : record frame =
        ⟨(Entry.Value.eraseEnvironment frame.environment) ++ [],
          [] ++ (supportKey frame.bindings).map (fun item => (item, item))⟩ := by simp [record]
    rw [splitRecord, Spec.Bindings.ScopeObservation.mem_specBindingVars_append
      ⟨Entry.Value.eraseEnvironment frame.environment, []⟩
      ⟨[], (supportKey frame.bindings).map (fun item => (item, item))⟩ name]
    have marks : name ∈ specBindingVars ⟨[], (supportKey frame.bindings).map (fun item => (item, item))⟩ ↔
        name ∈ supportKey frame.bindings := by
      simp [specBindingVars, List.flatMap_map]
    rw [marks, mem_supportKey]
    exact ⟨Or.inr, fun found => found.elim (table_support frame.certified) id⟩

def canonical (frame : Frame) : Frame := frame.represent (record frame) (record_agrees frame)

theorem canonical_agrees (frame : Frame) : Agrees frame (canonical frame) := ⟨rfl, record_agrees frame⟩

theorem canonical_eq_iff {first second : Frame} : canonical first = canonical second ↔ Agrees first second := by
  constructor
  · intro equal
    exact (canonical_agrees first).trans (equal.symm ▸ (canonical_agrees second).symm)
  · intro agrees
    have encoded : record first = record second := by
      simp only [record, agrees.environment, supportKey_eq agrees.bindings]
    unfold canonical
    cases first; cases second
    cases agrees.environment
    simp only [Frame.represent, Frame.mk.injEq, and_true]
    exact encoded

@[simp] theorem canonical_idem (frame : Frame) : canonical (canonical frame) = canonical frame :=
  canonical_eq_iff.mpr (canonical_agrees frame).symm

theorem canonical_rename (frame : Frame) (p : Equiv.Perm String) :
    canonical ((canonical frame).rename p) = canonical (frame.rename p) :=
  canonical_eq_iff.mpr ((canonical_agrees frame).rename p).symm

end Mettapedia.Languages.MeTTa.HE.FramePresentation
