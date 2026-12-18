module

import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

public import Mettapedia.Validation.GSLT.IndexedSourceData
public import Mettapedia.Validation.GSLT.IndexedSourceFolds
public import Mettapedia.Validation.GSLT.DependentData
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceRefusals
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourcePrograms

/-!
# Indexed module application controls

The inputs can come from the Lean module command or the grammar trees.
Include the traversal module in the library under the importing file's
key. Refusals identify the actual binder and declaration in each module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource

structure Applications (α : Type) where
  append : α
  folds : α
  formation : α
  traversal : α
  repeated : α
  shadow : α

def decode (s : Applications Atom) : Result (Applications ModuleData) := do
  return ⟨← LbnfDecode.decode s.append,← LbnfDecode.decode s.folds,← LbnfDecode.decode s.formation,
    ← LbnfDecode.decode s.traversal,← LbnfDecode.decode s.repeated,← LbnfDecode.decode s.shadow⟩

/-- Require both interface policies and every application policy to
refuse the selected invalid block. Check its judgment registry too. -/
def checkRefusal (lib : Library) (m : ModuleData) : Result Unit := do
  refuses lib m
  for policy in [IndexedOperations.Corpus.InterfacePolicy.strict,.registeredDefault] do
    for app in [ApplicationPolicy.nominal,.staticInclusion,.positiveInclusion] do
      let .error .indexedInterface := ModuleAdmission.prepare policy lib m app
        | throw "an invalid block reached public admission"
  let [⟨_,[],.extend none blocks⟩] := m.theories | throw "expected a direct block inventory"
  let .error why := Correctness.DependentJudgments.assemble
      (blocks.map JudgmentTelescopes.Section.objects) | throw "an invalid block entered the registry"
  unless why == "ill-scoped indexed block or constructor result" do throw why

def diagnose (lib : Library) (m : ModuleData) (clash : Clash) : Result Unit :=
  if clash.directEntry m then checkRefusal lib m
  else .error s!"the named telescope fault is absent: {repr clash}"

theorem diagnosed {lib : Library} {m : ModuleData} {clash : Clash}
    (seen : diagnose lib m clash = .ok ()) (policy : ApplicationPolicy) (forms : Notation) :
    ¬ ∃ p, prepare lib m none policy forms = .ok p := by
  unfold diagnose at seen
  split at seen
  · exact Clash.refused (by assumption) lib policy forms
  · contradiction

def check (lib : Library) (s : Applications ModuleData) : Result Unit := do
  append lib s.append
  folds lib s.folds
  data lib s.formation
  traversal lib s.traversal
  diagnose lib s.repeated (.repeated "Bad" "f")
  diagnose lib s.shadow (.shadow "Cons" "Zero")

def trees (lib : List (String × Atom)) (s : Applications Atom) : Result Unit := do
  let sources ← lib.mapM fun (key,tree) => do return (key,← LbnfDecode.decode tree)
  check sources (← decode s)

/-- Joining the shared colour declarations must not add another
occurrence. Only the grammar also publishes Colour and Walk as sorts. -/
def sharedWalk : Bool := Id.run do
  let lib := DependentData.IndexedWalk.library
  let m := DependentData.IndexedWalk.module
  let .ok (.indexedData data) := ModuleAdmission.prepare .strict lib m | return false
  let .ok program := prepare lib m (policy := .nominal) | return false
  let old := data.entry
  let current := program.entry
  return (flattenRaw old.name old.value).typeNames == ["Type"] &&
    current.language.typeNames == ["Type","Colour","Walk"] &&
    old.value.operations == current.value.operations &&
    old.value.operations.map (·.name) == ["Colour","Red","Blue","Walk","Wait","Go","Loop"] &&
    old.registration.profiles.map (fun p => (p.1,p.2.type)) ==
      current.registration.profiles.map (fun p => (p.1,p.2.type))

theorem sharedWalk_checked : sharedWalk := by decide +kernel

#print axioms sharedWalk_checked
#print axioms diagnosed

end Mettapedia.Validation.GSLT.IndexedSource
