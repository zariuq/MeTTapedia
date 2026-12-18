module

public import Mettapedia.GSLT.Compilation.Correctness.DependentData
public import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.LanguageDef.IndexedOperationFallback

/-! # Reading ordinary and indexed module entries

An ordinary entry can be compiled at each selected sort and supply. An
indexed entry returns a checked backend and its effective operation
interface. The caller supplies its binder context and search budget when
instantiating the Transform machine. The indexed reader is tried precisely when the ordinary elaborator
encounters an inductive declaration. Other source diagnostics pass through.

Ordinary theory parameters use the caller's application policy. The indexed
interface policy governs supplying a missing interface for a registered
rewrite inventory. A pure declaration entry exposes one dependent formation
site per selected family head, constructor and operation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ModuleAdmission

open Mettapedia.GSLT.LanguageDef
open IndexedOperations.Corpus (InterfacePolicy Selection installWith)
open ModuleSource (Module ApplicationPolicy)
open Correctness

inductive Prepared where
  | ordinary (entry : ModuleProgram.Entry)
  | indexed (selection : Selection)
  | indexedData (program : DependentFormation.Data)

inductive Error where
  | source (reason : ModuleSource.Error)
  | indexedInterface
  | unresolvedFormation

def indexed (policy : InterfacePolicy) (library : ModuleProgram.Library) (m : Module)
    (application : ApplicationPolicy) : Except Error Prepared :=
  match installWith policy m with
  | some result => .ok (.indexed result)
  | none =>
    match DependentFormation.review library m application with
    | .checked program => .ok (.indexedData program)
    | .unresolved _ => .error .unresolvedFormation
    | .unavailable => .error .indexedInterface

def prepare (policy : InterfacePolicy) (library : ModuleProgram.Library) (m : Module)
    (application : ApplicationPolicy := .nominal) : Except Error Prepared :=
  match ModuleProgram.read library m application with
  | .ok entry => .ok (.ordinary entry)
  | .error .requiresIndexedAdmission => indexed policy library m application
  | .error reason => .error (.source reason)

theorem ordinary_iff (policy : InterfacePolicy) (library : ModuleProgram.Library) (m : Module)
    (entry : ModuleProgram.Entry) (application : ApplicationPolicy := .nominal) :
    prepare policy library m application = .ok (.ordinary entry) ↔ ModuleProgram.read library m application = .ok entry := by
  cases h : ModuleProgram.read library m application with
  | ok other => simp [prepare,h]
  | error e =>
    cases e <;> simp [prepare,h,indexed]
    cases hi : installWith policy m <;> cases hf : DependentFormation.review library m application <;> simp

theorem indexed_iff (policy : InterfacePolicy) (library : ModuleProgram.Library) (m : Module)
    (selection : Selection) (application : ApplicationPolicy := .nominal) :
    prepare policy library m application = .ok (.indexed selection) ↔
      ModuleProgram.read library m application = .error .requiresIndexedAdmission ∧ installWith policy m = some selection := by
  cases h : ModuleProgram.read library m application with
  | ok other => simp [prepare,h]
  | error e =>
    cases e <;> simp [prepare,h,indexed]
    split <;> simp_all
    split <;> simp_all

theorem indexedData_iff (policy : InterfacePolicy) (library : ModuleProgram.Library) (m : Module)
    (program : DependentFormation.Data) (application : ApplicationPolicy := .nominal) :
    prepare policy library m application = .ok (.indexedData program) ↔
      ModuleProgram.read library m application = .error .requiresIndexedAdmission ∧
        installWith policy m = none ∧ DependentFormation.review library m application = .checked program := by
  cases h : ModuleProgram.read library m application with
  | ok other => simp [prepare,h]
  | error e =>
    cases e <;> simp [prepare,h,indexed]
    split <;> simp_all
    split <;> simp_all

/-- A pure source declaration has the same typed answers through its
ordered calls and the finite certificate checker. The selected entry is
the result of the actual module application, including its imports. -/
theorem formation_answer {policy : InterfacePolicy} {library : ModuleProgram.Library} {m : Module}
    {out : DependentFormation.Data} {application : ApplicationPolicy}
    (ready : prepare policy library m application = .ok (.indexedData out))
    (term type : ModuleSource.InductiveSyntax.Term) :
    DependentFormation.resolveEntry DependentFormation.Standard.defaults library m application =
      some out.entry ∧
    ((∃ cert, out.check term type cert) ↔ DependentFormation.Standard.Holds out.entry term type) := by
  have found := ((indexedData_iff (application := application) ..).mp ready).2.2
  exact ⟨((DependentFormation.reviewed ..).mp found).1, DependentFormation.Standard.check_iff _ _ _⟩

theorem formation_unresolved {application : ApplicationPolicy} {library : ModuleProgram.Library}
    {m : Module} {policy : InterfacePolicy}
    (requested : ModuleProgram.read library m application = .error .requiresIndexedAdmission)
    (unsupported : installWith policy m = none) {e}
    (pending : DependentFormation.review library m application = .unresolved e) :
    prepare policy library m application = .error .unresolvedFormation := by
  simp [prepare,requested,indexed,unsupported,pending]

theorem indexed_refusal {application : ApplicationPolicy} {library : ModuleProgram.Library} {m : Module} {policy : InterfacePolicy}
    (requested : ModuleProgram.read library m application = .error .requiresIndexedAdmission)
    (unsupported : installWith policy m = none)
    (noFormation : DependentFormation.review library m application = .unavailable) :
    prepare policy library m application = .error .indexedInterface := by
  simp [prepare,requested,indexed,unsupported,noFormation]

theorem source_error {application : ApplicationPolicy} (policy : InterfacePolicy) {library : ModuleProgram.Library} {m : Module}
    {reason : ModuleSource.Error} (failed : ModuleProgram.read library m application = .error reason)
    (ordinary : reason ≠ .requiresIndexedAdmission) :
    prepare policy library m application = .error (.source reason) := by
  cases reason <;> simp_all [prepare]

/-- Every indexed result installs the backend checked against the recorded source. -/
theorem installed {application : ApplicationPolicy} {policy : InterfacePolicy} {library : ModuleProgram.Library} {m : Module}
    {s : Selection} (ok : prepare policy library m application = .ok (.indexed s)) :
    IndexedOperations.Corpus.registered s.effectiveSource = some s.backend :=
  IndexedOperations.Corpus.checked_effective ((indexed_iff (application := application) ..).mp ok).2

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open DependentSignatures.FramedTransform (Fires)
open DependentSignatures.StructuralTreeFolds (wire)

/-- The admitted module determines the schema inventory and its dependent
typing theory. The actual instantiated machine preserves and reflects every
root move at the supplied display in every formed context. -/
theorem indexed_correct {application : ApplicationPolicy} {policy : InterfacePolicy} {library : ModuleProgram.Library} {m : Module}
    {s : Selection} (ok : prepare policy library m application = .ok (.indexed s)) {n : Nat} (Γ : Tower.Ctx n)
    (formed : FormationSensitive.ContextFormation s.backend.theory Γ) (a x y : Tower.Tm n) :
    IndexedOperations.Corpus.registered s.effectiveSource = some s.backend ∧
      (DependentSignatures.InstanceAt s.backend.theory {r | r ∈ s.backend.inventory} Γ a x y ↔
        ∃ k, Fires (s.atContext Γ k) ((wire n).store (a,x)) ((wire n).store (a,y))) :=
  ⟨installed ok, s.backend.fires_iff Γ formed a x y⟩

end Mettapedia.GSLT.Compilation.ModuleAdmission
