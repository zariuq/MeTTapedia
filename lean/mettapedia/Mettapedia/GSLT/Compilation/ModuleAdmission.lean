module

public import Mettapedia.GSLT.Compilation.IndexedDataFormationSource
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
rewrite inventory. A rule-free Nat/Vec presentation instead exposes its
constructor-formation program.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ModuleAdmission

open Mettapedia.GSLT.LanguageDef
open IndexedOperations.Corpus (InterfacePolicy Selection installWith)
open ModuleSource (Module ApplicationPolicy)

inductive Prepared where
  | ordinary (entry : ModuleProgram.Entry)
  | indexed (selection : Selection)
  | indexedData (program : IndexedDataFormation.Program)

inductive Error where
  | source (reason : ModuleSource.Error)
  | indexedInterface

def indexed (policy : InterfacePolicy) (m : Module) : Except Error Prepared :=
  match installWith policy m with
  | some result => .ok (.indexed result)
  | none =>
    match IndexedDataFormation.install m with
    | some program => .ok (.indexedData program)
    | none => .error .indexedInterface

def prepare (policy : InterfacePolicy) (library : ModuleProgram.Library) (m : Module)
    (application : ApplicationPolicy := .nominal) : Except Error Prepared :=
  match ModuleProgram.read library m application with
  | .ok entry => .ok (.ordinary entry)
  | .error .requiresIndexedAdmission => indexed policy m
  | .error reason => .error (.source reason)

theorem ordinary_iff (policy : InterfacePolicy) (library : ModuleProgram.Library) (m : Module)
    (entry : ModuleProgram.Entry) (application : ApplicationPolicy := .nominal) :
    prepare policy library m application = .ok (.ordinary entry) ↔ ModuleProgram.read library m application = .ok entry := by
  cases h : ModuleProgram.read library m application with
  | ok other => simp [prepare,h]
  | error e =>
    cases e <;> simp [prepare,h,indexed]
    cases hi : installWith policy m <;> cases hf : IndexedDataFormation.install m <;> simp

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
    (program : IndexedDataFormation.Program) (application : ApplicationPolicy := .nominal) :
    prepare policy library m application = .ok (.indexedData program) ↔
      ModuleProgram.read library m application = .error .requiresIndexedAdmission ∧
        installWith policy m = none ∧ IndexedDataFormation.install m = some program := by
  cases h : ModuleProgram.read library m application with
  | ok other => simp [prepare,h]
  | error e =>
    cases e <;> simp [prepare,h,indexed]
    split <;> simp_all
    split <;> simp_all

/-- The selected formation program answers the constructor judgment on the
terms read from this source, with the displayed index checked by Transform. -/
theorem formation_answer {policy : InterfacePolicy} {library : ModuleProgram.Library} {m : Module}
    {out : IndexedDataFormation.Program} {application : ApplicationPolicy}
    (ready : prepare policy library m application = .ok (.indexedData out))
    (term type : ModuleSource.InductiveSyntax.Term) :
    out.answer? term type = some true ↔ ∃ t ty, out.labels.read term = some t ∧
      out.labels.read type = some ty ∧ IndexedDataFormation.Forms t ty :=
  IndexedDataFormation.answer_iff ((indexedData_iff (application := application) ..).mp ready).2.2 term type

theorem indexed_refusal {application : ApplicationPolicy} {library : ModuleProgram.Library} {m : Module} {policy : InterfacePolicy}
    (requested : ModuleProgram.read library m application = .error .requiresIndexedAdmission)
    (unsupported : installWith policy m = none) (noFormation : IndexedDataFormation.install m = none) :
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
