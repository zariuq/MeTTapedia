module

public import Mettapedia.GSLT.LanguageDef.IndexedOperationPrograms

/-! # Choosing written or registered interfaces for the indexed backends

An interface written in the input has priority under either policy. The
optional fallback supplies a checked default only for an exact registered
direct core whose source contains no operation rows. A result retains both
the origin and the effective module whose signature was checked.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Mettapedia.GSLT.LanguageDef.IndexedOperations.Corpus

open ContextualOperationDeclarations (Operation)
open IndexedInductive.OperationSource (DirectModule selectModule)

inductive InterfacePolicy where
  | strict | registeredDefault
  deriving DecidableEq, Repr

inductive InterfaceOrigin where
  | authored | registered
  deriving DecidableEq, Repr

structure Selection where
  origin : InterfaceOrigin
  effectiveSource : ModuleSource.Module
  backend : Backend

def Selection.operations (s : Selection) : List Operation := s.effectiveSource.operationRows

def defaultFor (m : ModuleSource.Module) :=
  (select m).bind fun s => (identify s.core).map (fun b => (InterfaceOrigin.registered,b.annotated))

def interfaceFor (policy : InterfacePolicy) (m : ModuleSource.Module) :
    Option (InterfaceOrigin × ModuleSource.Module) :=
  match policy with
  | .strict => some (.authored,m)
  | .registeredDefault =>
      if m.operationRows.isEmpty then defaultFor m else some (.authored,m)

/-- The strict installer checks the effective module in both cases. -/
def installWith (policy : InterfacePolicy) (m : ModuleSource.Module) : Option Selection :=
  (interfaceFor policy m).bind fun (origin,effectiveSource) =>
    (registered effectiveSource).map (fun backend => ⟨origin,effectiveSource,backend⟩)

private theorem produced {policy : InterfacePolicy} {m : ModuleSource.Module} {result : Selection}
    (ok : installWith policy m = some result) :
    interfaceFor policy m = some (result.origin,result.effectiveSource) ∧ registered result.effectiveSource = some result.backend := by
  unfold installWith at ok
  simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
  obtain ⟨⟨o,s⟩,choice,p,installed,made⟩ := ok
  obtain rfl := made
  exact ⟨choice,installed⟩

theorem checked_effective {policy : InterfacePolicy} {m : ModuleSource.Module} {result : Selection}
    (ok : installWith policy m = some result) : registered result.effectiveSource = some result.backend :=
  (produced ok).2

/-- Compile and execute at the caller's context and search budget. -/
def Selection.atContext {n : Nat} (s : Selection)
    (Γ : Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tower.Ctx n) (fuel : Nat) :=
  s.backend.atContext Γ fuel

theorem strict_eq (m : ModuleSource.Module) : installWith .strict m =
    (registered m).map fun backend => ⟨.authored,m,backend⟩ := by
  simp [installWith,interfaceFor]

/-- Every nonempty written interface receives exactly the strict answer,
including refusal of an incompatible operation. -/
theorem written_priority {m : ModuleSource.Module} (written : m.operationRows ≠ []) :
    installWith .registeredDefault m = installWith .strict m := by
  have nonempty := List.isEmpty_eq_false_iff.mpr written
  simp [installWith,interfaceFor,nonempty]

theorem authored_source {policy : InterfacePolicy} {m : ModuleSource.Module} {result : Selection}
    (ok : installWith policy m = some result) (origin : result.origin = .authored) :
    result.effectiveSource = m := by
  have source := (produced ok).1
  rw [origin] at source
  cases policy with
  | strict => exact (Prod.mk.inj (Option.some.inj source)).2.symm
  | registeredDefault =>
    cases empty : m.operationRows.isEmpty with
    | false =>
      simpa [interfaceFor,empty,eq_comm] using source
    | true =>
      simp only [interfaceFor,empty,ite_true,defaultFor,Option.bind_eq_some_iff,Option.map_eq_some_iff] at source
      obtain ⟨_,_,_,_,bad⟩ := source
      cases bad

/-- A registered origin certifies absence of literal operations and identifies
the entire original family-and-rewrite core behind the recorded default. -/
theorem default_provenance {policy : InterfacePolicy} {m : ModuleSource.Module} {result : Selection}
    (ok : installWith policy m = some result) (origin : result.origin = .registered) :
    policy = .registeredDefault ∧ m.operationRows = [] ∧ ∃ c b,
      select m = some c ∧ identify c.core = some b ∧ c.core = b.core ∧ result.effectiveSource = b.annotated := by
  have source := (produced ok).1
  rw [origin] at source
  cases policy with
  | strict => cases source
  | registeredDefault =>
    cases empty : m.operationRows.isEmpty with
    | true =>
      simp only [interfaceFor,empty,ite_true,defaultFor,Option.bind_eq_some_iff,Option.map_eq_some_iff] at source
      obtain ⟨c,read,b,found,finish⟩ := source
      exact ⟨rfl,List.isEmpty_iff.mp empty,c,b,read,found,identified found,(Prod.mk.inj finish).2.symm⟩
    | false => simp [interfaceFor,empty] at source

theorem fallback_empty {m : ModuleSource.Module} {source : Source} {b : Backend}
    (read : select m = some source) (empty : source.operations = []) (key : identify source.core = some b) :
    installWith .registeredDefault m =
      (registered b.annotated).map fun backend => ⟨.registered,b.annotated,backend⟩ := by
  have noRows : m.operationRows = [] := (select_written read).symm.trans empty
  simp [installWith,interfaceFor,defaultFor,noRows,read,key]

theorem fallback_plain {m : ModuleSource.Module} {c : DirectModule} {b : Backend}
    (known : selectModule m = some c) (key : identify c = some b) :
    installWith .registeredDefault m =
      (registered b.annotated).map fun backend => ⟨.registered,b.annotated,backend⟩ := by
  rw [← IndexedInductive.OperationSource.selectModule_exact m c known]
  exact fallback_empty (select_plain c) rfl key

theorem unknown_refused {m : ModuleSource.Module} {s : Source} (found : select m = some s)
    (unknown : identify s.core = none) (policy : InterfacePolicy) : installWith policy m = none := by
  have missing : registered m = none := by simp [registered,found,unknown]
  cases policy with
  | strict => simp [strict_eq,missing]
  | registeredDefault =>
    by_cases empty : m.operationRows = []
    · simp [installWith,interfaceFor,defaultFor,empty,found,unknown]
    · rw [written_priority empty,strict_eq,missing]; rfl

theorem originals :
    installWith .registeredDefault Append.original = some ⟨.registered,Append.source,.append⟩ ∧
    installWith .registeredDefault SearchTree.original = some ⟨.registered,SearchTree.source,.searchTree⟩ ∧
    installWith .registeredDefault VectorTree.original = some ⟨.registered,VectorTree.source,.vectorTree⟩ := by
  have a : selectModule Append.original = some Append.core := (Option.some_get _).symm
  have s : selectModule SearchTree.original = some SearchTree.core := (Option.some_get _).symm
  have v : selectModule VectorTree.original = some VectorTree.core := (Option.some_get _).symm
  rw [fallback_plain a (b := .append) (by decide +kernel),
    fallback_plain s (b := .searchTree) (by decide +kernel),
    fallback_plain v (b := .vectorTree) (by decide +kernel)]
  simp [Backend.annotated,registered_append,registered_search,registered_vector]

theorem originals_strict :
    [Append.original,SearchTree.original,VectorTree.original].all
      (fun m => (installWith .strict m).isNone) = true := by decide +kernel

theorem authored_append :
    installWith .registeredDefault Append.source = some ⟨.authored,Append.source,.append⟩ := by
  rw [written_priority (by decide +kernel),strict_eq,registered_append]; rfl

theorem wrong_interface_refused : installWith .registeredDefault Append.wrong = none := by
  rw [written_priority (by decide +kernel),strict_eq,wrong_registration]; rfl

/-- Even the original module and theory names confer no default on a
changed rewrite inventory. -/
theorem changed_original_refused (policy : InterfacePolicy) :
    installWith policy {Append.core with rules := Append.core.rules.reverse}.assemble = none := by
  apply unknown_refused (select_plain _)
  decide +kernel

end Mettapedia.GSLT.LanguageDef.IndexedOperations.Corpus
