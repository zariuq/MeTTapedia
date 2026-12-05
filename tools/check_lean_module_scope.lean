import Mettapedia.Languages.Lean.ModuleManifest.ImportPhase
import Mettapedia.Languages.Lean.ModuleManifest.SourceCoverage
import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import Mettapedia.OSLF.MeTTaIL.ContextualStep
import Mettapedia.Tools.KernelReflexivity

/-! Check the authored import-scope rules against the typed scope action. -/

open Lean
open Mettapedia.Languages.Lean.ModuleManifest
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Engine

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands in
#module_file "../metta/gslt/module/KernelPrim.module"

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands in
#module_file "../metta/gslt/module/LeanModuleScope.module"

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands in
#module_file "../metta/gslt/module/LeanModulePhase.module"

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands in
#module_file "../metta/gslt/module/LeanImportPath.module"

namespace LeanModuleScopeCheck

private def bit (value : Bool) : Pattern :=
  .apply (if value then "bool.t" else "bool.f") []

private def encode : ImportScope → Pattern
  | .absent => .apply "scope.absent" []
  | .visible p e => .apply "scope.visible" [bit p, bit e]

private def authored (state : Pattern) (exported all : Bool) : Option (List Pattern) :=
  LeanModuleScope.language.toOption.map fun language =>
    rewriteStepWithPremises language (.apply "scope.follow" [state, bit exported, bit all])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem authored_one (scope : ImportScope) (exported all : Bool) :
    authored (encode scope) exported all = some [encode (scope.follow exported all)] := by
  cases scope with
  | absent => cases exported <;> cases all <;> kernel_reflexivity
  | visible p e => cases p <;> cases e <;> cases exported <;> cases all <;> kernel_reflexivity

private def runPath (step : Pattern → Bool → Bool → Option (List Pattern))
    (state : Pattern) (path : List Lean.Import) : Option Pattern :=
  match path with
  | [] => some state
  | edge :: tail =>
    match step state edge.isExported edge.importAll with
    | some [next] => runPath step next tail
    | _ => none

private theorem runPath_eq (step : Pattern → Bool → Bool → Option (List Pattern))
    (correct : ∀ s e a, step (encode s) e a = some [encode (s.follow e a)])
    (path : List Lean.Import) :
    ∀ scope : ImportScope, runPath step (encode scope) path = some (encode (scope.followPath path)) := by
  induction path with
  | nil => intro s; rfl
  | cons edge rest ih =>
    intro s
    rw [runPath, correct]
    exact ih _

theorem authoredPath_eq (scope : ImportScope) (path : List Lean.Import) :
    runPath authored (encode scope) path = some (encode (scope.followPath path)) :=
  runPath_eq authored authored_one path scope

private def authoredJoin (left right : Pattern) : Option Pattern := do
  let language ← LeanModuleScope.language.toOption
  let [joined] := Mettapedia.OSLF.MeTTaIL.ContextualStep.reducts language 2
    (.apply "scope.join" [left, right]) | none
  return joined

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem authoredJoin_eq (left right : ImportScope) :
    authoredJoin (encode left) (encode right) = some (encode (left.join right)) := by
  cases left with
  | absent =>
    cases right with
    | absent => kernel_reflexivity
    | visible p e => cases p <;> cases e <;> kernel_reflexivity
  | visible p e =>
    cases right with
    | absent => cases p <;> cases e <;> kernel_reflexivity
    | visible q f => cases p <;> cases e <;> cases q <;> cases f <;> kernel_reflexivity

private def mergeRoute (root : ImportScope) (acc : Pattern) (path : List Lean.Import) :
    Option Pattern := do
  let next ← runPath authored (encode root) path
  authoredJoin acc next

private theorem mergeRoute_eq (root acc : ImportScope) (path : List Lean.Import) :
    mergeRoute root (encode acc) path = some (encode (acc.join (root.followPath path))) := by
  simp only [mergeRoute, authoredPath_eq, Option.bind_eq_bind, Option.bind_some, authoredJoin_eq]

/-- Collect the permissions reaching one provider along a finite list of import paths. -/
theorem authoredBranches_eq (root initial : ImportScope) (paths : List (List Lean.Import)) :
    paths.foldlM (mergeRoute root) (encode initial) =
    some (encode (paths.foldl (fun acc path => acc.join (root.followPath path)) initial)) := by
  induction paths generalizing initial with
  | nil => rfl
  | cons path paths ih =>
    simp only [List.foldlM_cons, mergeRoute_eq, Option.bind_eq_bind, Option.bind_some, List.foldl_cons]
    exact ih _

/-- The logical observation of the analyzer's worklist update. -/
theorem authoredWorklistStep (old incoming : ImportAccess) (edge : Lean.Import) :
    mergeRoute incoming.logical (encode old.logical) [edge] =
      some (encode (old.join (incoming.follow edge)).logical) := by
  rw [mergeRoute_eq, ImportAccess.logical_join, ImportAccess.logical_follow]
  rfl

private def authoredExport (state : Pattern) : Option (List Pattern) :=
  LeanModuleScope.language.toOption.map fun language =>
    rewriteStepWithPremises language (.apply "scope.exported" [state])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem authoredExport_eq (scope : ImportScope) :
    authoredExport (encode scope) = some [bit scope.reexports] := by
  cases scope with
  | absent => kernel_reflexivity
  | visible p e => cases p <;> cases e <;> kernel_reflexivity

private def authoredReexports (imports : List Lean.Import) : Bool :=
  ((runPath authored (encode (.visible true true)) imports).bind authoredExport) == some [bit true]

theorem authoredPublicTarget (header : ExportSupport.Headers) (enabled : ExportSupport.Enabled)
    (source : Name) (positions : List Nat) :
    ExportSupport.publicTarget header enabled source positions =
      (ExportSupport.readPath header enabled source positions).bind fun (target, imports) =>
        if authoredReexports imports then some target else none := by
  rw [ExportSupport.publicTarget_eq]
  have observe (imports : List Lean.Import) :
      authoredReexports imports = ((.visible true true : ImportScope).followPath imports).reexports := by
    rw [authoredReexports, authoredPath_eq, Option.bind_some, authoredExport_eq]
    cases ((.visible true true : ImportScope).followPath imports).reexports <;> rfl
  simp only [observe]

/-- Replaying public paths with the authored scope rules gives the same
criterion for preserving the root's entire public interface of provider names. -/
theorem authoredPublicBasis {header : ExportSupport.Headers} {rank : Name → Nat}
    (descending : ExportSupport.Descends header rank) (root : Name) (hidden : Nat → Bool) :
    (∀ target i, ExportSupport.Supports header root target i → ∃ j tail,
      (ExportSupport.readPath header (ExportSupport.omitAt root hidden) root (j :: tail)).bind
        (fun (n, imports) => if authoredReexports imports then some n else none) = some target) ↔
      ∀ p, ExportSupport.MaximalProvider header root p →
        ∃ j, hidden j = false ∧ ExportSupport.publicEdge? header root j = some p := by
  simp only [← authoredPublicTarget]
  exact ExportSupport.preserves_iff_keeps_maximal descending root hidden

private def authoredMeta (inherited : Bool) (state : Pattern) (isMeta : Bool) : Option (List Pattern) :=
  LeanModulePhase.language.toOption.map fun language =>
    rewriteStepWithPremises language (.apply "phase.request" [bit inherited, state, bit isMeta])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem authoredMeta_one (inherited : Bool) (scope : ImportScope) (isMeta : Bool) :
    authoredMeta inherited (encode scope) isMeta = some [bit (requestsMetaIR inherited scope isMeta)] := by
  cases scope with
  | absent => cases inherited <;> cases isMeta <;> kernel_reflexivity
  | visible p e => cases p <;> cases e <;> cases inherited <;> cases isMeta <;> kernel_reflexivity

private def pathEnd : Pattern := .apply "path.nil" []

private def pathCell (exported all isMeta : Bool) (tail : Pattern) : Pattern :=
  .apply "path.cons" [bit exported, bit all, bit isMeta, tail]

private def encodePath (path : List Import) : Pattern :=
  path.foldr (fun edge => pathCell edge.isExported edge.importAll edge.isMeta) pathEnd

private def pathRun (scope : ImportScope) (ir : Bool) (edges : Pattern) : Pattern :=
  .apply "path.run" [encode scope, bit ir, edges]

private def pathView (scope : ImportScope) (ir : Bool) : Pattern :=
  .apply "path.view" [encode scope, bit ir]

private def replayStep (extraDepth : Nat) (focus : Pattern) : Option (List Pattern) :=
  LeanImportPath.language.toOption.map fun lang =>
    Mettapedia.OSLF.MeTTaIL.ContextualStep.reducts lang (extraDepth + 2) focus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem replayStep_end (scope : ImportScope) (ir : Bool) (extraDepth : Nat) :
    replayStep extraDepth (pathRun scope ir pathEnd) = some [pathView scope ir] := by
  have symbolic :
      (fun depth => replayStep depth (pathRun scope ir pathEnd)) = fun _ => some [pathView scope ir] := by
    cases scope with
    | absent => cases ir <;> kernel_reflexivity
    | visible p e => cases p <;> cases e <;> cases ir <;> kernel_reflexivity
  exact congrFun symbolic extraDepth

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem replayStep_cons (scope : ImportScope) (ir exported all isMeta : Bool)
    (extraDepth : Nat) (tail : Pattern) :
    let next := scope.follow exported all
    replayStep extraDepth (pathRun scope ir (pathCell exported all isMeta tail)) =
      some [pathRun next (requestsMetaIR ir next isMeta) tail] := by
  intro next
  -- The rule carries an arbitrary tail through a depth-zero substitution.
  have symbolic :
      (fun depth rest => replayStep depth (pathRun scope ir (pathCell exported all isMeta rest))) =
        fun _ rest => some [pathRun next (requestsMetaIR ir next isMeta)
          (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 0 rest)] := by
    clear tail
    dsimp only [next]
    cases scope with
    | absent => cases ir <;> cases all <;> cases exported <;> cases isMeta <;> kernel_reflexivity
    | visible p e =>
      cases p <;> cases e <;> cases ir <;> cases all <;> cases exported <;> cases isMeta <;>
        kernel_reflexivity
  simpa only [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero] using
    congrFun (congrFun symbolic extraDepth) tail

private def replaySteps (extraDepth : Nat) : Nat → Pattern → Option Pattern
  | 0, focus => some focus
  | n + 1, focus => (replayStep extraDepth focus).bind fun
      | [next] => replaySteps extraDepth n next
      | _ => none

private theorem replaySteps_next (extraDepth n : Nat) {focus next : Pattern}
    (step : replayStep extraDepth focus = some [next]) :
    replaySteps extraDepth (n + 1) focus = replaySteps extraDepth n next := by
  rw [replaySteps.eq_2, step]
  rfl

private def replayImportPath (extraDepth : Nat) (scope : ImportScope) (ir : Bool)
    (path : List Import) : Option Pattern :=
  replaySteps extraDepth (path.length + 1) (pathRun scope ir (encodePath path))

private def accessView (access : ImportAccess) : Pattern :=
  pathView access.logical access.throughMeta.isSome

/-- At any contextual depth of at least two, each occurrence yields exactly
one authored step. The end rule returns the logical and inherited IR view. -/
theorem authoredImportReplay (extraDepth : Nat) (scope : ImportScope) (ir : Bool) (path : List Import) :
    replayImportPath extraDepth scope ir path =
      some (accessView ((ImportAccess.ofPath scope ir).followPath path)) := by
  induction path generalizing scope ir with
  | nil =>
      change replaySteps extraDepth 1 (pathRun scope ir pathEnd) = _
      rw [replaySteps_next extraDepth 0 (replayStep_end scope ir extraDepth)]
      cases ir <;> cases scope <;> rfl
  | cons edge rest ih =>
      let next := scope.follow edge.isExported edge.importAll
      let nextIR := requestsMetaIR ir next edge.isMeta
      have semantic : (ImportAccess.ofPath scope ir).followPath (edge :: rest) =
          (ImportAccess.ofPath next nextIR).followPath rest := by
        change ((ImportAccess.ofPath scope ir).follow edge).followPath rest = _
        rw [ImportAccess.follow_ofPath]
      calc
        replayImportPath extraDepth scope ir (edge :: rest) = replayImportPath extraDepth next nextIR rest :=
          replaySteps_next extraDepth (rest.length + 1)
            (replayStep_cons scope ir edge.isExported edge.importAll edge.isMeta extraDepth (encodePath rest))
        _ = _ := semantic ▸ ih next nextIR

/-- Replay actual header positions and retain the resolved endpoint.
A position outside a header produces no authored request. -/
def authoredImportView (header : ExportSupport.Headers) (source : Name) (positions : List Nat) :
    Option (Name × Pattern) :=
  (ExportSupport.readPath header ExportSupport.allEnabled source positions).bind fun (target, path) =>
    (replayImportPath 6 (.visible true true) false path).map (target, ·)

theorem authoredImportView_eq (header : ExportSupport.Headers) (source : Name) (positions : List Nat) :
    authoredImportView header source positions =
      (ExportSupport.readPath header ExportSupport.allEnabled source positions).map
        (fun (target, path) => (target, accessView (ImportAccess.root.followPath path))) := by
  unfold authoredImportView
  cases ExportSupport.readPath header ExportSupport.allEnabled source positions with
  | none => rfl
  | some endpoint =>
      rcases endpoint with ⟨target, path⟩
      simp only [Option.bind_some, authoredImportReplay, Option.map_some, ImportAccess.root]

set_option maxRecDepth 8192 in
example :
    LeanImportPath.language.toOption.map (fun lang =>
      Mettapedia.OSLF.MeTTaIL.ContextualStep.reducts lang 1
        (pathRun (.visible true true) false (pathCell true false true pathEnd))) = some [] := by
  kernel_reflexivity

private def privateEdge : Lean.Import := { module := `A, isExported := false }
private def allEdge : Lean.Import := { module := `B, importAll := true, isExported := false }
private def full : ImportScope := .visible true true

-- A private import sees public declarations locally. A second private
-- import is visible only after a route that retained private access.
example : full.followPath [privateEdge] = .visible false false := rfl
example : full.followPath [privateEdge, allEdge] = .absent := rfl
example : full.followPath [allEdge, privateEdge] = .visible false false := rfl
example : (ImportScope.visible true false).join (.visible false true) = full := rfl

private def diamondHeader : ExportSupport.Headers
  | `Root => #[{ module := `Left }, { module := `Right }]
  | `Left | `Right => #[{ module := `Shared }]
  | `A => #[{ module := `B }]
  | `B => #[{ module := `A }]
  | _ => #[]

private def localMetaHeader : ExportSupport.Headers
  | `Root => #[{ module := `Leaf, isExported := false, isMeta := true }]
  | _ => #[]

private def repeatedProviderHeader : ExportSupport.Headers
  | `Root => #[{ module := `Leaf }, { module := `Leaf, isMeta := true }]
  | _ => #[]

example : authoredImportView repeatedProviderHeader `Root [0] =
    some (`Leaf, pathView (.visible false true) false) := by
  rw [authoredImportView_eq]
  rfl

example : authoredImportView repeatedProviderHeader `Root [1] =
    some (`Leaf, pathView (.visible false true) true) := by
  rw [authoredImportView_eq]
  rfl

example : authoredImportView repeatedProviderHeader `Root [2] = none := by
  rw [authoredImportView_eq]
  rfl

-- A private meta import contributes a build dependency without a public re-export.
example : ExportSupport.dependencyTarget localMetaHeader `Root [0] = some `Leaf := rfl
example : ExportSupport.publicTarget localMetaHeader ExportSupport.allEnabled `Root [0] = none := rfl
example : ExportSupport.dependencyTarget localMetaHeader `Root [1] = none := rfl

private def leftColumn : ExportSupport.Column :=
  Std.HashMap.ofList [(`Left, ⟨`Root, 0, 1⟩), (`Shared, ⟨`Left, 0, 2⟩)]

#guard ExportSupport.checkColumn diamondHeader `Root 0 leftColumn == true

-- A second route to Shared at the root cannot fill the missing first-column entry.
#guard ExportSupport.checkColumn diamondHeader `Root 0 (leftColumn.erase `Shared) == false

#guard ExportSupport.checkColumn diamondHeader `Root 1 leftColumn == false

-- The added cycle has real edges and is closed, but has no path from the root occurrence.
#guard ExportSupport.checkColumn diamondHeader `Root 0
    ((leftColumn.insert `A ⟨`B, 0, 4⟩).insert `B ⟨`A, 0, 3⟩) == false

#print axioms ExportSupport.checkColumn_exact
#print axioms ExportSupport.reexport_after_omit_iff_member
#print axioms authored_one
#print axioms authoredPath_eq
#print axioms authoredJoin_eq
#print axioms authoredBranches_eq
#print axioms authoredWorklistStep
#print axioms authoredExport_eq
#print axioms authoredPublicTarget
#print axioms authoredPublicBasis
#print axioms ExportSupport.onlyOwnOccurrences_iff
#print axioms ExportSupport.maximal_length_le
#print axioms ExportSupport.covers_sources_iff_keeps_maximal
#print axioms ExportSupport.reexport_after_omit_iff
#print axioms authoredMeta_one
#print axioms authoredImportReplay
#print axioms authoredImportView_eq
#print axioms ImportScope.follow_join
#print axioms ImportScope.localScope_public_to_private
#print axioms ImportAccess.follow_ofPath
#print axioms ImportAccess.followPath_join
#print axioms ImportAccess.logical_followPath
#print axioms ImportAccess.phase_does_not_factor

end LeanModuleScopeCheck
