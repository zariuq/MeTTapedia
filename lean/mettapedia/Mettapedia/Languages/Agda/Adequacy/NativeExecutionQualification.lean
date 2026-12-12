module

public import Mettapedia.Languages.Agda.Adequacy.NativeFoundationQualification
public import Mettapedia.Languages.Agda.Adequacy.NativeProducedData
public import Mettapedia.Languages.Agda.Native.SyntaxControls
public import Mettapedia.Languages.Agda.Native.ProofControls
public import Mettapedia.Languages.Agda.Native.SelectionControls
public import Mettapedia.OSLF.Syntax.FiniteRuleLabelledProofWireControls
public import Mettapedia.OSLF.Syntax.FiniteRuleSearchWire
public import Mettapedia.OSLF.Syntax.FiniteRuleSearchControls
public import Mettapedia.OSLF.Syntax.FiniteRuleProofDataControls

/-!
# Native proof-execution qualification

This extends the mathematical foundation with partial structural proof
production, exact native proof data, and independent source soundness for
accepted data. Every selected module origin and the types and bodies of its
transitive dependencies are audited, including opaque bodies.

The bounded Agda selector has partial coverage. Failure to produce a tree is
incomplete, not a negative typing decision. Rejected wire data rejects that
certificate only. JSON transport, external Agda reflection, declaration
admission, complete conversion and C execution are outside this theorem scope.
-/

@[expose] public section

open Lean Lean.Elab.Command

private structure BodyAuditState where
  seen : NameSet := {}
  opaqueBodies : Nat := 0
  /-- Constants met as axioms. Imported theorems arrive without their proofs, as axioms;
  each is judged after the walk by its recorded axioms. -/
  axiomLike : Array Name := #[]
  /-- Private helpers of imported modules, which are not loaded; the recorded axioms of the
  selected declarations cover them. -/
  unloaded : Array Name := #[]

private partial def auditBodyConstant (env : Environment) (name : Name) :
    StateT BodyAuditState (Except String) Unit := do
  if (← get).seen.contains name then return
  modify fun state => { state with seen := state.seen.insert name }
  let inspect (value : Expr) := value.getUsedConstants.forM (auditBodyConstant env)
  match env.checked.get.find? name with
  | none =>
      unless isPrivateName name do throw s!"Missing checked constant: {name}"
      modify fun state => { state with unloaded := state.unloaded.push name }
  | some (.axiomInfo value) =>
      modify fun state => { state with axiomLike := state.axiomLike.push name }
      inspect value.type
  | some (.defnInfo value) => inspect value.type; inspect value.value
  | some (.thmInfo value) => inspect value.type; inspect value.value
  | some (.opaqueInfo value) =>
      modify fun state => { state with opaqueBodies := state.opaqueBodies + 1 }
      inspect value.type
      inspect value.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo value) => inspect value.type
  | some (.recInfo value) => inspect value.type
  | some (.inductInfo value) =>
      inspect value.type
      value.ctors.forM (auditBodyConstant env)

run_cmd do
  let modules := [
    `Mettapedia.OSLF.Syntax.FiniteRuleSearch,
    `Mettapedia.OSLF.Syntax.FiniteRuleSearchCompleteness,
    `Mettapedia.OSLF.Syntax.FiniteRuleSearchControls,
    `Mettapedia.Languages.Agda.Native.Selection,
    `Mettapedia.Languages.Agda.Native.SelectionControls,
    `Mettapedia.Languages.Agda.Adequacy.NativeProductionSoundness,
    `Mettapedia.OSLF.Syntax.FiniteRuleLabelledProofWire,
    `Mettapedia.OSLF.Syntax.FiniteRuleLabelledProofWireControls,
    `Mettapedia.OSLF.Syntax.FiniteRuleSearchWire,
    `Mettapedia.OSLF.Syntax.FiniteRuleProofData,
    `Mettapedia.OSLF.Syntax.FiniteRuleProofDataControls,
    `Mettapedia.OSLF.Syntax.BindingWireData,
    `Mettapedia.OSLF.Syntax.BindingWireString,
    `Mettapedia.OSLF.Syntax.BindingWireCodec,
    `Mettapedia.OSLF.Syntax.BindingTelescopeWireCodec,
    `Mettapedia.Languages.Agda.Native.SyntaxCodec,
    `Mettapedia.Languages.Agda.Native.ParameterCodec,
    `Mettapedia.Languages.Agda.Native.JudgmentCodec,
    `Mettapedia.Languages.Agda.Native.CoreRuleCodec,
    `Mettapedia.Languages.Agda.Native.SpineRuleCodec,
    `Mettapedia.Languages.Agda.Native.RuleCodec,
    `Mettapedia.Languages.Agda.Native.ProofCodec,
    `Mettapedia.Languages.Agda.Native.SyntaxControls,
    `Mettapedia.Languages.Agda.Native.ProofControls,
    `Mettapedia.Languages.Agda.Adequacy.NativeProducedData,
    `Mettapedia.OSLF.Syntax.FiniteRuleProofWire,
    `Mettapedia.OSLF.Syntax.FiniteRuleProofWireControls]
  let env := (← getEnv).setExporting false
  let selected := env.constants.toList.filterMap fun (name, _) =>
    match env.getModuleIdxFor? name |>.bind (env.header.modules[·]?) with
    | some origin => if modules.contains origin.module then some name else none
    | none => none
  for origin in modules do
    let count := selected.countP fun name =>
      ((env.getModuleIdxFor? name).bind (env.header.modules[·]?)).any (·.module == origin)
    if count == 0 then throwError "Missing module origin: {origin}"
    logInfo m!"ORIGIN AUDIT: {origin}: {count} declarations."
  match (selected.forM (auditBodyConstant env)).run {} with
  | .error message => throwError "{message}"
  | .ok (_, state) =>
      let allowed := [``propext, ``Quot.sound]
      -- A real axiom is its own axiom; an imported theorem is judged by its recorded axioms.
      for name in state.axiomLike do
        let axioms ← collectAxioms name
        if axioms.contains name then
          unless allowed.contains name do throwError "Excess axiom: {name}"
        else
          for dependency in axioms do
            unless allowed.contains dependency do throwError "Excess axiom {dependency} in {name}"
      -- Unloaded private helpers are covered by the recorded axioms of the selected declarations.
      for name in selected do
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do throwError "Excess axiom {dependency} in {name}"
      logInfo m!"BODY AUDIT: {selected.length} selected declarations; {state.seen.size} transitive checked constants; {state.unloaded.size} unloaded private helpers; {state.opaqueBodies} opaque bodies; axioms <= [propext, Quot.sound]."
