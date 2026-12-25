module

public meta import Lean.Elab.Command
public meta import Batteries.Tactic.Lint.Misc

/-!
# Checking what statements say, by imported module

The kernel checks that a proof fits its statement. It does not check that
the statement says anything. This audit lists the declarations of the chosen
modules that deserve a second look:

* an argument that neither the statement nor the proof uses,
* a hypothesis that is the conclusion,
* a theorem whose whole proof is reflexivity,
* a proposition that is `True` by definition.

A finding is a question for a reader, not an error. A theorem that holds by
reflexivity can restate a definition on purpose. An empty list does not show
that the statements are strong.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Tools.AuditStatements

open Lean Meta Elab Command

/-- A hypothesis that agrees with the conclusion without unfolding definitions. -/
def assumedConclusion? (type : Expr) : MetaM (Option Name) :=
  forallTelescope type fun hypotheses conclusion => do
    for hypothesis in hypotheses do
      let declared ← hypothesis.fvarId!.getDecl
      if ← isProp declared.type then
        if ← withReducible (isDefEq declared.type conclusion) then return some declared.userName
    return none

private def reflexive : Array Name := #[``rfl, ``Eq.refl, ``Iff.rfl, ``Iff.refl, ``HEq.refl]

structure Receipt where
  examined : Nat := 0
  /-- Theorems whose proofs are not part of the imported data. -/
  withoutProof : Nat := 0
  findings : Array MessageData := #[]

/-- What deserves a second look in one declaration. -/
def examine (receipt : Receipt) (info : ConstantInfo) : MetaM Receipt := do
  let name := info.name
  if name.isInternalDetail || (← Batteries.Tactic.Lint.isAutoDecl name) then return receipt
  let mut receipt := { receipt with examined := receipt.examined + 1 }
  let found (receipt : Receipt) (what : MessageData) : Receipt :=
    { receipt with findings := receipt.findings.push m!"{.ofConstName name}: {what}" }
  if let some unused ← Batteries.Tactic.Lint.unusedArguments.test name then
    receipt := found receipt unused
  let value := info.value? (allowOpaque := true)
  if ← isProp info.type then
    if let some hypothesis ← assumedConclusion? info.type then
      receipt := found receipt m!"the hypothesis {hypothesis} is the conclusion"
    match value with
    | none => receipt := { receipt with withoutProof := receipt.withoutProof + 1 }
    | some proof =>
      if (← lambdaTelescope proof fun _ body => pure body.getAppFn).isConstOf ``of_decide_eq_true then
        pure ()
      else if ← lambdaTelescope proof fun _ body => pure (reflexive.any body.getAppFn.isConstOf) then
        receipt := found receipt m!"the proof is reflexivity"
  else if ← forallTelescope info.type fun _ sort => pure (sort == .sort .zero) then
    if let some proposition := value then
      if ← lambdaTelescope proposition fun _ body => pure (body.isConstOf ``True) then
        receipt := found receipt m!"the proposition is True by definition"
  return receipt

/-- Examine the declarations of all imported modules with one of these prefixes. -/
def audit (prefixes : Array Name) : MetaM Receipt := do
  let env ← getEnv
  let names := env.header.moduleNames
  if prefixes.isEmpty then throwError "Supply at least one imported module prefix"
  for scope in prefixes do
    unless names.any scope.isPrefixOf do throwError "No imported module matches {scope}"
  let mut receipt : Receipt := {}
  for index in [:names.size] do
    unless prefixes.any (·.isPrefixOf names[index]!) do continue
    for name in env.header.moduleData[index]!.constNames do
      if let some info := env.find? name then receipt ← examine receipt info
  return receipt

/-- Examine the declarations of the current module. -/
def auditCurrent : MetaM Receipt := do
  let env ← getEnv
  let own := env.checked.get.constants.foldStage2 (fun own _ info => own.push info)
    (#[] : Array ConstantInfo)
  let sorted := own.qsort fun first second => first.name.lt second.name
  sorted.foldlM examine {}

private def report (receipt : Receipt) : MessageData :=
  .joinSep (receipt.findings.toList ++
    [m!"Examined {receipt.examined} declarations, {receipt.withoutProof} of them theorems \
      without an imported proof. Findings {receipt.findings.size}."]) "\n"

syntax "#audit_statements " "[" ident,+ "]" : command

elab_rules : command
  | `(#audit_statements [$prefixes:ident,*]) => liftTermElabM do
    logInfo (report (← audit (prefixes.getElems.map (·.getId))))

elab "#audit_current_statements" : command => liftTermElabM do
  logInfo (report (← auditCurrent))

end Mettapedia.Tools.AuditStatements
