module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredGrounding

/-!
# Installing paper declarations for scoped return replay

The shared file reader supplies the rule forms and lexical variable
slots. Relation declarations fix the receipt ports, family declarations
fix their assumption judgments, and signature entries select carriers.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper

open TCalcSpec (Term)
open TCalcSpec.Sets (Carrier)
open RuleFileReader (RawPaperRule PaperRule parseRawRule parseCarrier decodePaperRulePositioned)
open AuthoredGrounding (Port Family Signature Clauses Snapshot Witness closedValue)
open ScopedCallReceipts (FreshChecks Receipt)
open ScopedReturnReplay (Slice Work)
open ScopedCalls (Request)

inductive Command where
  | admit (rule : RawPaperRule)
  | step (inputs : List Term) (rule : RawPaperRule)

inductive StoreKind where
  | map (epochOnTake : Bool)
  | set (arity : Nat)
  deriving DecidableEq

structure Paper where
  signature : Signature
  carriers : List (String × Carrier)
  stores : List (String × StoreKind)
  written : Array RawPaperRule
  commands : Array Command := #[]
  projected : List String := []

def Paper.modeCount (paper : Paper) : Nat := paper.signature.modeCount

def Paper.hostIndex (paper : Paper) (name : String) : Option Nat := do
  let index ← paper.signature.portIndex name
  if paper.modeCount ≤ index then some index else none

def Paper.clauseIndex (paper : Paper) (relation : Nat) (label : String) : Option Nat := do
  let name := (← paper.signature.ports[relation]?).name
  let index ← paper.written.findIdx? (·.name == label)
  let [.app head _] := (← paper.written[index]?).concls | none
  if head = name ∧ relation < paper.modeCount then some index else none

def Paper.positionedClause (paper : Paper) (position : Nat) : Option (PaperRule × List Nat) := do
  let source ← paper.written[position]?
  let [.app head _] := source.concls | none
  let relation ← paper.signature.portIndex head
  if !(relation < paper.modeCount) then none else
    let carrier := match paper.carriers with
      | [(_, carrier)] => some carrier
      | _ => none
    let declared := fun name => (paper.signature.portIndex name).isSome || (paper.stores.lookup name).isSome
    decodePaperRulePositioned ⟨carrier, paper.carriers, declared, ["read", "take", "make", "absent", "fresh"]⟩ source

def Paper.clause (paper : Paper) (position : Nat) : Option PaperRule :=
  (paper.positionedClause position).map Prod.fst

def Paper.premisePositions (paper : Paper) (clause : Nat) : Option (Array Nat) :=
  (paper.positionedClause clause).map (·.2.toArray)

def Paper.clauses (paper : Paper) : Clauses :=
  (Array.range paper.written.size).map paper.clause

def fields : List Term → Option (Nat × Nat)
  | .app "in" inputs :: tail =>
    match tail with
    | .app "out" outputs :: _ => some (inputs.length, outputs.length)
    | _ => some (inputs.length, 0)
  | _ => none

def carrierDecl : Term → Except String (Option (String × Carrier))
  | .app "carrier" args =>
    match parseCarrier (.app "carrier" args) with
    | some (.spine cons nil) => .ok (some (cons, .spine cons nil))
    | some (.args head) => .ok (some (head, .args head))
    | some .set => .ok (some ("set", .set))
    | none => .error "unsupported paper carrier declaration"
  | _ => .ok none

def readEntries (forms : List TCalcSpec.Text.Entry) : Except String Paper := do
  let mut modes : Array Port := #[]
  let mut hosts : Array Port := #[]
  let mut families : List (String × String) := []
  let mut carriers : List (String × Carrier) := []
  let mut stores : List (String × StoreKind) := []
  let mut projected : List String := []
  let mut rules : Array RawPaperRule := #[]
  let mut steps : List (String × List Term) := []
  for entry in forms do
    let .form form := entry | throw "notation declarations need a shared compiler interpretation"
    match form with
    | .app "mode" (.app name [] :: ports) =>
      let some (inputs, outputs) := fields ports | throw s!"invalid mode {name}"
      modes := modes.push ⟨name, inputs, outputs⟩
    | .app "host-rel" [.app name [], .code arity] =>
      if arity < 0 then throw s!"invalid host arity for {name}"
      hosts := hosts.push ⟨name, arity.toNat, 0⟩
    | .app "host-rel" (.app name [] :: ports) =>
      let some (inputs, outputs) := fields ports | throw s!"invalid host relation {name}"
      hosts := hosts.push ⟨name, inputs, outputs⟩
    | .app "family" [.app name [], .app relation []] =>
      families := families ++ [(name, relation)]
    | .app "signature" entries =>
      carriers := carriers ++ (← entries.filterMapM carrierDecl)
    | .app "store-map" [.app name []] =>
      stores := (name, .map false) :: stores
    | .app "store-map" [.app name [], .app "epoch-on-take" []] =>
      stores := (name, .map true) :: stores
    | .app "store-set" [.app name [], .code arity] =>
      if arity ≤ 0 then throw s!"invalid arity for store-set {name}"
      stores := (name, .set arity.toNat) :: stores
    | .app "ignore-make" [.app name []] =>
      projected := name :: projected
    | .app "infer" _ | .app "admit" _ =>
      let some rule := parseRawRule form | throw "invalid authored rule"
      rules := rules.push rule
    | .app "admit-step" (.app name [] :: inputs) =>
      steps := (name, inputs) :: steps
    | .app keyword _ =>
      unless ["store", "prefix"].contains keyword do
        throw s!"unsupported paper declaration {keyword}"
    | _ => throw "expected a paper declaration"
  let ports := modes ++ hosts
  let storeNames := stores.map Prod.fst
  unless ((ports.toList.map (·.name)) ++ storeNames).Nodup do throw "duplicate paper relation"
  unless (families.map Prod.fst).Nodup do throw "duplicate assumption family"
  unless (carriers.map Prod.fst).Nodup do throw "duplicate paper carrier"
  unless projected.Nodup do throw "duplicate paper projection"
  unless (rules.toList.map (·.name)).Nodup do throw "duplicate authored clause label"
  unless (steps.map Prod.fst).Nodup do throw "duplicate admit-step label"
  for (name, _) in steps do
    let some rule := rules.find? (·.name == name) | throw s!"admit-step has no rule named {name}"
    let heads := rule.concls.filterMap fun
      | .app head _ => some head
      | _ => none
    if heads.any (fun head => modes.any (·.name == head)) then
      throw s!"admit-step {name} concludes a judgment"
    unless heads.any storeNames.contains do throw s!"admit-step {name} has no declared store destination"
  let declaredFamilies ← families.mapM fun (name, relation) => do
    let some index := modes.findIdx? (·.name == relation) | throw s!"unknown judgment in family {name}"
    return (⟨name, index⟩ : Family)
  let mut written := #[]
  let mut commands := #[]
  for rule in rules do
    match steps.lookup rule.name, rule.kind with
    | some inputs, _ => commands := commands.push (.step inputs rule)
    | none, .admit => commands := commands.push (.admit rule)
    | none, .infer => written := written.push rule
  return ⟨⟨ports, modes.size, declaredFamilies.toArray⟩, carriers, stores, written, commands, projected⟩

def read (text : String) : Except String Paper := do
  let .ok forms := TCalcSpec.Text.readFile text | throw "invalid Transform text"
  readEntries forms

def Paper.hostFact (paper : Paper) (fact : Term) : Bool :=
  match paper.signature.decode fact with
  | some (relation, _, _) => decide (paper.modeCount ≤ relation) && closedValue fact
  | none => false

structure Capture (paper : Paper) where
  facts : Snapshot
  declared : facts.all paper.hostFact = true

def Paper.capture (paper : Paper) (facts : Snapshot) : Option (Capture paper) :=
  if declared : facts.all paper.hostFact = true then some ⟨facts, declared⟩ else none

theorem Capture.host_origin {paper : Paper} (capture : Capture paper)
    {fact : Term} (present : fact ∈ capture.facts) :
    ∃ judgment, paper.signature.decode fact = some judgment ∧
      paper.modeCount ≤ judgment.1 ∧ closedValue fact = true := by
  have accepted := List.all_eq_true.mp capture.declared fact present
  cases decoded : paper.signature.decode fact with
  | none => simp [Paper.hostFact, decoded] at accepted
  | some judgment =>
    exact ⟨judgment, rfl, by simpa [Paper.hostFact, decoded] using accepted⟩

/-- The inferred result uses the authored rule list, its mode and family
ports, and only the declared externally captured facts. -/
theorem checked_from_text {text : String} {paper : Paper} (parsed : read text = .ok paper)
    (capture : Capture paper) {witnesses : Array Witness}
    (fresh : FreshChecks (AuthoredGrounding.plan paper.signature paper.clauses capture.facts witnesses))
    {previous : List Receipt} {charge : Work} {slices : List Slice}
    {request : Request} {value : Term} {paid : Nat}
    (checked : ScopedReturnReplay.check (AuthoredGrounding.plan paper.signature paper.clauses capture.facts witnesses)
      fresh previous charge slices request value = some paid) :
    ∃ readback, read text = .ok readback ∧
      ScopedCalls.derives (AuthoredGrounding.rules readback.signature readback.clauses capture.facts) request value :=
  ⟨paper, parsed, AuthoredGrounding.check_sound fresh checked⟩

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper
