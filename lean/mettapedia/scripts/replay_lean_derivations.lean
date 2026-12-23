import Mettapedia.Tools.Formats.Lean.Derivation
import Mettapedia.Validation.Lean.ProjectionReplayControls
import Mettapedia.Validation.Lean.SingleSteps
import Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter
import Mettapedia.Languages.MM0.Formats.MMB.FastVerify
import Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct
import Mettapedia.Languages.MM0.LeanLogic.ProjSharedSteps
import Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables

/-!
Check the evidence for the declarations of a Lean export: one packet of proof steps for each declaration
(`Tools/Formats/Lean/Derivation.lean`). No search is performed here.

  [--open] [--source-nodes N] --check EXPORT < PACKETS
    Reads each packet after its declaration.

  [--open] BASE.mmb EXPORT OUT.mmb [PUBLIC.mm0] < PACKETS
    Writes a receipt as well: a proof file for MM0 checkers, with one theorem for each claim and a proof heap
    of its own for each. BASE.mmb holds the proofs of the theory of `NatOpsSpecTables`. PUBLIC.mm0 gets the
    text of that theory and the statements of the claims. The theory needs a family for every literal
    operation that a declaration uses.

  [--open] [--source-nodes N] --live CETTA WORK EXPORT
  [--open] --live CETTA WORK EXPORT BASE.mmb OUT.mmb PUBLIC.mm0 PACKETS
    Starts the producer with the allowance WORK for each declaration, sends it the export line by line and
    checks its answer as soon as a declaration is complete. PACKETS gets the answers.

With `--open` an export may have axioms. They are listed.

For evidence checking alone, `--source-nodes N` sets the positive tree-size
budget for ordinary source expressions, including the expansion of local
bindings. A shared proof can have many more occurrences than graph nodes.
The history, rule, work and receipt checks keep their own bounds.

Exit codes: 0 verified, 1 rejected (the export is wrong), 2 declined (the evidence does not prove it,
or something here is not supported), 3 input or output failed, 4 the program itself failed.
-/

set_option autoImplicit false

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Validation.Lean
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Validation.Lean.DerivationReplay (Evidence)
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit (InductAdmitError)
open Mettapedia.Languages.MM0.LeanLogic.SpecTables (exprSortIdx)
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge (pubCtx)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit (buildProjDeclStatementsAuxWithSpec)

/-- Literals in the export and in receipts: natural numbers of at most `maxNatLitInputDigits` decimal
digits, strings of at most `maxStrLitLen` characters. -/
private abbrev mode : LitMode := .compact maxNatLitInputDigits maxStrLitLen

private structure Receipt where
  writer : ProofEncoding.Builder
  claims : Array Kernel.TheoremDecl := #[]
  blocks : Array String := #[]
  /-- What a proof may cite, by index: the library's rules, then each theorem written. -/
  rules : Array Kernel.TheoremDecl := #[]
  /-- The literal-operation certificates written so far (local theorems). -/
  natCerts : Std.HashMap ProjDerive.NatOpCertKey ProjDerive.EmittedNatCert := {}
  strCert? : Option ProjDerive.EmittedStrCert := none
  /-- The steps stated as local theorems so far, by the judgment they state. -/
  stepTheorems : Std.HashMap ProjSharedFacts.CanonFactKey ProjSharedFacts.EmittedLemma := {}
  /-- The labels of the public theorems. -/
  labels : List String := []

private def startReceipt (base : ByteArray) : Except String Receipt := do
  let theory := leanNatOpsTheory
  let some (tables, source) := FastVerify.readExportFast? theory theory.theorems.length base []
    | throw "base MMB disagrees with the fixed library"
  let rules ← (List.range theory.theorems.length).mapM fun i =>
    match theory.theoremSignature i with
    | some d => pure d
    | none => throw "the library's rules are not numbered contiguously"
  return { writer := ← ProofEncoding.Builder.start tables source, rules := rules.toArray }

/-- The entries that the heap of the stock checker holds. It refuses a proof that needs more. -/
private def stockHeap : Nat := 65536

/-- Encode a proof against everything written so far, as a public or a local theorem. The
statement of a local theorem shares its repeated terms. -/
private def appendDAG (r : Receipt) (d : Kernel.TheoremDecl) (dummies : Nat)
    (dag : DAGProofEncoding.WitnessDAG) (root : Nat) (isLocal : Bool := false) :
    Except String Receipt := do
  let dummy := Array.replicate dummies exprSortIdx
  let encoded ← DAGProofEncoding.encodeDAGPruned (fun i => r.rules[i]?) d dummy dag root
  if encoded.heapSize > stockHeap then
    throw s!"MMB heap limit {stockHeap} exceeded: {encoded.heapSize} needed"
  let writer ←
    if isLocal then
      let entry ← ProofEncoding.declarationShared d
      unless Statements.theoremDecl r.writer.base.terms entry == some d do
        throw "a local statement does not read back"
      r.writer.pushLocal { encoded with entry }
    else r.writer.push encoded
  return { r with writer, rules := r.rules.push d }

/-- The declarations read so far, and the receipt. -/
private structure Session where
  prior : ProjectionReplay.Prefix := .empty
  /-- The constants without universe parameters, as `CitedConstant` numbers them. -/
  constants : Array Lean.Name := #[]
  receipt : Option Receipt := none
  openWorld : Bool := false
  sourceNodes : Nat := ProjectionReplay.maxTermNodes
  assumptions : Array Lean.Name := #[]

/-- The public binder allocation is fixed before proof search. Only the
optional binary output has this limit. A proof may need further temporary
variables, which the writer checks when it receives that proof. -/
private def checkCapacity (label : String) (bound : Nat) : Except String Unit := do
  if bound > ProofEncoding.maxBoundVars then
    throw s!"{label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {bound} needed"

/-- Read a packet. The table holds the terms that were read; it is passed along and not kept in the
session, so that it has one owner and changes in place. -/
private abbrev Consume := SharedTerms.Table → String → Except String (Session × SharedTerms.Table)

/-! ## Receipts

A literal-operation step cites the certificate of its family: a local theorem proved by the
family's `mk*` rule from the derivations of the family's role nodes. A string literal cites the
`isStrLit` certificate, whose premises are typings of constants. A step that would be derived at
two places, in two scopes or in two theorems, becomes a local theorem about an arbitrary scope
(`ProjSharedSteps`). All of them are written before the first theorem that cites them, in the
order of the graph's addresses. -/

open ProjDerive in
/-- The certificate key of a family in the receipt's theory. -/
private def certKey : ProjectionReplay.FamKey → Except String NatOpCertKey
  | .add c => pure (.add c) | .pred c => pure (.pred c) | .sub c => pure (.sub c)
  | .mul c => pure (.mul c) | .pow c => pure (.pow c) | .shl c => pure (.shl c)
  | .beq c => pure (.beq c `Bool `Bool.true `Bool.false)
  | .ble c => pure (.ble c `Bool `Bool.true `Bool.false)
  | .cond e => do
    let some t := ProjApartEncoding.projExprApartWith mode e | throw "unencodable condition helper"
    pure (.boolCond `Bool `Bool.true `Bool.false t)
  | .branch R br => do
    let some tR := ProjApartEncoding.projExprApartWith mode R | throw "unencodable branch helper"
    let some tBr := ProjApartEncoding.projExprApartWith mode br | throw "unencodable branch helper"
    pure (.boolBranch `Bool `Bool.true `Bool.false tR tBr)
  | .eager e => do
    let some t := ProjApartEncoding.projExprApartWith mode e | throw "unencodable eager helper"
    pure (.natEager t)
  | .div c => pure (.div c) | .mod c => pure (.mod c) | .gcd c => pure (.gcd c)
  | .log2 c => pure (.log2 c) | .bitwise c => pure (.bitwise c `Bool `Bool.true `Bool.false)
  | .land c => pure (.land c) | .lor c => pure (.lor c) | .xor c => pure (.xor c)
  | .shr c => pure (.shr c)

open ProjDerive in
/-- The dependencies and the world facts of a certificate written so far. -/
private def Receipt.certificate (r : Receipt) (key : NatOpCertKey) :
    Option (List NatOpCertKey × List Term) :=
  r.natCerts[key]?.map fun c => (c.depKeys, c.worldFacts)

open ProjDerive in
/-- The world facts that a step of a claim cites itself. -/
private def Receipt.ownFacts (r : Receipt) : ProjDeriv → List Term :=
  ProjDeriv.ownWorldFacts mode (ProjReconstruct.certWorldFacts r.certificate [])
    ((r.strCert?.map (·.worldFacts)).getD [])

/-- The steps of a graph that are stated as local theorems: which are to be, at how many universe
parameters, and the theorems written so far. `derivs` gives the derivations of each step. -/
private structure Stated where
  derivs : Array (List ProjDerive.ProjDeriv)
  levels : Nat
  chosen : Array Bool
  table : ProjDAGEmitter.StepTheorems := ∅

/-- The theorems that the derivations `ds` cite. -/
private def Stated.cited (s : Stated) (ds : List ProjDerive.ProjDeriv) :
    ProjDAGEmitter.StepTheorems :=
  ProjSharedSteps.cited s.derivs s.table ds

/-- The collector of facts that the program runs visits each object of a derivation once. Here a step
stands behind another one with the same conclusion, and it alone cites the equation. -/
private def factsBehindRefl : Nat :=
  let nat : Spec.Expr := .const Spec.natName []
  let own := ProjDerive.ProjDeriv.ownWorldFacts (.compact 1 1) (fun _ => []) []
  let unfolds (f : Lean.Name → Spec.Expr → Spec.Expr → ProjDerive.ProjDeriv) :=
    f `Nat.log2 (.lam nat (.bvar 0)) (.forallE nat nat)
  let step := unfolds ProjSharedSteps.Controls.unfoldsBehindRefl
  (ProjReconstruct.citedWorldFacts own [step, step]
    (own (unfolds ProjSharedSteps.Controls.unfolds))).length

#guard factsBehindRefl == 1

/-- `n` steps from `x` to `f x x`, and a lift of the result: the numbers of its nodes in the table. -/
private def doubled (n : Nat) : Nat :=
  let work : SharedTerms.WithTable Unit := do
    let f ← SharedTerms.const `f []
    let mut t := (← SharedTerms.bvar 0).1
    for _ in [:n] do t := (← SharedTerms.app (← SharedTerms.app f.1 t).1 t).1
    discard (SharedTerms.lift 1 t)
  (work.run {}).2.terms.size

-- As a tree the term has more than `2 ^ 60` nodes.
#guard doubled 60 < 1000

/-- The result of a compilation, if its variables fit into the format. -/
private def withinVariables (bound : Nat) (c : ProjDAGEmitter.CompiledProjDAG) :
    Except String Unit := do
  if bound + c.numDummies > ProofEncoding.maxBoundVars then
    throw s!"MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {bound + c.numDummies} needed"

open ProjDerive in
/-- Write the certificate of a verified family, unless written already. It may use the world facts
`facts`, those of the claim. Its dependencies are written before it and nothing is written twice,
so no certificate rests on itself. -/
private def writeCert (facts : List Term) (r : Receipt) (stated : Stated)
    (fc : ProjectionReplay.FamilyCert) : Except String Receipt := do
  let key ← certKey fc.key
  if r.natCerts.contains key then return r
  let deps ← fc.deps.mapM certKey
  let some opTy := fc.opTy | throw s!"certificate {key.opName}: no derivation"
  let some roles := fc.roles.mapM id | throw s!"certificate {key.opName}: no derivation"
  let (depKey?, depKeys) := match fc.key with
    | .sub _ | .mul _ | .pow _ | .shl _ => (deps.head?, deps.drop 1)
    | _ => (none, deps)
  for k in deps do
    unless r.natCerts.contains k do
      throw s!"literal operation {key.opName}: no family chain for its dependency {k.opName}"
  let needsInduct := match fc.key with
    | .cond _ | .branch _ _ | .land _ | .lor _ | .xor _ => false
    | .eager _ => fc.variant == 0
    | _ => true
  let worldFacts := ProjReconstruct.pruneCertWorldFacts mode facts r.certificate
    (depKey?.toList ++ depKeys) (opTy :: roles) needsInduct
  let cert : NatOpCert :=
    ⟨key, depKey?, depKeys, fc.extra, fc.variant, opTy, roles, worldFacts⟩
  let (decl, bound, c) ← (show Except String _ from do
    let (decl, bound, c, _) ← ProjDAGEmitter.compileNatOpCertDAG cert r.natCerts ∅ mode
      (stated.cited (opTy :: roles))
    withinVariables bound c
    return (decl, bound, c)).mapError (s!"certificate {key.opName}: " ++ ·)
  let idx := r.rules.size
  let r ← appendDAG r decl c.numDummies c.dag c.root (isLocal := true)
  let emitted : EmittedNatCert := ⟨key, idx, bound, depKey?.toList ++ depKeys, worldFacts⟩
  return { r with natCerts := r.natCerts.insert key emitted }

open ProjDerive in
/-- Write the `isStrLit` certificate, unless written already: its premises are the typings of
the constants a string's constructor form uses, read from the environment. -/
private def writeStrCert (env : Spec.Env) (r : Receipt) : Except String Receipt := do
  if r.strCert?.isSome then return r
  let typing (c : Lean.Name) (ls : List VLevel) (expected : Spec.Expr) : Except String ProjDeriv := do
    let some ci := env.lookup c | throw s!"string certificate: no {c}"
    unless Spec.constAllowed .safe ci && ci.type.instL ls == expected do
      throw s!"string certificate: {c} does not have the expected type"
    return .constDF c ci.uvars ci.type ls ls
  let some strCi := env.lookup Spec.stringName | throw "string certificate: no String"
  let some hasStr := ProjApartEncoding.projHasApartWith mode Spec.stringName strCi.uvars strCi.type
    | throw "string certificate: String's typing does not encode"
  let natE := Spec.NatLitArith.natE
  let charE : Spec.Expr := .const Spec.charName []
  let listChar : Spec.Expr := .app (.const Spec.listName [.zero]) charE
  let dZero ← typing Spec.natZeroName [] natE
  let dSucc ← typing Spec.natSuccName [] (.forallE natE natE)
  let dChar ← typing Spec.charName [] (.sort (.succ .zero))
  let dCharOfNat ← typing Spec.charOfNatName [] (.forallE natE charE)
  let dNil ← typing Spec.listNilName [.zero]
    (.forallE (.sort (.succ .zero)) (.app (.const Spec.listName [.zero]) (.bvar 0)))
  let dCons ← typing Spec.listConsName [.zero]
    (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (.forallE (.app (.const Spec.listName [.zero]) (.bvar 1))
        (.app (.const Spec.listName [.zero]) (.bvar 2)))))
  let dOfList ← typing Spec.stringOfListName [] (.forallE listChar (.const Spec.stringName []))
  let worldFacts := ProjReconstruct.dedupPreterms
    ([ProjApartEncoding.natLitNatInductApart, hasStr] ++
      [dZero, dSucc, dChar, dCharOfNat, dNil, dCons, dOfList].flatMap
        (ProjDeriv.ownWorldFacts mode (fun _ => []) []))
  let cert : StrLitCert :=
    ⟨strCi.uvars, strCi.type, dZero, dSucc, dChar, dCharOfNat, dNil, dCons, dOfList, worldFacts⟩
  let (decl, bound, c, _) ← ProjDAGEmitter.compileStrLitCertDAG cert r.natCerts ∅ mode
  if bound + c.numDummies > ProofEncoding.maxBoundVars then
    throw "string certificate: MMB bound-variable limit exceeded"
  let idx := r.rules.size
  let r ← appendDAG r decl c.numDummies c.dag c.root (isLocal := true)
  return { r with strCert? := some { ruleIdx := idx, worldBound := bound, worldFacts := worldFacts } }

/-- A step with at most this many steps, itself and those below it, is derived again where it is
used. Only a larger one is stated as a local theorem. -/
private def smallStep : Nat := 8

open ProjDerive ProjSharedSteps in
/-- State the step `i`, a judgment of the scope `Γ`, as a local theorem, if it is to be. Its
variables and facts are those of `read`. If the format cannot hold the theorem, the step is not
stated, and it is derived again where it is cited. -/
private def writeStep (r : Receipt) (stated : Stated) (i : Nat)
    (Γ : List Spec.Expr) (d : ProjDeriv) (read : Read) (facts : List Term) : Receipt × Stated :=
  if !stated.chosen.getD i false then (r, stated) else
  match stepSpec? mode stated.levels i Γ d read.vars facts with
  | none => (r, stated)
  | some (kept, spec) =>
    let cite (t : ProjSharedFacts.EmittedLemma) : Stated :=
      { stated with table := stated.table.insert i ⟨kept, t⟩ }
    if let some t := r.stepTheorems[spec.key]?.filter fun t => t.worldFacts.all facts.contains then
      (r, cite t)
    else
      let written := do
        let (c, _) ← ProjDAGEmitter.compileLocalLemmaDAG spec ∅ mode r.natCerts r.strCert?
          (stated.cited [d])
        withinVariables spec.boundArgCount c
        appendDAG r spec.decl c.numDummies c.dag c.root (isLocal := true)
      match written with
      | .error _ => (r, stated)
      | .ok r' =>
        let t := emitted spec r.rules.size
        ({ r' with stepTheorems := r'.stepTheorems.insert spec.key t }, cite t)

/-- The world facts that a hypothesis of a claim packs. -/
private partial def unpacked (hypothesis : Term) : List Term :=
  match ProjDAGEmitter.splitWConj? hypothesis with
  | some (a, b) => unpacked a ++ unpacked b
  | none => [hypothesis]

open ProjDerive ProjSharedSteps in
/-- Write the local theorems that a claim cites, then the theorem `l ≡ rr : A` itself. `graph` is the
claim's graph, which was read in `known`. `scope` is the context and facts bound of a `let` claim;
`none` for a closed claim. The theory of the receipts has single steps only, so the graph is written
out in these and read again. A line of an earlier graph becomes a theorem where it is cited first. -/
private def writeClaim {h : ProjectionReplay.History}
    (known : ProjectionReplay.Known h) (r : Receipt) (graph : Array ProjectionReplay.Step)
    (label : String) (u bound : Nat) (facts : List Term) (conclusion : Term)
    (scope : Option (Nat × List Spec.Expr)) (l rr A : Spec.Expr) : Except String Receipt := do
  let (graph, copied) := SingleSteps.expand { graphs := known.graphs, graph, levels := u }
  let some steps := known.readSteps u ((scope.map (·.2)).getD []) l rr A graph
    | throw s!"{label}: no derivation in single steps"
  let some (.judgment _ d) := steps.back? | throw s!"{label}: no derivation"
  let derivs := steps.map fun
    | .judgment _ d => [d]
    | .family fc => (fc.opTy :: fc.roles).filterMap id
  let family (i : Nat) : Bool := steps[i]? matches some (.family _)
  let claimed (i : Nat) : Bool := i + 1 == steps.size
  let copied := Std.HashSet.ofArray copied
  let mut r := r
  if derivs.any (·.any ProjDeriv.citesStrCert) then r ← writeStrCert known.env r
  -- Certificates are stated without universe parameters, the claim with those of its declaration.
  let mut roles : Stated :=
    { derivs, levels := 0
      chosen := statedSteps derivs (fun i => family i || u == 0 && claimed i)
        copied.contains smallStep }
  let mut own : Stated :=
    { derivs, levels := u
      chosen := if u == 0 then #[] else statedSteps derivs claimed copied.contains smallStep }
  let shares := roles.chosen.any id || own.chosen.any id
  let mut reads : Reads := {}
  for step in steps, i in [:steps.size] do
    match step with
    | .family fc =>
      r ← writeCert (facts.flatMap unpacked) r roles fc
      reads := { reads with steps := reads.steps.push {} }
    | .judgment Γ d =>
      if shares then
        let (read, reads') := reads.ofDeriv (r.ownFacts) d
        reads := { reads' with steps := reads'.steps.push read }
        (r, roles) := writeStep r roles i Γ d read (reads.factsOf read)
        (r, own) := writeStep r own i Γ d read (reads.factsOf read)
  let cited := (if u == 0 then roles else own).cited [d]
  let c ← (show Except String _ from do
    let (c, _) ← (match scope with
      | none =>
        ProjDAGEmitter.compileProjDerivDAGWithLemmas u bound facts l rr A d ∅ mode r.natCerts
          r.strCert? cited
      | some (H, Γ) =>
        ProjDAGEmitter.compileProjDerivDAGInScopeWithLemmas u H bound facts Γ l rr A d ∅ mode
          r.natCerts r.strCert? cited)
    withinVariables bound c
    return c).mapError (s!"{label}: " ++ ·)
  let claim : Kernel.TheoremDecl := ⟨pubCtx bound,facts,conclusion⟩
  r ← appendDAG r claim c.numDummies c.dag c.root
  let block ← renderProjTheoremBlockWith mode label bound facts conclusion
  return { r with claims := r.claims.push claim, blocks := r.blocks.push block }

/-- Write the theorems of a declaration whose evidence was read: first the `let` claims, each at the
context of its `let`, then the formation, then the declaration's own claim. -/
private def writeDeclaration (prior : ProjectionReplay.Prefix) (r : Receipt)
    (s : PublicProjDeclStatementM mode) (read : Evidence ProjectionReplay.Step) :
    Except String Receipt := do
  let u := s.decl.levelParams.length
  let closed (r : Receipt) (label : String) (bound : Nat) (facts : List Term) (v T : Spec.Expr)
      (graph : Array ProjectionReplay.Step) (conclusion : Term) : Except String Receipt := do
    writeClaim prior.known r graph label u bound facts conclusion none v v T
  let mut r := r
  for lc in s.letClaims, graph in read.lets do
    let ob := lc.obligation
    r ← writeClaim prior.known r graph lc.label u lc.bound lc.facts lc.conclusion
      (some (lc.factsBound, ob.ctx)) ob.val ob.val ob.type
  if let some fc := s.formation? then
    r ← closed r fc.label fc.bound fc.facts s.decl.type (.sort .zero) read.formation fc.conclusion
  match s.claim, s.decl.value?, read.axiomLevel? with
  | .value claim, some v, _ => r ← closed r s.label s.bound s.facts v s.decl.type read.value claim
  | .axiomSort a, _, some l =>
    let some claim := projAxiomFormationWith? a l | throw "invalid universe in axiom"
    r ← closed r s.label s.bound s.facts a.type (.sort l) read.value claim
  | .inductBlock _ _, _, _ | .quotBlock _, _, _ => pure ()
  | _, _, _ => throw s!"{s.label}: the evidence is not that of the statement"
  return { r with labels := s.allLabels ++ r.labels }

/-- The theory writes field numbers in unary, so a huge one must not reach it. -/
private def smallFields : Spec.Expr → Bool
  | .app f a | .lam f a | .forallE f a => smallFields f && smallFields a
  | .letE A v b => smallFields A && smallFields v && smallFields b
  | .proj _ i s => i < 4096 && smallFields s
  | .bvar _ | .sort _ | .const _ _ | .lit _ => true

/-- The public statement is needed for a receipt only. It is fixed before the evidence is read. -/
private def prepare (state : Session) (d : ArenaProjDeclM mode)
    (block : { v : ProjectionReplay.Blocks // ProjectionReplay.Admitted state.prior.entries v d }) :
    Except String Consume := do
  let ⟨v, admitted⟩ := block
  let prior := state.prior
  let isBlock := d matches .induct _ | .quot _
  let target ← state.receipt.mapM fun r => do
    unless smallFields d.type && d.value?.all smallFields do throw "a field number is too large"
    let .ok [s] := buildProjDeclStatementsAuxWithSpec mode v prior.entries r.labels [d]
      | throw "public statement or reserved name conflict"
    unless isBlock do
      for lc in s.letClaims do checkCapacity lc.label lc.bound
      if let some fc := s.formation? then checkCapacity fc.label fc.bound
      checkCapacity s.label s.bound
    return (r, s)
  return fun table line => do
    let ev ← Mettapedia.Tools.Formats.Lean.Derivation.decode state.constants d.name d.levelParams.length
      (d matches .axm _) line
    let (⟨typed, annotated⟩, read, ⟨known, table⟩) ← ProjectionReplay.license d ev ⟨prior.known, table⟩
    let prior := { prior with known }
    let receipt ← target.mapM fun (r, s) => writeDeclaration prior r s read
    let some (_, next) := prior.extend v d ⟨admitted, typed, annotated⟩
      | throw s!"{d.name}: missing, duplicate, out-of-scope or very large record"
    let state := { state with
      prior := next, receipt
      constants := if !isBlock && d.levelParams.isEmpty then state.constants.push d.name
        else state.constants
      assumptions := if let .axm a := d then state.assumptions.push a.name else state.assumptions }
    return (state, table)

private def finish (receipt : Receipt) : Except String ByteArray := do
  let bytes ← receipt.writer.finish
  let theory := leanNatOpsTheory
  unless (FastVerify.readExportFast? theory theory.theorems.length bytes receipt.claims.toList).isSome do
    throw "MMB replay against the public statements failed"
  return bytes

private abbrev Run := ExceptT InductAdmitError IO

private def checked {α : Type} : Except String α → Run α
  | .error msg => throw (.declined msg)
  | .ok x => pure x

/-- The lines of a stream. A file is read in blocks, as raw bytes. The other side of a pipe may write
its next line only after our answer, so a pipe is read line by line, as text. -/
private structure Lines where
  stream : IO.FS.Stream
  isFile : Bool
  /-- The last block of a file, and how much of it was returned. -/
  buffer : IO.Ref (ByteArray × Nat)

private def Lines.ofStream (stream : IO.FS.Stream) (isFile : Bool := false) : IO Lines :=
  return { stream, isFile, buffer := ← IO.mkRef (ByteArray.empty, 0) }

private def isRegular (path : System.FilePath) : IO Bool := do
  let .ok found ← path.metadata.toBaseIO | return false
  return found.type matches .file

private def Lines.ofStdin : IO Lines := do
  Lines.ofStream (← IO.getStdin) (← isRegular "/dev/stdin")

/-- The position after the first newline of the block from `i` on, or the end of the block. -/
private def lineEnd (block : ByteArray) (i : Nat) : Nat :=
  if h : i < block.size then
    if block[i] == 10 then i + 1 else lineEnd block (i + 1)
  else block.size
termination_by block.size - i

/-- The next line with its newline, or what is left without one; empty at the end. -/
private partial def packet (src : Lines) : Run ByteArray := do
  if src.isFile then
    let (block, first) ← src.buffer.get
    go ByteArray.empty block first
  else
    let line ← src.stream.getLine
    -- The text reader puts U+FFFD where the bytes are no UTF-8.
    if line.contains '�' then
      throw (.declined "U+FFFD or malformed UTF-8 in a pipe; a file can be read exactly")
    return line.toUTF8
where
  /-- `line` is what was read of the line already. It goes on in `block` at `first`. -/
  go (line block : ByteArray) (first : Nat) : IO ByteArray := do
    if first < block.size then
      let stop := lineEnd block first
      let line := block.copySlice first line line.size (stop - first) (exact := false)
      if block[stop - 1]! == 10 then
        src.buffer.set (block, stop)
        return line
      go line block stop
    else
      let next ← src.stream.read 65536
      if next.isEmpty then
        src.buffer.set (next, 0)
        return line
      go line next 0

private def proofLine (input : Lines) : Run String := do
  let bytes ← packet input
  let some line := String.fromUTF8? bytes | throw (.declined "invalid UTF-8 in the evidence stream")
  return line

/-- Feed the producer only a single declaration's input at a time. Its
answer cannot refer to declarations that have not been read. -/
private def replay (source input : Lines) (sender : Option IO.FS.Handle)
    (record : Option IO.FS.Handle) (initial : Session) : Run (Session × Nat × Nat) := do
  -- A receipt writes terms out as trees, so it needs small ones.
  let mut st : ProjDecodeState :=
    if initial.receipt.isSome then {} else { limit := initial.sourceNodes }
  let mut lines := 0
  let mut state := initial
  let mut table : SharedTerms.Table := {}
  let mut count := 0
  repeat
    let bytes ← packet source
    if bytes.isEmpty then break
    let (next,decl) ← match decodeProjLineSliceWith mode st bytes 0 bytes.size with
      | .ok pair => pure pair
      | .declined msg => throw (.declined msg)
      | .rejected msg => throw (.rejected msg)
    st := next
    lines := lines + 1
    let forward : Run Unit := do
      if let some send := sender then
        send.write bytes
        unless bytes[bytes.size - 1]! == 10 do send.putStr "\n"
    if let some decl := decl then
      if let .axm a := decl then
        unless state.openWorld do throw (.declined s!"{a.name}: the sealed policy does not admit axioms")
      let consume ← checked (prepare state decl (← liftExcept (state.prior.admit decl (lets := state.receipt.isSome))))
      forward
      if let some send := sender then send.flush
      let pair ← proofLine input
      if pair.isEmpty then throw (.declined s!"line {lines}: missing evidence")
      (state, table) ← checked (consume table pair)
      if let some file := record then
        file.putStr pair
        file.flush
      count := count + 1
      if sender.isSome then
        let out ← IO.getStdout
        out.putStrLn s!"CHECKED {count} at line {lines}"
        out.flush
    else
      forward
  if st.quotBuf.isPending then throw (.declined "the export ends inside the records of the quotient")
  if count == 0 then throw (.declined "expected a nonempty export")
  return (state,count,lines)

private def fromGraph (source : Lines) (initial : Session) : Run Session := do
  let input ← Lines.ofStdin
  let (state,_,_) ← replay source input none none initial
  unless (← packet input).isEmpty do throw (.declined "unexpected proof after last declaration")
  return state

private def live (source : Lines) (initial : Session) (binary : String) (budget : Nat)
    (record : Option IO.FS.Handle) : Run Session := do
  let call := s!"!(import! &self \"lib/lean_packets.metta\") !(lean:propose {budget})"
  let proc ← IO.Process.spawn { cmd := binary, args := #["--lang","petta","--no-results","-e",call]
                                stdin := .piped, stdout := .piped }
  let (sender,child) ← proc.takeStdin
  let reaped ← IO.mkRef false
  try
    let input ← Lines.ofStream (IO.FS.Stream.ofHandle child.stdout)
    let (state,count,lines) ← replay source input (some sender) record initial
    let trailer ← packet input
    let .ok (.arr parts) := parseLineJSON trailer 0 trailer.size
      | throw (.declined "missing completion record")
    let [.str "end",.nat n,.nat m] := parts.toList | throw (.declined "incomplete proposal")
    unless n == count && m == lines do throw (.declined "incorrect completion counts")
    unless (← packet input).isEmpty do throw (.declined "unexpected data after completion")
    let code ← child.wait
    reaped.set true
    unless code == 0 do throw (.declined "producer failed")
    return state
  finally
    unless ← reaped.get do
      if (← child.tryWait).isNone then
        child.kill
        discard child.wait

private def readSource (name : String) : IO Lines := do
  if name == "-" then Lines.ofStdin
  else Lines.ofStream (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk name .read)) (← isRegular name)

private def run (args : List String) : Run Unit := do
  let (policy,args) := match args with
    | "--open" :: rest => (true,rest)
    | _ => (false,args)
  let (limit,args) ← match args with
    | "--source-nodes" :: value :: rest => do
      let some n := value.toNat? | throw (.declined "invalid source node budget")
      if n == 0 then throw (.declined "expected a positive source node budget")
      match rest with
      | ["--check",_] | ["--live",_,_,_] => pure (n,rest)
      | _ => throw (.declined "a source node budget requires --check or --live without a receipt")
    | ["--source-nodes"] => throw (.declined "missing source node budget")
    | _ => pure (ProjectionReplay.maxTermNodes,args)
  let initial : Session := { openWorld := policy, sourceNodes := limit }
  let (state,output?) ← match args with
    | ["--check","-"] => throw (.declined "provide an export file when proof records come from standard input")
    | ["--check",path] => do
      let s ← fromGraph (← readSource path) initial
      pure (s,none)
    | "--live" :: binary :: budget :: path :: dest => do
      let some n := budget.toNat? | throw (.declined "invalid work budget")
      let source ← readSource path
      match dest with
      | [] => do
        let s ← live source initial binary n none
        pure (s,none)
      | [base,output,spec,steps] => do
        let r ← checked (startReceipt (← IO.FS.readBinFile base))
        let file ← IO.FS.Handle.mk steps .writeNew
        let s ← live source { initial with receipt := some r } binary n (some file)
        pure (s,some (output,some spec))
      | _ => throw (.declined "expected BASE.mmb OUTPUT.mmb PUBLIC.mm0 GRAPH.ndjson")
    | [_,"-",_] | [_,"-",_,_] =>
      throw (.declined "provide an export file when proof records come from standard input")
    | [base,path,output] | [base,path,output,_] => do
      let r ← checked (startReceipt (← IO.FS.readBinFile base))
      let s ← fromGraph (← readSource path) { initial with receipt := some r }
      pure (s,some (output,args[3]?))
    | _ => throw (.declined "expected --check EXPORT, BASE.mmb EXPORT OUTPUT.mmb [PUBLIC.mm0], or --live CETTA WORK EXPORT [BASE.mmb OUTPUT.mmb PUBLIC.mm0 GRAPH.ndjson]")
  if let some (output,spec?) := output? then
    let some r := state.receipt | throw (.declined "missing receipt")
    let bytes ← checked (finish r)
    if let some spec := spec? then
      let f ← IO.FS.Handle.mk spec .writeNew
      let some library := String.fromUTF8? (Encode.bytes leanNatOpsBytes)
        | throw (.declined "ill-formed library text")
      f.putStr (library ++ "\n\n" ++ String.intercalate "\n" r.blocks.toList)
    let f ← IO.FS.Handle.mk output .writeNew
    f.write bytes
    IO.println s!"Emitted and replayed {bytes.size} MMB bytes"
  for a in state.assumptions do IO.println s!"ASSUMPTION {a}"
  IO.println s!"VERIFIED {state.prior.entries.length} declarations"

/-! ## Exit codes

Lean's runtime ends a program that runs out of memory with code 1, and here that would say that a
declaration is wrong. So this program leaves only through `endWith`, and any other end has code 4. -/

@[extern c inline "({ extern int fflush(void *); extern void _Exit(int); fflush(0); _Exit(#1); lean_box(0); })"]
private opaque endWith (code : UInt32) : BaseIO Unit

@[export lean_evidence_fault] private def fault : BaseIO Unit := endWith 4

@[extern c inline "({ extern int atexit(void (*)(void)); atexit((void (*)(void))lean_evidence_fault); lean_box(0); })"]
private opaque expectEndWith : BaseIO Unit

def main (args : List String) : IO Unit := do
  expectEndWith
  let code ← try
    match ← (run args).run with
    | .error (.rejected msg) => IO.eprintln s!"REJECT: {msg}"; pure 1
    | .error (.declined msg) => IO.eprintln s!"DECLINE: {msg}"; pure 2
    | .ok () => pure 0
  catch err =>
    IO.eprintln s!"I/O error: {err}"
    pure 3
  endWith code
