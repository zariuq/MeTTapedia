import Mettapedia.Tools.Formats.Lean.Derivation
import Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter
import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
import Mettapedia.Languages.MM0.LeanLogic.DAGEmitter
import Mettapedia.Languages.MM0.Formats.MMB.FastVerify
import Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct
import Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables

/-!
Replay ordered LeanLogic proofs. Either read evidence from standard input
or stream each source line to CeTTa and check the returned pair as soon
as its declaration arrives. No search is performed here. The optional
MMB writer accumulates a file, with a separate proof heap per statement.
-/

set_option autoImplicit false

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Validation.Lean
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Tools.Formats.Lean.Derivation
open Mettapedia.Validation.Lean.DerivationReplay
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.DAGEmitter
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit (SpecBlockMap specBlockMapOfV
  admitProjInductBlocksSpecAux buildProjDeclStatementsAuxWithSpec)

private structure Receipt where
  writer : ProofEncoding.Builder
  claims : Array Kernel.TheoremDecl := #[]
  blocks : Array String := #[]
  /-- What a proof may cite, by index: the library's rules, then each theorem written. -/
  rules : Array Kernel.TheoremDecl := #[]
  /-- The literal-operation certificates written so far (local theorems). -/
  natCerts : Std.HashMap ProjDerive.NatOpCertKey ProjDerive.EmittedNatCert := {}
  strCert? : Option ProjDerive.EmittedStrCert := none

private def startReceipt (theory : Kernel.Theory) (base : ByteArray) : Except String Receipt := do
  let some (tables, source) := FastVerify.readExportFast? theory theory.theorems.length base []
    | throw "base MMB disagrees with the fixed library"
  let rules ← (List.range theory.theorems.length).mapM fun i =>
    match theory.theoremSignature i with
    | some d => pure d
    | none => throw "the library's rules are not numbered contiguously"
  return { writer := ← ProofEncoding.Builder.start tables source, rules := rules.toArray }

/-- Encode a proof against everything written so far, as a public or a local theorem. -/
private def appendDAG (r : Receipt) (d : Kernel.TheoremDecl) (dummies : Nat)
    (dag : DAGProofEncoding.WitnessDAG) (root : Nat) (isLocal : Bool := false) :
    Except String Receipt := do
  let dummy := Array.replicate dummies exprSortIdx
  let encoded ← DAGProofEncoding.encodeDAGPruned (fun i => r.rules[i]?) d dummy dag root
  let writer ← if isLocal then r.writer.pushLocal encoded else r.writer.push encoded
  return { r with writer, rules := r.rules.push d }

private structure Session (Past : Type) where
  prior : Past
  constants : Array Lean.Name := #[]
  receipt : Option Receipt := none
  openWorld : Bool := false
  assumptions : Array Lean.Name := #[]
  infos : List Spec.ConstInfo := []
  eqs : List Spec.Equation := []
  quotInit : Bool := false
  /-- The inductive blocks admitted so far, for nested admission. -/
  blocks : List Spec.InductDecl := []

/-- A block is recomputed by the shared admission pass. The program
cannot install an equation by proposing a proof node for it. -/
private def admit (state : Session Prefix) (d : ArenaDecl) : Except StatementError BlockMap := do
  unless d matches .induct _ || d matches .quot _ do return fun _ => none
  match admitInductBlocks5aAux 256 state.infos state.eqs state.quotInit [] [d] with
  | .ok blocks => return blockMapOfList blocks
  | .error (.declined msg) => throw (.declined msg)
  | .error (.rejected msg) => throw (.rejected msg)

/-- Sharing a transport pass is optional. Every call first reads the graph
against a fixed scope, conclusion and list of admissible world facts. -/
private def replayClaim (p : Prefix) (out : Option Receipt) (name : String)
    (U : Nat) (hs : List Term) (ctx : List VExpr) (v T : VExpr) (steps : Array Step)
    (bound : Nat) (statement : Term)
    (emit : Cited p.environment U hs ctx v v T → CompiledDAG) :
    Except String (Option Receipt) := do
  let some proof := readProof _ p.envClosed p.lookup U hs ctx v v T steps
    | throw s!"{name}: proof does not derive the licensed judgment"
  let some r := out | return none
  let claim : Kernel.TheoremDecl := ⟨pubCtx bound,hs,statement⟩
  let c := emit proof
  let r ← appendDAG r claim c.numDummies c.dag c.root
  let block ← renderTheoremBlock name bound hs statement
  return some { r with claims := r.claims.push claim, blocks := r.blocks.push block }

/-- The public binder allocation is fixed before proof search. Only the
optional binary output has this limit. A proof may need further temporary
variables, which the writer checks when it receives that proof. -/
private def checkCapacity (label : String) (bound : Nat) : Except String Unit := do
  if bound > ProofEncoding.maxBoundVars then
    throw s!"{label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {bound} needed"

private abbrev Consume (Past : Type) := String → Except String (Session Past)

private def consume (state : Session Prefix) (blocks : BlockMap) (d : ArenaDecl)
    (s : PublicDeclStatement) (h : state.prior.build blocks [d] = .ok [s])
    (line : String) : Except String (Session Prefix) := do
  let p := state.prior
  let ev ← Mettapedia.Tools.Formats.Lean.Derivation.decode state.constants d line
  have spec := (buildDeclStatementsWithBlocksAux_spec h).2 s List.mem_cons_self
  have ready := p.readyAll h
  let u := s.decl.levelParams.length
  let mut out := state.receipt
  unless ev.lets.size == s.letClaims.length do throw "let annotations need separate typing obligations"
  for mem : lc in s.letClaims, i in [:ev.lets.size] do
    let ob := lc.obligation
    have le : letClaimBound lc.factsBound ob ≤ lc.bound :=
      le_of_eq (spec.2.2.2.2.2.2.2 lc mem).2.2.2.1.symm
    out ← replayClaim p out lc.label u lc.facts ob.ctx ob.val ob.type ev.lets[i]!
      lc.bound lc.conclusion fun proof =>
        compileViaDAGInScope (ready.2.2 lc mem) ob.ctxClosed ob.valClosed ob.valClosed
          ob.typeClosed le proof.val proof.property
  match hf : s.formation? with
  | none => unless ev.formation.isEmpty do throw s!"{s.label}: unexpected formation proof"
  | some fc =>
    have bound := (spec.2.2.2.2.2.1 fc hf).2.2.1
    out ← replayClaim p out fc.label u fc.facts [] s.decl.type (.sort .zero)
      ev.formation fc.bound fc.conclusion fun proof =>
        compileViaDAG (ready.2.1 fc hf)
          s.decl.typeClosed s.decl.typeClosed (by simp [VExpr.ClosedN])
          bound bound (Nat.zero_le _) proof.val proof.property
  match s.claim with
  | .value claim =>
    let ⟨v,hv⟩ ← (show Except String {v : VExpr // s.decl.value? = some v} from
      match s.decl.value? with
      | some v => .ok ⟨v,rfl⟩
      | none => .error "missing value")
    have cl := s.decl.valueClosed_of_some v hv
    have bounds : max (ApartEncoding.binderCount v) (ApartEncoding.binderCount s.decl.type) ≤ s.bound := by
      simpa [declBinderBase,hv] using spec.2.2.1
    have vb := le_trans (Nat.le_max_left _ _) bounds
    have tb := le_trans (Nat.le_max_right _ _) bounds
    out ← replayClaim p out s.label u s.facts [] v s.decl.type ev.value s.bound claim fun proof =>
      compileViaDAG ready.1 cl cl s.decl.typeClosed vb vb tb proof.val proof.property
  | .axiomSort a =>
    unless state.openWorld do throw s!"{a.name}: the sealed policy does not admit axioms"
    let some l := ev.axiomLevel? | throw "missing sort level for axiom"
    let some claim := s.claim.resolve? (fun _ => some l) | throw "invalid universe in axiom"
    have bound : ApartEncoding.binderCount s.decl.type ≤ s.bound := by
      have base := spec.2.2.1
      unfold declBinderBase at base
      split at base
      · exact le_trans (Nat.le_max_right _ _) base
      · exact base
    out ← replayClaim p out s.label u s.facts [] s.decl.type (.sort l) ev.value s.bound claim fun proof =>
      compileViaDAG ready.1 s.decl.typeClosed s.decl.typeClosed (show (VExpr.sort l).ClosedN 0 from trivial)
        bound bound (Nat.zero_le _) proof.val proof.property
  | .inductBlock _ _ =>
    unless ev.value.isEmpty do throw "unexpected proof in an inductive admission"
  | .quotBlock _ =>
    unless ev.value.isEmpty do throw "unexpected proof in a quotient admission"
  let some infos := specInfosOfDecl blocks d | throw "missing installed records"
  let some eqs := specEqnsOfDecl blocks d | throw "missing installed equations"
  let some entry := AdmittedEntry.ofDeclWithBlocks blocks d | throw "missing installed block"
  if ok : checkAdmittedEntryClosed entry then
    let mut names := state.constants
    let mut assumptions := state.assumptions
    if let .axm a := d then assumptions := assumptions.push a.name
    if !s.claim.isAdmittedBlock && d.levelParams.isEmpty then names := names.push d.name
    return { state with
      prior := p.next s entry (checkAdmittedEntryClosed_sound ok)
      constants := names, receipt := out, assumptions
      infos := infos.reverse ++ state.infos
      eqs := state.eqs ++ eqs
      quotInit := state.quotInit || (d matches .quot _) }
  throw s!"{d.name}: unclosed declaration or equation"

private def prepare (state : Session Prefix) (blocks : BlockMap) (d : ArenaDecl) :
    Except String (Consume Prefix) := do
  let p := state.prior
  let ⟨s,h⟩ ← (show Except String {s : PublicDeclStatement // p.build blocks [d] = .ok [s]} from
    match p.build blocks [d] with
    | .ok [s] => .ok ⟨s,rfl⟩
    | _ => .error "public statement or reserved name conflict")
  if state.receipt.isSome && !s.claim.isAdmittedBlock then
    for lc in s.letClaims do checkCapacity lc.label lc.bound
    if let some fc := s.formation? then checkCapacity fc.label fc.bound
    checkCapacity s.label s.bound
  return consume state blocks d s h

private def admitProjected {mode : LitMode} (state : Session ProjectionReplay.Prefix)
    (d : ArenaProjDeclM mode) : Except StatementError BlockMap := do
  unless d matches .induct _ || d matches .quot _ do return fun _ => none
  match admitProjInductBlocksAux 256 state.infos state.eqs state.quotInit [] [d] with
  | .ok blocks => return blockMapOfList blocks
  | .error (.declined msg) => throw (.declined msg)
  | .error (.rejected msg) => throw (.rejected msg)

/-- Inductive and quotient blocks of the compact vocabulary are admitted by the
specification's own checkers, which read literals, projections, lets and nested
occurrences in a block. -/
private def admitCompact {mode : LitMode} (state : Session ProjectionReplay.Prefix)
    (d : ArenaProjDeclM mode) : Except StatementError SpecBlockMap := do
  unless d matches .induct _ || d matches .quot _ do return fun _ => none
  match admitProjInductBlocksSpecAux 256 state.infos state.eqs state.quotInit state.blocks [] [d] with
  | .ok blocks => return fun n => (blocks.find? (·.1 == n)).map (·.2)
  | .error (.declined msg) => throw (.declined msg)
  | .error (.rejected msg) => throw (.rejected msg)

/-! ## Receipts of the projection and compact vocabularies

A literal-operation step cites the certificate of its family: a local theorem proved by the
family's `mk*` rule from the derivations of the family's role nodes. Certificates are written
before the first theorem that cites them, their dependencies first. A string literal cites the
`isStrLit` certificate, whose premises are typings of constants. -/

open ProjDerive in
/-- The certificate key of a family in the receipt's theory. -/
private def certKey (mode : LitMode) : ProjectionReplay.FamKey → Except String NatOpCertKey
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
/-- Write the certificate of a verified family, unless written already. -/
private def writeCert (mode : LitMode) (facts : List Term) (r : Receipt)
    (fc : ProjectionReplay.FamilyCert) : Except String Receipt := do
  let key ← certKey mode fc.key
  if r.natCerts.contains key then return r
  let deps ← fc.deps.mapM (certKey mode)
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
  let worldFacts := ProjReconstruct.pruneCertWorldFacts mode facts {} (depKey?.toList ++ depKeys)
    (fc.opTy :: fc.roles) needsInduct
  let cert : NatOpCert :=
    ⟨key, depKey?, depKeys, fc.extra, fc.variant, fc.opTy, fc.roles, worldFacts⟩
  let (decl, bound, c, _) ← ProjDAGEmitter.compileNatOpCertDAG cert r.natCerts ∅ mode
  if bound + c.numDummies > ProofEncoding.maxBoundVars then
    throw s!"certificate {key.opName}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded"
  let idx := r.rules.size
  let r ← appendDAG r decl c.numDummies c.dag c.root (isLocal := true)
  let emitted : EmittedNatCert := ⟨key, idx, bound, depKey?.toList ++ depKeys, worldFacts⟩
  return { r with natCerts := r.natCerts.insert key emitted }

/-- Whether a derivation cites the string-literal certificate. -/
private partial def usesStr : ProjDerive.ProjDeriv → Bool
  | .strLitRefl _ | .strLitExpand _ | .strLitExpandDirect .. => true
  | .symm _ _ _ d | .eta _ _ _ d => usesStr d
  | .trans _ _ _ _ a b | .appDF _ _ _ _ _ _ a b | .lamDF _ _ _ _ _ _ a b
  | .forallEDF _ _ _ _ _ _ a b | .defeqDF _ _ _ _ _ a b | .beta _ _ _ _ a b =>
    usesStr a || usesStr b
  | .proofIrrel _ _ _ a b c => usesStr a || usesStr b || usesStr c
  | .projEq _ _ _ _ _ _ _ _ _ _ a b c _ => usesStr a || usesStr b || usesStr c
  | .projEqProp _ _ _ _ _ _ _ _ _ _ a b props c =>
    usesStr a || usesStr b || usesStr c || props.any fun p => p.any usesStr
  | .projBeta _ _ _ _ _ _ _ ps fs a b => usesStr a || usesStr b || ps.any usesStr || fs.any usesStr
  | .structEta _ _ _ _ a b => usesStr a || usesStr b
  | _ => false

open ProjDerive in
/-- Write the `isStrLit` certificate, unless written already: its premises are the typings of
the constants a string's constructor form uses, read from the environment. -/
private def writeStrCert (mode : LitMode) (hist : ProjectionReplay.History) (r : Receipt) :
    Except String Receipt := do
  if r.strCert?.isSome then return r
  let env := specEnvOfProjHistory hist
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
  let worldFacts := ProjReconstruct.collectDerivWorldFactsList mode
    [dZero, dSucc, dChar, dCharOfNat, dNil, dCons, dOfList]
    [ProjApartEncoding.natLitNatInductApart, hasStr]
  let cert : StrLitCert :=
    ⟨strCi.uvars, strCi.type, dZero, dSucc, dChar, dCharOfNat, dNil, dCons, dOfList, worldFacts⟩
  let (decl, bound, c, _) ← ProjDAGEmitter.compileStrLitCertDAG cert r.natCerts ∅ mode
  if bound + c.numDummies > ProofEncoding.maxBoundVars then
    throw "string certificate: MMB bound-variable limit exceeded"
  let idx := r.rules.size
  let r ← appendDAG r decl c.numDummies c.dag c.root (isLocal := true)
  return { r with strCert? := some { ruleIdx := idx, worldBound := bound, worldFacts := worldFacts } }

/-- Write the certificates a derivation cites, then the theorem itself. `scope` is the context
and facts bound of a `let` claim; `none` for a closed claim. -/
private def writeClaim (mode : LitMode) (hist : ProjectionReplay.History) (r : Receipt)
    (certs : List ProjectionReplay.FamilyCert) (label : String) (u bound : Nat)
    (facts : List Term) (conclusion : Term) (scope : Option (Nat × List Spec.Expr))
    (l rr A : Spec.Expr) (d : ProjDerive.ProjDeriv) : Except String Receipt := do
  let allFacts := hist.flatMap (ProjAdmittedEntry.factsWith mode)
  let mut r := r
  for fc in certs do r ← writeCert mode allFacts r fc
  if usesStr d then r ← writeStrCert mode hist r
  let compiled : Except String (ProjDAGEmitter.CompiledProjDAG × Std.HashMap Nat Nat) :=
    match scope with
    | none =>
      ProjDAGEmitter.compileProjDerivDAGWithLemmas u bound facts l rr A d ∅ mode r.natCerts r.strCert?
    | some (H, Γ) =>
      ProjDAGEmitter.compileProjDerivDAGInScopeWithLemmas u H bound facts Γ l rr A d ∅ mode r.natCerts
        r.strCert?
  let (c, _) ← compiled.mapError (s!"{label}: " ++ ·)
  if bound + c.numDummies > ProofEncoding.maxBoundVars then
    throw s!"{label}: MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded"
  let claim : Kernel.TheoremDecl := ⟨pubCtx bound,facts,conclusion⟩
  r ← appendDAG r claim c.numDummies c.dag c.root
  let block ← renderProjTheoremBlockWith mode label bound facts conclusion
  return { r with claims := r.claims.push claim, blocks := r.blocks.push block }

private def projectedClaim (mode : LitMode) (prior : ProjectionReplay.Prefix) (out : Option Receipt)
    (label : String) (u bound : Nat) (facts : List Term) (v T : Spec.Expr)
    (steps : Array ProjectionReplay.Step) (conclusion : Term) : Except String (Option Receipt) := do
  let some (proof, certs) := ProjectionReplay.readProofCerts prior.entries u prior.closed [] v v T steps
    | throw s!"{label}: proof does not derive the required typed equality"
  let some r := out | return none
  if mode matches .unary _ then
    unless prior.checkStatement u bound facts v T conclusion do
      throw s!"{label}: unlicensed or ill-formed projection claim"
  return some (← writeClaim mode prior.entries r certs label u bound facts conclusion none v v T proof.val)

/-- A packet decoder of one vocabulary: the projection steps, or the compact steps
(projections and literals). -/
private abbrev PacketDecoder (mode : LitMode) :=
  Array Lean.Name → ArenaProjDeclM mode → String →
    Except String (Mettapedia.Tools.Formats.Lean.Derivation.Evidence ProjectionReplay.Step)

private def consumeProjected {mode : LitMode} (decodePacket : PacketDecoder mode)
    (state : Session ProjectionReplay.Prefix) (vOf : SpecBlockMap)
    (d : ArenaProjDeclM mode) (s : PublicProjDeclStatementM mode) (line : String) :
    Except String (Session ProjectionReplay.Prefix) := do
  let prior := state.prior
  let ev ← decodePacket state.constants d line
  let u := d.levelParams.length
  unless ev.lets.size == d.letObligations.length do
    throw "let annotations need separate typing obligations"
  let some _ := ProjectionReplay.readLets prior.entries u prior.closed d.letObligations ev.lets.toList
    | throw s!"{s.label}: a let annotation's proof does not derive its typing"
  let mut out := state.receipt
  -- In a receipt the let claims come first, each a theorem at the context of its `let`.
  if let some r0 := out then
    let mut r := r0
    for lc in s.letClaims, dag in ev.lets.toList do
      let ob := lc.obligation
      let some (p, certs) := ProjectionReplay.readProofCerts prior.entries u prior.closed ob.ctx
          ob.val ob.val ob.type dag
        | throw s!"{lc.label}: a let annotation's proof does not derive its typing"
      r ← writeClaim mode prior.entries r certs lc.label u lc.bound lc.facts lc.conclusion
        (some (lc.factsBound, ob.ctx)) ob.val ob.val ob.type p.val
    out := some r
  match s.formation? with
  | none => unless ev.formation.isEmpty do throw s!"{s.label}: unexpected formation proof"
  | some fc =>
    out ← projectedClaim mode prior out fc.label u fc.bound fc.facts d.type (.sort .zero)
      ev.formation fc.conclusion
  match s.claim with
  | .value claim =>
    let some v := d.value? | throw "missing value"
    out ← projectedClaim mode prior out s.label u s.bound s.facts v d.type ev.value claim
  | .axiomSort a =>
    unless state.openWorld do throw s!"{a.name}: the sealed policy does not admit axioms"
    let some l := ev.axiomLevel? | throw "missing sort level for axiom"
    let some claim := projAxiomFormationWith? a l | throw "invalid universe in axiom"
    out ← projectedClaim mode prior out s.label u s.bound s.facts a.type (.sort l) ev.value claim
  | .inductBlock _ _ =>
    unless ev.value.isEmpty do throw "unexpected proof in an inductive admission"
  | .quotBlock _ =>
    unless ev.value.isEmpty do throw "unexpected proof in a quotient admission"
  let some (entry, next) := prior.extend vOf d s.allLabels
    | throw s!"{d.name}: missing, duplicate or out-of-scope record"
  let mut names := state.constants
  let mut assumptions := state.assumptions
  if let .axm a := d then assumptions := assumptions.push a.name
  if !(d matches .induct _ || d matches .quot _) && d.levelParams.isEmpty then names := names.push d.name
  return { state with
    prior := next
    constants := names, receipt := out, assumptions
    infos := entry.constInfos.reverse ++ state.infos
    eqs := state.eqs ++ entry.equations
    quotInit := state.quotInit || (d matches .quot _)
    blocks := match d with
      | .induct b => state.blocks ++ (vOf b.primaryName).toList
      | _ => state.blocks }

private def prepareProjected {mode : LitMode} (decodePacket : PacketDecoder mode)
    (state : Session ProjectionReplay.Prefix) (vOf : BlockMap)
    (d : ArenaProjDeclM mode) : Except String (Consume ProjectionReplay.Prefix) := do
  let prior := state.prior
  let s ← match buildProjDeclStatementsAuxWith mode vOf prior.entries prior.labels [d] with
    | .ok [s] => pure s
    | _ => throw "public statement or reserved name conflict"
  if state.receipt.isSome && !(d matches .induct _ || d matches .quot _) then
    if let some fc := s.formation? then checkCapacity fc.label fc.bound
    checkCapacity s.label s.bound
  return consumeProjected decodePacket state (specBlockMapOfV vOf) d s

private def prepareCompact {mode : LitMode} (decodePacket : PacketDecoder mode)
    (state : Session ProjectionReplay.Prefix) (dOf : SpecBlockMap)
    (d : ArenaProjDeclM mode) : Except String (Consume ProjectionReplay.Prefix) := do
  let prior := state.prior
  let s ← match buildProjDeclStatementsAuxWithSpec mode dOf prior.entries prior.labels [d] with
    | .ok [s] => pure s
    | _ => throw "public statement or reserved name conflict"
  if state.receipt.isSome && !(d matches .induct _ || d matches .quot _) then
    for lc in s.letClaims do checkCapacity lc.label lc.bound
    if let some fc := s.formation? then checkCapacity fc.label fc.bound
    checkCapacity s.label s.bound
  return consumeProjected decodePacket state dOf d s

/-- The two theories share the same protocol and the same topological
graph check. The projection theory has different expression syntax
and formation guards. A session fixes its choice before the first byte. -/
private structure ReplayTheory (Parser Decl Past Blocks : Type) where
  name : String
  program : String
  /-- The MM0 theory of the theory's receipts (`none`: verdicts only). -/
  theory? : Option Kernel.Theory
  /-- The joined text of that theory, for a self-contained public specification. -/
  library? : Option (List UInt8) := none
  start : Parser
  empty : Past
  decode : Parser → ByteArray → Nat → Nat → DecodeOutcome (Parser × Option Decl)
  axiom? : Decl → Option Lean.Name
  size : Past → Nat
  admit : Session Past → Decl → Except StatementError Blocks
  prepare : Session Past → Blocks → Decl → Except String (Consume Past)

private def alpha : ReplayTheory DecodeState ArenaDecl Prefix BlockMap where
  name := "alpha"
  program := "lean:propose"
  theory? := some leanAlphaTheory
  start := {}
  empty := Prefix.empty
  decode := decodeLineSlice
  axiom? | .axm a => some a.name | _ => none
  size p := p.history.size
  admit := admit
  prepare := prepare

private def projections :
    ReplayTheory ProjDecodeState ArenaProjDecl ProjectionReplay.Prefix BlockMap where
  name := "proj"
  program := "lean:propose-projections"
  theory? := some leanProjTheory
  library? := some leanProjBytes
  start := {}
  empty := ProjectionReplay.Prefix.empty
  decode := decodeProjLineSlice
  axiom? | .axm a => some a.name | _ => none
  size p := p.entries.length
  admit := admitProjected
  prepare := prepareProjected decodeProjected

/-- Literals with their compact encoding (`natops`): natural numbers in binary up to
`maxNatLitInputDigits` decimal digits, strings up to `maxStrLitLen` characters. -/
private abbrev compactMode : LitMode := .compact maxNatLitInputDigits maxStrLitLen

/-- Lets, projections and literals in one vocabulary. Verdicts only for now: its
receipts (the `natops` MM0 theory) are not written yet. -/
private def compact : ReplayTheory ProjDecodeState (ArenaProjDeclM compactMode)
    ProjectionReplay.Prefix SpecBlockMap where
  name := "natops"
  program := "lean:propose-compact"
  theory? := some leanNatOpsTheory
  library? := some leanNatOpsBytes
  start := {}
  empty := ProjectionReplay.Prefix.empty
  decode := decodeProjLineSliceWith compactMode
  axiom? | .axm a => some a.name | _ => none
  size p := p.entries.length
  admit := admitCompact
  prepare := prepareCompact decodeCompact

variable {Parser Decl Past Blocks : Type}

private def finish (theory : Kernel.Theory) (receipt : Receipt) : Except String ByteArray := do
  let bytes ← receipt.writer.finish
  unless (FastVerify.readExportFast? theory theory.theorems.length bytes receipt.claims.toList).isSome do
    throw "MMB replay against the public statements failed"
  return bytes

private abbrev Run := ExceptT StatementError IO

private def checked {α : Type} : Except String α → Run α
  | .error msg => throw (.declined msg)
  | .ok x => pure x

/-- Text streams may replace malformed UTF-8 before the JSON reader sees
it. Preserve raw bytes and stop at the current line even on a live pipe. -/
private def packet (src : IO.FS.Stream) : IO ByteArray := do
  let mut result := ByteArray.empty
  repeat
    let chunk ← src.read 1
    if chunk.isEmpty then break
    let b := chunk[0]!
    result := result.push b
    if b == 10 then break
  return result

private def proofLine (input : IO.FS.Stream) : Run String := do
  let bytes ← packet input
  let some line := String.fromUTF8? bytes | throw (.declined "invalid UTF-8 in the evidence stream")
  return line

/-- Feed the producer only a single declaration's input at a time. Its
answer cannot refer to declarations that have not been read. -/
private def replay (lang : ReplayTheory Parser Decl Past Blocks) (source input : IO.FS.Stream) (sender : Option IO.FS.Handle)
    (record : Option IO.FS.Handle) (initial : Session Past) : Run (Session Past × Nat × Nat) := do
  let mut st := lang.start
  let mut lines := 0
  let mut state := initial
  let mut count := 0
  repeat
    let bytes ← packet source
    if bytes.isEmpty then break
    let (next,decl) ← match lang.decode st bytes 0 bytes.size with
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
      if let some name := lang.axiom? decl then
        unless state.openWorld do throw (.declined s!"{name}: the sealed policy does not admit axioms")
      let blocks ← match lang.admit state decl with
        | .ok blocks => pure blocks
        | .error err => throw err
      let consume ← checked (lang.prepare state blocks decl)
      forward
      if let some send := sender then send.flush
      let pair ← proofLine input
      if pair.isEmpty then throw (.declined s!"line {lines}: missing evidence")
      state ← checked (consume pair)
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
  if count == 0 then throw (.declined "expected a nonempty export")
  return (state,count,lines)

private def fromGraph (lang : ReplayTheory Parser Decl Past Blocks) (source : IO.FS.Stream) (initial : Session Past) : Run (Session Past) := do
  let input ← IO.getStdin
  let (state,_,_) ← replay lang source input none none initial
  unless (← packet input).isEmpty do throw (.declined "unexpected proof after last declaration")
  return state

private def live (lang : ReplayTheory Parser Decl Past Blocks) (source : IO.FS.Stream) (initial : Session Past) (binary : String) (budget : Nat)
    (record : Option IO.FS.Handle) : Run (Session Past) := do
  let call := s!"!(import! &self \"lib/lean_export.metta\") !({lang.program} {budget})"
  let proc ← IO.Process.spawn { cmd := binary, args := #["--lang","petta","--no-results","-e",call]
                                stdin := .piped, stdout := .piped }
  let (sender,child) ← proc.takeStdin
  let reaped ← IO.mkRef false
  try
    let input := IO.FS.Stream.ofHandle child.stdout
    let (state,count,lines) ← replay lang source input (some sender) record initial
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

private def readSource (name : String) : IO IO.FS.Stream :=
  if name == "-" then IO.getStdin else IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk name .read

private def runWith (lang : ReplayTheory Parser Decl Past Blocks) (args : List String) : Run Unit := do
  let (policy,args) := match args with
    | "--open" :: rest => (true,rest)
    | _ => (false,args)
  let initial : Session Past := {prior := lang.empty, openWorld := policy}
  let (state,output?) ← match args with
    | ["--check","-"] => throw (.declined "provide an export file when proof records come from standard input")
    | ["--check",path] => do
      let s ← fromGraph lang (← readSource path) initial
      pure (s,none)
    | "--live" :: binary :: budget :: path :: dest => do
      let some n := budget.toNat? | throw (.declined "invalid work budget")
      let source ← readSource path
      match dest with
      | [] => do
        let s ← live lang source initial binary n none
        pure (s,none)
      | [base,output,spec,steps] => do
        let some theory := lang.theory? | throw (.declined s!"the {lang.name} theory writes no receipts yet")
        let r ← checked (startReceipt theory (← IO.FS.readBinFile base))
        let file ← IO.FS.Handle.mk steps .writeNew
        let s ← live lang source { initial with receipt := some r } binary n (some file)
        pure (s,some (output,some spec))
      | _ => throw (.declined "expected BASE.mmb OUTPUT.mmb PUBLIC.mm0 GRAPH.ndjson")
    | [base,path,output] | [base,path,output,_] => do
      let some theory := lang.theory? | throw (.declined s!"the {lang.name} theory writes no receipts yet")
      let r ← checked (startReceipt theory (← IO.FS.readBinFile base))
      let s ← fromGraph lang (← readSource path) { initial with receipt := some r }
      pure (s,some (output,args[3]?))
    | _ => throw (.declined "expected --check EXPORT, BASE.mmb EXPORT OUTPUT.mmb [PUBLIC.mm0], or --live CETTA WORK EXPORT [BASE.mmb OUTPUT.mmb PUBLIC.mm0 GRAPH.ndjson]")
  if let some (output,spec?) := output? then
    let some r := state.receipt | throw (.declined "missing receipt")
    let some theory := lang.theory? | throw (.declined s!"the {lang.name} theory writes no receipts yet")
    let bytes ← checked (finish theory r)
    if let some spec := spec? then
      let f ← IO.FS.Handle.mk spec .writeNew
      let header ← match lang.library? with
        | some bytes =>
          match String.fromUTF8? (Encode.bytes bytes) with
          | some text => pure text
          | none => throw (.declined "ill-formed library text")
        | none => pure s!"import \"{lang.name}.mm0\";"
      f.putStr (header ++ "\n\n" ++ String.intercalate "\n" r.blocks.toList)
    let f ← IO.FS.Handle.mk output .writeNew
    f.write bytes
    IO.println s!"Emitted and replayed {bytes.size} MMB bytes"
  for a in state.assumptions do IO.println s!"ASSUMPTION {a}"
  IO.println s!"VERIFIED {lang.size state.prior} declarations"

private def run : List String → Run Unit
  | "--proj" :: args => runWith projections args
  | "--compact" :: args => runWith compact args
  | args => runWith alpha args

def main (args : List String) : IO UInt32 := do
  try
    match ← (run args).run with
    | .error (.rejected msg) => IO.eprintln s!"REJECT: {msg}"; return 1
    | .error (.declined msg) => IO.eprintln s!"DECLINE: {msg}"; return 2
    | .ok () => return 0
  catch err =>
    IO.eprintln s!"I/O error: {err}"
    return 3
