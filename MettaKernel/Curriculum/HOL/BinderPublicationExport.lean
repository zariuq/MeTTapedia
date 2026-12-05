import Mettapedia.Logic.TierZero.Adequacy.HOLLightBinderPublication
import Mettapedia.Languages.HOLLight.ExportCodec
import Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation
import Mettapedia.Logic.TierZero.Adequacy.HOLLightPrimeRoute
import Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay

/-! Replay the actual HOL Light JSONL export at the specimen's source signature
and compare its named root with the sequent used by the protected firing. -/
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic.TierZero.Adequacy.HOLLightBinderPublication
open DefinitionAdapters SignatureFormation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Logic.TierZero.Adequacy.HOLLightPrimeRoute

private def predSymbol : Const := .mk (Name.global "cross_pred") .undefined

private def basis : ExportCodec.State :=
  let core := ContextControls.coreContext
  let schema := Ty.function (.var (Name.global "A")) Ty.bool
  let context := core.addConstant predSymbol schema
    ((typeFormedB_eq_true_iff _ _).mp (by decide +kernel)) (by decide +kernel)
  { received := ExportReplay.empty context
    symbols := ⟨[("fun", TypeOp.function), ("bool", TypeOp.bool)],
      [("=", Const.equality), ("cross_pred", predSymbol)]⟩ }

private def requireCheck (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

open Mettapedia.Logic.TierZero in
private def tierZeroControls (claim : Theorem) (cert : ProofSystem.Certificate) : IO Unit := do
  let policy := emptyAxiomPolicy
  let T := Adequacy.HOLLightTransport.theory policy
  let g := Adequacy.HOLLightTransport.graph policy cert.1
  let target := Adequacy.HOLLightTransport.closed policy claim
  let rows := Scoped.Flat.install T (Scoped.Flat.keysOf T g)
  requireCheck "scoped proof graph refused" (Scoped.checkGraph [] g (.node cert.2) target)
  requireCheck "installed flat program refused" (check (P := Scoped.Flat.machine rows) []
    (Scoped.Flat.code rows (Scoped.Flat.emit T 0 g)) (.node cert.2) target)
  let some tape := Adequacy.HOLLightTransport.toFrames? policy cert claim
    | throw (IO.userError "frame compilation refused")
  requireCheck "frame execution refused" (decide (Scoped.Frames.exec (T := T) [] [[target]] tape = some []))

private def routeControls (source : Pattern) (authority : Authority) (claim : Theorem)
    (cert : ProofSystem.Certificate) : IO Unit := do
  let registry : Registry := fun key => if key = source then some authority else none
  let run := dispatch registry (fun _ _ => []) source
  let target := (routeDecl source).targetSpace
  let atTarget := Mettapedia.GSLT.LanguageDef.GSLTIL.atPattern target
  let expected := issued source claim cert
  requireCheck "source export or its receipt changed on crossing"
    (run (request claim cert) == [atTarget expected] && recheck registry expected)

  let other := ProofExecution.Controls.reflexivityTheorem
  let otherGraph := ProofSystem.Controls.reflexivityCertificate
  requireCheck "second theorem failed through the same route"
    (run (request other otherGraph) == [atTarget (issued source other otherGraph)] &&
      recheck registry (issued source other otherGraph))
  let erased := { claim with sequent := { claim.sequent with hyp := ∅ } }
  requireCheck "erased hypotheses or wrong graph passed"
    ((run (request erased cert)).isEmpty && (run (request claim otherGraph)).isEmpty)
  let forged := Pattern.apply "Prime.import" [image other.sequent,
    .apply "HOLLight.receipt" [source, request claim cert]]
  requireCheck "tampered target or unknown source accepted"
    (!recheck registry forged && !recheck (fun _ => none) expected)
  let core : Authority := ⟨ContextControls.coreContext, emptyAxiomPolicy, inferInstance⟩
  requireCheck "missing source declaration was accepted" (!recheck (fun _ => some core) expected)

  let Γ := [Ty.bool, Ty.bool]
  let t := DBTerm.abs Ty.bool (.abs .bool (.bound 2))
  let swap := fun i => DBTerm.bound (if i == 0 then 1 else 0)
  let result := termImage Γ (.abs .bool (.abs .bool (.bound 3))) (.function .bool (.function .bool .bool))
  requireCheck "open substitution captured the outer variable"
    (run (termRequest Γ (substituteBound swap t)) == [atTarget result])
  requireCheck "dangling index or malformed packet admitted"
    ((run (termRequest Γ (.bound 2))).isEmpty && (run (.apply "HOLLight.request" [])).isEmpty)
  let A := Ty.var (Name.global "A")
  requireCheck "inferred function type absent from the signature"
    ((termType? TheoryContext.empty [] (.abs A (.bound 0))).isNone)
  let pending := Pattern.apply "still-running" []
  let waiting := Mettapedia.GSLT.LanguageDef.GSLTIL.viaPattern
    Mettapedia.GSLT.LanguageDef.GSLTIL.Syntax.forwardKind
    (Mettapedia.GSLT.LanguageDef.GSLTIL.Syntax.routeIdentity (routeDecl source)) source target pending
  requireCheck "rejection lost the independent source step"
    (dispatch registry (fun _ _ => [pending]) source (request erased cert) == [waiting])

  -- An unused axiom node still belongs to the source graph. Its independent
  -- REFL root has no axiom tags, but the entire graph needs the selected policy.
  let premise : Sequent := ⟨∅, ProofExecution.Controls.proposition⟩
  let selected : AxiomPolicy := fun s => s = premise
  let decideSelected : DecidablePred selected := fun q => inferInstanceAs (Decidable (q = premise))
  let some licensed := @RuleRequest.check selected decideSelected (.axiom premise)
    | throw (IO.userError "test axiom refused")
  let graph : ProofSystem.Certificate := ([
    ⟨licensed, .axiom premise, [], ("policy-control", 0)⟩,
    ProofExecution.Controls.reflexivity ("policy-control", 1)], 1)
  let permissive : Authority := ⟨core.context, selected, decideSelected⟩
  requireCheck "source policy failed to distinguish an unused proof node"
    (recheck (fun _ => some permissive) (issued source other graph) &&
     !recheck (fun _ => some core) (issued source other graph))

open Mettapedia.Logic.TierZero.SharedPayload (Row)
open Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate (Packet)
open Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate (encode decode)

private def packetJSON (p : Packet) : Lean.Json :=
  let fields := p.rows.map fun
    | .atom n => [n]
    | .pair l r => [l,r]
  Lean.Json.mkObj [("entry",Lean.toJson p.entry),("rows",Lean.toJson fields)]

private def parsePacket (j : Lean.Json) : Except String Packet := do
  let root ← j.getObjValAs? Nat "entry"
  let fields ← j.getObjValAs? (List (List Nat)) "rows"
  let rows ← fields.mapM fun
    | [n] => pure (Row.atom n)
    | [l,r] => pure (Row.pair l r)
    | _ => throw "invalid constructor arity"
  return ⟨rows,root⟩

private def receiveSpace (path : String) (claim : Theorem) (cert : ProofSystem.Certificate) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let p ← IO.ofExcept (parsePacket j)
  let some recovered := decode p | throw (IO.userError "Space returned malformed proof data")
  requireCheck "Space changed a typed operand, origin, occurrence or proof root"
    (ProofDataEncoding.certificateCodec.put recovered == ProofDataEncoding.certificateCodec.put cert)
  let world := "HOLLight.core+cross_pred/v1"
  let .ok submission := Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation.compile world claim recovered
    | throw (IO.userError "decoded proof cites a contradictory premise")
  let some work := Mettapedia.Logic.TierZero.SharedPayload.expandedAt p.rows p.entry
    | throw (IO.userError "invalid constructor graph")
  requireCheck "unfolded constructor count disagrees with source" (work ==
    Mettapedia.Logic.TierZero.SharedPayload.occurrences (ProofDataEncoding.certificateCodec.put cert))
  let ctx := basis.received.registered.context
  let erased := {claim with sequent := {claim.sequent with hyp := ∅}}
  let corrupt := {p with rows := p.rows ++ [.pair p.rows.length 0]}
  for backend in [Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport.Backend.dag,.flat,.frames] do
    let atWorld := Mettapedia.Logic.TierZero.Adequacy.HOLSharedCertificate.check emptyAxiomPolicy
    let check := atWorld ctx backend
    let binding := Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation.check world emptyAxiomPolicy backend
    requireCheck "addressed binding graph refused the publication" (binding ctx cert.2 claim submission)
    requireCheck "binding graph accepted another root" (!binding ctx (cert.2+1) claim submission)
    requireCheck "binding graph lost a hypothesis" (!binding ctx cert.2 erased submission)
    requireCheck "binding graph granted the missing predicate"
      (!binding ContextControls.coreContext cert.2 claim submission)
    requireCheck "shared graph refused" (check cert.2 claim p)
    requireCheck "erased hypothesis accepted" (!check cert.2 erased p)
    requireCheck "different root accepted" (!check (cert.2+1) claim p)
    requireCheck "disconnected cyclic row accepted" (!check cert.2 claim corrupt)
    requireCheck "missing declaration accepted" (!atWorld ContextControls.coreContext backend cert.2 claim p)
  IO.println s!"Received {p.rows.length} constructor nodes. All three registered kernels checked the source root and refusals through both constructor and binding graphs."

def main (args : List String) : IO UInt32 := do
  let nodes :: roots :: options := args | throw (IO.userError "expected nodes.jsonl and roots.jsonl")
  let events ← (← IO.FS.lines nodes).toList.mapM (fun line => IO.ofExcept (Lean.Json.parse line))
  let #[root] ← IO.FS.lines roots | throw (IO.userError "expected one source root")
  let root ← IO.ofExcept (Lean.Json.parse root)
  let name ← IO.ofExcept ((← IO.ofExcept (root.getObjVal? "name")).getStr?)
  let id ← IO.ofExcept ((← IO.ofExcept (root.getObjVal? "id")).getNat?)
  unless name == "BINDER_PUBLICATION" do throw (IO.userError "wrong root name")
  let some state := ExportCodec.receiveMany? emptyAxiomPolicy basis events
    | throw (IO.userError "source proof or claimed intermediate sequent refused")
  let expected := claim Ty.bool
  let some actual := ExportReplay.root? state.received id expected.sequent
    | throw (IO.userError "named root does not have the publication sequent")
  unless actual == expected do throw (IO.userError "root has different axiom dependencies")
  let some graph := Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport.fromRecorded?
      emptyAxiomPolicy state.received id actual | throw (IO.userError "recorded proof refused")
  -- Source event identifiers are local to a HOL Light session. Normalize only
  -- the comparison with the fixture; replay the original origins and edges.
  let encoded := graph.1.mapIdx fun i node => ProofDataEncoding.receiptCodec.put { node with origin := (name, i) }
  unless encoded == certificate.1.map ProofDataEncoding.receiptCodec.put && graph.2 == certificate.2 do
    throw (IO.userError "different inference graph or named root slot")
  match options with
  | [] => pure ()
  | ["export-space",path] => IO.FS.writeFile path (packetJSON (encode graph)).compress
  | ["receive-space",path] => receiveSpace path expected graph
  | _ => throw (IO.userError "expected export-space or receive-space and a packet filename")
  let source := Pattern.apply "HOLLight.core+cross_pred/v1" []
  let authority : Authority := ⟨basis.received.registered.context, emptyAxiomPolicy, inferInstance⟩
  tierZeroControls actual graph
  IO.println "HOL Light → scoped DAG, finite flat program and call/return frames: recorded binder proof accepted"
  routeControls source authority actual graph
  IO.println "HOL Light → Prime.simpleSlice: both theorems, source policies, scoped substitution and receipt replay passed"
  IO.println s!"{name}: {events.length} source events, {actual.sequent.hyp.card} hypothesis, {actual.axioms.card} axioms"
  return 0
