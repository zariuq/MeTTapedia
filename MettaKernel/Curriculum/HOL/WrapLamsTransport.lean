import Mettapedia.Logic.TierZero.ScopedSpecialization
import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph
import Mettapedia.Languages.HOLLight.ExportCodec
import Mettapedia.Languages.HOLLight.ProofDataEncoding

/-! Replay the open HOL proof of the two-binder machine specification in each
Tier-0 presentation. Its parameters come from the exporting HOL session as
typed, uninterpreted names. The receiving HOL session resolves their actual
definitions and discharges the hypotheses with its live machine theorem. -/

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.Adequacy
open Adequacy.HOLLightTransport
open SignatureFormation DefinitionAdapters

private theorem requestKey_injective : Function.Injective ProofDataEncoding.putRequest := by
  intro a b eq
  have decoded := congrArg ProofDataEncoding.getRequest eq
  rw [ProofDataEncoding.getRequest_putRequest,ProofDataEncoding.getRequest_putRequest] at decoded
  exact Option.some.inj decoded

private instance : DecidableEq RuleRequest := fun a b =>
  decidable_of_iff (ProofDataEncoding.putRequest a = ProofDataEncoding.putRequest b)
    ⟨fun h => requestKey_injective h,congrArg _⟩

private def requireSome {α : Type} (msg : String) (value : Option α) : IO α :=
  match value with
  | none => throw (IO.userError msg)
  | some a => pure a

private def basis? (json : Lean.Json) : Option ExportCodec.State := do
  let mut ctx := ContextControls.coreContext
  let mut syms : ExportCodec.Symbols :=
    ⟨[("bool", TypeOp.bool), ("fun", TypeOp.function)], [("=", Const.equality)]⟩
  let ops ← ExportCodec.array? (← ExportCodec.field? json "types")
  for decl in ops do
    let [key,arity] ← ExportCodec.array? decl | none
    let name ← ExportCodec.string? key
    let n ← ExportCodec.natural? arity
    if let some op := syms.operators.lookup name then
      guard (ctx.signature.typeOperators op == some n)
    else
      let op : TypeOp := .mk (.global name) .undefined
      if fresh : .typeOperator (operatorName op) ∉ ctx.names then
        ctx := ctx.addTypeOperator op n fresh
        syms := {syms with operators := (name,op) :: syms.operators}
      else none
  let cs ← ExportCodec.array? (← ExportCodec.field? json "constants")
  for decl in cs do
    let [key,type] ← ExportCodec.array? decl | none
    let name ← ExportCodec.string? key
    let t ← ExportCodec.sourceType? syms type
    if let some c := syms.constants.lookup name then
      let existing ← ctx.signature.constants c
      guard (Ty.same existing t)
    else
      let c : Const := .mk (.global name) .undefined
      if formed : typeFormedB ctx.signature t = true then
        if fresh : .constant (constantName c) ∉ ctx.names then
          ctx := ctx.addConstant c t ((typeFormedB_eq_true_iff ..).mp formed) fresh
          syms := {syms with constants := (name,c) :: syms.constants}
        else none
      else none
  return {received := ExportReplay.empty ctx, symbols := syms, sourceOrigin := "wrap_lams"}

private def readJson (p : System.FilePath) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile p))

private structure Incidence where
  slot : Nat
  world : String
  origin : ProofExecution.Origin
  ports : List (String × Nat)
  deriving Lean.ToJson, Lean.FromJson

private def role : HOLLightMetagraph.Mark → String
  | .context _ => "context"
  | .declarationUse .. => "declaration"
  | .binder .. => "binder"
  | .occurrence .. => "binding-use"
  | .abstraction _ => "abstraction"
  | .termSubstitution _ => "term-substitution"
  | .typeSubstitution _ => "type-substitution"
  | .axiomUse _ => "axiom"
  | .support _ => "support"

private def decorations (r : ProofExecution.Receipt) :=
  HOLLightMetagraph.marks r.witness r.conclusion

private def readIncidence? (catalog : Array ProofExecution.Receipt) (slot : Nat) (row : Incidence) :
    Option (MetagraphReplay.Vertex String Theorem RuleRequest ProofExecution.Origin HOLLightMetagraph.Mark) := do
  let r ← catalog[slot]?
  guard (row.slot == slot && row.origin == r.origin)
  let marks := (decorations r).toArray
  let ports ← row.ports.mapM fun (kind,n) => do
    match kind with
    | "premise" => return .premise n
    | "alternative" => return .alternative n
    | _ =>
      let m ← marks[n]?
      guard (role m == kind)
      return .evidence m
  return ⟨row.world,r.conclusion,r.witness,r.origin,ports⟩

private def exchangeMetagraph (d : System.FilePath) (ctx : TheoryContext)
    (cert : ProofSystem.Certificate) (claim : Theorem) : IO (ProofSystem.Certificate × HOLLightMetagraph.Graph) := do
  let world := "HOLLight.wrap-lams"
  let input := cert.1.mapIdx fun i r =>
    {slot := i, world, origin := r.origin,
     ports := (decorations r).mapIdx (fun k m => (role m,k)) ++ r.parents.map ("premise",·) ++
       [("alternative",(i+1) % cert.1.length)] : Incidence}
  let received ← match ← IO.getEnv "TCALC_METAGRAPH_SPACE" with
    | none => pure input
    | some script => do
      let some cetta ← IO.getEnv "TCALC_METAGRAPH_CETTA" | throw (IO.userError "missing CeTTa binary")
      IO.FS.writeFile (d / "metagraph-input.json") (Lean.toJson input).compress
      let run ← IO.Process.output {cmd := "python3", args := #[script,cetta,d.toString]}
      unless run.exitCode == 0 do throw (IO.userError run.stderr)
      let rows ← IO.ofExcept (Lean.fromJson? (α := List Incidence) (← readJson (d / "metagraph-output.json")))
      IO.println s!"live CeTTa metagraph returned {rows.length} vertices"
      pure rows
  unless received.length == input.length do throw (IO.userError "incomplete submitted graph")
  let catalog := cert.1.toArray
  let vertices ← requireSome "unknown origin or malformed port" (received.zipIdx.mapM fun (r,i) =>
    readIncidence? catalog i r)
  unless HOLLightMetagraph.check world emptyAxiomPolicy vertices cert.2 claim do
    throw (IO.userError "metagraph refused")
  let bad := vertices.mapIdx (fun i v => if i == cert.2 then
    {v with ports := v.ports.map (fun edge => match edge with
        | .evidence (.context _) => .alternative i
        | other => other)} else v)
  if HOLLightMetagraph.check world emptyAxiomPolicy bad cert.2 claim ||
     HOLLightMetagraph.check "unrelated" emptyAxiomPolicy vertices cert.2 claim then
    throw (IO.userError "missing scope edge or incorrect theory accepted")
  let out ← requireSome "cannot project proof ports"
    (MetagraphReplay.project world HOLLightMetagraph.marks vertices)
  unless out.map (·.parents) == cert.1.map (·.parents) do throw (IO.userError "ordered edges changed")
  for b in [Backend.dag,.flat,.frames] do
    let history ← requireSome "registered metagraph refused" (HOLLightMetagraph.registered world emptyAxiomPolicy ctx b vertices)
    unless history.cache[cert.2]? == some claim do throw (IO.userError "registered root differs")
  return ((out,cert.2),vertices)

private def headName? : SourceTerm → Option String
  | .app f _ => headName? f
  | .const (.mk n _) _ => some (NativeCertificateExport.nativeName n)
  | _ => none

/-- Drop exactly the interning premise while preserving the frame assumption,
the remaining hypotheses and the machine postcondition. -/
private def withoutIntern? (term : SourceTerm) : Option CanonicalTerm := do
  let .app (.app imp (.app (.app conj frame) (.app (.app inner intern) rest))) post := term | none
  guard (headName? imp == some "==>" && headName? conj == some "/\\" &&
    headName? inner == some "/\\" &&
    (headName? intern == some "ho_intern_contract" || headName? intern == some "ho_v2_intern_contract"))
  (SourceTerm.app (.app imp (.app (.app conj frame) rest)) post).check

private def replayRoot? (b : Backend) (cert : ProofSystem.Certificate) : Option Theorem := do
  let cache ← cert.1.foldlM (executeAtParents emptyAxiomPolicy b) #[]
  cache[cert.2]?

private def shareRoot (cert : ProofSystem.Certificate) (root : Theorem) :
    Option ProofSystem.Certificate := do
  let e := InferenceRequest.deductAntisym root root
  let equality ← e.check
  let transport := InferenceRequest.eqMp equality root
  guard ((← transport.check) == root)
  let n := cert.1.length
  return (cert.1 ++ [⟨equality,.inference e,[cert.2,cert.2],("reuse",n)⟩,
    ⟨root,.inference transport,[n,cert.2],("reuse",n+1)⟩],n+1)

private def citedFrameCommands (cert : ProofSystem.Certificate) :=
  cert.1.foldl (fun n r => n + (frameCall r).length) 0

private def checkSharing (cert : ProofSystem.Certificate) (root : Theorem) : IO Unit := do
  let mut shared := cert
  for depth in [1,2] do
    shared ← requireSome "cannot reuse checked machine sequent" (shareRoot shared root)
    for b in [Backend.dag,.flat,.frames] do
      unless replayRoot? b shared == some root do throw (IO.userError "lost a shared premise")
    let tape ← requireSome "cannot compile shared proof to frames" (toFrames? emptyAxiomPolicy shared root)
    unless decide (Scoped.Frames.exec (T := theory emptyAxiomPolicy) [] [[closed emptyAxiomPolicy root]] tape = some []) do
      throw (IO.userError "uncached frame replay refused the shared proof")
    IO.println s!"reuse depth {depth}: {shared.1.length} DAG nodes / flat instructions, {citedFrameCommands shared} frame commands with citations, {tape.length} uncached frame commands"

private def checkHistory (initial received : ExportReplay.State) (index : Nat) (claim : Theorem) : IO Unit := do
  let commands := received.receipts.toList.map (·.command)
  let p := emptyAxiomPolicy
  let pre := received.registered
  let param := Mettapedia.Languages.OpenTheory.Name.global "x"
  let defn : ProofExecution.Registered.Command := .constant ("signature",0) (.global "wrap_lams_identity")
    (.abs param Ty.bool (.var param Ty.bool)) (ExportReplay.instanceCertificates pre.context.signature)
  let after ← requireSome "reference definition refused" (ProofExecution.Registered.apply p pre defn)
  let definitionSlot := pre.cache.size
  let th ← requireSome "missing definition" after.cache[definitionSlot]?
  let rflTh ← requireSome "cannot reflect the actual machine conclusion" ((InferenceRequest.refl claim.sequent.concl).check)
  let congr := InferenceRequest.mkComb th rflTh
  let equality ← requireSome "cannot apply the defined identity to the machine conclusion" congr.check
  let w := ExportReplay.instanceCertificates after.context.signature
  let rflRow : ProofExecution.Receipt := ⟨rflTh,.inference (.refl claim.sequent.concl),[],("signature",1)⟩
  let applied : ProofExecution.Receipt := ⟨equality,.inference congr,[definitionSlot,definitionSlot+1],("signature",2)⟩
  let suffix := [defn,.proof rflRow w,.proof applied w]
  for b in [Backend.dag,.flat,.frames] do
    let endState ← requireSome "registered history refused" (replayRegistered p b initial.registered (commands ++ suffix))
    unless endState.cache[index]? == some claim && endState.cache.back? == some equality do
      throw (IO.userError "the declaration history lost its original or extended root")
    if (replayRegistered p b endState [defn]).isSome then throw (IO.userError "redefinition accepted")
  IO.println "all three registered histories accepted a fresh definition and its use; duplicate declaration refused"

unsafe def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the HOL export directory")
  let d : System.FilePath := dir
  let base ← requireSome "invalid fixed signature" (basis? (← readJson (d / "signature.json")))
  let events ← (← IO.FS.lines (d / "nodes.jsonl")).mapM fun line => IO.ofExcept (Lean.Json.parse line)
  let mut state := base
  for event in events do
    state ← requireSome "source inference or printed sequent refused"
      (ExportCodec.receive? emptyAxiomPolicy state event)
  let root ← readJson (d / "root.json")
  let id ← requireSome "invalid root address" (ExportCodec.field? root "id" >>= ExportCodec.natural?)
  let (s,rawConclusion) ← requireSome "invalid root sequent"
    (ExportCodec.field? root "theorem" >>= ExportCodec.sequent? base.symbols)
  let claim := Theorem.emptyResult s.hyp s.concl
  unless s.hyp.card == 2 do throw (IO.userError "expected the two native premises")
  let p := emptyAxiomPolicy
  let cert ← requireSome "source root refused" (fromRecorded? p state.received id claim)
  let (cert,vertices) ← exchangeMetagraph d base.received.registered.context cert claim
  let T := theory p
  let g := graph p cert.1
  let origins := cert.1.map (·.origin)
  let k := Kid.node cert.2
  let goal := closed p claim
  let keys := Scoped.Flat.keysOf T g
  let code := Scoped.Flat.emit T 0 g
  let rows := Scoped.Flat.install T keys
  unless Scoped.checkGraph [] g k goal do throw (IO.userError "scoped proof refused")
  unless check (P := Scoped.Flat.machine rows) [] (Scoped.Flat.code rows code) k goal do
    throw (IO.userError "flat proof refused")
  let proposal := (Scoped.Flat.Specialization.build T (keys.take 2)).entries
  let cache ← requireSome "specialized rules do not match the receiving HOL world"
    (Scoped.Flat.Specialization.install? (T := T) proposal)
  -- A single suggested slot hits the first key. All different requests use
  -- the schematic operation, including those absent from this small table.
  let hybrid := Scoped.Flat.Specialization.link cache (fun _ => some 0) g
  unless check (P := Scoped.Flat.Specialization.machine cache) [] hybrid k goal do
    throw (IO.userError "incomplete specialization lost a valid HOL inference")
  if (Scoped.Flat.Specialization.install? (T := T) (proposal.map fun r => {r with result := none})).isSome then
    throw (IO.userError "counterfeit negative specialization passed installation")
  let tape ← requireSome "cannot compile frame calls" (toFrames? p cert claim)
  let searched ← requireSome "backward frame search failed on the recorded witnesses"
    (HOLLightMetagraph.search? "HOLLight.wrap-lams" p vertices cert.2 tape.length claim)
  let dag ← requireSome "cannot recover DAG receipts" (fromDAG? p g origins k claim)
  let flat ← requireSome "cannot recover flat receipts" (fromFlat? p keys code origins k claim)
  let frames ← requireSome "frame execution or reification refused"
    (fromFrames? p tape (fun i => ("wrap_lams.frames",i)) claim)
  let weakened ← requireSome "expected the concrete x86 interning assumption" (withoutIntern? rawConclusion)
  let badEdges : ProofSystem.Certificate := (cert.1.mapIdx (fun i r =>
    if i == cert.2 then {r with parents := r.parents.reverse} else r),cert.2)
  for b in [Backend.dag,.flat,.frames] do
    if (replayRoot? b badEdges).isSome then throw (IO.userError "reversed root premises accepted")
  for forged in [Theorem.emptyResult ∅ s.concl, Theorem.emptyResult s.hyp weakened] do
    if Scoped.checkGraph [] g k (closed p forged) ||
       check (P := Scoped.Flat.machine rows) [] (Scoped.Flat.code rows code) k (closed p forged) ||
       (fromFrames? p tape (fun i => ("negative",i)) forged).isSome then
      throw (IO.userError "a checker dropped a machine theorem premise")
  let fusion := "29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a"
  let sig := base.received.registered.context.signature
  let types ← requireSome "unknown type operator" (base.symbols.operators.mapM (fun (n,o) =>
    (sig.typeOperators o).map (n,·)))
  let consts ← requireSome "unknown constant" (base.symbols.constants.mapM (fun (n,c) =>
    (sig.constants c).map (n,·)))
  for (kind,out) in [("dag",dag),("flat",flat),("frames",frames),("search",searched)] do
    for (name,b) in [("dag",Backend.dag),("flat",.flat),("frames",.frames)] do
      unless replayRoot? b out == some claim do
        throw (IO.userError s!"{kind} → {name} lost the root sequent")
    let bytes ← IO.ofExcept (fixedSignatureHOLR p claim out fusion types consts .installed (some "wrap_lams.two"))
    IO.FS.writeBinFile (d / (kind ++ ".holr")) bytes
    let standalone ← IO.ofExcept (fixedSignatureHOLR p claim out fusion types consts .parameters (some "wrap_lams.two"))
    IO.FS.writeBinFile (d / (kind ++ ".parameters.holr")) standalone
    IO.println s!"{kind}: {out.1.length} receipts, {bytes.size} bytes, erased hypotheses and missing interning contract refused"
  IO.println s!"{g.length} scoped nodes, {code.length} installed instructions, {citedFrameCommands cert} frame commands with citations, {tape.length} uncached frame commands; all nine presentation pairs agree, reversed root premises refused"
  checkSharing cert claim
  checkHistory base.received state.received cert.2 claim
