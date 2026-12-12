module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightFrames
public import Mettapedia.Languages.HOLLight.ExportReplay
public import Mettapedia.Languages.HOLLight.NativeCertificateExport

/-! # Exporting Tier-0 HOL evidence to native replay

Recover chronological HOL receipts from scoped nodes, linked flat instructions,
or completed frame calls. A scoped or flat graph retains shared addresses.
A free-standing frame script numbers calls when they return. It has no source
origins, so its caller supplies origins for those new occurrences.

HOLR serialization uses the existing writer, emits a sequent and axiom-support
check for every node, and publishes only the requested root. The portable wrapper
accepts pure inference certificates in the built-in signature. Its legacy open
wire tag permits stock fusion.ml replay; a CeTTa receiver can enforce sealed
policy. The receiving kernel reconstructs the theorem.

`replayRegistered` handles finite command histories containing conservative
definitions. Each presentation checks primitive inferences at their cited
addresses and uses the existing registered declaration checks. The wire
export of a proof in an installed signature is a separate operation.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic
open ProofExecution (Origin Receipt)
open Scoped
variable (policy : AxiomPolicy) [DecidablePred policy]

def nodeId : Kid → Option Nat
  | .node i => some i
  | .hyp _ => none

private theorem parent_ids (ids : List Nat) : (ids.map Kid.node).mapM nodeId = some ids := by
  induction ids with
  | nil => rfl
  | cons i is ih => simp [List.mapM_cons,nodeId,ih]

def readRow (n : Node (presentation (theory policy))) (origin : Origin) : Option Receipt :=
  match n with
  | (.applyRule (request,claim),[],kids) =>
    (kids.mapM nodeId).map fun parents => ⟨claim,request,parents,origin⟩
  | _ => none

def readGraph : Graph (theory policy) → List Origin → Option (List Receipt)
  | [],[] => some []
  | n :: ns,o :: os => do
    let r ← readRow policy n o
    let rest ← readGraph ns os
    return r :: rest
  | _,_ => none

theorem read_encoded (rs : List Receipt) :
    readGraph policy (graph policy rs) (rs.map (fun r : Receipt => r.origin)) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (do
      let first ← readRow policy (row policy r) r.origin
      let rest ← readGraph policy (graph policy rs) (rs.map (fun r : Receipt => r.origin))
      pure (first :: rest)) = _
    have head : readRow policy (row policy r) r.origin = some r := by
      change ((r.parents.map Kid.node).mapM nodeId).map _ = _
      rw [parent_ids]; rfl
    rw [head,ih]; rfl

private theorem parent_shape (kids : List Kid) (ids : List Nat) (ok : kids.mapM nodeId = some ids) :
    ids.map Kid.node = kids := by
  induction kids generalizing ids with
  | nil => cases ok; rfl
  | cons k ks ih =>
    cases k with
    | hyp => simp [List.mapM_cons,nodeId] at ok
    | node i =>
      cases tail : ks.mapM nodeId with
      | none => simp [List.mapM_cons,nodeId,tail] at ok
      | some is =>
        simp [List.mapM_cons,nodeId,tail] at ok
        subst ids; simp [ih is tail]

/-- Every decodable scoped graph round-trips with its ordered parent addresses
and origins. Thus changing a parent or origin changes the recovered artifact. -/
theorem graph_of_read {g : Graph (theory policy)} {os : List Origin} {rs : List Receipt}
    (ok : readGraph policy g os = some rs) :
    graph policy rs = g ∧ rs.map (·.origin) = os := by
  induction g generalizing os rs with
  | nil => cases os <;> cases ok; exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    cases os with
    | nil => contradiction
    | cons o os =>
      obtain ⟨head,first,part⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail,last,eq⟩ := Option.bind_eq_some_iff.mp part
      obtain rfl := Option.some.inj eq
      obtain ⟨reason,ctx,kids⟩ := n
      cases ctx with
      | cons impossible => cases impossible
      | nil =>
        cases reason with
        | localAt => contradiction
        | applyRule w =>
          obtain ⟨req,claim⟩ := w
          change (kids.mapM nodeId).map _ = some head at first
          obtain ⟨ids,checked,rfl⟩ := Option.map_eq_some_iff.mp first
          obtain ⟨agrees,origins⟩ := ih last
          constructor
          · change row policy ⟨claim,req,ids,o⟩ :: graph policy tail = _
            rw [agrees]; simp [row,parent_shape kids ids checked]
          · exact congrArg (List.cons o) origins

def resolveTape (keys : List (Flat.Key (theory policy))) : List Flat.Instruction → Option (Graph (theory policy))
  | [] => some []
  | (i,parents) :: tail => do
    let (why,ctx) ← keys[i]?
    let g ← resolveTape keys tail
    return (why,ctx,parents) :: g

theorem resolve_linked {keys tape g} (link : Flat.Linked (theory policy) keys tape g) :
    resolveTape policy keys tape = some g := by
  induction link with
  | nil => rfl
  | cons get _ ih => simp [resolveTape,get,ih]

def certify? (claim : Theorem) (cert : ProofSystem.Certificate) : Option ProofSystem.Certificate :=
  if (ProofSystem.checker policy).check claim cert then some cert else none

theorem certify_checked {claim : Theorem} {candidate cert : ProofSystem.Certificate}
    (ok : certify? policy claim candidate = some cert) : (ProofSystem.checker policy).check claim cert = true := by
  unfold certify? at ok
  split at ok
  · cases ok; assumption
  · contradiction

/-- Convert a named proof from a received HOL Light export. Addresses in the
receipt journal have already been resolved by the source reader. A caller can
choose a stricter axiom policy for the crossing. An intervening signature
change requires a registered-theory transport and is refused here. -/
def fromRecorded? (state : ExportReplay.State) (sourceId : Nat) (claim : Theorem) :
    Option ProofSystem.Certificate := do
  let root ← state.addresses.get? sourceId
  guard (state.registered.cache[root]? == some claim)
  let nodes ← state.receipts.toList.mapM fun event =>
    match event.command with
    | .proof receipt _ => some receipt
    | _ => none
  certify? policy claim (nodes,root)

theorem fromRecorded_checked {state : ExportReplay.State} {sourceId : Nat} {claim : Theorem} {cert}
    (ok : fromRecorded? policy state sourceId claim = some cert) :
    (ProofSystem.checker policy).check claim cert = true := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  exact certify_checked policy done

/-! A registered history can change signature between primitive inferences.
Each presentation uses the registered declaration gates. Primitive inference
uses the chosen backend at the original parent addresses, followed by the
registered signature checks. -/

def checkRegistered (b : Backend) (s : ProofExecution.Registered.State)
    (cmd : ProofExecution.Registered.Command) : Option ProofExecution.Registered.Output :=
  match cmd with
  | .proof r witnesses => do
    let _ ← executeAtParents policy b s.cache r
    if ProofExecution.Registered.requestFormedB s.context.signature witnesses r.witness &&
        DefinitionAdapters.theoremFormedB s.context.signature witnesses r.conclusion then
      return ⟨s.context,[r.conclusion]⟩
    else none
  | cmd@(.constant ..) | cmd@(.typeDefinition ..) => cmd.check policy s.context s.cache

theorem checkRegistered_eq (b : Backend) (s : ProofExecution.Registered.State)
    (cmd : ProofExecution.Registered.Command) :
    checkRegistered policy b s cmd = cmd.check policy s.context s.cache := by
  cases cmd with
  | proof r w => simp [checkRegistered, ProofExecution.Registered.Command.check, executeAtParents_eq]
  | constant => rfl
  | typeDefinition => rfl

def replayRegistered (b : Backend) : ProofExecution.Registered.State →
    List ProofExecution.Registered.Command → Option ProofExecution.Registered.State
  | s, [] => some s
  | s, cmd :: rest => do
    let out ← checkRegistered policy b s cmd
    replayRegistered b ⟨out.context,s.cache ++ out.theorems.toArray,
      s.receipts.push ⟨cmd,out.theorems⟩⟩ rest

/-- Agreement includes refusal, the final signature, both results of a type
definition, the ordered theorem cache and the complete command journal. -/
theorem replayRegistered_eq (b : Backend) (s : ProofExecution.Registered.State)
    (commands : List ProofExecution.Registered.Command) :
    replayRegistered policy b s commands = ProofExecution.Registered.replayFrom policy s commands := by
  induction commands generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [replayRegistered, ProofExecution.Registered.replayFrom, ProofExecution.Registered.apply,
      checkRegistered_eq, bind]
    cases c.check policy s.context s.cache with
    | none => rfl
    | some out => exact ih _

def fromDAG? (g : Graph (theory policy)) (origins : List Origin) (root : Kid) (claim : Theorem) :
    Option ProofSystem.Certificate := do
  let i ← nodeId root
  let rows ← readGraph policy g origins
  certify? policy claim (rows,i)

def fromFlat? (keys : List (Flat.Key (theory policy))) (tape : List Flat.Instruction)
    (origins : List Origin) (root : Kid) (claim : Theorem) : Option ProofSystem.Certificate := do
  let g ← resolveTape policy keys tape
  fromDAG? policy g origins root claim

theorem graph_round_trip (cert : ProofSystem.Certificate) (claim : Theorem) :
    fromDAG? policy (graph policy cert.1) (cert.1.map (·.origin)) (.node cert.2) claim =
      certify? policy claim cert := by
  simp [fromDAG?,nodeId,read_encoded]

theorem flat_round_trip {keys tape g} (link : Flat.Linked (theory policy) keys tape g)
    (origins : List Origin) (root : Kid) (claim : Theorem) :
    fromFlat? policy keys tape origins root claim = fromDAG? policy g origins root claim := by
  simp [fromFlat?,resolve_linked policy link]

structure Pending where
  request : RuleRequest
  claim : Theorem
  parentsRev : List Nat

/-- Returns are numbered in postorder. The extra outer return is checked at the root. -/
def reify (origin : Nat → Origin) : Tape → List Pending → Array Receipt → Option ProofSystem.Certificate
  | .enter (.inference (.applyRule (r,c))) :: cs,stack,cache =>
      reify origin cs (⟨r,c,[]⟩ :: stack) cache
  | .ret :: cs,frame :: stack,cache => do
      let i := cache.size
      let next := cache.push ⟨frame.claim,frame.request,frame.parentsRev.reverse,origin i⟩
      match stack with
      | [] => match cs with
        | [.ret] => some (next.toList,i)
        | _ => none
      | parent :: rest => reify origin cs ({parent with parentsRev := i :: parent.parentsRev} :: rest) next
  | _,_,_ => none

def fromFrames? (tape : Tape) (origin : Nat → Origin) (claim : Theorem) : Option ProofSystem.Certificate := do
  guard (Frames.exec (T := theory policy) [] [[closed policy claim]] tape = some [])
  let cert ← reify origin tape [] #[]
  certify? policy claim cert

theorem fromFrames_checked {tape : Tape} {origin : Nat → Origin} {claim : Theorem} {cert}
    (ok : fromFrames? policy tape origin claim = some cert) : (ProofSystem.checker policy).check claim cert = true := by
  obtain ⟨_,_,certified⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,_,checked⟩ := Option.bind_eq_some_iff.mp certified
  exact certify_checked policy checked

inductive SignatureUse where
  /-- All referenced names are resolved by the existing receiving theory. -/
  | installed
  /-- Declare the symbols as uninterpreted parameters in a fresh receiver. -/
  | parameters

/-- In both modes the writer emits no axioms or definitions. Replay in parameter
mode proves the sequent uniformly in those parameters. Only a receiver with
the intended definitions can discharge hypotheses about their meanings. -/
unsafe def fixedSignatureHOLR (claim : Theorem) (cert : ProofSystem.Certificate) (sourceDigest : String)
    (types : List (String × Nat)) (constants : List (String × Ty)) (mode : SignatureUse)
    (rootLabel : Option String := none) :
    Except String ByteArray := do
  unless (ProofSystem.checker policy).check claim cert do throw "HOL receipt replay refused"
  let initial ← NativeCertificateExport.initial .unrestricted sourceDigest
  let write : NativeCertificateExport.Write Unit := do
    match mode with
    | .installed =>
      modify fun s => {s with
        declaredTypes := types.foldl (fun names decl => names.insert decl.1) s.declaredTypes
        declaredConstants := constants.foldl (fun names decl => names.insert decl.1) s.declaredConstants}
    | .parameters =>
      for (name,arity) in types do NativeCertificateExport.declareType (.global name) arity
      for (name,ty) in constants do NativeCertificateExport.declareConstant (.global name) ty
    for r in cert.1 do
      match r.witness with
      | .axiom _ => throw "portable inference replay requires an axiom-free certificate"
      | .inference _ => let _ ← NativeCertificateExport.receipt r true
    if let some name := rootLabel then
      let i ← NativeCertificateExport.internName name
      NativeCertificateExport.record 0x31 [cert.2,i]
    NativeCertificateExport.emitRoot cert.2
  let (_,out) ← write.run initial
  return NativeCertificateExport.finish out

/-- Portable primitive inference in the built-in equality signature. -/
unsafe def portableHOLR (claim : Theorem) (cert : ProofSystem.Certificate) (sourceDigest : String)
    (rootLabel : Option String := none) : Except String ByteArray :=
  fixedSignatureHOLR policy claim cert sourceDigest [] [] .installed rootLabel

end Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport
