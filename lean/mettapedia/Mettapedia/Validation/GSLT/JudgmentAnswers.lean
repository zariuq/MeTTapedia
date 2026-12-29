module

public import Mettapedia.Validation.GSLT.ReceiptGraph

/-!
# Answers and replay requests for judgment proofs

A returned answer fixes the required conclusion independently of the
graph. Shared and explicit judgments differ only in the way terms are
encoded. A finite answer prefix provides positive proofs without making
a statement about later answers.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReceiptGraph

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open MovementReceipt (natural arguments)
open ContextualMovement (Piece Verified)
open MovementParameters (Key)

variable (P : Program)

def target (keys : List Key) (name : String) (fields : List Atom) : Decode (View P) := do
  let slot ← ordinal P name
  let env ← ambient P keys
  readGoal P env slot (← fields.mapM (exposeAt P keys env))

def claimAt (keys : List Key) (term : Atom) : Decode (View P) := do
  match term with
  | .expression [.symbol "shared",ts,s] =>
    sequent P keys (← SharedReceipt.sequent (← SharedReceipt.table ts) s)
  | .expression [.symbol name,ins,outs] => do
    -- The public answer has separate inputs and outputs even when
    -- the internal numbered telescope stores a single joined vector.
    expected P keys name (← arguments ins) (← arguments outs)
  | .expression (.symbol name :: ports) =>
    let (ins,outs) ← splitAtSlot P (← ordinal P name) ports
    expected P keys name ins outs
  | _ => throw "malformed output sequent"

/-- Keep the root parameters found when unpacking the submitted graph.
The displayed answer cannot introduce additional object names. -/
def submitted (input : Atom) : Decode (List Key × View P × Piece P) := do
  let .expression (.symbol "read-judgment" :: record :: more) := input
    | throw "expected a judgment replay request"
  let nodes ← SharedReceipt.unpack record
  let some (.expression (_ :: root :: _)) := nodes.getLast? | throw "no conclusion"
  let keys := MovementParameters.freshNames P.root root
  let (v,p) ← graph P keys nodes none
  match more with
  | [] => pure ()
  | [.expression [.symbol "conclusion",.expression (.symbol name :: fields)]] =>
    let q ← target P keys name fields
    unless q.claim = v.claim do throw "the requested conclusion differs"
  | _ => throw "malformed requested conclusion"
  unless v.scope.shape.isEmpty do throw "unexpected local context at the root"
  return (keys,v,p)

def replay (input : Atom) (trace : List Atom) : Decode (Verified P) := do
  let [.expression [.symbol "judgment-proof",.symbol "checked",shown]] := trace
    | throw "expected a checked conclusion"
  let (keys,v,p) ← submitted P input
  let q ← claimAt P keys shown
  unless q.claim = v.claim do throw "the reported conclusion differs"
  ContextualMovement.check P q.claim p

/-- An open proof may reuse exactly the assumptions of its caller.
The query uses declaration order. The stored contexts index hypotheses
from the inside and can group them by family. -/
def readSequent (request : Atom) : Decode (Verified P) := do
  let .expression [.symbol "read-sequent",.expression (.symbol "context" :: fields),proof] := request
    | throw "expected a sequent with its input context"
  let keys := MovementParameters.freshNames P.root (.expression fields)
  let caller ← fields.foldlM (extend P keys) (← ambient P keys)
  let (v,p) ← graph P keys (← SharedReceipt.unpack proof) none (caller.shape.filterMap id)
  let ⟨n,_,_,goal⟩ := v.claim
  if h : n = caller.env.size then
    let q : Motion.Query P.root :=
      ⟨caller.env.size,caller.env.context,caller.facts,h ▸ goal⟩
    unless (caller.shape.filterMap id) == (v.scope.shape.filterMap id) do
      throw "the opening changed the caller's variables"
    ContextualMovement.check P q (← ContextualMovement.displayAs P q p)
  else throw "the opening changed the caller's context"

def shownSequent (request : Atom) (trace : List Atom) : Decode (Verified P) := do
  let [.expression [.symbol "sequent-proof",.symbol "checked",shown]] := trace
    | throw "expected one checked sequent"
  let .expression [.symbol "read-sequent",context,_] := request | throw "missing caller"
  let v ← readSequent P request
  let visible ← sequent P (MovementParameters.freshNames P.root context) shown
  unless visible.claim = v.claim.val do throw "the returned sequent changed"
  return v

def recheck (input : Atom) : Decode (Verified P) := do
  let (_,v,p) ← submitted P input
  ContextualMovement.check P v.claim p

/-- Check each referenced judgment at its own position before checking
the terminal movement. The graph supplies neither the question nor its
formal parameters or external table rows. -/
def movementRows : MovementParameters.DerivationReader P := fun keys env request basis nodes => do
  let .expression [.symbol "prove",sorts,x,op,y] := request
    | throw "expected a movement request"
  let expected ← MovementParameters.query P env sorts x op y
  let (v,answer) ← graph P keys nodes none [] [] basis
  if v.slot = P.root.judgments.length ∧ v.scope.shape = [] ∧ v.claim = expected then
    return (expected,answer)
  else throw "the final row differs from the requested movement"

/-- The caller and the evidence determine independently the same endpoint
sequent. The selected piece is the one returned by the ordered graph. -/
theorem movement_rows_iff (keys : List Key) (env : MovementParameters.Parameters)
    (sorts x op y : Atom) (basis : MovementParameters.Basis P) (nodes : List Atom)
    (q : Motion.Query P.root) (answer : Piece P) :
    movementRows P keys env (.expression [.symbol "prove",sorts,x,op,y]) basis nodes =
        .ok (q,answer) ↔
      MovementParameters.query P env sorts x op y = .ok q ∧
        ∃ v, graph P keys nodes none [] [] basis = .ok (v,answer) ∧
          v.slot = P.root.judgments.length ∧ v.scope.shape = [] ∧ v.claim = q := by
  simp only [movementRows, bind, Except.bind]
  cases request : MovementParameters.query P env sorts x op y with
  | error => simp
  | ok expected =>
    cases evidence : graph P keys nodes none [] [] basis with
    | error => simp
    | ok pair =>
      rcases pair with ⟨v,body⟩
      simp only [Except.ok.injEq,Prod.mk.injEq]
      split
      · rename_i h
        simp [h.1,h.2.1,h.2.2,pure,Except.pure]
        tauto
      · rename_i h
        simp
        rintro rfl rfl
        exact fun a b c => h ⟨a,b,c⟩

def checkMovement (tables : List Atom) (request evidence : Atom) :
    Decode (MovementParameters.OpenProof P) :=
  MovementParameters.checkWith P (some (movementRows P)) tables request evidence

def deriveHead : Atom → Decode (String × List Atom × List Atom)
  | .expression (.symbol "derive" :: .expression (.symbol name :: args) :: options) =>
    return (name,args,options)
  | .expression (.symbol "derive" :: .symbol name :: args) => return (name,args,[])
  | _ => throw "expected a derivation request"

structure Packet where
  row : Nat
  outputs : Option (List Atom)
  record : Atom

def packets (name : String) : List Atom → Decode (List Packet × List Atom)
  | .expression [.symbol "answer",.symbol label,o,.expression [.symbol "evidence",i]] :: d :: rest =>
    do
    unless name == label do throw "wrong answer label"
    let (ps,tail) ← packets name rest
    return (⟨← natural i,some (← arguments o),d⟩ :: ps,tail)
  | .expression [.symbol "answer",.symbol label,.expression [.symbol "root",i]] :: d :: rest => do
    unless name == label do throw "wrong shared answer label"
    let (ps,tail) ← packets name rest
    return (⟨← natural i,none,d⟩ :: ps,tail)
  | other => return ([],other)

def readAnswer (keys : List Key) (name : String) (fields table : List Atom) (packet : Packet) :
    Decode (Verified P) := do
  let nodes ← SharedReceipt.unpack packet.record
  let (ins,selected) := match fields.getLast? with
    | some (.expression (.symbol "out" :: args)) => (fields.dropLast,some args)
    | _ => (fields,none)
  let (q,evidence) ← match packet.outputs with
    | none => do
      unless packet.row == nodes.length do throw "wrong shared root position"
      let q ← target P keys name (ins ++ selected.getD [])
      pure (q,none)
    | some outs => do
      let q ← expected P keys name ins outs
      if let some ys := selected then
        let wanted ← expected P keys name ins ys
        unless wanted.claim = q.claim do throw "the requested output changed"
      pure (q,some (← ContextualMovement.slice packet.row table))
  let (_,p) ← graph P keys nodes evidence
  ContextualMovement.check P q.claim p

def derive (request : Atom) (trace : List Atom) : Decode (List (Verified P)) := do
  let (name,fields,options) ← deriveHead request
  let keys := MovementParameters.freshNames P.root request
  let (ps,tail) ← packets name trace
  unless !ps.isEmpty && tail.getLast? == some (.expression
      [.symbol "queried",.symbol name,.symbol "answered"]) do throw "missing answered derivation"
  let shared := options.contains (.expression [.symbol "shared"])
  unless ps.all (fun packet => packet.outputs.isNone == shared) do throw "wrong answer format"
  let mut table := tail.dropLast
  if let some (.expression [.symbol "proofs",.symbol label,.symbol state,
      .expression [.symbol "rank",r],.expression [.symbol "count",c]]) := table.getLast? then
    unless label == name && ["pending","complete"].contains state && (← natural c) == ps.length do
      throw "inconsistent prefix size"
    let _ ← natural r
    table := table.dropLast
  if shared && !table.isEmpty then throw "extra evidence after shared derivation"
  ps.mapM (readAnswer P keys name fields table)

universe u
variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem replay_executes {input : Atom} {trace : List Atom} {v : Verified P}
    (ok : replay P input trace = .ok v) :
    (∃ keys submittedView, submitted P input = .ok (keys,submittedView,v.claim,v.lines) ∧
      submittedView.claim = v.claim.val) ∧
    (∃ n, P.code.issue ([],v.claim) n = some v.lines) ∧
    RuleExecution.proves P.system X a prior [] v.claim := by
  unfold replay at ok
  split at ok <;> try contradiction
  obtain ⟨⟨keys,s,w⟩,seen,rest⟩ := SortReadback.bind_ok ok
  dsimp only at rest
  obtain ⟨q,_,done⟩ := SortReadback.bind_ok rest
  split at done <;> try contradiction
  rename_i eq
  have same := ContextualMovement.checked_entry P (q := q.claim) (p := w) done
  have parts := Prod.mk.inj same
  exact ⟨⟨keys,s,seen.trans (congrArg (fun z => Except.ok (keys,s,z)) parts.2),eq.symm.trans parts.1⟩,
    (P.code.issued _ _).mpr v.accepted,(P.executes X a prior [] v.claim).mp ⟨v.lines,v.accepted⟩⟩

#print axioms replay_executes
#print axioms movement_rows_iff

end Mettapedia.Validation.GSLT.ReceiptGraph
