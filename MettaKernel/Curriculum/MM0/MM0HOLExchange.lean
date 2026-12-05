import Mettapedia.Logic.TierZero.Adequacy.MM0HOLEquality
import Mettapedia.Logic.TierZero.Adequacy.MMBTransport
import Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay
import Mettapedia.Languages.MM0.Formats.MMB.Statements

/-! Translate the checked shared equality fragment, retaining MMB theorem
uses as addresses in the resulting HOL receipts. The reverse translation
compiles checked HOL assumptions, reflexivity and transitivity into native
MMB instructions. The MM0 specification remains independently supplied. -/
set_option autoImplicit false
open Mettapedia.Languages
open MM0.Formats.MMB MM0.Kernel OpenTheory HOLLight
open Mettapedia.Logic.TierZero.Adequacy.MM0HOLEquality
open Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport

private def require {α : Type} (msg : String) : Option α → IO α
  | none => throw (IO.userError msg)
  | some a => pure a

private def objectAt (s : MM0.Formats.MMB.State) (index : Nat) : Option Obj := do
  let a ← s.store[index]?
  guard (a.type.sort == 1)
  match a.node with
  | .app 0 [] => some .point
  | .var 0 => some .x
  | .var 1 => some .y
  | .var 2 => some .z
  | _ => none

private def eqAt (s : MM0.Formats.MMB.State) (pos : Nat) : Option Equation := do
  let a ← s.store[pos]?
  guard (a.type.sort == 0)
  let .app 1 [l,r] := a.node | none
  return ⟨← objectAt s l,← objectAt s r⟩

private structure Line where
  equation : Equation
  receipt : ProofExecution.Receipt
  usedAxioms : Finset Nat
  usedHyps : Finset Equation

private structure Evidence where
  stack : List (Option Nat) := []
  heap : Array (Option Nat)
  lines : Array Line := #[]

private def publish (s : Evidence) (e : Equation) (q : InferenceRequest) (parents : List Nat)
    (origin : ProofExecution.Origin) (axioms : Finset Nat) (hyps : Finset Equation) : Option Evidence := do
  let expected := Theorem.emptyResult (hyps.image holImage) (holImage e)
  let th ← q.check
  guard (th == expected)
  let r : ProofExecution.Receipt := ⟨th,.inference q,parents,origin⟩
  return {s with lines := s.lines.push ⟨e,r,axioms,hyps⟩}

private def trace (tables : Tables) (theoremId : Nat) (init : MM0.Formats.MMB.State)
    (cmds : List ProofCmd) : Option (List Line × Nat × List Equation) := do
  let mut st := init
  let mut ev : Evidence := {heap := Array.replicate init.heap.length none}
  let mut hyps := #[]
  for (cmd,pc) in cmds.zipIdx do
    let after ← step tables .assertion st cmd
    let pos := ev.lines.size
    let origin := (s!"mm0.equality.{theoremId}",pc)
    match cmd with
    | .term t | .termSave t =>
      let decl ← tables.terms[t]?
      ev := {ev with stack := none :: ev.stack.drop decl.args.length}
      if cmd == .termSave t then ev := {ev with heap := ev.heap.push none}
    | .ref i =>
      let parent ← ev.heap[i]?
      let actual ← st.heap[i]?
      match actual, parent with
      | .expr _, none | .proof _, some _ => ev := {ev with stack := parent :: ev.stack}
      | _,_ => failure
    | .save =>
      let k ← ev.stack.head?
      ev := {ev with heap := ev.heap.push k}
    | .hyp =>
      let .expr index :: _ := st.stack | failure
      let e ← eqAt st index
      ev ← publish ev e (.assume (holImage e)) [] origin ∅ {e}
      ev := {ev with stack := ev.stack.drop 1,heap := ev.heap.push (some pos)}
      hyps := hyps.push e
    | .thm t | .thmSave t =>
      let decl ← tables.thms[t]?
      let shape ← Statements.theoremDecl tables.terms decl
      let (goal, rest) ← st.popExpr
      let (args,_) ← rest.popExprs decl.args.length
      let e ← eqAt st goal
      let marks := ev.stack.drop (1 + decl.args.length)
      let ks ← ((marks.take shape.hypotheses.length).reverse).mapM id
      match t,args,ks with
      | 0,[a],[] =>
        guard (shape == reflDecl)
        let obj ← objectAt st a
        ev ← publish ev e (.refl (holObject obj)) [] origin {0} ∅
      | 1,[_,_,_],[l,r] =>
        guard (shape == transDecl)
        let left ← ev.lines[l]?
        let right ← ev.lines[r]?
        ev ← publish ev e (.trans left.receipt.conclusion right.receipt.conclusion) [l,r] origin
          (insert 1 (left.usedAxioms ∪ right.usedAxioms)) (left.usedHyps ∪ right.usedHyps)
      | _,_,_ => failure
      ev := {ev with stack := some pos :: marks.drop shape.hypotheses.length}
      if cmd == .thmSave t then ev := {ev with heap := ev.heap.push (some pos)}
    | _ => failure
    guard (ev.heap.size == after.heap.length && ev.stack.length == after.stack.length)
    st := after
  let [some root] := ev.stack | none
  return (ev.lines.toList,root,hyps.toList)

private def objects := [Obj.point,Obj.x,Obj.y,Obj.z]
private def eqOf? (c : CanonicalTerm) :=
  (objects.flatMap fun obj => objects.map (Equation.mk obj)).find? (fun e => (holImage e).same c)

private structure Compiler where
  code : Array ProofCmd := #[]
  next : Nat := 0
  objects : List (Obj × Nat) := []
  equations : List (Equation × Nat) := []
  proofs : List (Nat × Nat) := []
  hypotheses : List (Equation × Nat) := []

private def emit (st : Compiler) (c : ProofCmd) := {st with code := st.code.push c}

private def objectCode (st : Compiler) (a : Obj) : Option Compiler :=
  match st.objects.lookup a with
  | some i => some (emit st (.ref i))
  | none => if a = .point then some {emit st (.termSave 0) with
      next := st.next+1,objects := (a,st.next)::st.objects} else none

private def eqCode (st : Compiler) (e : Equation) : Option Compiler := do
  if let some i := st.equations.lookup e then return emit st (.ref i)
  let added ← (objectCode st e.left).bind (objectCode · e.right)
  return {emit added (.termSave 1) with next := added.next+1,equations := (e,added.next)::added.equations}

private def buildProof (rs : Array ProofExecution.Receipt) : Nat → Nat → Compiler → Option Compiler
  | 0,_,_ => none
  | depth+1,i,st => do
    if let some j := st.proofs.lookup i then return emit st (.ref j)
    let r ← rs[i]?
    let e ← eqOf? r.conclusion.sequent.concl
    let (t,st) ← match r.witness,r.parents with
    | .inference (.assume _),[] =>
      let j ← st.hypotheses.lookup e
      pure (none,emit st (.ref j))
    | .inference (.refl _),[] => do
      guard (e.left == e.right)
      pure (some 0,← objectCode st e.left)
    | .inference (.trans _ _),[l,k] => do
      guard (l < i && k < i)
      let a ← eqOf? (← rs[l]?).conclusion.sequent.concl
      let b ← eqOf? (← rs[k]?).conclusion.sequent.concl
      guard (a.left == e.left && a.right == b.left && b.right == e.right)
      let children ← (buildProof rs depth l st).bind (buildProof rs depth k)
      let args ← [a.left,a.right,b.right].foldlM objectCode children
      pure (some 1,args)
    | _,_ => none
    match t with
    | none => pure st
    | some t => do
      let st ← eqCode st e
      return {emit st (.thmSave t) with next := st.next+1,proofs := (i,st.next)::st.proofs}

private def recoverProof? (arity : Nat) (hyps : List Equation) (claim : Theorem)
    (cert : ProofSystem.Certificate) : Option (Array ProofCmd) := do
  guard ((ProofSystem.checker emptyAxiomPolicy).check claim cert)
  guard (arity ≤ 3)
  let mut st : Compiler := ⟨#[],arity,([Obj.x,.y,.z].take arity).zipIdx,[],[],[]⟩
  for h in hyps do
    st ← eqCode st h
    st := {emit st .hyp with next := st.next+1,hypotheses := (h,st.next)::st.hypotheses}
  return (← buildProof cert.1.toArray (cert.2+1) cert.2 st).code

private def wire (cmd : ProofCmd) : Option (List UInt8) := do
  let (op,arg) ← match cmd with
    | .termSave i => some (0x11,i)
    | .ref i => some (0x12,i)
    | .thmSave i => some (0x15,i)
    | .hyp => some (0x16,0)
    | _ => none
  if arg == 0 then return [op]
  if arg ≥ 2^32 then none else
    let (tag,n) := if arg < 256 then (64,1) else if arg < 65536 then (128,2) else (192,4)
    return (op+tag) :: (List.range n).map fun i => ((arg / 256^i) % 256).toUInt8

unsafe def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected equality file and output directory")
  let (tables,statements) ← require "invalid MMB" (Decode.file (← IO.FS.readBinFile input))
  unless verify tables (Decode.proofStatements statements) do throw (IO.userError "unlicensed MMB")
  unless tables.terms.length == 2 && tables.sorts.length == 2 do throw (IO.userError "unexpected signature")
  for i in [0,1] do
    let t ← require "missing term" tables.terms[i]?
    let (d,body) ← require "invalid term" (Statements.termDecl tables.terms t)
    unless signature i == some d && body.isNone do throw (IO.userError "different equality signature")
  let mut seen : Tables := ⟨[],[],[]⟩
  let dest : System.FilePath := output
  for event in statements do
    match event.statement.kind with
    | .sort => seen := {seen with sorts := tables.sorts.take (seen.sorts.length+1)}
    | .term => seen := {seen with terms := tables.terms.take (seen.terms.length+1)}
    | .axiomDecl | .theoremDecl =>
      let i := seen.thms.length
      let d ← require "assertion declaration" tables.thms[i]?
      if i < 2 then
        let actual ← require "axiom shape" (Statements.theoremDecl seen.terms d)
        unless event.statement.kind == .axiomDecl && actual == (if i == 0 then reflDecl else transDecl) do
          throw (IO.userError "equality interface requires its declared axioms")
      else
        unless event.statement.kind == .theoremDecl do throw (IO.userError "unexpected imported axiom")
        let init ← require "arguments" (loadArgs seen.sorts d.args)
        let (lines,k,hyps) ← require "outside the shared equality fragment" (trace seen i init event.statement.proof)
        let root ← require "missing root" lines[k]?
        let rs := lines.map (·.receipt)
        let p := emptyAxiomPolicy
        if let [l,r] := root.receipt.parents then
          if l != r then
            let swapped := rs.mapIdx fun j v => if j == k then {v with parents := [r,l]} else v
            if (ProofSystem.checker p).check root.receipt.conclusion (swapped,k) then
              throw (IO.userError "swapped transitivity parents accepted")
        let g := graph p rs
        let origins := rs.map (·.origin)
        let rootId := Mettapedia.Logic.TierZero.Kid.node k
        let keys := Mettapedia.Logic.TierZero.Scoped.Flat.keysOf (theory p) g
        let tape := Mettapedia.Logic.TierZero.Scoped.Flat.emit (theory p) 0 g
        let dag ← require "HOL DAG refused" (fromDAG? p g origins rootId root.receipt.conclusion)
        let flat ← require "HOL flat refused" (fromFlat? p keys tape origins rootId root.receipt.conclusion)
        let script ← require "HOL frames refused" (toFrames? p (rs,k) root.receipt.conclusion)
        let frames ← require "HOL frame recovery refused" (fromFrames? p script (fun j => ("frames",j)) root.receipt.conclusion)
        for (backend,cert) in [("dag",dag),("flat",flat),("frames",frames)] do
          let label := s!"mm0.equality.{i}"
          let bytes ← IO.ofExcept (fixedSignatureHOLR p root.receipt.conclusion cert
            "29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a" [] [] .installed (some label))
          IO.FS.writeBinFile (dest / s!"{i}.{backend}.holr") bytes
          let code ← require "cannot return HOL proof to MMB" (recoverProof? d.args.length hyps root.receipt.conclusion cert)
          unless checkAssertion seen d code.toList false do throw (IO.userError "MMB rejected the returned HOL proof")
          let encoded ← require "unencodable proof command" (code.toList.mapM wire)
          IO.FS.writeBinFile (dest / s!"{i}.{backend}.commands") ⟨(encoded.flatten ++ [0]).toArray⟩
        IO.println s!"assertion {i}: source axiom occurrences use {[0,1].filter (fun a => decide (a ∈ root.usedAxioms))}; ordered HOL parents {rs.map (·.parents)}; {root.usedHyps.card} hypotheses, {root.receipt.conclusion.axioms.card} HOL axioms"
      seen := {seen with thms := seen.thms ++ [d]}
