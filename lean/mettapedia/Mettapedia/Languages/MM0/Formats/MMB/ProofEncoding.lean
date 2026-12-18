module

public import Mettapedia.Languages.MM0.Formats.MMB.Encode
public import Mettapedia.Languages.MM0.Formats.MMB.Statements
public import Mettapedia.Languages.MM0.Kernel.ProofChecking
public import Std.Data.HashMap.Basic

/-!
# Shared MMB proofs from explicit theorem applications

A proof has one heap. Public arguments occupy the first slots, followed
by the allocations made by the hypotheses and then by the derivation.
Each reference points strictly backwards. Internal bound variables are
allocated at their first use, with the original variable index as key.

An application is shared only when its rule, argument slots and ordered
premise slots agree. Sharing by conclusion would lose dependencies.
A repeated application replaces its tentative operand references with a
single reference. The writer never rolls back a heap allocation.

This fragment has hypotheses and theorem applications. Conversion needs
its own allocation-sensitive instructions and is refused here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding

open Mettapedia.Languages.MM0.Kernel

/-- MMB binary format limit on bound variables (public arguments + proof dummies) per theorem. -/
def maxBoundVars : Nat := 55

/-- True when an error returned by `descriptorsFrom`, `variableSlot`, or `encode` reflects
an MMB binary format limit (which callers must surface as `DECLINE`, never `PRODUCER-ERROR`). -/
def isFormatLimitError (e : String) : Bool :=
  e == "more than 55 bound arguments" ||
  e == "MMB dummy limit" ||
  e == "MMB sort overflow" ||
  e.startsWith "MMB bound-variable limit"

/-- Each dependency is encoded by its rank among earlier bound arguments. -/
def ranks (prior : List Nat) (deps : Finset Nat) : Finset Nat :=
  (Finset.range prior.length).filter fun k => prior.getD k k ∈ deps

def descriptorsFrom (pos : Nat) (prior : List Nat) : Context → Except String (List ExprType)
  | [] => .ok []
  | .bound s :: rest =>
    if s ≥ 128 then .error "MMB sort overflow"
    else if prior.length ≥ 55 then .error "more than 55 bound arguments"
    else (descriptorsFrom (pos+1) (prior ++ [pos]) rest).map (⟨s,true,{prior.length}⟩ :: ·)
  | .regular s deps :: rest =>
    if s ≥ 128 then .error "MMB sort overflow"
    else if deps ⊆ prior.toFinset then
      (descriptorsFrom (pos+1) prior rest).map (⟨s,false,ranks prior deps⟩ :: ·)
    else .error "dependency outside earlier bound arguments"

/-- Preorder for unification, in contrast to postorder on the proof stack. -/
def pattern : Preterm → List UnifyCmd → List UnifyCmd
  | .var i, tail => .ref i :: tail
  | .term i, tail => .term i :: tail
  | .app f x, tail => pattern f (pattern x tail)

def declaration (d : TheoremDecl) : Except String ThmEntry := do
  let args ← descriptorsFrom 0 [] d.arguments
  let hs := d.hypotheses.foldl (fun tail h => .hyp :: pattern h tail) []
  return ⟨args, pattern d.conclusion hs⟩

def splitUnifySpineAux : Preterm → List Preterm → Option (Nat × List Preterm)
  | .term tid, args => some (tid, args)
  | .app f a, args => splitUnifySpineAux f (a :: args)
  | .var _, _ => none

theorem splitUnifySpineAux_sizeOf {p : Preterm} {acc : List Preterm} {tid : Nat} {args : List Preterm}
    (h : splitUnifySpineAux p acc = some (tid, args)) :
    ∀ a ∈ args, sizeOf a < sizeOf p ∨ a ∈ acc := by
  induction p generalizing acc with
  | var _ => cases h
  | term _ =>
      intro a ha; cases h; exact .inr ha
  | app f x ihf _ =>
      intro a ha
      rcases ihf h a ha with h1 | h2
      · exact .inl (by simp only [Preterm.app.sizeOf_spec]; omega)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact .inl (by simp only [Preterm.app.sizeOf_spec]; omega)
        · exact .inr h3

def hashUnifyPretermAux : Preterm → Nat → UInt64 → Nat × UInt64
  | _, 0, acc => (0, mixHash acc 7)
  | .var i, n + 1, acc => (n, mixHash acc (mixHash 1 (hash i)))
  | .term t, n + 1, acc => (n, mixHash acc (mixHash 2 (hash t)))
  | .app fn arg, n + 1, acc =>
      let argB := (n + 1) / 2
      let (remA, hA) := hashUnifyPretermAux arg argB 13
      hashUnifyPretermAux fn (n - argB + remA) (mixHash acc (mixHash 3 hA))

structure UnifyKey where
  h : UInt64
  t : Preterm

instance : BEq UnifyKey where
  beq a b := a.h == b.h && a.t == b.t

instance : Hashable UnifyKey where
  hash k := k.h

def mkUnifyKey (t : Preterm) : UnifyKey :=
  ⟨(hashUnifyPretermAux t 512 17).2, t⟩

def countUnifyShared (t : Preterm) : StateM (Std.HashMap UnifyKey Nat) Unit := do
  match hT : t with
  | .var _ | .term _ => pure ()
  | .app f x =>
      let k := mkUnifyKey t
      let st ← get
      let c := st.getD k 0
      if c ≥ 1 then
        set (st.insert k (c + 1))
      else
        set (st.insert k 1)
        match hEq : splitUnifySpineAux (.app f x) [] with
        | none => pure ()
        | some (_, args) =>
            for hMem : a in args do
              have : sizeOf a < sizeOf (f.app x) := by
                rcases splitUnifySpineAux_sizeOf hEq a hMem with hlt | hnil
                · exact hlt
                · simp at hnil
              countUnifyShared a
termination_by sizeOf t
decreasing_by all_goals exact this

structure UnifyEmitState where
  cmds : Array UnifyCmd := #[]
  nextSlot : Nat
  saved : Std.HashMap UnifyKey Nat := ∅

def emitUnifyShared (counts : Std.HashMap UnifyKey Nat) (t : Preterm) :
    StateM UnifyEmitState Unit := do
  match hT : t with
  | .var i =>
      modify fun st => { st with cmds := st.cmds.push (.ref i) }
  | .term tid =>
      modify fun st => { st with cmds := st.cmds.push (.term tid) }
  | .app f x =>
      let k := mkUnifyKey t
      let st ← get
      if let some slot := st.saved[k]? then
        set { st with cmds := st.cmds.push (.ref slot) }
      else
        match hEq : splitUnifySpineAux (.app f x) [] with
        | none => pure ()
        | some (tid, args) =>
            if counts.getD k 0 ≥ 2 && st.nextSlot < 65000 then
              let slot := st.nextSlot
              set { st with cmds := st.cmds.push (.termSave tid), nextSlot := slot + 1 }
              for hMem : a in args do
                have : sizeOf a < sizeOf (f.app x) := by
                  rcases splitUnifySpineAux_sizeOf hEq a hMem with hlt | hnil
                  · exact hlt
                  · simp at hnil
                emitUnifyShared counts a
              modify fun st' => { st' with saved := st'.saved.insert k slot }
            else
              set { st with cmds := st.cmds.push (.term tid) }
              for hMem : a in args do
                have : sizeOf a < sizeOf (f.app x) := by
                  rcases splitUnifySpineAux_sizeOf hEq a hMem with hlt | hnil
                  · exact hlt
                  · simp at hnil
                emitUnifyShared counts a
termination_by sizeOf t
decreasing_by all_goals exact this

/-- Compact theorem-table declaration encoder sharing repeated compound subterms across
the conclusion and all hypotheses via `UTermSave` / `URef` (within MMB's `UNIFY_HEAP_SIZE = 65536`). -/
def declarationShared (d : TheoremDecl) : Except String ThmEntry := do
  let args ← descriptorsFrom 0 [] d.arguments
  let hypsRev := d.hypotheses.reverse
  let runCount : StateM (Std.HashMap UnifyKey Nat) Unit := do
    countUnifyShared d.conclusion
    for h in hypsRev do
      countUnifyShared h
  let counts := (runCount.run (∅ : Std.HashMap UnifyKey Nat)).2
  let runEmit : StateM UnifyEmitState Unit := do
    emitUnifyShared counts d.conclusion
    for h in hypsRev do
      modify fun s => { s with cmds := s.cmds.push .hyp }
      emitUnifyShared counts h
  let st := (runEmit.run { nextSlot := d.arguments.length }).2
  return ⟨args, st.cmds.toList⟩

/-- Slots are addresses in this declaration only. List order and multiplicity
matter for both parts of a theorem application. -/
inductive Key where
  | dummy (variableIndex : Nat)
  | term (symbol : Nat) (args : List Nat)
  | proof (rule : Nat) (args parents : List Nat)
  deriving BEq, Hashable

structure Output where
  code : Array ProofCmd := #[]
  slots : Std.HashMap Key Nat := {}
  next : Nat
  bound : Nat
  hypotheses : Array Nat := #[]
  applications : Nat := 0
  shared : Nat := 0

abbrev Emit := StateT Output (Except String)

def reference (i : Nat) : Emit Nat := do
  if i ≥ (← get).next then throw "forward MMB reference"
  modify fun s => {s with code := s.code.push (.ref i)}
  return i

def save (key : Key) (c : ProofCmd) : Emit Nat := do
  let i := (← get).next
  modify fun s => {s with next := i + 1, code := s.code.push c, slots := s.slots.insert key i}
  return i

structure Mark where
  offset : Nat
  next : Nat

def mark : Emit Mark := do return ⟨(← get).code.size,(← get).next⟩

/-- On a hit, all operands must themselves have been references. -/
def reuse (start : Mark) (slot : Nat) : Emit Nat := do
  unless (← get).next = start.next do throw "sharing would discard a heap allocation"
  modify fun s => {s with code := s.code.shrink start.offset}
  reference slot

def variableSlot (publicCount : Nat) (dummies : Array Nat) (i : Nat) : Emit Nat := do
  if i < publicCount then return ← reference i
  if let some k := (← get).slots[Key.dummy i]? then return ← reference k
  let some sort := dummies[i - publicCount]? | throw "variable outside the proof context"
  if sort ≥ 128 || (← get).bound ≥ 55 then throw "MMB dummy limit"
  modify fun s => {s with bound := s.bound + 1}
  save (.dummy i) (.dummy sort)

def internTerm (start : Mark) (f : Nat) (args : List Nat) : Emit Nat := do
  let key := Key.term f args
  if let some k := (← get).slots[key]? then reuse start k
  else save key (.termSave f)

mutual
def expression (publicCount : Nat) (dummies : Array Nat) : Preterm → Emit Nat
  | .var i => variableSlot publicCount dummies i
  | .term f => do internTerm (← mark) f []
  | .app f x => do
    let start ← mark
    let (head,args) ← operands publicCount dummies f
    let arg ← expression publicCount dummies x
    internTerm start head (arg :: args)
termination_by structural t => t

/-- Arguments reach the stack from left to right. Keys keep them in reverse
order so extending the spine takes constant time. -/
def operands (publicCount : Nat) (dummies : Array Nat) : Preterm → Emit (Nat × List Nat)
  | .var _ => throw "MMB application with variable head"
  | .term f => pure (f,[])
  | .app f x => do
    let (head,args) ← operands publicCount dummies f
    let arg ← expression publicCount dummies x
    return (head,arg :: args)
termination_by structural t => t
end

structure Input where
  premises : TheoremSignature
  publicCount : Nat
  dummies : Array Nat

mutual
/-- Each theorem consumes the proofs of its hypotheses, the instantiating
terms, then the instantiated conclusion. -/
def witness (input : Input) : ProofWitness → Emit Nat
  | .hyp i => do
    let some k := (← get).hypotheses[i]? | throw "MMB hypothesis index out of range"
    reference k
  | .conversion .. => throw "conversion requires an explicit conversion program"
  | .theoremApp rule args children => do
    let some decl := input.premises rule | throw "unknown MMB theorem"
    unless args.length = decl.arguments.length && children.length = decl.hypotheses.length do
      throw "wrong theorem arity"
    let start ← mark
    let ps ← witnesses input children
    let as ← args.mapM (expression input.publicCount input.dummies)
    let key := Key.proof rule as ps
    if let some k := (← get).slots[key]? then
      modify fun s => {s with shared := s.shared + 1}
      reuse start k
    else
      let some result := decl.conclusion.substitute (Substitution.ofList args)
        | throw "theorem substitution failed"
      let _ ← expression input.publicCount input.dummies result
      modify fun s => {s with applications := s.applications + 1}
      save key (.thmSave rule)
termination_by structural p => p

def witnesses (input : Input) : List ProofWitness → Emit (List Nat)
  | [] => pure []
  | p :: ps => do
    let k ← witness input p
    return k :: (← witnesses input ps)
termination_by structural ps => ps
end

def emit (input : Input) (hs : List Preterm) (p : ProofWitness) : Emit Unit := do
  for h in hs do
    let _ ← expression input.publicCount #[] h
    modify fun s => {s with code := s.code.push .hyp, hypotheses := s.hypotheses.push s.next,
                             next := s.next + 1}
  let _ ← witness input p

structure Encoded where
  entry : ThmEntry
  proof : List ProofCmd
  applications : Nat
  shared : Nat
  heapSize : Nat
  boundCount : Nat

/-- Produce a candidate. Acceptance requires checking the MMB against the
independently fixed statements, including any external premise licenses. -/
def encode (rules : TheoremSignature) (statement : TheoremDecl)
    (dummies : Array Nat) (p : ProofWitness) : Except String Encoded := do
  let entry ← declaration statement
  let n := entry.args.length
  let (_,out) ← (emit ⟨rules,n,dummies⟩ statement.hypotheses p).run
    {next := n, bound := entry.args.countP (·.bound)}
  return ⟨entry,out.code.toList,out.applications,out.shared,out.next,out.bound⟩

/-- A proof stream in declaration order. Retain the public table and bytes,
so each theorem's command list and proof heap can be dropped immediately.
Absolute offsets are fixed once the last entry is known. -/
structure Builder where
  base : Tables
  publicEntries : Array ThmEntry
  body : ByteArray

def Builder.start (base : Tables) (source : List Decode.DecodedStatement) :
    Except String Builder := do
  return ⟨base, #[], ← Encode.statements base source⟩

def Builder.push (b : Builder) (r : Encoded) : Except String Builder := do
  let packet ← Encode.statement .theoremDecl false true r.proof
  return ⟨b.base, b.publicEntries.push r.entry, b.body ++ packet⟩

/-- Append a verified local helper theorem (`CMD_STMT_LOCAL_THM = 0x0E`).
It occupies a theorem table slot for citation by later theorems in the same file
without appearing in the public `.mm0` specification. -/
def Builder.pushLocal (b : Builder) (r : Encoded) : Except String Builder := do
  let packet ← Encode.statement .theoremDecl true true r.proof
  return ⟨b.base, b.publicEntries.push r.entry, b.body ++ packet⟩

def Builder.finish (b : Builder) : Except String ByteArray := do
  let tables := {b.base with thms := b.base.thms ++ b.publicEntries.toList}
  return Encode.finish (← Encode.header tables) b.body

/-! ## Independent replay

A later public theorem must stand on its own over the fixed library.
Earlier declarations in the input are available through the explicitly
licensed world hypotheses. Numbering an earlier proof in the same file
must not silently add an inference rule to the library.
-/

/-- Include strictness, freeness, purity and provability in the comparison. -/
def matchesSorts (T : Theory) (sorts : List SortInfo) : Bool :=
  sorts.zipIdx.all fun (s,i) => T.sortSignature i == some s

/-- Check the signature against the decoded definition-free library. -/
def matchesLibrary (T : Theory) (base : Tables) : Bool :=
  matchesSorts T base.sorts &&
  T.sorts.all (fun s => decide (s.1 < base.sorts.length)) &&
  T.terms.all (fun (i, d) => Statements.arityOf base.terms i == some d.arguments.length) &&
  base.terms.zipIdx.all (fun (t, i) =>
    t.value.isNone &&
    match Statements.termDecl base.terms t with
    | some (d, none) => T.termSignature i == some d
    | _ => false) &&
  base.thms.zipIdx.all (fun (t, i) =>
    match Statements.theoremDecl base.terms t with
    | some d => T.theoremSignature i == some d
    | none => false)

/-- Both theorem opcodes can cite the library. Neither may cite another
public proof, even when an ordinary file checker permits the citation. -/
def withinLibrary (n : Nat) : ProofCmd → Bool
  | .thm i | .thmSave i => decide (i < n)
  | _ => true

def matchesPublic (n : Nat) (terms : List TermEntry) :
    List ThmEntry → List Statement → List TheoremDecl → Bool
  | [], [], [] => true
  | e :: es, s :: ss, d :: ds =>
    s.kind == .theoremDecl && s.proof.all (withinLibrary n) &&
      Statements.theoremDecl terms e == some d && matchesPublic n terms es ss ds
  | _, _, _ => false

/-- Theorem opcodes may cite only indices marked `true` in `allowed`
(the fixed library `< n` and earlier local helper theorems, never public theorems). -/
def withinAllowed (allowed : Array Bool) : ProofCmd → Bool
  | .thm i | .thmSave i => allowed.getD i false
  | _ => true

/-- Match the post-library theorem stream against the theorem table and expected public claims.
Local helper theorems (`isLocal = true`, `.theoremDecl`) must decode cleanly and are added to
`allowed` after checking; public theorems (`isLocal = false`, `.theoremDecl`) must match the
next expected public claim and are never added to `allowed`. Any non-theorem statement is refused. -/
def matchesPostLibrary (allowed : Array Bool) (terms : List TermEntry) :
    List ThmEntry → List Decode.DecodedStatement → List TheoremDecl → Bool
  | [], [], [] => true
  | e :: es, s :: ss, ds =>
      if s.statement.kind != .theoremDecl then false
      else if !s.statement.proof.all (withinAllowed allowed) then false
      else if s.isLocal then
        (Statements.theoremDecl terms e).isSome &&
          matchesPostLibrary (allowed.push true) terms es ss ds
      else
        match ds with
        | [] => false
        | d :: ds' =>
            Statements.theoremDecl terms e == some d &&
              matchesPostLibrary (allowed.push false) terms es ss ds'
  | _, _, _ => false

/-- Check the library boundary, interleaved local helper theorems, ordered public claims,
and the MMB machine run. Each proof runs once, even when there are many theorems. -/
def verifyExport (T : Theory) (n : Nat) (t : Tables) (src : List Decode.DecodedStatement)
    (expected : List TheoremDecl) : Bool :=
  let libSrc := src.takeWhile (fun s => !s.isLocal && s.statement.kind != .theoremDecl)
  let postSrc := src.drop libSrc.length
  let lib := Decode.proofStatements libSrc
  let prog := Decode.proofStatements src
  (lib.countP fun s => s.kind == .sort) == t.sorts.length &&
    (lib.countP fun s => s.kind == .term) == t.terms.length &&
    (lib.countP fun s => s.kind == .axiomDecl || s.kind == .theoremDecl) == n &&
    matchesLibrary T {t with thms := t.thms.take n} &&
    matchesPostLibrary (Array.replicate n true) t.terms (t.thms.drop n) postSrc expected &&
    verify t prog

/-- Replay an export against the fixed library and the independently
computed list of public claims. Retain the decoded declarations for
subsequent checks of the world hypotheses. -/
def readExport? (T : Theory) (n : Nat) (file : ByteArray) (expected : List TheoremDecl) :
    Option (Tables × List Decode.DecodedStatement) := do
  let (tables, program) ← Decode.file file
  if verifyExport T n tables program expected then some (tables, program) else none

end Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding
