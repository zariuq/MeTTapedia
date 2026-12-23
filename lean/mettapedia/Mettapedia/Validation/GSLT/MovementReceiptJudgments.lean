module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.ApplicationFormation
public import Mettapedia.Validation.GSLT.MovementReceiptReplay
public import Mettapedia.GSLT.Compilation.Correctness.IndCompiler
public import Mettapedia.GSLT.Compilation.Correctness.Presentations.ModuleTelescope

/-!
# Judgment derivations with computed parents

Read an ordered derivation together with its evidence references. A
computed node must repeat its exact operands and witness in the evidence
table. A closed nullary inference uses its declared predicate position
and its original inference ordinal. Each parent must already have been
checked in this graph. Repeated references insert repeated calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementReceipt

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open LbnfDecode (Decode)
open Motion (Theory Query Record Ticket)

variable (T : Motion.Theory)

abbrev Result := (q : Query T) × Checked T q

def arguments : Atom → Decode (List Atom)
  | .symbol "arguments" => return []
  | .expression (.symbol "arguments" :: fields) => return fields
  | _ => throw "malformed argument vector"

/-- Read the caller and the returned fields together. The original
telescope checks the split and the dependency of later field types. -/
def assertion (name : String) (inputs outputs : List Atom) : Decode (Query T × List Pattern) := do
  let vs ← values T 0 [] (inputs ++ outputs)
  let ps := vs.map Prod.fst
  let some q := readCall T.entry T.judgments (n := 0) (fun _ => none) ⟨name,ps⟩
    | throw s!"unknown or ill-formed closed judgment {name}"
  let h := (T.judgments.get q.index).header
  unless h.inputs.length == inputs.length && h.outputs.length == outputs.length do
    throw "the input and output positions disagree with the declaration"
  unless forward q.values = vs.map Prod.snd do throw "the field annotations disagree"
  return (⟨0,.nil,[],.judgment q⟩,ps)

def judgment (name : String) : Decode (Query T) := do
  let some q := readCall T.entry T.judgments (n := 0) (fun _ => none) ⟨name,[]⟩
    | throw s!"unknown closed judgment {name}"
  return ⟨0,.nil,[],.judgment q⟩

def inferences : List T.Index :=
  ((List.finRange T.source.sites.length).zip T.source.sites).filterMap fun (i,site) =>
    match site.statement with
    | .inference _ => some i
    | .movement _ => none

/-- Provider obligations inferred from unbound relation calls do
not displace any numbered judgment or the terminal proof mode. -/
def modeSlots : List Nat :=
  T.judgments.zipIdx.filterMap fun (d,i) => if d.header.externalRelation then none else some i

def mode (wire : Nat) : Decode Nat := do
  let slots := modeSlots T
  if wire == slots.length then return T.judgments.length
  let some i := slots[wire]? | throw "unknown native mode"
  return i

/-- Ordinary inferences come first. Computed sites follow in declaration
order, followed by the general movement site. -/
def producer (slot : Nat) :=
  (inferences T).length +
    (T.judgments.take slot).countP (fun d => d.header.observation != .ordinary)

/-- A telescope can arrive as one vector or split at the declared
mode. Neither presentation may move that boundary or change arity. -/
def fieldsAt (slot : Nat) (fields : List Atom) : Decode (List Atom × List Atom) := do
  let some d := T.judgments[slot]? | throw "no such judgment position"
  let (xs,ys) ← match fields with
    | [ins,outs,.expression [.symbol "context"]] => do
      pure (← arguments ins,← arguments outs)
    | [args,.expression [.symbol "context"]] => do
      unless d.header.fields.any (·.name != "") do throw "missing result vector"
      let xs ← arguments args
      pure (xs.take d.header.inputs.length,xs.drop d.header.inputs.length)
    | _ => throw "malformed judgment or unsupported scope"
  unless xs.length == d.header.inputs.length && ys.length == d.header.outputs.length do
    throw "the argument vectors disagree with the declared mode"
  return (xs,ys)

section Reading

/- The same proof graph can feed a call machine or a line reader.
Both recover the original labels, order and scopes here. -/
variable {A : Type} (use : Query T → Ticket T → List A → Decode A)
  (run : Atom → Decode A)

/-- Structural apartness is a local check in the native rule, so it
has no parent number. Reconstruct the missing premise from the actual
substitution. Every other premise consumes one cited proof in order. -/
def orderedParents : List (Query T) → List A → Decode (List A)
  | [],[] => return []
  | [],_::_ => throw "unclaimed parent"
  | q :: qs,ps => do
    if let .apart .. := q.goal then
      let some ticket := Motion.suggest T (Motion.allowance T.entry) (.structural q)
        | throw "the operands are not apart"
      return (← use q ticket []) :: (← orderedParents qs ps)
    let p :: rest := ps | throw "missing parent"
    return p :: (← orderedParents qs rest)

def inferenceAt (label : String) (predicate ordinal : Nat) (fields : List Atom) (children : List A) :
    Decode A := do
  let some i := (inferences T)[ordinal]? | throw "no such inference ordinal"
  let .inference r := (T.original i).statement | throw "movement in inference position"
  unless r.name == label do throw "the evidence label differs from the inference"
  let some j := T.judgments[predicate]? | throw "no such judgment position"
  unless j.header.name == r.conclusion.head do throw "the inference concludes a different judgment"
  unless j.header.observation == .ordinary do throw "a computation cannot be supplied by an inference"
  let (args,results) ← fieldsAt T predicate fields
  let (q,ps) ← assertion T j.header.name args results
  let candidates := (Match.matchArgs r.conclusion.args ps).filterMap fun bs => do
    let fields ← r.arguments.mapM fun a => Match.Bindings.lookup bs a.name
    let actual ← readTelescope T.entry (n := 0) (fun _ => none)
      (T.atIndex i).telescope Fin.elim0 fields
    let ticket ← Motion.issue T (Motion.allowance T.entry) i .nil [] actual
    let goals := (Motion.activate T ticket.citation).obligations.children
    let parents ← (orderedParents T use goals children).toOption
    (use q ticket parents).toOption
  let [row] := candidates | throw "no unique checked application at the claimed inference"
  return row

def prior (rows : List A) : Nat → Decode A
  | 0 => throw "evidence references start at one"
  | i+1 => match rows[i]? with
    | some row => return row
    | none => throw "a parent is missing or refers forward"

def computed (sequent ordinal proof : Atom) : Decode A := do
  let .expression [.symbol "sequent",slot,.expression (.symbol "arguments" :: fields),
      .symbol "arguments",.expression [.symbol "context"]] := sequent
    | throw "unexpected computed sequent or scope"
  unless (← mode T (← natural slot)) = T.judgments.length ∧ (← natural ordinal) = producer T T.judgments.length do
    throw "the computed slot is not the selected one"
  let .expression [.symbol "prove",sorts,x,op,y,_] := proof | throw "missing computation"
  unless fields = [sorts,x,op,y] do throw "the computation changed its sequent"
  run proof

abbrev Named (A : Type) := String → Atom → Atom → Atom → Decode A

def node (rows : List A) (entry evidence : Atom) (named : Option (Named A) := none) :
    Decode (A × List Nat) := do
  let .expression (.symbol "evidence" :: key :: .symbol label ::
      .expression (.symbol "parents" :: refs) :: more) := evidence | throw "malformed evidence row"
  unless (← natural key) = rows.length + 1 do throw "wrong evidence position"
  let indices ← refs.mapM natural
  let parents ← indices.mapM (prior rows)
  match entry with
  | .expression [.symbol "computed",sequent,index,proof] =>
    unless refs.isEmpty && more == [.expression [.symbol "proof",proof]] do
      throw "the computed evidence and derivation differ"
    if let some handleNamed := named then return (← handleNamed label sequent index proof,indices)
    unless label == "prove" do throw "unexpected named computation"
    return (← computed T run sequent index proof,indices)
  | .expression [.symbol "inference",
      .expression (.symbol "sequent" :: slot :: fields),index,.expression [.symbol "fresh",a,b],
      .expression (.symbol "parents" :: links),.expression [.symbol "reads"],
      .expression [.symbol "members"]] =>
    -- An empty interval can start after names allocated by other branches.
    unless (← natural a) < UInt32.size ∧ (← natural b) = 0 do throw "a local name escaped its scope"
    unless links == refs && more.isEmpty do throw "inconsistent inference parents"
    return (← inferenceAt T use label (← mode T (← natural slot)) (← natural index) fields parents,indices)
  | _ => throw "unsupported judgment node or scope"

def graph (nodes evidence : List Atom) (named : Option (Named A) := none) : Decode A := do
  unless nodes.length = evidence.length do throw "missing evidence or unclaimed node"
  let mut rows := []
  let mut used := []
  for (n,item) in nodes.zip evidence do
    let (row,refs) ← node T use run rows n item named
    rows := rows ++ [row]
    used := refs ++ used
  let some result := rows.getLast? | throw "empty derivation"
  unless (List.range (rows.length-1)).all (fun i => used.contains (i+1)) do
    throw "unreachable evidence row"
  return result

def answered (name : String) (trace outputs : List Atom) : Decode A := do
  let .expression [.symbol "answer",.symbol answer,results,
      .expression [.symbol "evidence",id]] ::
    .expression (.symbol "derivation" :: nodes) :: rest := trace
    | throw "expected a single answered derivation"
  unless (← arguments results) == outputs do throw "unexpected output arguments"
  unless answer == name && (← natural id) == nodes.length do throw "wrong answer reference"
  unless rest.getLast? = some (.expression [.symbol "queried",.symbol name,.symbol "answered"]) do
    throw "wrong judgment status"
  graph T use run nodes rest.dropLast

end Reading

/-- A refusal reports the observed answer status. Only a returned
positive judgment can yield a dependent derivation. -/
def answer (name : String) (q : Query T) (trace : List Atom)
    (outputs : List Atom := []) : Decode (Option (Checked T q)) := do
  if trace = [.expression [.symbol "queried",.symbol name,.symbol "refused"]] then return none
  let p ← answered T (cite T) (movement T) name trace outputs
  return some (← verify T q p)

def checkedReply (name : String) (inputs outputs trace : List Atom) : Decode (Result T) := do
  let (q,_) ← assertion T name inputs outputs
  let some r ← answer T name q trace outputs | throw "no positive reply"
  return ⟨q,r⟩

def derive (name : String) (trace : List Atom) : Decode (Option (Result T)) := do
  let q ← judgment T name
  let checked ← answer T name q trace
  return checked.map fun reply => ⟨q,reply⟩

theorem derive_sound {name : String} {trace : List Atom} {r : Result T}
    (seen : derive T name trace = .ok (some r)) :
    judgment T name = .ok r.1 ∧ T.Formed ∧ Motion.TypedDerives T r.1 := by
  unfold derive at seen
  obtain ⟨q,read,next⟩ := SortReadback.bind_ok seen
  obtain ⟨out,_,result⟩ := SortReadback.bind_ok next
  cases out with
  | none => cases result
  | some claim =>
    cases result
    exact ⟨read,claim.sound⟩

def requested (sorts x op y : Atom) : Decode (Query T) := do
  let (a,b) ← ends T 0 [] sorts
  let (_,u) ← endpoint T .nil [] a x
  let (_,v) ← endpoint T .nil [] b y
  match op with
  | .symbol "~>" => return ⟨0,.nil,[],.step u v⟩
  | .symbol "~>*" => return ⟨0,.nil,[],.path u v⟩
  | .symbol "=" =>
    unless a = b do throw "equality requires a single sort"
    return ⟨0,.nil,[],.equation a u.value v.value⟩
  | _ => throw "unknown movement relation"

/-- Read the submitted goal independently of the certificate. -/
def direct (request : Atom) (trace : List Atom) : Decode (Result T) := do
  let .expression [.symbol "prove",sorts,x,op,y] := request | throw "malformed proof request"
  let [witness,.expression [.symbol "proof",.symbol "proved",.expression [.symbol "work",work]]] :=
      trace | throw "expected one proved movement"
  let _ ← natural work
  let q ← requested T sorts x op y
  let p ← movement T (.expression [.symbol "prove",sorts,x,op,y,witness])
  return ⟨q,← verify T q p⟩

private theorem same_record {q : Query T} {p : Block T} {r : Checked T q}
    (ok : verify T q p = .ok r) : p = (q,r.record) := by
  unfold verify at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact Prod.ext (by assumption) rfl

theorem direct_sound {sorts x op y witness work : Atom} {r : Result T}
    (seen : direct T (.expression [.symbol "prove",sorts,x,op,y])
      [witness,.expression [.symbol "proof",.symbol "proved",
      .expression [.symbol "work",work]]] = .ok r) :
    requested T sorts x op y = .ok r.1 ∧
      movement T (.expression [.symbol "prove",sorts,x,op,y,witness]) = .ok (r.1,r.2.record) ∧
      T.Formed ∧ Motion.TypedDerives T r.1 := by
  unfold direct at seen
  obtain ⟨_,_,more⟩ := SortReadback.bind_ok seen
  obtain ⟨q,asked,next⟩ := SortReadback.bind_ok more
  obtain ⟨p,read,last⟩ := SortReadback.bind_ok next
  obtain ⟨v,checked,result⟩ := SortReadback.bind_ok last
  cases result
  exact ⟨asked,read.trans (congrArg Except.ok (same_record T checked)),v.sound⟩

#print axioms derive_sound
#print axioms direct_sound

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

universe u
variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

theorem Checked.runs {q : Query T} (r : Checked T q) :
    ∃ h : Motion.Typed T q,
      RuleExecution.proves (Motion.Consequences.system T) X a prior [] ⟨q,h⟩ := by
  have yes := r.sound.2
  let x : Motion.Consequences.Fact T := ⟨q,((Motion.typed_iff T q).mp yes).1⟩
  exact ⟨x.property,(RuleExecution.closed (Motion.Consequences.system T) X a prior x).mpr
    ((Motion.Consequences.holds_iff T x).mpr yes)⟩

theorem reply_runs {name : String} {inputs outputs trace : List Atom} {r : Result T}
    (seen : checkedReply T name inputs outputs trace = .ok r) :
    (∃ ps, assertion T name inputs outputs = .ok (r.1,ps)) ∧
      ∃ h : Motion.Typed T r.1,
        RuleExecution.proves (Motion.Consequences.system T) X a prior [] ⟨r.1,h⟩ := by
  unfold checkedReply at seen
  obtain ⟨⟨q,ps⟩,read,rest⟩ := SortReadback.bind_ok seen
  obtain ⟨reply,_,last⟩ := SortReadback.bind_ok rest
  cases reply with
  | none => contradiction
  | some v =>
    cases last
    exact ⟨⟨ps,read⟩,Checked.runs T X a prior v⟩

#print axioms Checked.runs
#print axioms reply_runs

open Motion.Consequences (Stage)
open ModuleGrammar (Reader Files)

/-- The selected parse supplies the very same typed rules to the native
receipt checker and the filtered compiler. -/
def install (parser : Reader) (input : Files String) (pick : Option String)
    (p : Reader.Parse) : Decode Stage := do
  match parsed : parser.fileTrees input p with
  | none => throw "the syntax certificate does not describe this input"
  | some docs =>
    let c ← ModuleTelescope.issue docs pick
    return ⟨parser,input,pick,c.theory,by
      have chosen := (Motion.load_iff pick Motion.Binders.advise docs c.theory).mp
        (by rw [Motion.load,c.selected]; rfl)
      exact ⟨docs,(parser.fileTrees_iff input docs).mp ⟨p,parsed⟩,
        chosen.1,Motion.Advice.exactly c.theory⟩,c.formed⟩

/-- Only the caller chooses the request. The output supplies a value and
a witness, both checked against this particular receiving language. -/
def result (request : Atom) (trace : List Atom) : Decode (Result T) := do
  match request with
  | .expression (.symbol "prove" :: _) => direct T request trace
  | .expression (.symbol "derive" :: .symbol label :: inputs) =>
    let .expression [.symbol "answer",.symbol _,outputs,_] :: _ := trace
      | throw "no positive answer"
    checkedReply T label inputs (← arguments outputs) trace
  | _ => throw "expected a direct movement or a judgment with its inputs"

theorem from_files (A : Stage) (r : Result A.theory) :
    ∃ x : A.Judgment, x.val = r.1 ∧ A.FromFiles x ∧
      RuleExecution.proves (Stage.systems.obj A) X a prior [] x := by
  obtain ⟨ok,run⟩ := Checked.runs A.theory X a prior r.2
  let x : A.Judgment := ⟨r.1,ok⟩
  exact ⟨x,rfl,(A.from_files_iff x).mpr
    ((RuleExecution.closed (Stage.systems.obj A) X a prior x).mp run),run⟩

/-- A later representative need not repeat any of the witness's choices. -/
theorem included (D : Mettapedia.CategoryTheory.IndDiagram Stage) (i : D.I)
    (r : Result (D.F.obj i).theory) :
    ∃ x : (D.F.obj i).Judgment, x.val = r.1 ∧ (D.F.obj i).FromFiles x ∧
      Motion.Consequences.Holds D i x ∧
      RuleExecution.proves (Stage.systems.obj (D.F.obj i)) X a prior [] x := by
  obtain ⟨x,same,source,run⟩ := from_files X a prior (D.F.obj i) r
  exact ⟨x,same,source,(Mettapedia.GSLT.InferenceTheory.inclusion
    (Motion.Consequences.outputs D).F i).holds (((D.F.obj i).from_files_iff x).mp source),run⟩

section Lines

open Motion.Consequences (system Fact)
open IndCompiler.Movement (Label read)
open AuthoredMotion

abbrev Line := Fact T × Option (Label T)

/-- Reuse the native tickets in return order. The original replay checks
the control stack. The line checker independently reads the sites and
requires all the cited premises to have been established. -/
def linearize (r : Result T) : Decode (List (Line T)) := do
  let mut q := r.1
  let mut pending : List (Line T) := []
  let mut done_ : List (Line T) := []
  for action in r.2.record do
    match action with
    | .push child => q := child
    | .enter ticket =>
      let some (_,ps) := Native.children T q ticket | throw "the ticket does not apply to this call"
      let line : Line T := (← form T q, some (ticket,← ps.mapM (form T)))
      pending := line :: pending
    | .yield () =>
      let x :: xs := pending | throw "return without a call"
      pending := xs
      done_ := x :: done_
    | .cite .. => throw "a closed replay has no imported results"
    | .pop () | .test => pure ()
  unless pending.isEmpty do throw "unfinished local calls"
  return done_.reverse

def checkLines (hs : List (Fact T)) (q : Fact T) (ls : List (Line T)) :=
  RuleExecution.accepts (system T) (read T) hs q ls

theorem lines_iff (hs : List (Fact T)) (q : Fact T) :
    (∃ ls, checkLines T hs q ls) ↔ RuleExecution.proves (system T) X a prior hs q :=
  RuleExecution.certificate _ X a prior _ (IndCompiler.Movement.presents T) hs q

/-- Each line can also be presented in isolation as an open obligation,
with its immediate inputs made available by the caller. -/
def discharge (line : Line T) : Bool :=
  match line with
  | (_,none) => false
  | (x,some (_,ps)) => checkLines T ps x ((ps.map (·,none)) ++ [line])

def emitted (r : Result T) : Decode (List (Line T)) := do
  let ls ← linearize T r
  let q ← form T r.1
  unless checkLines T [] q ls do throw "the local rule reader rejected a returned call"
  unless ls.all (discharge T) do throw "a local rule failed on its own premises"
  return ls

#print axioms lines_iff

end Lines

#print axioms from_files
#print axioms included

end Mettapedia.Validation.GSLT.MovementReceipt
