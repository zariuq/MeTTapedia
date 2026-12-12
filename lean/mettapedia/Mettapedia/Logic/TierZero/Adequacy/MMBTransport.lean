module

public import Mettapedia.Languages.MM0.Formats.MMB.Decode
public import Mettapedia.Logic.TierZero.ScopedFlat
public import Mettapedia.Logic.TierZero.ScopedFrames

/-! # Binary MM0 commands on scoped proof graphs

A graph belongs to one source statement, its preceding declarations, mode and
argument state. Each transition checks the instruction at the original program
counter. A heap citation has a second child: the earlier publication of that
slot and its allocation identity. Repeated citations can share this child.
The root contains the complete MMB machine state, including conversion goals,
dummy dependencies, allocation addresses and the proof stack.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MMBTransport

open Mettapedia.Languages.MM0.Formats.MMB
open TierZero.Scoped
abbrev MachineState := Mettapedia.Languages.MM0.Formats.MMB.State
abbrev machineStep := Mettapedia.Languages.MM0.Formats.MMB.step

structure Program where
  tables : Tables
  mode : Mode
  initial : MachineState
  code : List ProofCmd

inductive Fact where
  | checkpoint (pc : Nat) (state : MachineState)
  | slot (index : Nat) (value : Elem)
  deriving DecidableEq

inductive Rule where
  | start
  | publish (pc : Nat) (state : MachineState) (slot : Nat)
  | advance (pc : Nat) (state : MachineState) (instruction : ProofCmd)
  deriving DecidableEq

def readSlots (s : MachineState) : ProofCmd → Option (List Fact)
  | .ref i => do return [.slot i (← s.heap[i]?)]
  | _ => some []

def instanceOf (p : Program) : Rule → Option (List Fact × Fact)
  | .start => some ([],.checkpoint 0 p.initial)
  | .publish pc s i => do
    let e ← s.heap[i]?
    return ([.checkpoint pc s],.slot i e)
  | .advance pc s submitted => do
    let cmd ← p.code[pc]?
    guard (cmd = submitted)
    let s' ← machineStep p.tables p.mode s cmd
    let citations ← readSlots s cmd
    return (.checkpoint pc s :: citations,.checkpoint (pc+1) s')

abbrev theory (p : Program) : Scoped.Theory where
  Decl := Empty
  J := Fact
  Rule := Rule × Fact
  lookupLocal _ _ := none
  instanceAt _ w := do
    let (ps,c) ← instanceOf p w.1
    if c = w.2 then some (ps.map ([],·),c) else none

/-- Independent source semantics: chronological fetch and the original MMB
command transition. It does not mention a Tier-0 certificate or its links. -/
inductive Prefix (p : Program) : Nat → MachineState → Prop where
  | start : Prefix p 0 p.initial
  | next {pc pre cmd post} : Prefix p pc pre → p.code[pc]? = some cmd →
      machineStep p.tables p.mode pre cmd = some post → Prefix p (pc+1) post

def Meaning (p : Program) : Fact → Prop
  | .checkpoint pc s => Prefix p pc s
  | .slot i e => ∃ pc s, Prefix p pc s ∧ s.heap[i]? = some e

private theorem local_sound (p : Program) (r : Rule) {ps c}
    (ok : instanceOf p r = some (ps,c)) (children : ∀ j ∈ ps, Meaning p j) : Meaning p c := by
  cases r with
  | start => cases ok; exact .start
  | publish pc s i =>
    obtain ⟨e,found,h⟩ := Option.bind_eq_some_iff.mp ok
    cases h
    exact ⟨pc,s,children (.checkpoint pc s) (by simp),found⟩
  | advance pc s submitted =>
    obtain ⟨cmd,fetch,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨post,checked,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨refs,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .next (children (.checkpoint pc s) (by simp)) fetch checked

theorem sound (p : Program) {s} (h : Scoped.Derives (theory p) [] s) : Meaning p s.2 := by
  induction h with
  | @imported _ m => simp at m
  | @localAt _ _ _ found => contradiction
  | @applyRule Γ r ps j hit _ ih =>
    obtain ⟨⟨qs,q⟩,ok,h⟩ := Option.bind_eq_some_iff.mp hit
    change (if q = r.2 then some (qs.map ([],·),q) else none) = some (ps,j) at h
    by_cases same : q = r.2
    · subst q
      simp only [ite_true] at h
      cases h
      apply local_sound p r.1 ok
      intro q m
      exact ih ([],q) (List.mem_map.mpr ⟨q,m,rfl⟩)
    · simp [same] at h

private theorem introduce (p : Program) (r : Rule) {ps c}
    (ok : instanceOf p r = some (ps,c)) (children : ∀ j ∈ ps, Scoped.Derives (theory p) [] ([],j)) :
    Scoped.Derives (theory p) [] ([],c) := by
  apply Scoped.Derives.applyRule (r := (r,c)) (ps := ps.map ([],·))
  · simp [theory,ok]
  · intro j m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact children a ma

theorem complete (p : Program) {pc s} (h : Prefix p pc s) :
    Scoped.Derives (theory p) [] ([],.checkpoint pc s) := by
  induction h with
  | start => exact introduce p .start rfl (by simp)
  | @next pc pre cmd post _ fetch checked ih =>
    have go {refs} (reads : readSlots pre cmd = some refs)
        (hs : ∀ j ∈ refs, Scoped.Derives (theory p) [] ([],j)) :
        Scoped.Derives (theory p) [] ([], .checkpoint (pc+1) post) := by
      apply introduce p (.advance pc pre cmd) (ps := .checkpoint pc pre :: refs)
      · simp [instanceOf,fetch,checked,reads]
      · intro j mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact ih
        · exact hs _ m
    cases cmd with
    | ref i =>
      cases found : pre.heap[i]? with
      | none => simp [machineStep,Mettapedia.Languages.MM0.Formats.MMB.step,found] at checked
      | some e =>
        apply go (refs := [.slot i e]) (by simp [readSlots,found])
        intro j m
        obtain rfl := List.mem_singleton.mp m
        exact introduce p (.publish pc pre i) (by simp [instanceOf,found])
          (fun q mq => (List.mem_singleton.mp mq) ▸ ih)
    | _ => exact go rfl (by simp)

theorem graph_iff_prefix (p : Program) (pc : Nat) (s : MachineState) :
    (∃ g root, Scoped.checkGraph (T := theory p) [] g root ([],.checkpoint pc s) = true) ↔ Prefix p pc s :=
  (Scoped.graph_iff (T := theory p) [] ([],.checkpoint pc s)).trans ⟨fun h => sound p h,complete p⟩

private theorem source_append (p : Program) (xs ys : List ProofCmd) (s : MachineState) :
    Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode s (xs ++ ys) =
      (Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode s xs).bind
        (fun t => Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,Mettapedia.Languages.MM0.Formats.MMB.run,bind]
    cases Mettapedia.Languages.MM0.Formats.MMB.step p.tables p.mode s c with
    | none => rfl
    | some t => exact ih t

theorem prefix_iff_run (p : Program) {n : Nat} {s : MachineState} :
    Prefix p n s ↔ n ≤ p.code.length ∧
      Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode p.initial (p.code.take n) = some s := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨Nat.zero_le _,rfl⟩
    | @next pc pre cmd post _ fetch checked ih =>
      obtain ⟨bound,same⟩ := List.getElem?_eq_some_iff.mp fetch
      refine ⟨by omega,?_⟩
      rw [List.take_succ_eq_append_getElem bound, source_append, ih.2]
      simp [Mettapedia.Languages.MM0.Formats.MMB.run,same,checked]
  · rintro ⟨bound,ok⟩
    induction n generalizing s with
    | zero => cases ok; exact .start
    | succ n ih =>
      have lt : n < p.code.length := by omega
      rw [List.take_succ_eq_append_getElem lt,source_append] at ok
      obtain ⟨pre,good,last⟩ := Option.bind_eq_some_iff.mp ok
      exact .next (ih (by omega) good) (List.getElem?_eq_getElem lt)
        (by simpa [Mettapedia.Languages.MM0.Formats.MMB.run] using last)

theorem graph_iff_run (p : Program) (s : MachineState) :
    (∃ g root, Scoped.checkGraph (T := theory p) [] g root ([],.checkpoint p.code.length s) = true) ↔
      Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode p.initial p.code = some s := by
  rw [graph_iff_prefix, prefix_iff_run]; simp

/-- Each row claims a public checkpoint or a precisely addressed saved cell.
The root is a checkpoint, even when it is followed by slot publications. -/
structure Row where
  rule : Rule
  claim : Fact
  parents : List Nat

structure Artifact where
  rows : Array Row
  root : Nat
  result : MachineState

/-- The checkpoint remains the root while later rows record newly saved slots. -/
structure Builder extends Artifact where
  owners : Array Nat

def publishSlots (pc : Nat) (q : Builder) : List Elem → Builder
  | [] => q
  | e :: tail =>
    let row : Row := ⟨.publish pc q.result q.owners.size,.slot q.owners.size e,[q.root]⟩
    publishSlots pc {q with owners := q.owners.push q.rows.size, rows := q.rows.push row} tail

def start (p : Program) : Builder :=
  publishSlots 0 ⟨⟨#[⟨.start,.checkpoint 0 p.initial,[]⟩],0,p.initial⟩,#[]⟩ p.initial.heap

def advance (p : Program) (pc : Nat) (cmd : ProofCmd) (q : Builder) : Option Builder := do
  let parents ← match cmd with
    | .ref i => do pure [q.root,← q.owners[i]?]
    | _ => pure [q.root]
  let next ← machineStep p.tables p.mode q.result cmd
  let row : Row := ⟨.advance pc q.result cmd,.checkpoint (pc+1) next,parents⟩
  let q := {q with rows := q.rows.push row, root := q.rows.size, result := next}
  return publishSlots (pc+1) q (next.heap.drop q.owners.size)

def compileFrom (p : Program) (pc : Nat) (q : Builder) : List ProofCmd → Option Artifact
  | [] => some q.toArtifact
  | cmd :: rest => (advance p pc cmd q).bind fun next => compileFrom p (pc+1) next rest

def compile (p : Program) : Option Artifact := compileFrom p 0 (start p) p.code

/-- Recover actual proof instructions, ignoring only administratively generated
slot publications. The instruction is carried in the witness and checked against
its source address during replay. -/
def readback (a : Artifact) : List ProofCmd :=
  a.rows.toList.filterMap fun row => match row.rule with
    | .advance _ _ cmd => some cmd
    | _ => none

def graph (p : Program) (a : Artifact) : Scoped.Graph (theory p) :=
  a.rows.toList.map fun row => (.applyRule (row.rule,row.claim),[],row.parents.map Kid.node)

def dag (p : Program) (a : Artifact) : Bool :=
  Scoped.checkGraph [] (graph p a) (.node a.root) ([],.checkpoint p.code.length a.result)

def flat (p : Program) (a : Artifact) : Bool :=
  let T := theory p
  let g := graph p a
  let rows := Scoped.Flat.install T (Scoped.Flat.keysOf T g)
  check (P := Scoped.Flat.machine rows) [] (Scoped.Flat.code rows (Scoped.Flat.emit T 0 g))
    (.node a.root) ([],.checkpoint p.code.length a.result)

theorem flat_eq_dag (p : Program) (a : Artifact) : flat p a = dag p a :=
  Scoped.Flat.compiled_check (T := theory p) (graph p a) [] _ _

def citations : List Nat → List (Scoped.Frames.Command (Rule × Fact))
  | [] => [.ret,.ret]
  | i :: is => .enter (.citation i) :: .ret :: citations is

def frameCall (r : Row) : List (Scoped.Frames.Command (Rule × Fact)) :=
  .enter (.inference (.applyRule (r.rule,r.claim))) :: citations r.parents

private theorem cited_ok (p : Program) (cache : List (Scoped.Sequent (theory p))) (indices : List Nat)
    (ps : List (Scoped.Sequent (theory p))) :
    Scoped.Frames.exec cache [ps,[]] (citations indices) = some [] ↔
      discharge (P := presentation (theory p)) (lookup [] cache) ps (indices.map Kid.node) = true := by
  induction indices generalizing ps with
  | nil => cases ps <;> simp [citations,Scoped.Frames.exec,Scoped.Frames.step,discharge]
  | cons i is ih =>
    cases ps with
    | nil => simp [citations,Scoped.Frames.exec,Scoped.Frames.step,discharge]
    | cons hd tl =>
      by_cases good : cache[i]? = some hd
      · simpa [citations,Scoped.Frames.exec,Scoped.Frames.step,Scoped.Frames.premises,
          discharge,presentation,lookup,good] using ih tl
      · simp [citations,Scoped.Frames.exec,Scoped.Frames.step,Scoped.Frames.premises,
          discharge,presentation,lookup,good]

def frameRows (p : Program) (cache : List (Scoped.Sequent (theory p))) : List Row →
    Option (List (Scoped.Sequent (theory p)))
  | [] => some cache
  | r :: rs =>
    if Scoped.Frames.exec (T := theory p) cache [[([],r.claim)]] (frameCall r) = some [] then
      frameRows p (cache ++ [([],r.claim)]) rs
    else none

private theorem frameRows_agree (p : Program) (rows : List Row) (cache : List (Scoped.Sequent (theory p))) :
    frameRows p cache rows = run (P := presentation (theory p)) [] cache
      (rows.map fun row => (.applyRule (row.rule,row.claim),[],row.parents.map Kid.node)) := by
  induction rows generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    cases h : instanceOf p r.rule with
    | none =>
      simp [frameRows,run,frameCall,Scoped.Frames.exec,Scoped.Frames.step,Scoped.Frames.premises,
        theory,presentation,h]
    | some v =>
      obtain ⟨ps,c⟩ := v
      by_cases eq : c = r.claim
      · subst c
        simp only [frameRows,List.map_cons,run,frameCall,Scoped.Frames.exec,Scoped.Frames.step,
          Scoped.Frames.premises,presentation,theory,h,Option.bind_some,Option.map_some,bind, ↓reduceIte]
        simp only [Scoped.under,List.map_map,Function.comp_def,List.nil_append]
        have gates := cited_ok p cache r.parents (ps.map ([],·))
        by_cases f : Scoped.Frames.exec (T := theory p) cache [ps.map ([],·),[]] (citations r.parents) = some []
        · simpa only [f,gates.mp f,↓reduceIte] using ih (cache ++ [([],r.claim)])
        · simp [f,mt gates.mpr f]
      · simp [frameRows,run,frameCall,Scoped.Frames.exec,Scoped.Frames.step,Scoped.Frames.premises,
          theory,presentation,h,eq]

def frames (p : Program) (a : Artifact) : Bool :=
  match frameRows p [] a.rows.toList with
  | none => false
  | some facts => decide (facts[a.root]? = some ([],.checkpoint p.code.length a.result))

theorem frames_eq_dag (p : Program) (a : Artifact) : frames p a = dag p a := by
  unfold frames dag Scoped.checkGraph check graph
  rw [frameRows_agree]
  cases run (P := presentation (theory p)) [] [] _ <;> rfl

theorem accepted_source_run (p : Program) (a : Artifact) (accepted : dag p a = true) :
    Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode p.initial p.code = some a.result :=
  (graph_iff_run p a.result).1 ⟨graph p a,.node a.root,accepted⟩

end Mettapedia.Logic.TierZero.Adequacy.MMBTransport
