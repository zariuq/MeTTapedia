module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferInterchange
public import Mettapedia.Machines.ReadOnlyQuery

/-! # Current demand and writer for scoped transfers
Queries are finite read-only programs. A permission can read a typed part
at an indirect address and distinguish a missing part. The writer is asked
about the actual assignment for this firing. The returned ordered decision
words are retained separately; ignoring their interleaving is an observer
choice, not a change to the guest's schedule. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Live
open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (Scope)
open Mettapedia.Machines.ReadOnlyQuery hiding Program
open Publication (Address separated)
variable {S : Signature} {V O : Type} {d : V → MetaArity S}
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] {outer : O → Scope (ScopedRuleUse.Ext S d)}
local instance : DecidableEq (ScopedRuleUse.Ext S d).Srt := inferInstanceAs (DecidableEq S.Srt)

abbrev Key (S : Signature) (O : Type) := Address O × Scope S
abbrev Reply (S : Signature) := Option (Sigma fun h : Scope S => ScopedAddress.At h)
abbrev Q (S : Signature) (O A : Type) := Mettapedia.Machines.ReadOnlyQuery.Program (Key S O) (Reply S) A
abbrev Trace (S : Signature) (O : Type) := Reads (Key S O) (Reply S)

def observed (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer)
    (k : Key (ScopedRuleUse.Ext S d) O) : Reply (ScopedRuleUse.Ext S d) :=
  (ScopedOccurrences.read r k.1 k.2).map (fun v => ⟨k.2,v⟩)

structure Rule (S : Signature) {V : Type} (d : V → MetaArity S) (O : Type) where
  request : Request S d O
  demand : Q (ScopedRuleUse.Ext S d) O Bool
  writer : Assignment d d → Q (ScopedRuleUse.Ext S d) O Bool

structure Entry (S : Signature) {V : Type} (d : V → MetaArity S) (O : Type) where
  answer : Assignment d d
  demandReads : Trace (ScopedRuleUse.Ext S d) O
  writerReads : Trace (ScopedRuleUse.Ext S d) O

/-- Demand precedes evaluation of the capture thunk. The writer is always
asked in the reached state about the actual returned assignment. -/
def prepareWith (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (rule : Rule S d O)
    (solve : Unit → Option (Assignment d d)) := do
  let gate := run (observed r) rule.demand
  if !gate.answer then none else
    let a ← solve ()
    let authority := run (observed r) (rule.writer a)
    if !authority.answer then none else
      return (⟨a,gate.reads,authority.reads⟩ : Entry S d O)

def prepare (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (rule : Rule S d O) :=
  prepareWith r rule (fun _ => capture r rule.request)

def publish (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (rule : Rule S d O)
    (e : Entry S d O) := (install r rule.request e.answer).map (fun next => (e,next))

def attempt (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (rule : Rule S d O) :=
  (prepare r rule).bind (publish r rule)

structure Allowed (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (rule : Rule S d O)
    (e : Entry S d O) : Prop where
  demand : run (observed r) rule.demand = ⟨true,e.demandReads⟩
  writer : run (observed r) (rule.writer e.answer) = ⟨true,e.writerReads⟩
  capture : ScopedTransfers.capture r rule.request = some e.answer

omit [DecidableEq O] in
theorem prepare_exact (r : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (rule : Rule S d O) (e : Entry S d O) :
    prepare r rule = some e ↔ Allowed r rule e := by
  constructor
  · intro yes
    cases gate : run (observed r) rule.demand with
    | mk enabled reads =>
      cases enabled with
      | false => simp [prepare,prepareWith,gate] at yes
      | true =>
        cases ca : capture r rule.request with
        | none => simp [prepare,prepareWith,gate,ca] at yes
        | some a =>
          cases auth : run (observed r) (rule.writer a) with
          | mk approved uses =>
            cases approved with
            | false => simp [prepare,prepareWith,gate,ca,auth] at yes
            | true =>
              obtain rfl : Entry.mk a reads uses=e := by simpa [prepare,prepareWith,gate,ca,auth] using yes
              exact ⟨gate,auth,ca⟩
  · intro p
    rcases e with ⟨a,rd,wr⟩
    have allow : run (observed r) (rule.writer a) = ⟨true,wr⟩ := p.writer
    have ca : capture r rule.request = some a := p.capture
    simp [prepare,prepareWith,p.demand,ca,allow]

structure Admitted (r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer)
    (rule : Rule S d O) (e : Entry S d O) : Prop where
  demand : run (observed r) rule.demand = ⟨true,e.demandReads⟩
  writer : run (observed r) (rule.writer e.answer) = ⟨true,e.writerReads⟩
  original : fire r rule.request = some (e.answer,next)

theorem attempt_exact (r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer) (rule : Rule S d O) (e : Entry S d O) :
    attempt r rule = some (e,next) ↔ Admitted r next rule e := by
  constructor
  · intro yes
    obtain ⟨entry,p,put⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨out,w,eq⟩ := Option.map_eq_some_iff.mp put
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have ok := (prepare_exact ..).mp p
    exact ⟨ok.demand,ok.writer,(fire_iff ..).mpr ⟨ok.capture,w⟩⟩
  · intro real
    obtain ⟨ac,place⟩ := (fire_iff ..).mp real.original
    have ok := (prepare_exact ..).mpr (show Allowed r rule e from ⟨real.demand,real.writer,ac⟩)
    simp [attempt,publish,ok,place]

def safeReads (a : Address O) (word : Trace (ScopedRuleUse.Ext S d) O) : Bool :=
  word.all fun x => separated a x.1.1

omit [DecidableEq V] in
theorem after_edit {r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer}
    {at_ : Address O} {h : Scope (ScopedRuleUse.Ext S d)} {v : ScopedAddress.At h}
    (done_ : ScopedOccurrences.write r at_ h v = some next)
    {A : Type} (test : Q (ScopedRuleUse.Ext S d) O A)
    (apart : safeReads at_ (run (observed r) test).reads = true) :
    run (observed next) test = run (observed r) test := by
  apply run_eq_of_agrees
  intro item mem
  have far := List.all_eq_true.mp apart item mem
  have equal := ScopedOccurrences.read_after (k:=item.1.2) far done_
  exact (congrArg (Option.map (fun v => (⟨item.1.2,v⟩ : Sigma (fun h => ScopedAddress.At h)))) equal).trans
    (run_agrees _ test item mem)

omit [DecidableEq V] in
theorem decision_stable {r next : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer}
    {rule : Request S d O} {a : Assignment d d} (done_ : install r rule a = some next)
    {A : Type} (test : Q (ScopedRuleUse.Ext S d) O A)
    (apart : safeReads rule.dest (run (observed r) test).reads = true) :
    run (observed next) test = run (observed r) test := after_edit done_ test apart

def compatible (a b : Rule S d O) (x y : Entry S d O) :=
  independent a.request b.request &&
  safeReads a.request.dest (y.demandReads++y.writerReads) &&
  safeReads b.request.dest (x.demandReads++x.writerReads)

private theorem retain {r left right : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer}
    {a b : Rule S d O} {x y : Entry S d O} (l : Admitted r left a x) (second : Admitted r right b y)
    (apart : safeReads a.request.dest (y.demandReads++y.writerReads) = true) :
    run (observed left) b.demand = ⟨true,y.demandReads⟩ ∧
    run (observed left) (b.writer y.answer) = ⟨true,y.writerReads⟩ := by
  have done_ := ((fire_iff ..).mp l.original).2
  obtain ⟨g,w⟩ := Bool.and_eq_true_iff.mp (by simpa only [safeReads,List.all_append] using apart)
  apply And.intro
  · exact (decision_stable done_ b.demand (by rw [second.demand]; exact g)).trans second.demand
  · exact (decision_stable done_ (b.writer y.answer) (by rw [second.writer]; exact w)).trans second.writer

theorem guarded_square {r left right : ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer}
    {a b : Rule S d O} {x y : Entry S d O} (l : Admitted r left a x) (rr : Admitted r right b y)
    (ok : compatible a b x y=true) :
    ∃ common, Admitted left common b y ∧ Admitted right common a x := by
  obtain ⟨⟨parts,keepB⟩,keepA⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨out,secondB,secondA⟩ := square parts l.original rr.original
  obtain ⟨dB,wB⟩ := retain l rr keepB
  obtain ⟨dA,wA⟩ := retain rr l keepA
  exact ⟨out,⟨dB,wB,secondB⟩,⟨dA,wA,secondA⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Live
