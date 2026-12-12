module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeStage
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferRunPublication

/-! # Publish an original addressed firing together with its live knowledge
Read the constraint request from the original match and the reached store.
A solver decline is neither guest refusal nor permission. A stopped
attempt publishes no replacement and no matching/tell batch. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Publication
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Ext)
open ScopedEncoding (Scope)
open ScopedTransfers.Live (Q Key Trace Reply observed Rule Entry)
open Mettapedia.Machines.ReadOnlyQuery (run)
open History (Batch Book facts)
open Cut (Request Budget stage)
variable {S : Signature} {V O : Type} {d : V → MetaArity S} {outer : O → Scope (Ext S d)}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer

def asObservation (v : Sigma fun h : Scope (Ext S d) => ScopedAddress.At h) : Observation S d := ⟨v.1.1,v.1.2,v.2⟩

/-- Missing is different from finding two unequal terms. The two
coordinates remain in the read word in their actual demand order. -/
def compareParts (a b : Key (Ext S d) O) : Q (Ext S d) O (Option (Query d)) :=
  .read a fun first => match first with
    | none => .pure none
    | some x => .read b fun second => .pure (second.map fun y => (asObservation x,asObservation y))

abbrev Extract (d : V → MetaArity S) (O : Type) := Entry S d O → Q (Ext S d) O (Option (Request d))
inductive Stop | matchDenied | missingPart | guard | conflict | unresolved | publication deriving DecidableEq, Repr

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq V] [DecidableEq O]
structure Issued (outer : O → Scope (Ext S d)) (w : List (Batch d)) (cost : Budget) where
  entry : Entry S d O
  request : Request d
  reads : Trace (Ext S d) O
  roots : ScopedOccurrences.Roots (S:=Ext S d) outer
  book : Book d (Cut.appended request cost w)

def attempt {w : List (Batch d)} (r : R) (book : Book d w) (rule : ScopedTransfers.Live.Rule S d O)
    (extract : Extract d O) (cost : Budget) : Except Stop (Issued outer w cost) := do
  let some e := ScopedTransfers.Live.prepare r rule | .error .matchDenied
  let seen := run (observed r) (extract e)
  let some req := seen.answer | .error .missingPart
  match Cut.transaction book req cost with
  | .stopped .conflict => .error .conflict
  | .stopped .refuse => .error .guard
  | .stopped _ => .error .unresolved
  | .ready saved =>
    let some (_,next) := ScopedTransfers.Live.publish r rule e | .error .publication
    return ⟨e,req,seen.reads,next,saved⟩

theorem issued_exact {w : List (Batch d)} (r : R) (book : Book d w) (rule : ScopedTransfers.Live.Rule S d O)
    (extract : Extract d O) (cost : Budget) (e : Entry S d O) (req : Request d)
    (uses : Trace (Ext S d) O) (next : R) :
    (∃ i, attempt r book rule extract cost = .ok i ∧ i.entry=e ∧ i.request=req ∧ i.reads=uses ∧ i.roots=next) ↔
      ScopedTransfers.Live.attempt r rule=some (e,next) ∧ run (observed r) (extract e)=⟨some req,uses⟩ ∧
        (stage book req cost).1=.allow := by
  constructor
  · rintro ⟨i,ok,rfl,rfl,rfl,rfl⟩
    unfold attempt at ok
    cases p : ScopedTransfers.Live.prepare r rule with
    | none => simp [p] at ok
    | some a =>
      cases seen : run (observed r) (extract a) with
      | mk reply trace =>
        cases reply with
        | none => simp [p,seen] at ok
        | some req =>
          cases g : (stage book req cost).1 <;> simp [p,seen,Cut.transaction_exact,Cut.onlyIf,g] at ok
          cases installed : ScopedTransfers.install r rule.request a.answer with
          | none => simp [ScopedTransfers.Live.publish,installed] at ok
          | some out =>
            simp [ScopedTransfers.Live.publish,installed] at ok
            obtain rfl := Except.ok.inj ok
            exact ⟨by simp [ScopedTransfers.Live.attempt,ScopedTransfers.Live.publish,p,installed],seen,g⟩
  · rintro ⟨raw,seen,g⟩
    obtain ⟨a,prepared,put⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨out,installed,eq⟩ := Option.map_eq_some_iff.mp put
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨⟨a,req,uses,out,(stage book req cost).2⟩,?_,rfl,rfl,rfl,rfl⟩
    simp [attempt,prepared,seen,Cut.transaction_exact,Cut.onlyIf,g,ScopedTransfers.Live.publish,installed]; rfl

theorem original {w : List (Batch d)} (r : R) (book : Book d w) (rule : ScopedTransfers.Live.Rule S d O)
    (extract : Extract d O) (cost : Budget) {i : Issued outer w cost}
    (issued : attempt r book rule extract cost = .ok i) :
    ScopedTransfers.Live.Admitted r i.roots rule i.entry ∧ Cut.Licensed (facts w) i.request ∧
      facts (Cut.appended i.request cost w) = Cut.full (facts w) i.request := by
  obtain ⟨raw,_,auth⟩ := (issued_exact r book rule extract cost i.entry i.request i.reads i.roots).mp ⟨i,issued,rfl,rfl,rfl,rfl⟩
  exact ⟨(ScopedTransfers.Live.attempt_exact ..).mp raw,(Cut.stage_valid ..).1 auth,rfl⟩

/-- The witness is for the original physical read/take/make, not a second
execution to rediscover its bindings. The contextual constraints stay in
their own declaration frame, not in the ground storage witness. -/
theorem physical {w : List (Batch d)} (r : R) (book : Book d w) (rule : ScopedTransfers.Live.Rule S d O)
    (extract : Extract d O) (cost : Budget) {i : Issued outer w cost}
    (issued : attempt r book rule extract cost=.ok i)
    (hc : Presentation.Intrinsic.HeadPresentation (Ext S d)) (st : Metagraph.Publication.Store O)
    (k : ScopedTransfers.Physical.Knowledge) (present_ : ScopedTransfers.Physical.Represents hc r st)
    (model : ScopedTransfers.Physical.Model k) :
    Cut.Licensed (facts w) i.request ∧ ∃ updated k',
      ScopedTransfers.Physical.Literal hc rule.request i.entry st updated k k' ∧
      ScopedTransfers.Physical.Represents hc i.roots updated ∧ ScopedTransfers.Physical.Model k' := by
  obtain ⟨raw,knowledge,_⟩ := original _ _ _ _ _ issued
  exact ⟨knowledge,ScopedTransfers.Physical.one hc rule present_ model raw⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Publication
