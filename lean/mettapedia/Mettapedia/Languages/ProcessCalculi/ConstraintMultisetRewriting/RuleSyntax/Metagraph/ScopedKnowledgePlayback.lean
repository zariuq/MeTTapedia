module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeRuns

/-! # Execute admitted interchanges without converting a solver decline into refusal
The replay takes only event labels. It does not import the source run's
assignments or make up its outcomes. A semantically successful word
completes with its exact labelled observations or stops at an actual
incomplete solver cut, with the original published prefix still available. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
open Mettapedia.OSLF.Binding
open ContextualFamily
open ContextualResidual (Problem)
open ScopedEncoding (Scope)
open ScopedOpening (Ext)
open History (Batch Book facts)
open Cut (Budget)
variable {S : Signature} {V O I : Type} {d : V → MetaArity S} {outer : O → Scope (Ext S d)}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer
local notation "W" => Witness d O
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] [∀ s, DecidableEq (S.Op s)]

structure Cursor (d : V → MetaArity S) (outer : O → Scope (Ext S d)) (I : Type) where
  batches : List (Batch d)
  saved : Book d batches
  roots : ScopedOccurrences.Roots (S:=Ext S d) outer
  history : List (I × Witness d O)

def witness {w : List (Batch d)} {cost : Budget} (x : Publication.Issued outer w cost) : W := ⟨x.entry,x.request,x.reads⟩

variable (ops : I → Event d O) (cost : I → Budget)
def step (s : Cursor d outer I) (i : I) : Except Publication.Stop (Cursor d outer I) :=
  match Publication.attempt s.roots s.saved (ops i).rule (ops i).extract (cost i) with
  | .error why => .error why
  | .ok x => .ok ⟨_,x.book,x.roots,(i,witness x)::s.history⟩

inductive End (I : Type) | complete | stopped (next : I) (why : Publication.Stop) (rest : List I) deriving Repr

def play (s : Cursor d outer I) : List I → Cursor d outer I × End I
  | [] => (s,.complete)
  | i::rest => match step ops cost s i with
    | .error why => (s,.stopped i why rest)
    | .ok next => play next rest

theorem issued_or_unknown (s : Cursor d outer I) (i : I) {w : W} {out : R}
    (valid : Admitted s.roots out (facts s.batches) (ops i) w) :
    (∃ next, step ops cost s i = .ok next ∧ next.roots=out ∧ facts next.batches=Cut.full (facts s.batches) w.request ∧
      next.history=(i,w)::s.history) ∨ step ops cost s i=.error .unresolved := by
  by_cases decided : (Cut.stage s.saved w.request (cost i)).1 ≠ .unknown
  · obtain ⟨x,yes,e,q,rd,roots⟩ := (original_iff s.saved s.roots out (ops i) w (cost i) decided).mpr valid
    left; refine ⟨⟨_,x.book,x.roots,(i,witness x)::s.history⟩,by simp [step,yes],roots,?_,?_⟩
    · change Cut.full (facts s.batches) x.request=_; rw [q]
    · cases w; simp_all [witness]
  · have unknown := not_ne_iff.mp decided
    obtain ⟨a,prepared,actual⟩ := Option.bind_eq_some_iff.mp ((ScopedTransfers.Live.attempt_exact ..).mpr valid.committed)
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp actual
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    right
    simp [step,Publication.attempt,prepared,valid.consulted,Cut.transaction_exact,Cut.onlyIf,unknown]

theorem play_admitted (s : Cursor d outer I) {w : List (I × W)} {out : R} {K : Facts d}
    (valid : Execution ops s.roots (facts s.batches) w out K) :
    let reached := play ops cost s (w.map Prod.fst)
    match reached.2 with
    | .complete => reached.1.roots=out ∧ facts reached.1.batches=K ∧ reached.1.history=w.reverse++s.history
    | .stopped i why rest => why=.unresolved ∧ ∃ prefix_ x suffix_, w=prefix_++(i,x)::suffix_ ∧
      suffix_.map Prod.fst=rest ∧ reached.1.history=prefix_.reverse++s.history := by
  induction w generalizing s with
  | nil => cases valid; exact ⟨rfl,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨i,x⟩ := z
    cases valid with | cons original tail =>
      rcases issued_or_unknown ops cost s i original with ⟨next,issue,data_,facts_,his⟩|unknown
      · rw [← data_,← facts_] at tail
        have more := ih next tail
        simp only [List.map_cons,play,issue]
        cases finish : play ops cost next (zs.map Prod.fst) with
        | mk reached end_ =>
          rw [finish] at more
          cases end_ with
          | complete => exact ⟨more.1,more.2.1,by simpa [his,List.append_assoc] using more.2.2⟩
          | stopped j why rest =>
            obtain ⟨why_,prefix_,hit,suffix_,eq,ids,log⟩ := more
            exact ⟨why_,(i,x)::prefix_,hit,suffix_,by simp [eq],ids,by simpa [his,List.append_assoc] using log⟩
      · simp only [List.map_cons,play,unknown]
        exact ⟨True.intro,[],x,zs,rfl,rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
