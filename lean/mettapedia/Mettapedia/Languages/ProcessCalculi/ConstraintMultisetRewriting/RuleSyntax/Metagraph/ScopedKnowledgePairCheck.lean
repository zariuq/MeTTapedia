module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgePlayback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixSwapCertificate

/-! # Check the adjacent pair on the actual prefix, not its final labels
The incumbent successful A;B word supplies a joint model. Testing B at
entry rules out enabling by A. The original captured assignment and the
request extracted at the two cuts are identified by determinism and stable
reads; the checker does not compare functions or rerun a guest effect. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedOpening (Ext)
open ScopedEncoding (Scope)
open History (Batch Book facts)
open Cut (Budget full)
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {S : Signature} {V O I : Type} {d : V → MetaArity S} {outer : O → Scope (Ext S d)}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer
local notation "W" => Witness d O
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] [∀ s, DecidableEq (S.Op s)]

theorem issued_fires {history : List (Batch d)} (book : Book d history) (r : R) (op : Event d O)
    (cost : Budget) {x : Publication.Issued outer history cost}
    (issued : Publication.attempt r book op.rule op.extract cost=.ok x) :
    Admitted r x.roots (facts history) op (witness x) := by
  obtain ⟨raw,law,_⟩ := Publication.original _ _ _ _ _ issued
  have seen := (Publication.issued_exact r book op.rule op.extract cost x.entry x.request x.reads x.roots).mp
    ⟨x,issued,rfl,rfl,rfl,rfl⟩
  exact ⟨raw,seen.2.1,law⟩

omit [∀ s, DecidableEq (S.Op s)] in
private theorem fixed {r l t : R} {op : Event d O} {a b : W}
    (one : ScopedTransfers.Live.Admitted r l op.rule a.entry)
    (two : ScopedTransfers.Live.Admitted r t op.rule b.entry)
    (read1 : run (ScopedTransfers.Live.observed r) (op.extract a.entry)=⟨some a.request,a.reads⟩)
    (read2 : run (ScopedTransfers.Live.observed r) (op.extract b.entry)=⟨some b.request,b.reads⟩) :
    a=b ∧ l=t := by
  have both := Option.some.inj (((ScopedTransfers.Live.attempt_exact ..).mpr one).symm.trans
    ((ScopedTransfers.Live.attempt_exact ..).mpr two))
  rcases a with ⟨ae,aq,aw⟩; rcases b with ⟨be,bq,bw⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
  have eq := read1.symm.trans read2
  obtain ⟨qr,wr⟩ := Mettapedia.Machines.ReadOnlyQuery.Observation.mk.inj eq
  cases Option.some.inj qr; cases wr; exact ⟨rfl,rfl⟩

variable (ops : I → Event d O) (cost : I → Budget)
def joint {w : List (Batch d)} (book : Book d w) (req : Cut.Request d) (fuel : Budget) : Feasibility :=
  let middle := History.push book (Cut.batch req.matching fuel.matchFuel)
  let result := History.push middle (Cut.batch req.tells fuel.tellFuel)
  feasible (Cut.full (facts w) req) (History.current result).result

theorem joint_sound {w : List (Batch d)} (book : Book d w) (req : Cut.Request d) (fuel : Budget)
    (accepted : joint book req fuel = Feasibility.feasible) : Feasible (Cut.full (facts w) req) :=
  (feasible_sound (Cut.full (facts w) req) _).1 accepted

def pairCheck (s : Cursor d outer I) (i j : I) := match
    Publication.attempt s.roots s.saved (ops i).rule (ops i).extract (cost i),
    Publication.attempt s.roots s.saved (ops j).rule (ops j).extract (cost j) with
  | .ok x,.ok y => compatible (ops i) (ops j) (witness x) (witness y) &&
      (joint x.book y.request (cost j) == Feasibility.feasible)
  | _,_ => false

/-- The extra solve establishes coexistence even when the caller has not
yet executed either ordering. The roots and all original event reads
are the same on the opposite edge. -/
theorem checked_square (s : Cursor d outer I) (i j : I) (ok : pairCheck ops cost s i j=true) :
    ∃ x y l r both, Admitted s.roots l (facts s.batches) (ops i) x ∧ Admitted s.roots r (facts s.batches) (ops j) y ∧
      Admitted l both (full (facts s.batches) x.request) (ops j) y ∧ Admitted r both (full (facts s.batches) y.request) (ops i) x ∧
      Cut.Equivalent (full (full (facts s.batches) x.request) y.request) (full (full (facts s.batches) y.request) x.request) := by
  cases a : Publication.attempt s.roots s.saved (ops i).rule (ops i).extract (cost i) with
  | error why => simp [pairCheck,a] at ok
  | ok x =>
    cases b : Publication.attempt s.roots s.saved (ops j).rule (ops j).extract (cost j) with
    | error why => simp [pairCheck,a,b] at ok
    | ok y =>
      have fa := issued_fires s.saved s.roots (ops i) _ a
      have fb := issued_fires s.saved s.roots (ops j) _ b
      simp only [pairCheck,a,b,Bool.and_eq_true_iff,beq_iff_eq] at ok
      have good := joint_sound x.book y.request (cost j) ok.2
      obtain ⟨both,laterB,laterA,same⟩ := diamond fa fb ok.1 good
      exact ⟨_,_,_,_,both,fa,fb,laterB,laterA,same⟩

/-- Identify the retained pair in an actual source history. -/
theorem pair_sound (s : Cursor d outer I) (i j : I) {l out : R} {x y : W}
    (first : Admitted s.roots l (facts s.batches) (ops i) x)
    (second : Admitted l out (full (facts s.batches) x.request) (ops j) y)
    (ok : pairCheck ops cost s i j=true) (tail : List (I × W)) :
    Swap ops s.roots (facts s.batches) ((i,x)::(j,y)::tail) ((j,y)::(i,x)::tail) := by
  cases a : Publication.attempt s.roots s.saved (ops i).rule (ops i).extract (cost i) with
  | error why => simp [pairCheck,a] at ok
  | ok aa =>
    cases b : Publication.attempt s.roots s.saved (ops j).rule (ops j).extract (cost j) with
    | error why => simp [pairCheck,a,b] at ok
    | ok bb =>
      have fa := issued_fires s.saved s.roots (ops i) _ a
      have fb := issued_fires s.saved s.roots (ops j) _ b
      obtain ⟨rfl,rfl⟩ := fixed (op:=ops i) first.committed fa.committed first.consulted fa.consulted
      have both : compatible (ops i) (ops j) (witness aa) (witness bb)=true :=
        (Bool.and_eq_true_iff.mp (by simpa only [pairCheck,a,b] using ok)).1
      have checks := (Bool.and_eq_true_iff.mp both).imp_left Bool.and_eq_true_iff.mp
      obtain ⟨_,raw,_⟩ := ScopedTransfers.Live.guarded_square fa.committed fb.committed checks.1.1
      have wrote := ((ScopedTransfers.fire_iff ..).mp fa.committed.original).2
      have seen := (ScopedTransfers.Live.decision_stable wrote ((ops j).extract (witness bb).entry)
        (by rw [fb.consulted]; exact checks.1.2)).trans fb.consulted
      obtain ⟨rfl,_⟩ := fixed (op:=ops j) second.committed raw second.consulted seen
      exact .here fb both

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
