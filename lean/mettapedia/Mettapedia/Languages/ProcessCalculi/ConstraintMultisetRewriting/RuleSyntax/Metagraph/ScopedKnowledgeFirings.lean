module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeInterchange

/-! # A guarded diamond with both addressed writes and live constraints
Disjoint data writes are insufficient. Preserve the actual reads used to
extract matching constraints, tells and checks, and require a common
solution of both requests. The two equivalent final theories need not be
identical lists or yield equal work at finite solver budgets. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedOpening (Ext)
open ScopedEncoding (Scope)
open ScopedTransfers.Live (Entry Trace observed)
open Mettapedia.Machines.ReadOnlyQuery (run)
open History (Batch Book facts)
open Cut (Request Budget Licensed full)
variable {S : Signature} {V O : Type} {d : V → MetaArity S} {outer : O → Scope (Ext S d)}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S d) outer
structure Event (d : V → MetaArity S) (O : Type) where
  rule : ScopedTransfers.Live.Rule S d O
  extract : Publication.Extract d O
structure Witness (d : V → MetaArity S) (O : Type) where
  entry : Entry S d O
  request : Request d
  reads : Trace (Ext S d) O

variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]
structure Admitted (r next : R) (K : Facts d) (op : Event d O) (w : Witness d O) : Prop where
  committed : ScopedTransfers.Live.Admitted r next op.rule w.entry
  consulted : run (observed r) (op.extract w.entry)=⟨some w.request,w.reads⟩
  authorized : Licensed K w.request

def compatible (a b : Event d O) (x y : Witness d O) :=
  ScopedTransfers.Live.compatible a.rule b.rule x.entry y.entry &&
  ScopedTransfers.Live.safeReads a.rule.request.dest y.reads && ScopedTransfers.Live.safeReads b.rule.request.dest x.reads

theorem diamond {r l t : R} {K : Facts d} {a b : Event d O} {x y : Witness d O}
    (left : Admitted r l K a x) (right : Admitted r t K b y) (ok : compatible a b x y=true)
    (joint : Feasible (full (full K x.request) y.request)) :
    ∃ common, Admitted l common (full K x.request) b y ∧ Admitted t common (full K y.request) a x ∧
      Cut.Equivalent (full (full K x.request) y.request) (full (full K y.request) x.request) := by
  obtain ⟨⟨base,ab⟩,ba⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨common,laterB,laterA⟩ := ScopedTransfers.Live.guarded_square left.committed right.committed base
  obtain ⟨kb,ka,endpoints⟩ := Cut.diamond K x.request y.request left.authorized right.authorized joint
  have afterA := ((ScopedTransfers.fire_iff ..).mp left.committed.original).2
  have afterB := ((ScopedTransfers.fire_iff ..).mp right.committed.original).2
  refine ⟨common,⟨laterB,?_,kb⟩,⟨laterA,?_,ka⟩,endpoints⟩
  · exact (ScopedTransfers.Live.decision_stable afterA (b.extract y.entry) (by rw [right.consulted]; exact ab)).trans right.consulted
  · exact (ScopedTransfers.Live.decision_stable afterB (a.extract x.entry) (by rw [left.consulted]; exact ba)).trans left.consulted

variable [∀ s, DecidableEq (S.Op s)]
theorem original_iff {history : List (Batch d)} (book : Book d history) (r next : R)
    (op : Event d O) (w : Witness d O) (cost : Budget) (decided : (Cut.stage book w.request cost).1 ≠ .unknown) :
    (∃ i, Publication.attempt r book op.rule op.extract cost=.ok i ∧ i.entry=w.entry ∧
      i.request=w.request ∧ i.reads=w.reads ∧ i.roots=next) ↔ Admitted r next (facts history) op w := by
  rw [Publication.issued_exact,ScopedTransfers.Live.attempt_exact,Cut.exact_of_decided (Cut.stage_valid ..) decided]
  exact ⟨fun ⟨data_,seen,law⟩ => ⟨data_,seen,law⟩,fun step => ⟨step.committed,step.consulted,step.authorized⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
