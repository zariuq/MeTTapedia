module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCaptureReuse
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeFirings
public import Mettapedia.GSLT.Dynamics.LiveRoutes

/-!
# Reviewed translations as live, higher-order Transform firings

Compile evidence requirements into the existing writer program, after
the original permission test. The additional tests are themselves
read-only programs, not a second store or a new kind of reduction.
An occurrence can denote a grant, a mapping version or a particular
observation. The policy may inspect the captured assignment. A declined
publication is not a judgment of falsity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reviewed

open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (Scope)
open Mettapedia.GSLT.Dynamics.LiveRoutes
open Mettapedia.Machines.ReadOnlyQuery (run run_bind)
open Live (Q observed)

variable {Key Value P : Type}

def testAll (query : P → Mettapedia.Machines.ReadOnlyQuery.Program Key Value Bool) : List P → Mettapedia.Machines.ReadOnlyQuery.Program Key Value Bool
  | [] => .pure true
  | p :: ps => Mettapedia.Machines.ReadOnlyQuery.bind (query p)
    fun valid => if valid then testAll query ps else .pure false

theorem testAll_iff (query : P → Mettapedia.Machines.ReadOnlyQuery.Program Key Value Bool) (ps : List P)
    (store : Key → Value) :
    (run store (testAll query ps)).answer = true ↔ ∀ p ∈ ps, (run store (query p)).answer = true := by
  induction ps with
  | nil => simp [testAll,run]
  | cons p ps ih =>
    rw [testAll,run_bind]
    cases h : (run store (query p)).answer <;> simp [h,run,ih]

variable {S : Signature} {V O : Type} {d : V → MetaArity S}
  {outer : O → Scope (ScopedRuleUse.Ext S d)}
  {I : Type} {View : I → Type} {N : Network View P}
  {a b : Sigma View}

local notation "R" => ScopedOccurrences.Roots (S := ScopedRuleUse.Ext S d) outer

structure Review (d : V → MetaArity S) (O : Type) (N : Network View P) (a b : Sigma View) where
  route : Assignment d d → N.Path a b
  test : Assignment d d → P → Q (ScopedRuleUse.Ext S d) O Bool

variable [LinearOrder P] (policy : Review d O N a b) (rule : Live.Rule S d O)

def compile : Live.Rule S d O where
  request := rule.request
  demand := rule.demand
  writer x := Mettapedia.Machines.ReadOnlyQuery.bind (rule.writer x) fun base =>
    if base then testAll (policy.test x) ((N.uses (policy.route x)).sort)
    else .pure false

variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]

def current (r : R) (x : Assignment d d) : Set P :=
  {p | (run (observed r) (policy.test x p)).answer = true}

omit [DecidableEq O] [DecidableEq V] in
theorem writer_iff (r : R) (x : Assignment d d) :
    (run (observed r) ((compile policy rule).writer x)).answer = true ↔
      (run (observed r) (rule.writer x)).answer = true ∧
      N.Traversable (current policy r x) (policy.route x) := by
  rw [Network.traversal]
  unfold compile
  simp only [run_bind]
  cases base : (run (observed r) (rule.writer x)).answer
  · simp [run]
  · simp only [↓reduceIte, testAll_iff, Finset.mem_sort, true_and]
    exact ⟨fun h _ p => h _ p, fun h _ m => h m⟩

/-- Independent source semantics: the original scoped transfer, with
no change to its assignment or to its destination, plus a valid route. -/
def Approved (r next : R) (x : Assignment d d) :=
  (∃ e, Live.Admitted r next rule e ∧ e.answer = x) ∧
    N.Traversable (current policy r x) (policy.route x)

theorem admission (r next : R) (x : Assignment d d) :
    (∃ e, Live.Admitted r next (compile policy rule) e ∧ e.answer = x) ↔
      Approved policy rule r next x := by
  constructor
  · rintro ⟨e,ok,rfl⟩
    obtain ⟨old,approved⟩ := (writer_iff policy rule r e.answer).mp
      (by rw [ok.writer])
    refine ⟨⟨⟨e.answer,e.demandReads,(run (observed r) (rule.writer e.answer)).reads⟩,
      ⟨ok.demand,?_,ok.original⟩,rfl⟩,approved⟩
    exact (by rw [← old])
  · rintro ⟨⟨e,ok,rfl⟩,approved⟩
    have passed := (writer_iff policy rule r e.answer).mpr
      ⟨by rw [ok.writer],approved⟩
    refine ⟨⟨e.answer,e.demandReads,(run (observed r) ((compile policy rule).writer e.answer)).reads⟩,
      ⟨ok.demand,?_,ok.original⟩,rfl⟩
    exact (by rw [← passed])

/-- The extra checks need no new matching semantics. This is both
forward realization and reflection of the actual assignment and store. -/
theorem attempt_iff (r next : R) (x : Assignment d d) :
    (∃ e, Live.attempt r (compile policy rule) = some (e,next) ∧ e.answer = x) ↔
      Approved policy rule r next x := by
  simp only [Live.attempt_exact, admission]

theorem reuse_iff {old now : R} (saved : Reuse.Saved old rule.request)
    (log : Reuse.Trail old now) (next : R) (x : Assignment d d) :
    (∃ e, Reuse.use? now (compile policy rule) saved log = some (e,next) ∧ e.answer = x) ↔
      Approved policy rule now next x := by
  erw [Reuse.exact_reuse (compile policy rule) saved log, attempt_iff]

/-- On competing transfers it is the read set of the *compiled*
policies that matters. The extra review must survive the other edit. -/
theorem interchange (policy' : Review d O N a b) (rule' : Live.Rule S d O)
    {r l t : R} {x y : Live.Entry S d O}
    (left : Live.attempt r (compile policy rule) = some (x,l))
    (right : Live.attempt r (compile policy' rule') = some (y,t))
    (safe : Live.compatible (compile policy rule) (compile policy' rule') x y = true) :
    ∃ common, Approved policy' rule' l common y.answer ∧ Approved policy rule t common x.answer := by
  obtain ⟨common,laterR,laterL⟩ := Live.guarded_square
    ((Live.attempt_exact ..).mp left) ((Live.attempt_exact ..).mp right) safe
  exact ⟨common,(admission ..).mp ⟨_,laterR,rfl⟩,(admission ..).mp ⟨_,laterL,rfl⟩⟩

section Knowledge

open LiveKnowledge

variable [∀ s, DecidableEq (S.Op s)]
  (factsOf : Assignment d d → Q (ScopedRuleUse.Ext S d) O (Option (Cut.Request d)))

/-- The guarded source asks about the chosen assignment, not about
the physical representation of the writer's trace. -/
def issuedEvent : Firings.Event d O :=
  ⟨compile policy rule, fun e => factsOf e.answer⟩

theorem guarded_iff {w : List (History.Batch d)} (book : History.Book d w)
    (r next : R) (x : Assignment d d) (req : Cut.Request d)
    (reads : Live.Trace (ScopedRuleUse.Ext S d) O) (cost : Cut.Budget)
    (decided : (Cut.stage book req cost).1 ≠ .unknown) :
    (∃ i, LiveKnowledge.Publication.attempt r book (compile policy rule)
        (fun e => factsOf e.answer) cost = .ok i ∧ i.entry.answer = x ∧
        i.request = req ∧ i.reads = reads ∧ i.roots = next) ↔
      Approved policy rule r next x ∧ run (observed r) (factsOf x) = ⟨some req, reads⟩ ∧
        Cut.Licensed (History.facts w) req := by
  let op := issuedEvent policy rule factsOf
  rw [← admission]
  constructor
  · rintro ⟨i,ok,rfl,rfl,rfl,rfl⟩
    have fired := (Firings.original_iff book r i.roots op
      ⟨i.entry,i.request,i.reads⟩ cost decided).mp ⟨i,ok,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨i.entry,fired.committed,rfl⟩,fired.consulted,fired.authorized⟩
  · rintro ⟨⟨e,ok,rfl⟩,read,valid⟩
    obtain ⟨i,h,he,g,u,v⟩ := (Firings.original_iff book r next op
      ⟨e,req,reads⟩ cost decided).mpr ⟨ok,read,valid⟩
    exact ⟨i,h,congrArg Live.Entry.answer he,g,u,v⟩

/-- Once preparation and extraction have succeeded, an unresolved
logical request stops with its own status. It is not a guard denial,
a publication error, or evidence that there is no possible proof. -/
theorem unresolved {w : List (History.Batch d)} (book : History.Book d w)
    (r : R) (cost : Cut.Budget) {e : Live.Entry S d O} {req : Cut.Request d}
    {trace : Live.Trace (ScopedRuleUse.Ext S d) O}
    (prepared : Live.prepare r (compile policy rule) = some e)
    (seen : run (observed r) (factsOf e.answer) = ⟨some req,trace⟩)
    (openCase : (Cut.stage book req cost).1 = .unknown) :
    LiveKnowledge.Publication.attempt r book (compile policy rule)
      (fun result => factsOf result.answer) cost = .error .unresolved := by
  simp [LiveKnowledge.Publication.attempt, prepared, seen, Cut.transaction_exact, openCase, Cut.onlyIf]

end Knowledge
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reviewed
