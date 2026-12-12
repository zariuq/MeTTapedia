module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHistory
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundLiveDispatcher

/-! # Reusing a selected rule body is separate from performing a fresh lookup
A cached body is admissible at its own address when the site is still
selected, readable, and contains that body. A genuine fresh dispatch
reads the new body instead. Both paths still check the data premises,
capture interpretation and write authority at commit. A disjoint edit
establishes only the code-read half of this test. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PinnedRuleUse
open Publication RulePositions RuleDomains RuleData GroundLiveDispatcher LiveRuleDispatch RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := Interchange.Ground.structuralEq
variable {C O Obj : Type} [DecidableEq C] [DecidableEq O]

def current (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (sites : List (Address C))
    (p : Address C × Clause Obj) :=
  decide (p.1 ∈ sites) && access p.1 && decide (bank.read p.1 = some ((clause frames).write p.2))

theorem current_exact (frames : Codec Obj) (bank : Store C) (access : Address C → Bool) (sites : List (Address C))
    (p : Address C × Clause Obj) :
    current frames bank access sites p = true ↔ p ∈ entries frames bank access sites := by
  obtain ⟨a,c⟩ := p; rw [entries_exact]; simp [current,and_assoc]

theorem code_survives {frames : Codec Obj} {s t : Store C} {edits : List (Write C)}
    {grants : Write C → Bool} (commit : Batch grants s edits t) (p : Address C × Clause Obj)
    {access newAccess : Address C → Bool} {sites newSites : List (Address C)}
    (auth : access p.1 = newAccess p.1) (listed : p.1 ∈ sites ↔ p.1 ∈ newSites)
    (apart : ∀ e ∈ edits, separated e.address p.1 = true) :
    current frames s access sites p = current frames t newAccess newSites p := by
  apply Bool.eq_iff_iff.mpr; simp only [current,Bool.and_eq_true,decide_eq_true_eq,listed,auth,read_batch commit p.1 apart]

def commit? (ctx : RuleHistory.Context Unit O C) (s : State T O) (which : Address C × Clause Unit) (r : Request O) :=
  if current ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s) which then
    issueClause? (ctx.policy s) (ctx.symbols s) (ctx.writes s) s which.2 r
  else none

theorem commit_exact (ctx : RuleHistory.Context Unit O C) (s t : State T O) (p : Address C × Clause Unit) :
    (∃ r, commit? ctx s p r = some t) ↔ RuleHistory.Selected (E := GroundRuleAdmission.Ext) ground ctx s p t := by
  unfold RuleHistory.Selected
  cases h : current ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s) p with
  | false =>
    have absent : p ∉ entries ctx.frames (ctx.repository s) (ctx.authority s) (ctx.sites s) :=
      fun x => by rw [(current_exact ..).mpr x] at h; contradiction
    simp [commit?,h,absent]
  | true =>
    have listed := (current_exact ..).mp h
    simpa [commit?,h,listed] using GroundLiveDispatcher.clause_exact (ctx.policy s) (ctx.symbols s) (ctx.writes s) s t p.2

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PinnedRuleUse
