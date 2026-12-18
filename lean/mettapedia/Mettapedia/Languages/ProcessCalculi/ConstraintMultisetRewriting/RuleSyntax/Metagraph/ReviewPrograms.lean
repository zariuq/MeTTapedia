module

public import Mettapedia.GSLT.Memo.PositiveReads
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedTransfer

/-!
# Programming the review of a scoped transfer

A review can itself run an adaptive decision program. Compile the decision
into a list of sufficient positive observations only after checking that
this preserves the verdict. Otherwise execute the original adaptive tests.
The criterion concerns all token stocks. A particular store may represent
a smaller class. Costs and physical traces are not part of this equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reviewed.Programs

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.GSLT.Memo PositiveReads
open Mettapedia.GSLT.Dynamics.SupportProfiles

section Queries

variable {P Key Value : Type} (ask : P → Mettapedia.Machines.ReadOnlyQuery.Program Key Value Bool)
  (c : Calls P Bool Bool) (store : Key → Value)

/-- A decision may ask the same question more than once. -/
def direct : Calls P Bool Bool → Mettapedia.Machines.ReadOnlyQuery.Program Key Value Bool
  | .pure b => .pure b
  | .call k next => Mettapedia.Machines.ReadOnlyQuery.bind (ask k) fun b => direct (next b)

def available : Set P := {p | (run store (ask p)).answer = true}

theorem direct_exact :
    (run store (direct ask c)).answer = true ↔ passes id c (available ask store) := by
  induction c with
  | pure => exact Iff.rfl
  | call k next ih =>
    have reply : answers (available ask store) k = (run store (ask k)).answer := by
      cases h : (run store (ask k)).answer
      · exact no.mpr (by simp [available,h])
      · exact yes.mpr h
    rw [direct,run_bind]
    simp only [passes, Calls.run, reply] at ih ⊢
    exact ih _

variable [LinearOrder P]

def menu :=
  let paths := candidates id c
  let valid := basis id paths
  (paths.filter fun s => decide (s ∈ valid)).eraseDups

def alternatives : List (Finset P) → Mettapedia.Machines.ReadOnlyQuery.Program Key Value Bool
  | [] => .pure false
  | s :: more => Mettapedia.Machines.ReadOnlyQuery.bind (testAll ask s.sort)
      fun ok => if ok then .pure true else alternatives more

theorem alternatives_exact (ss : List (Finset P)) :
    (run store (alternatives ask ss)).answer = true ↔
      ∃ s ∈ ss, (s : Set P) ⊆ available ask store := by
  induction ss with
  | nil => simp [alternatives,run]
  | cons s more ih =>
    have eq : (run store (testAll ask s.sort)).answer = true ↔ (s : Set P) ⊆ available ask store := by
      rw [testAll_iff]
      simp only [Finset.mem_sort]
      exact ⟨fun h _ m => h _ m,fun h _ m => h m⟩
    rw [alternatives,run_bind]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← eq]
    cases h : (run store (testAll ask s.sort)).answer <;> simp [run,ih]

/-- Retain first occurrence order between incomparable explanations.
This is a plan for testing existence, not for returning occurrences. -/
def plan := if (conflicts id c).isEmpty then alternatives ask (menu c) else direct ask c

theorem exact_plan :
    (run store (plan ask c)).answer = true ↔ passes id c (available ask store) := by
  unfold plan
  split
  · rename_i h
    have clean := (check_exact id c).mp (List.isEmpty_iff.mp h)
    rw [alternatives_exact, ← (compile_iff id c).mpr clean]
    have mem (s : Finset P) : s ∈ menu c ↔ s ∈ basis id (candidates id c) := by
      simp only [menu, List.mem_eraseDups, List.mem_filter, decide_eq_true_eq]
      refine ⟨And.right,fun m => ⟨?_,m⟩⟩
      obtain ⟨t,n,eq⟩ := (mem_supports id).mp (Finset.mem_filter.mp m).1
      exact eq ▸ n
    simp only [mem]
  · exact direct_exact ask c store

/-- The approved plan can itself pause between reads, including in an
inner test. Validate the performed reads, not just the pending ones. -/
theorem resumed (old : Key → Value) (n : ℕ)
    (valid : Agrees store (pausePrefix old n (plan ask c)).1) :
    (run store (pausePrefix old n (plan ask c)).2).answer = true ↔
      passes id c (available ask store) := by
  rw [(resumed_eq_fresh_of_prefix_agrees old store n _ valid).1, exact_plan]

end Queries

open Mettapedia.OSLF.Binding ContextualFamily ScopedEncoding
open Mettapedia.GSLT.Dynamics.LiveRoutes

section Transfers

variable {S : Signature} {V O T P : Type} {d : V → MetaArity S}
  {outer : O → Scope (ScopedRuleUse.Ext S d)}
  {I : Type} {View : I → Type} {N : Network View P}
  {a b : Sigma View} [LinearOrder T] [LinearOrder P]
  (route : Assignment d d → N.Path a b)
  (ask : Assignment d d → T → Live.Q (ScopedRuleUse.Ext S d) O Bool)
  (check : Assignment d d → P → Calls T Bool Bool)
  (rule : Live.Rule S d O)

local notation "R" => ScopedOccurrences.Roots (S := ScopedRuleUse.Ext S d) outer

def revised : Review d O N a b :=
  ⟨route,fun x p => plan (ask x) (check x p)⟩

def original : Review d O N a b :=
  ⟨route,fun x p => direct (ask x) (check x p)⟩

variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]

omit [DecidableEq V] [LinearOrder P] [DecidableEq O] in
theorem current_eq (r : R) (x : Assignment d d) :
    current (revised route ask check) r x = current (original route ask check) r x := by
  ext p
  exact (exact_plan (ask x) (check x p) (Live.observed r)).trans
    (direct_exact (ask x) (check x p) (Live.observed r)).symm

omit [LinearOrder P] in
theorem approved_iff (r next : R) (x : Assignment d d) :
    Approved (revised route ask check) rule r next x ↔
      Approved (original route ask check) rule r next x := by
  unfold Approved
  rw [current_eq]
  rfl

theorem transfer (r next : R) (x : Assignment d d) :
    (∃ e, Live.attempt r (compile (revised route ask check) rule) = some (e,next) ∧ e.answer = x) ↔
      ∃ e, Live.attempt r (compile (original route ask check) rule) = some (e,next) ∧
        e.answer = x := by
  rw [attempt_iff,attempt_iff,approved_iff]

theorem retained {old now : R} (saved : Reuse.Saved old rule.request)
    (log : Reuse.Trail old now) (next : R) (x : Assignment d d) :
    (∃ e, Reuse.use? now (compile (revised route ask check) rule) saved log = some (e,next) ∧
      e.answer = x) ↔
      ∃ e, Live.attempt now (compile (original route ask check) rule) = some (e,next) ∧
        e.answer = x := by
  rw [reuse_iff,attempt_iff,approved_iff]

end Transfers

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reviewed.Programs
