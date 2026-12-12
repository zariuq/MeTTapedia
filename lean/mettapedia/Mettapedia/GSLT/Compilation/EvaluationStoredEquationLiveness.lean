module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationCommit

/-! # Entry checks for a receipt even when the store has changed -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Store Write)
open EvaluationMetagraphValues (tree)

theorem issued_liveness {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language)
    (st : Store O) (subject : O) (whole : Pattern) {r : Receipt O} (h : r ∈ issue m snap st subject whole) :
    ∃ i, r.ordinal = i.val ∧ r.declaration = snap.occurrence i ∧ r.subject = subject ∧ subject ∈ st.live ∧
      st.label subject = tree whole ∧ r.declaration ∈ st.live ∧ st.label r.declaration = stored r.lhs r.rhs := by
  obtain ⟨i,_,at_⟩ := List.mem_flatMap.mp h
  unfold issueOne at at_
  split at at_
  · rename_i guard_
    cases sel : m.spec.declaration.decompose () whole with
    | value _ | blocked _ => simp [sel] at at_
    | redex ctx red =>
      cases decl : designated snap st i with
      | none => simp [sel,decl] at at_
      | some body =>
        obtain ⟨a,b⟩ := body
        rw [sel,decl] at at_
        obtain ⟨⟨bs,t⟩,_,rfl⟩ := List.mem_map.mp at_
        have read := (designated_iff snap st i a b).mp decl
        exact ⟨i,rfl,rfl,rfl,guard_.1,Mettapedia.Algorithms.Compression.FramedTree.encode_injective guard_.2.1,read.1,read.2.1⟩
  · cases at_

theorem commit_liveness {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language)
    (st : Store O) (subject : O) (whole : Pattern) (r : Receipt O) (can : Write O → Bool) {out : Store O}
    (committed : commit? m snap st subject whole r can = some out) :
    ∃ i, r.ordinal = i.val ∧ r.declaration = snap.occurrence i ∧ r.subject = subject ∧ subject ∈ st.live ∧
      st.label subject = tree whole ∧ r.declaration ∈ st.live ∧ st.label r.declaration = stored r.lhs r.rhs := by
  unfold commit? at committed
  split at committed
  · exact issued_liveness m snap st subject whole ‹_›
  · contradiction

theorem stale_refused {O : Type} [DecidableEq O] (m : Machine) (snap : Snapshot O m.language)
    (st : Store O) (subject : O) (whole : Pattern) (r : Receipt O) (can : Write O → Bool)
    (stale : subject ∉ st.live ∨ st.label subject ≠ tree whole ∨
      r.declaration ∉ st.live ∨ st.label r.declaration ≠ stored r.lhs r.rhs) :
    commit? m snap st subject whole r can = none := by
  cases h : commit? m snap st subject whole r can with
  | none => rfl
  | some out =>
    obtain ⟨_,_,_,_,live,old,row,body⟩ := commit_liveness m snap st subject whole r can h
    tauto

end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
