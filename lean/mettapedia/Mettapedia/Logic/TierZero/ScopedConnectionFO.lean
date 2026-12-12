module

public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.LP.FirstOrderConnectionScopedControls

/-! # First-order connection proofs with fresh clause copies

A first-order unifier can change pending siblings. The checked judgment therefore
contains the whole agenda and next activation scope. One rule checks one reduction
or extension and hands the updated agenda to its premise. The proof compares these
individual applications against the independent scoped clause-source replay, including
its original unification fuel and per-use copies. Signature equality follows the
existing first-order development's classical implementation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.ConnectionFO
open Mettapedia.Logic.LP Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.TierZero
noncomputable section

variable {σ : LPSignature.{0,0,0,0}} [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]

abbrev Frontier (σ : LPSignature) := Nat × ConnFOAgenda σ

def advance (src : Nat → ConnFOCNF σ) (fuel : Nat) (f : Frontier σ)
    (move : FOProofStep σ) : Option (Frontier σ) := match f.2 with
  | [] => none
  | ⟨lit,path⟩ :: rest => match move with
    | .step_reduce selected =>
      if selected ∈ path then
        (unifyComplementLit? fuel lit selected).map fun θ => (f.1,θ.applyConnFOAgenda rest)
      else none
    | .step_extend clause selected =>
      if clause ∈ src f.1 ∧ selected ∈ clause then
        (unifyComplementLit? fuel lit selected).map fun θ =>
          (f.1+1,θ.applyConnFOAgenda (connectionGoals (clause.erase selected) (lit :: path) ++ rest))
      else none

private theorem replay_cons (src : Nat → ConnFOCNF σ) (fuel : Nat) (f : Frontier σ)
    (m : FOProofStep σ) (ms : FOProofTrace σ) :
    replayFOClauseSource src fuel f.1 f.2 (m :: ms) =
    match advance src fuel f m with
    | none => false
    | some g => replayFOClauseSource src fuel g.1 g.2 ms := by
  obtain ⟨idx,agenda⟩ := f
  cases agenda with
  | nil => rfl
  | cons g rest =>
    obtain ⟨lit,path⟩ := g
    cases m with
    | step_reduce selected =>
      by_cases good : selected ∈ path
      · cases h : unifyComplementLit? fuel lit selected <;> simp [replayFOClauseSource,advance,good,h]
      · simp [replayFOClauseSource,advance,good]
    | step_extend clause selected =>
      by_cases good : clause ∈ src idx ∧ selected ∈ clause
      · cases h : unifyComplementLit? fuel lit selected <;> simp [replayFOClauseSource,advance,good,h]
      · simp [replayFOClauseSource,advance,good]

abbrev theory (src : Nat → ConnFOCNF σ) (fuel : Nat) : Theory where
  Decl := Unit
  J := Frontier σ
  Rule := Frontier σ × Option (FOProofStep σ)
  lookupLocal _ _ := none
  instanceAt _ rule := match rule.2 with
    | none => if rule.1.2.isEmpty then some ([],rule.1) else none
    | some move => (advance src fuel rule.1 move).map fun g => ([([],g)],rule.1)

theorem derives_iff_trace (src : Nat → ConnFOCNF σ) (fuel : Nat) (f : Frontier σ) :
    Derives (theory src fuel) [] ([],f) ↔ ∃ trace, replayFOClauseSource src fuel f.1 f.2 trace = true := by
  constructor
  · intro proof
    refine Derives.rec (T := theory src fuel) (lib := [])
      (motive := fun s _ => ∃ trace, replayFOClauseSource src fuel s.2.1 s.2.2 trace = true)
      (fun m => False.elim (List.not_mem_nil m)) (fun h => by contradiction) ?_ proof
    intro Γ k ps c hit _ ih
    obtain ⟨g,_ | move⟩ := k
    · by_cases emp : g.2 = []
      · simp [theory,emp] at hit
        obtain ⟨_,rfl⟩ := hit
        exact ⟨[],by simp [replayFOClauseSource,emp]⟩
      · simp [theory,emp] at hit
    · cases succ : advance src fuel g move with
      | none => simp [theory,succ] at hit
      | some next =>
        simp [theory,succ] at hit
        obtain ⟨rfl,rfl⟩ := hit
        obtain ⟨ms,accepted⟩ := ih ([],next) (by simp)
        exact ⟨move :: ms,by rw [replay_cons src fuel g,succ]; exact accepted⟩
  · rintro ⟨trace,accepted⟩
    induction trace generalizing f with
    | nil =>
      have empty : f.2 = [] := by simpa [replayFOClauseSource] using accepted
      exact .applyRule (r := (f,none)) (ps := []) (by simp [theory,empty]) (by simp)
    | cons m ms ih =>
      rw [replay_cons src fuel f] at accepted
      cases succ : advance src fuel f m with
      | none => simp [succ] at accepted
      | some g =>
        refine .applyRule (r := (f,some m)) (ps := [([],g)]) (by simp [theory,succ]) ?_
        intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact ih g (by simpa [succ] using accepted)

/-- Existential certificate equivalence for a chosen root, including the root's
scope-zero membership and the first extension's scope-one coordinate. -/
theorem graph_iff_scoped_replay (matrix : ConnFOCNF σ) (fuel : Nat) (root : ConnFOClause σ.scoped) :
    (root ∈ connFOMatrixAtScope matrix 0 ∧ ∃ g r,
      checkGraph (T := theory (connFOMatrixAtScope matrix) fuel) [] g r
        ([],(1,connectionGoals root [])) = true) ↔
    ∃ ms, checkProofScopedFO matrix fuel ⟨ms.length,root,ms⟩ = true := by
  rw [graph_iff, derives_iff_trace]
  simp only [checkProofScopedFO, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h,ms,r⟩ => ⟨ms,h,r⟩,fun ⟨ms,h,r⟩ => ⟨h,ms,r⟩⟩

theorem graph_excludes_model (matrix : ConnFOCNF σ) (fuel : Nat) (root : ConnFOClause σ.scoped)
    {Model : Type*} [(language σ).Structure Model] [Nonempty Model]
    (member : root ∈ connFOMatrixAtScope matrix 0) {g r}
    (checked : checkGraph (T := theory (connFOMatrixAtScope matrix) fuel) [] g r
      ([],(1,connectionGoals root [])) = true) : ¬ ConnFOModels matrix Model := by
  obtain ⟨ms,replayed⟩ := (graph_iff_scoped_replay matrix fuel root).mp ⟨member,g,r,checked⟩
  exact checkProofScopedFO_unsatisfiable matrix fuel ⟨ms.length,root,ms⟩ replayed

open FirstOrderConnectionScopedControls in
theorem two_fresh_copies_checked :
    ∃ dag root, checkGraph (T := theory (connFOMatrixAtScope matrix) 4) [] dag root
      ([],(1,connectionGoals proof.root [])) = true :=
  ((graph_iff_scoped_replay matrix 4 proof.root).mpr
    ⟨proof.trace,the_same_source_unit_is_used_at_two_fresh_scopes⟩).2

open FirstOrderConnectionScopedControls FirstOrderConnectionSemanticControls in
theorem satisfiable_matrix_refused (fuel : Nat) (candidate : ConnFOClause FirstOrderConnectionSemanticControls.signature.scoped)
    (member : candidate ∈ connFOMatrixAtScope satisfiableMatrix 0) :
    ¬ ∃ dag root, checkGraph (T := theory (connFOMatrixAtScope satisfiableMatrix) fuel) [] dag root
      ([],(1,connectionGoals candidate [])) = true := by
  intro hasGraph
  obtain ⟨ms,accepted⟩ := (graph_iff_scoped_replay satisfiableMatrix fuel candidate).mp ⟨member,hasGraph⟩
  rw [a_satisfiable_source_matrix_has_no_accepted_scoped_proof] at accepted
  contradiction


end
end Mettapedia.Logic.TierZero.Scoped.ConnectionFO
