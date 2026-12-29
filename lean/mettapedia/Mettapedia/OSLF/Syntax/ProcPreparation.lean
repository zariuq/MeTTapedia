module

public import Mettapedia.OSLF.Syntax.ProcSpelling

/-!
# Alpha invariance of preparation

The freshness operation in the named model changes exactly the spellings
needed to avoid capture. Its complete translation is unchanged, including
the tests on repeated names in different clauses.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


variable {Γ Δ : Ctx psig} {a : Plan} {bound : List ℕ}

/-- The declaration list may change. The intrinsic term and failures
in checking open occurrences are independent of that choice. -/
def Renames (a : Plan) (p : Proc) : Prop :=
  Within a (indices p) →
    ∀ {Γ} {bound} {v w : Scope Γ}, Aligned a bound v w →
      v.process (prepare a bound p) = w.process p

theorem Renames.read {p : Proc} (ih : Renames a p) (h : Within a (indices p))
    {v : Scope Γ} {w : Scope Δ} (r : Aligned a bound v w) :
    HEq (v.process (prepare a bound p)) (w.process p) := by
  cases r with
  | same a' q b => exact heq_of_eq (ih h (.same a' q b))

theorem aligned_input {v w : Scope Γ} (r : Aligned a bound v w)
    (kind : InputKind) (cs : List JoinClause) {p : Proc}
    {xs : List ℕ} (width : xs = joinClausesVars cs)
    (names : Within a (inputIndices cs)) (body : Within a (indices p)) (ih : Renames a p) :
    v.input kind (renameClauses a bound cs)
        ((v.under (joinClausesVars (renameClauses a bound cs))).process
          (prepare a (xs ++ bound) p)) =
      w.input kind cs ((w.under (joinClausesVars cs)).process p) := by
  subst xs
  have act : Follows a bound v.active w.active := by cases r; assumption
  unfold Scope.input
  refine listen_congr _ ?_ (tests_rename a bound cs) (act.channels cs names) ?_
  · rw [clauseVars_rename,List.length_map]
  · rw [clauseVars_rename]
    exact ih.read body (r.under _)

theorem isQuote_prepare (a : Plan) (bound : List ℕ) (p : Proc) :
    isQuote (prepare a bound p) = isQuote p := by cases p <;> rw [prepare] <;> rfl

def RenameList (a : Plan) (ps : List Proc) : Prop :=
  Within a (ps.flatMap indices) → ∀ {Γ} {bound} {v w : Scope Γ}, Aligned a bound v w →
    v.processes (ps.map (prepare a bound)) = w.processes ps

theorem renames (a : Plan) (p : Proc) : Renames a p := by
  induction p using Proc.rec (motive_2 := RenameList a)
  all_goals
    intro small Γ bound v w r
    simp only [indices,List.flatMap_cons,List.flatMap_nil,within_append,within_cons,
      prepare,Scope.process,Scope.processes,List.map_cons,List.map_nil] at small ⊢
  case cons p ps ih rest => rw [ih small.1 r,rest small.2 r]
  case par ps ih => rw [ih small r]
  case send n d =>
    have act : Follows a bound v.active w.active := by cases r; assumption
    rw [Scope.emit,Scope.emit,act.name n small.1,act.value d small.2]
  case recv n q p ih | contract n q p ih =>
    refine aligned_input r _ [⟨n,q⟩] ?_ ?_ small.2 ih
    · simp [joinClausesVars,joinClauseVars]
    · simpa [inputIndices] using small.1.1
  case join cs p ih | pjoin cs p ih =>
    refine aligned_input r _ cs rfl ?_ small.2 ih
    exact (within_append.mp small.1).1
  case join2 n q m t p ih | pjoin2 n q m t p ih =>
    refine aligned_input r _ [⟨n,q⟩,⟨m,t⟩] ?_ ?_ small.2 ih
    · simp [joinClausesVars,joinClauseVars]
    · simpa [inputIndices,within_append] using And.intro small.1.1.1.1 small.1.1.2
  case drop p ih => rw [isQuote_prepare,ih small r]
  case fresh x p ih => rw [ih small.2 (r.push x)]
  case quote p ih =>
    split
    · rename_i h
      cases r with
      | same _ _ root => rw [root (List.isEmpty_iff.mp h)]
    · rw [ih small r.seal]

theorem prepare_preserves (v : Scope Γ) (s : Subst) (p : Proc) :
    v.process (prepare (plan s p) [] p) = v.process p :=
  renames _ _ (fun _ hx => below_base s hx) (.root v _)

end Mettapedia.OSLF.Binding.ProcMigration
