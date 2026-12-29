module

public import Mettapedia.OSLF.Syntax.ProcDeliveryScope
public import Mettapedia.OSLF.Syntax.ProcPreparation

/-!
# Capture-free delivery in the full named language

Interpretation commutes with the executable substitution at every
scope. This is equality of partial computations. No success condition
on the message, its use as a channel or the continuation is needed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


variable {Γ : Ctx psig}

def Receives (p : Proc) :=
  ∀ (s : Subst), Apart s (live p) → ∀ {Γ} (v : Scope Γ),
    v.process (applyPrepared s p) = (v.after s).process p

def ReceiveList (ps : List Proc) :=
  ∀ (s : Subst), Apart s (ps.flatMap live) → ∀ {Γ} (v : Scope Γ),
    v.processes (ps.map (applyPrepared s)) = (v.after s).processes ps

theorem input_after (v : Scope Γ) (s : Subst)
    (kind : InputKind) (cs : List JoinClause) {p : Proc}
    {xs : List ℕ} (width : xs = joinClausesVars cs)
    (fresh : Apart s xs) (body : Apart s (live p)) (ih : Receives p) :
    v.input kind (substJoinClauses s cs)
        ((v.under (joinClausesVars (substJoinClauses s cs))).process
          (applyPrepared (eraseVars xs s) p)) =
      (v.after s).input kind cs (((v.after s).under (joinClausesVars cs)).process p) := by
  subst xs
  unfold Scope.input
  refine listen_congr _ ?_ (tests_subst s cs) (v.active.after_channels s cs) ?_
  · rw [clauseVars_subst]
  · rw [clauseVars_subst,ih _ (body.shadow _),Scope.under_after _ _ _ fresh]

theorem isQuote_apply (s : Subst) (p : Proc) :
    isQuote (applyPrepared s p) = isQuote p := by cases p <;> rw [applyPrepared] <;> rfl

theorem receives (p : Proc) : Receives p := by
  induction p using Proc.rec (motive_2 := ReceiveList)
  all_goals
    intro s fresh Γ v
    simp only [live,List.flatMap_cons,List.flatMap_nil,apart_append,apart_cons,
      applyPrepared,Scope.process,Scope.processes,List.map_cons,List.map_nil] at fresh ⊢
  case cons p ps ih rest => rw [ih _ fresh.1,rest _ fresh.2]
  case par ps ih => rw [ih _ fresh]
  case send n d =>
    rw [Scope.emit,Scope.emit,Valuation.after_name,Valuation.after_value]
    rfl
  case recv n q p ih | contract n q p ih =>
    refine input_after v s _ [⟨n,q⟩] ?_ fresh.1 fresh.2 ih
    simp [joinClausesVars,joinClauseVars]
  case join cs p ih | pjoin cs p ih =>
    exact input_after v s _ cs rfl fresh.1 fresh.2 ih
  case join2 n q m t p ih | pjoin2 n q m t p ih =>
    rw [← erase_block]
    refine input_after v s _ [⟨n,q⟩,⟨m,t⟩] ?_ (apart_append.mpr fresh.1) fresh.2 ih
    simp [joinClausesVars,joinClauseVars]
  case drop p ih => rw [isQuote_apply,ih _ fresh]
  case fresh x p ih => rw [ih _ (fresh.2.shadow_one x),Scope.push_after _ _ _ fresh.1]
  case quote p => rfl

theorem process_subst (v : Scope Γ) (s : Subst) (p : Proc) :
    v.process (substProc s p) = (v.after s).process p := by
  unfold substProc
  split
  · rename_i h
    exact receives p s (by simp [Apart,List.isEmpty_iff.mp h]) v
  · have apart : Apart s (live (prepare (plan s p) [] p)) := by
      rw [live_prepare]
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact avoids_range s p y
    rw [receives _ s apart,prepare_preserves]

theorem delivery_domain (s : Subst) (p : Proc) :
    ((closed.after s).process p).isSome = procWF [] (substProc s p) := by
  rw [← process_subst,process_ok closed_defines]

theorem checked_delivery (s : Subst) (p : Proc) :
    (checkedSubstProc s p).bind closed.process = (closed.after s).process p := by
  dsimp only [checkedSubstProc]
  rw [← delivery_domain]
  cases h : (closed.after s).process p with
  | none => rfl
  | some t => exact (process_subst closed s p).trans h

end Mettapedia.OSLF.Binding.ProcMigration
