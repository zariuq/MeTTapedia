module

public import Mettapedia.OSLF.Syntax.ProcInterpretationDomain
public import Mettapedia.OSLF.Syntax.ProcBindingCorrespondence

/-!
# Compatibility with the initial binary fragment

Every previous successful translation uses exactly the same intrinsic
term. In particular open positions, channel projections and the scope
of a singleton receive have the same indices.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


variable {xs : List ℕ}

theorem translate_lookup (xs : List ℕ) (x : ℕ) :
    (Scope.translate xs).active.data x = (lookupEnv xs x).map Term.var ∧
    (Scope.translate xs).active.channel x = (lookupEnv xs x).map (fun i => nameOf (.var i)) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    by_cases h : y = x
    · simp [Scope.translate,Scope.push,Valuation.push,lookupEnv,h]
    · simp only [Scope.translate,Scope.push,Valuation.push,lookupEnv,ite_eq_right h,ih.1,ih.2]
      cases lookupEnv ys x <;> exact ⟨rfl,rfl⟩

theorem extends_name {n : Name} {c : N (ctxOf xs)} (h : toName xs n = some c) :
    (Scope.translate xs).active.name n = some c := by
  cases n with
  | fresh => contradiction
  | free => exact h
  | var x =>
    rw [Valuation.name,(translate_lookup xs x).2]
    simpa [toName,toData,nameOf] using h

theorem extends_data {d : Data} {t : D (ctxOf xs)} (h : toData xs d = some t) :
    (Scope.translate xs).active.value d = some t := by
  cases d with
  | tuple => contradiction
  | var x => exact (translate_lookup xs x).1.trans h
  | atom => exact h
  | name n => cases n <;> first | contradiction | exact h

theorem extends_process {p : Proc} {t : P (ctxOf xs)} (h : toProc xs p = some t) :
    (Scope.translate xs).process p = some t := by
  fun_induction toProc xs p <;> try contradiction
  case case1 => exact h
  case case2 xs a b ta tb eb ea ia ib =>
    simp only [Scope.process,Scope.processes,ia ea,ib eb]
    exact h
  case case4 xs c d tc td ed ec =>
    rw [Scope.process,Scope.emit,extends_name ec,extends_data ed]
    exact h
  case case6 xs c x p tc tb eb ec ih =>
    have body := ih eb
    rw [Scope.translate] at body
    simp only [Scope.process,Scope.input]
    have vars : joinClausesVars [⟨c,.bind x⟩] = [x] := by
      simp [joinClausesVars,joinClauseVars,patVars]
    have normalized : testsOf [⟨c,.bind x⟩] = [.bind 0] := by
      simp [testsOf,joinClausesVars,joinClauseVars,patVars,renamePat]
    refine Eq.trans (listen_congr (n := 1) .recv (ys := some [tc]) (b := some tb)
      ?_ normalized ?_ ?_) ?_
    · rw [vars]; rfl
    · simp [Valuation.channels,extends_name ec]
    · rw [vars]; exact heq_of_eq body
    · have form : [Pat.bind 0].length = (prepareInput (Γ := ctxOf xs) (m := 1) tb [tc]).1 ∧
          (([Pat.bind 0]).flatMap patVars).length = 1 := by
        rw [prepare_width]
        exact ⟨rfl,Tests.single.width⟩
      simp only [listen,Option.bind_eq_bind,Option.bind_some,buildInput,dite_eq_left form]
      exact h

end Mettapedia.OSLF.Binding.ProcMigration
