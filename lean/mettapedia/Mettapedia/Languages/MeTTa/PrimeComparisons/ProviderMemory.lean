module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderStrategies
public import Mettapedia.Machines.Specialization.ServicePlans
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking

/-!
# What an inference program can remember across a service change

Read the two calls of the higher-order provider client as a query split
before its second read. The query predicts the returned terms; the provider
schedule predicts the ordered event histories. They do not execute the
machine. The comparison below tests both predictions against the machine,
including a second query that can mention the first answer.

A prepared strategy, a suspended invocation, and a published answer have
strictly different reuse conditions. The service is a total function in
each epoch. A service call that itself changes this state is not modeled.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderMemory

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies
open Mettapedia.Machines.Specialization.PlanCapture (prepare)
open Mettapedia.Machines

abbrev Term := Tower.Tm 0

def query (a : Term) (b : Tower.Tm 1) : ReadOnlyQuery.Program (Term ⊕ Term) Term Term :=
  .read (.inl (subst Fin.elim0 a)) fun x =>
    .read (.inr (subst (Fin.cases x Fin.elim0) b)) fun y =>
      .pure (.pair x y)

def publish (result : Term) := paths.map (fun h => (some result, h))

theorem publish_injective : Function.Injective publish := by
  intro x y eq
  have head := (List.cons.inj eq).1
  exact Option.some.inj (congrArg Prod.fst head)

variable (s t u : Service) (a : Term) (b : Tower.Tm 1)

def cut (s : Service) (a : Term) (b : Tower.Tm 1) := run s 33 (start a b)

def continueWith (s t : Service) (a : Term) (b : Tower.Tm 1) := run t 11 (cut s a b)

/-- A predictor using the earlier service for the static read and an
arbitrary later service for the residual read. -/
theorem plan_predicts :
    (continueWith s t a b).map probe =
      publish (((prepare (s .check) (query a b)).resume (u .check) (t .check)).answer) := by
  rw [continueWith, cut, live_exact]
  rfl

theorem cut_eq_iff :
    cut s a b = cut t a b ↔ ask s a = ask t a := by
  constructor
  · intro eq
    have same := congrArg (fun states => (run t 11 states).map probe) eq
    change (continueWith s t a b).map probe = (continueWith t t a b).map probe at same
    rw [plan_predicts s t t, plan_predicts t t t] at same
    exact (Tm.pair.inj (publish_injective same)).1
  · intro eq
    exact (first_only s a b).trans
      ((congrArg (fun x => run (fun _ _ => x) 33 (start a b)) eq).trans (first_only t a b).symm)

theorem cut_eq_plan_iff :
    cut s a b = cut t a b ↔ prepare (s .check) (query a b) = prepare (t .check) (query a b) := by
  rw [cut_eq_iff, Specialization.PlanCapture.prepare_eq_iff]
  simp [ReadOnlyQuery.Agrees, query, prepare, ask, eq_comm]

theorem fresh (t : Service) :
    run t 44 (start a b) = continueWith t t a b :=
  run_add t 33 11 _

theorem resume_eq_fresh_iff :
    continueWith s t a b = run t 44 (start a b) ↔ ask s a = ask t a := by
  rw [fresh]
  constructor
  · intro eq
    have same := congrArg (List.map probe) eq
    rw [plan_predicts s t t, plan_predicts t t t] at same
    exact (Tm.pair.inj (publish_injective same)).1
  · intro eq
    rw [continueWith, (cut_eq_iff s t a b).mpr eq]
    rfl

def second (s : Service) (b : Tower.Tm 1) (x : Term) :=
  s .check (subst (Fin.cases x Fin.elim0) b)

def issued (s : Service) (a : Term) (b : Tower.Tm 1) :=
  (run s 44 (start a b)).map probe

theorem issued_eq : issued s a b = publish (answer s s a b) := by
  rw [issued, fresh, plan_predicts s s s]
  rfl

/-- Only the old path must be tested. The second *key* can change
when the earlier observation changes. -/
theorem reuse_answer_iff :
    issued s a b = issued t a b ↔
      ask s a = ask t a ∧ second s b (ask s a) = second t b (ask s a) := by
  rw [issued_eq, issued_eq, publish_injective.eq_iff]
  change Tm.pair (ask s a) (second s b (ask s a)) =
    Tm.pair (ask t a) (second t b (ask t a)) ↔ _
  rw [Tm.pair.injEq]
  exact and_congr_right (fun eq => by rw [eq])

/-- A client may observe the second answer without retaining the first.
A missing answer is not an answer with a distinguished default value. -/
def lastReply : Option Term → Option Term
  | some (.pair _ y) => some y
  | _ => none

def finalOnly (s t : Service) (a : Term) (b : Tower.Tm 1) :=
  ((continueWith s t a b).map probe).map (lastReply ∘ Prod.fst)

theorem finalOnly_iff :
    finalOnly s u a b = finalOnly t u a b ↔
      second u b (ask s a) = second u b (ask t a) := by
  have formula (v : Service) :
      finalOnly v u a b = paths.map (fun _ => some (second u b (ask v a))) := by
    rw [finalOnly, continueWith, cut, live_exact, List.map_map]
    rfl
  rw [formula, formula]
  constructor
  · intro eq
    exact Option.some.inj (List.cons.inj eq).1
  · intro eq
    rw [eq]

theorem next_key_iff (x y : Term) :
    subst (Fin.cases x Fin.elim0) b = subst (Fin.cases y Fin.elim0) b ↔
      (0 ∈ b.freeVariables → x = y) := by
  rw [subst_eq_iff_agree_freeVariables]
  constructor
  · exact fun h => h 0
  · intro h i
    exact Fin.cases h (fun j => Fin.elim0 j) i

/-- All future total services may inspect their received term. Thus a
free occurrence forces retention even when the first reply is hidden.
This is not a necessity statement for a single fixed checker. -/
theorem future_iff :
    (∀ later, finalOnly s later a b = finalOnly t later a b) ↔
      (0 ∈ b.freeVariables → ask s a = ask t a) := by
  simp only [finalOnly_iff]
  rw [← next_key_iff]
  constructor
  · intro h
    exact (Tm.pair.inj (h (fun _ x => .pair x x))).1
  · intro eq later
    exact congrArg (later .check) eq

theorem settled : (continueWith s t a b).all isHalted = true := by
  have clocks := congrArg (fun xs => xs.all Prod.fst) (final_clock s t a b)
  rw [List.all_map] at clocks
  exact clocks

/-- After completion even replacing the service cannot change a retained
frontier. This says nothing about whether an earlier reply is still valid. -/
theorem stay_done (extra : Nat) :
    run u extra (continueWith s t a b) = continueWith s t a b :=
  NeedLocalSteps.runFrontier_halted (api u) extra _ (settled s t a b)

theorem any_cut (m n : Nat) (enough : 44 ≤ m + n) :
    run s n (run s m (start a b)) = continueWith s s a b := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le enough
  rw [← run_add, hk, run_add, fresh, stay_done]

theorem closed_forgets (c : Term) :
    finalOnly s u a (rename wk c) = finalOnly t u a (rename wk c) := by
  rw [finalOnly_iff]
  simp only [second, subst_rename]
  rfl

theorem under_binder :
    (∀ later, finalOnly s later a (.lam (.var 1)) = finalOnly t later a (.lam (.var 1))) ↔
      ask s a = ask t a := by
  rw [future_iff]
  simp [Tm.freeVariables]

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderMemory
