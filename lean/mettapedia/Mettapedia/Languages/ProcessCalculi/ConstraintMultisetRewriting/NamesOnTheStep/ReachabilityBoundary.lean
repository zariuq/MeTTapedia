module

public import Mettapedia.Computability.HaltingGate
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.IssuedNamesRuns

/-!
# An exact static test for unissued writes is impossible with bounded simulation

Consider a service with one code parameter. Its clock is the number of present
occurrences. Each firing makes one row and issues no names. After k rows the
service runs k steps of the bounded universal evaluator. It writes a public
symbol until that evaluator returns, then writes a reserved atom.

Each individual test terminates. The question here is whether *any finite
run* can ever use an unissued name. The result is about the service extension
of the occurrence step. It does not assert universality of a particular
guest syntax or preclude an exact test on a restricted fragment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ReachabilityBoundary

open IssuingControls
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_complete)

theorem test_primitive_recursive :
    Primrec₂ fun (k : ℕ) (c : Code) => (evaln k c 0).isSome :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair Primrec.fst Primrec.snd) (Primrec.const 0)))

/-- A finite computation at each firing, even for a divergent code. -/
def response (c : Code) (clock : ℕ) : Expr :=
  if (evaln clock c 0).isSome then .name 0 else .sym 0

def service (c : Code) : Disc :=
  fun s _ f issued => issued = [] ∧ f = makeA (response c s.present.card) s.present.card

abbrev machine (c : Code) := withLedger base (service c)

/-- Every write in every finite trace is licensed by the previous ledger
or by the fresh list of this very event. -/
def Safe (c : Code) : Prop :=
  ∀ r : (machine c).Run empty, ∀ x ∈ r.word,
    naming.firing (s := x.1.1) x.2.1 ⊆ x.1.2 ∪ {n | n ∈ x.2.2}

structure Clock (σ : Conf × Set ℕ) (k : ℕ) : Prop where
  size : σ.1.present.card = k
  earlier : ∀ o ∈ σ.1.present, o.2 < k
  consistent : ∀ e ∈ σ.1.equations, e.1 = e.2
  ledger : σ.2 = ∅

variable {c : Code} {σ : Conf × Set ℕ} {k : ℕ}

theorem tick (h : Clock σ k) :
    (machine c).Admits (s := σ) (makeA (response c k) k, []) := by
  refine admits_of (by simp) (by simp) rfl rfl rfl ?_ h.consistent rfl
    (no_checks rfl) ⟨rfl, ?_⟩
  · refine ⟨Finset.empty_subset _, Finset.empty_subset _, by simp [Selection.commit], ?_, ?_⟩
    · refine Finset.disjoint_left.mpr ?_
      intro o made before
      have idx : o.2 = k := by
        simp only [Selection.commit, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_singleton] at made
        exact congrArg Prod.snd made
      exact (Nat.ne_of_lt (h.earlier o before)) idx
    · simp [Selection.commit]
  · rw [h.size]
    rfl

theorem advance (h : Clock σ k) :
    Clock ((machine c).result (s := σ) _ (tick h)) (k + 1) := by
  have added : ((machine c).result (s := σ) _ (tick h)).1.present =
      insert (factA (response c k), k) σ.1.present := by
    ext o
    rw [present_after (tick h)]
    simp [makeA, or_comm]
  constructor
  · have outside : (factA (response c k), k) ∉ σ.1.present :=
      fun here => Nat.lt_irrefl k (h.earlier _ here)
    rw [added, Finset.card_insert_of_notMem outside, h.size]
  · rw [added]
    intro o here
    rcases Finset.mem_insert.mp here with rfl | old
    · exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (h.earlier o old)
  · change ∀ e ∈ (makeA (response c k) k).selection.problem Prod.fst
        (makeA (response c k) k).rule σ.1, e.1 = e.2
    simpa [makeA, p, rule, Selection.problem, Selection.equations] using h.consistent
  · rw [ledger_after (tick h)]
    simp [h.ledger]

theorem reaches (c : Code) (k : ℕ) : ∃ r : (machine c).Run empty, Clock r.last k := by
  induction k with
  | zero => exact ⟨.nil _, by constructor <;> simp [Interface.Step.Run.last, empty]⟩
  | succ k ih =>
    obtain ⟨r, h⟩ := ih
    refine ⟨r.append (.cons _ (tick h) (.nil _)), ?_⟩
    rw [Interface.Step.Run.last_append]
    exact advance h

theorem safe_iff (c : Code) : Safe c ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro safe halted
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp halted
    obtain ⟨k, hk⟩ := evaln_complete.mp hx
    obtain ⟨r, h⟩ := reaches c k
    have answer : response c k = .name 0 := by
      simp [response, Option.mem_def.mp hk]
    let f : Fir × List ℕ := (makeA (response c k) k, [])
    have used := safe (r.append (.cons f (tick h) (.nil _))) ⟨r.last, f⟩ (by
      rw [Interface.Step.Run.word_append]
      exact List.mem_append_right _ (List.mem_cons_self))
    have written : 0 ∈ naming.firing (s := r.last.1) f.1 := by
      apply mem_firingNames.mpr
      refine Or.inr (Or.inr (Or.inr ⟨factA (.name 0), ?_, ?_⟩))
      · simp [f, makeA, p, rule, answer]
      · simp [factA]
    have held := used written
    simp [f, h.ledger] at held
  · intro diverges
    apply no_use_before_issue (D := service c)
    rintro s L f ns ⟨rfl, rfl⟩ n written
    have silent : evaln s.present.card c 0 = none := by
      cases h : evaln s.present.card c 0 with
      | none => rfl
      | some x => exact False.elim (diverges (Part.dom_iff_mem.mpr
          ⟨x, evaln_complete.mpr ⟨_, Option.mem_def.mpr h⟩⟩))
    have hn := makeA_writes written
    simp [response, silent] at hn

theorem safety_not_re : ¬ REPred Safe := by
  rw [show Safe = fun c => ¬ (c.eval 0).Dom from funext fun c => propext (safe_iff c)]
  exact ComputablePred.halting_problem_not_re 0

theorem safety_not_computable : ¬ ComputablePred Safe :=
  fun test => safety_not_re (ComputablePred.computable_iff_re_compl_re'.mp test).1

theorem safe_example : Safe Mettapedia.Computability.silentCode := by
  rw [safe_iff, Mettapedia.Computability.silentCode_eval]
  exact id

theorem unsafe_example : ¬ Safe (.const 7) := by
  rw [safe_iff, Code.eval_const]
  exact fun h => h trivial

#print axioms test_primitive_recursive
#print axioms reaches
#print axioms safe_iff
#print axioms safety_not_computable
#print axioms safety_not_re

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ReachabilityBoundary

