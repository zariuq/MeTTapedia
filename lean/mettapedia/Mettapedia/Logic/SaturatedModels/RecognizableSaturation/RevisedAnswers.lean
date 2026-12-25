module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedReadout
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.UniformExtraction
public import Mettapedia.Logic.WorldModel.DefiniteViews.Basic

/-!
# One change of mind describes a model

For an inseparable system no computable function answers all closed questions `sep x` of the clocked
theory as a model does (`Theory.no_computable_answers`).  A program that may change each answer once
does: it says no until it sees the run reach the first output.

* `one_revision_describes_a_model`: such a program settles on the answers of one model of the theory, with
  at most one change for each question.  Without a change it is impossible.
* `one_revision_is_uniform`: one such program serves the whole family of `restart` problems, for which no
  computable function finds one right answer each (`no_uniform_answer`), although each problem has a
  computable model.
* `open_questions_missed`: no sound and enumerable way to certify that a question is open, that is, left
  open by the theory, finds all open questions; it misses infinitely many.  "Open" and "not finished"
  look the same from inside.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter
open Mettapedia.Logic.WorldModel.DefiniteViews
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

variable {S : System}

/-- After `n` steps: yes if the run from `x` has reached the first output. -/
def revised (S : System) (n : ℕ) (x : BTree) : Bool := decide (S.next^[n] x = S.out0)

theorem revised_primrec (S : System) : Primrec₂ (revised S) :=
  (Primrec.eq.comp (Primrec.nat_iterate Primrec.fst Primrec.snd (S.primrec_next.comp Primrec.snd).to₂)
    (Primrec.const _)).decide

theorem revised_stays (hS : S.Deterministic) (n : ℕ) (x : BTree) (yes : revised S n x = true) :
    revised S (n + 1) x = true := by
  simp only [revised, decide_eq_true_eq] at yes ⊢
  rw [Function.iterate_succ_apply', yes]
  exact System.next_of_stuck hS.final0

/-- **One change of mind describes a model.**  Along every computable list of closed questions a program that
changes each answer at most once settles on the answers of one model of the theory with both separator
clauses.  If the two output classes are inseparable along the list, no computable function, that is, no
program without changes, does. -/
theorem one_revision_describes_a_model (hS : S.Deterministic) (d : Bool) {q : ℕ → BTree} (hq : Computable q) :
    (∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ (∀ e, price f e ≤ 1) ∧ ∃ v, Settles f v ∧
      ∃ I, Theory S ⟨d, true, true⟩ I ∧ ∀ e, v e = true ↔ I.sep (term I (q e))) ∧
    (InseparableAlong S q → ∀ v : ℕ → Bool, Computable v →
      ¬ ∃ I, Theory S ⟨d, true, true⟩ I ∧ ∀ e, v e = true ↔ I.sep (term I (q e))) := by
  constructor
  · obtain ⟨cheap, v, settles, yes_iff⟩ := settles_of_persistent (r := fun n e => revised S n (q e))
      fun n e => revised_stays hS n (q e)
    refine ⟨fun n e => revised S n (q e), (revised_primrec S).to_comp.comp Computable.fst (hq.comp Computable.snd),
      cheap, v, settles, data S fun x => S.Reach x S.out0, (data_theory_iff hS _ _).mpr
        ⟨fun _ _ reach => reach, fun _ _ second first => hS.not_both first second⟩, fun e => ?_⟩
    rw [yes_iff]
    simp only [revised, decide_eq_true_eq]
    rw [data_term]
    rfl
  · rintro inseparable v computable ⟨I, theory, right⟩
    refine theory.no_computable_answers inseparable ?_
    exact ComputablePred.computable_iff.mpr ⟨v, computable, funext fun e => propext (right e).symm⟩

/-- **One program with one change serves the whole family.**  For every problem `restart S (q e)` it settles
on the right answer to the question `start (q e)` in some model of the problem.  Without a change no program
does this (`no_uniform_answer`). -/
theorem one_revision_is_uniform {M : ℕ} (h : S.check M = true) {q : ℕ → BTree} (hq : Computable q) :
    ∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ (∀ e, price f e ≤ 1) ∧ ∃ v, Settles f v ∧
      ∀ e d, ∃ I, Theory (restart S (q e)) ⟨d, true, true⟩ I ∧
        (v e = true ↔ I.sep (term I (start (q e)))) := by
  have hS := System.deterministic_of_check h
  obtain ⟨cheap, v, settles, yes_iff⟩ := settles_of_persistent (r := fun n e => revised S n (q e))
    fun n e => revised_stays hS n (q e)
  refine ⟨fun n e => revised S n (q e), (revised_primrec S).to_comp.comp Computable.fst (hq.comp Computable.snd),
    cheap, v, settles, fun e d => ?_⟩
  have hR := System.deterministic_of_check (restart_check h (q e))
  refine ⟨data (restart S (q e)) fun x => (restart S (q e)).Reach x (restart S (q e)).out0,
    (data_theory_iff hR _ _).mpr ⟨fun _ _ reach => reach, fun _ _ second first => hR.not_both first second⟩, ?_⟩
  rw [yes_iff, data_term]
  simp only [revised, decide_eq_true_eq]
  exact (start_iff hS hR .first).symm

/-- An enumerable predicate is the existence of a stage in a computable table. -/
theorem exists_table {C : ℕ → Prop} (hC : REPred C) :
    ∃ p : ℕ → ℕ → Bool, Computable₂ p ∧ ∀ e, C e ↔ ∃ n, p e n = true := by
  have marked : Partrec fun e : ℕ => (Part.assert (C e) fun _ => Part.some ()).map fun _ => 0 :=
    hC.map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp marked)
  refine ⟨fun e n => (c.evaln n e).isSome, (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const c)) Primrec.fst))).to_comp, fun e => ?_⟩
  have dom : C e ↔ (c.eval e).Dom := by
    rw [hc]
    simp [Part.assert]
  rw [dom]
  constructor
  · intro halts
    obtain ⟨n, shown⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem halts)
    exact ⟨n, Option.isSome_iff_exists.mpr ⟨_, shown⟩⟩
  · rintro ⟨n, shown⟩
    obtain ⟨x, value⟩ := Option.isSome_iff_exists.mp shown
    exact Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_sound value⟩

/-- **Openness cannot be recognized.**  Let `C` be an enumerable predicate that holds only for questions which
the theory leaves open, for instance "there is a certificate of this format".  Then infinitely many open
questions of the list have no certificate. -/
theorem open_questions_missed (hS : S.Deterministic) {q : ℕ → BTree} (hq : Computable q)
    (inseparable : InseparableAlong S q) {C : ℕ → Prop} (enumerable : REPred C)
    (sound : ∀ e, C e → Silent S (q e)) : {e | Silent S (q e) ∧ ¬ C e}.Infinite := by
  classical
  intro finite
  let missed : List ℕ := finite.toFinset.toList
  have mem_missed (e : ℕ) : e ∈ missed ↔ Silent S (q e) ∧ ¬ C e := by simp [missed]
  obtain ⟨p, hp, spec⟩ := exists_table enumerable
  -- every question is settled, certified or on the finite list, so a search always ends
  let ends (e n : ℕ) : Bool := (readout S n (q e)).isSome || (p e n || decide (e ∈ missed))
  have hends : Computable₂ ends := by
    have shown : Computable₂ fun e n : ℕ => (readout S n (q e)).isSome :=
      Primrec.option_isSome.to_comp.comp ((primrec_readout S).to_comp.comp Computable.snd (hq.comp Computable.fst))
    have listed : Computable₂ fun e _n : ℕ => decide (e ∈ missed) :=
      ((primrecPred_mem missed).decide.to_comp).comp Computable.fst
    exact Primrec.or.to_comp.comp shown (Primrec.or.to_comp.comp hp listed)
  have total (e : ℕ) : ∃ n, ends e n = true := by
    by_cases silent : Silent S (q e)
    · by_cases certified : C e
      · obtain ⟨n, yes⟩ := (spec e).mp certified
        exact ⟨n, by simp [ends, yes]⟩
      · exact ⟨0, by simp [ends, (mem_missed e).mpr ⟨silent, certified⟩]⟩
    · have : ∃ b, Forced S (q e) b := by
        simp only [Silent, not_and_or, not_not] at silent
        exact silent.elim (fun first => ⟨true, (forced_true_iff hS _).mpr first⟩)
          fun second => ⟨false, (forced_false_iff hS _).mpr second⟩
      obtain ⟨b, forced⟩ := this
      obtain ⟨n, shown⟩ := (readout_iff_forced hS _ _).mpr forced
      exact ⟨n, by simp [ends, shown]⟩
  obtain ⟨stage, search, ended⟩ : ∃ stage : ℕ → ℕ, Computable stage ∧ ∀ e, ends e (stage e) = true :=
    ⟨fun e => Nat.find (total e), (Partrec.rfind hends.partrec₂).of_eq_tot fun e => Nat.mem_rfind.mpr
      ⟨by simpa using (Nat.find_spec (total e)).symm, fun less => by simpa using Nat.find_min (total e) less⟩,
      fun e => Nat.find_spec (total e)⟩
  -- say yes when the search ends with the first output
  let decides (e : ℕ) : Bool := decide (readout S (stage e) (q e) = some true)
  have hdecides : Computable decides :=
    (Primrec.eq.comp Primrec.id (Primrec.const (some true))).decide.to_comp.comp
      ((primrec_readout S).to_comp.comp search hq)
  refine inseparable ⟨fun e => decides e = true, ComputablePred.computable_iff.mpr ⟨decides, hdecides, rfl⟩,
    fun e first => ?_, fun e second => ?_⟩
  · -- the search ends with an answer, because the question is not open, and the answer is the forced one
    have forced := (forced_true_iff hS (q e)).mpr first
    have settled : ¬ Silent S (q e) := fun silent => silent.1 first
    have ended := ended e
    simp only [ends, Bool.or_eq_true, decide_eq_true_eq] at ended
    have value : ∃ b, readout S (stage e) (q e) = some b := by
      rcases ended with shown | certified | listed
      · exact Option.isSome_iff_exists.mp shown
      · exact absurd (sound e ((spec e).mpr ⟨_, certified⟩)) settled
      · exact absurd ((mem_missed e).mp listed).1 settled
    obtain ⟨b, shown⟩ := value
    have right := (readout_iff_forced hS (q e) b).mp ⟨_, shown⟩
    cases b with
    | true => simpa [decides] using shown
    | false => exact absurd ((forced_false_iff hS _).mp right) (hS.not_both first)
  · intro yes
    simp only [decides, decide_eq_true_eq] at yes
    have right := (readout_iff_forced hS (q e) true).mp ⟨_, yes⟩
    exact hS.not_both ((forced_true_iff hS _).mp right) second

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
