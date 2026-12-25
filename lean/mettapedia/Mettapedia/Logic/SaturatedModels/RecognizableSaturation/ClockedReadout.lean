module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedInstances
public import Mettapedia.GSLT.Control.ResumableSearch.Cursor

/-!
# What a run can and cannot say about `sep`

The answers forced by the clocked theory are listed by a resumable search (`answers`): soundly, and
completely for the queries that are forced. For an inseparable system

* some query of a computable list is forced neither way (`exists_silent`);
* two models with the same carrier and the same functions, so with the same bounded runs, differ in
  that one answer and nowhere else (`differ_at_one_query`);
* a search that has published nothing has then listed every forced answer, but no algorithm recognizes
  the queries for which this is so (`no_exhaustion_test`).

The last section says for each of the three systems and each of the eight subsets of optional clauses
whether there is a finite model.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.GSLT.Control.ResumableSearch
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

variable {S : System}

/-! ## Reaching an output is enumerable -/

theorem reaches_re (S : System) (o : BTree) : REPred fun x => S.Reach x o := by
  have hdec : Primrec₂ fun (x : BTree) (n : ℕ) => decide (S.next^[n] x = o) :=
    (Primrec.eq.comp (Primrec.nat_iterate Primrec.snd Primrec.fst
      (S.primrec_next.comp Primrec.snd).to₂) (Primrec.const _)).decide
  exact (Partrec.rfind hdec.to_comp.partrec₂).dom_re.of_eq fun x =>
    Nat.rfind_dom.trans (by simp [System.Reach])

/-- Neither output is ever reached. -/
def Silent (S : System) (x : BTree) : Prop := ¬ S.Reach x S.out0 ∧ ¬ S.Reach x S.out1

/-- If the silent queries of a computable list were recognizable, the two output classes could be
separated along it. -/
theorem silent_not_computable (hS : S.Deterministic) {q : ℕ → BTree} (hc : Computable q)
    (hq : InseparableAlong S q) : ¬ ComputablePred fun e => Silent S (q e) := by
  intro h
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  have hs : ∀ e, Silent S (q e) ↔ f e = true := fun e => Iff.of_eq (congrFun he e)
  apply least_sep_not_computable hS hq
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨(reaches_re S S.out0).comp hc, ?_⟩
  have hdec : Computable₂ fun (e n : ℕ) => f e || decide (S.next^[n] (q e) = S.out1) := by
    have h1 : Computable₂ fun (e n : ℕ) => decide (S.next^[n] (q e) = S.out1) := by
      have : Primrec₂ fun (x : BTree) (n : ℕ) => decide (S.next^[n] x = S.out1) :=
        (Primrec.eq.comp (Primrec.nat_iterate Primrec.snd Primrec.fst
          (S.primrec_next.comp Primrec.snd).to₂) (Primrec.const _)).decide
      exact this.to_comp.comp (hc.comp Computable.fst) Computable.snd
    exact Primrec.or.to_comp.comp (hf.comp Computable.fst) h1
  refine (Partrec.rfind hdec.partrec₂).dom_re.of_eq fun e => Nat.rfind_dom.trans ?_
  have hn : ∀ n, true ∈ (Part.some (f e || decide (S.next^[n] (q e) = S.out1))) ↔
      f e = true ∨ S.next^[n] (q e) = S.out1 := fun n => by
    rw [Part.mem_some_iff, eq_comm, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, hm, -⟩ h0
    rcases (hn n).mp hm with h1 | h1
    · exact ((hs e).mpr h1).1 h0
    · exact hS.not_both h0 ⟨n, h1⟩
  · intro h0
    by_cases h1 : S.Reach (q e) S.out1
    · obtain ⟨n, h1⟩ := h1
      exact ⟨n, (hn n).mpr (.inr h1), fun _ => trivial⟩
    · exact ⟨0, (hn 0).mpr (.inl ((hs e).mp ⟨h0, h1⟩)), fun _ => trivial⟩

/-- Some query of the list reaches neither output. -/
theorem exists_silent (hS : S.Deterministic) {q : ℕ → BTree} (hc : Computable q)
    (hq : InseparableAlong S q) : ∃ e, Silent S (q e) := by
  by_contra h
  push Not at h
  exact silent_not_computable hS hc hq
    (ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const _, by
      funext e
      simp [h e]⟩)

/-! ## Two models that differ in one answer -/

/-- At a silent query two models of all clauses differ, although they have the same carrier, the same
functions and the same answers everywhere else. -/
theorem differ_at_one_query (hS : S.Deterministic) (k : Switches) {x : BTree} (hx : Silent S x) :
    ∃ sep sep' : BTree → Prop, Theory S k (data S sep) ∧ Theory S k (data S sep') ∧
      ¬ sep x ∧ sep' x ∧ ∀ y, y ≠ x → (sep y ↔ sep' y) := by
  refine ⟨fun y => S.Reach y S.out0, fun y => S.Reach y S.out0 ∨ y = x,
    (data_theory_iff hS k _).mpr ⟨fun _ _ h => h, fun _ _ h1 h0 => hS.not_both h0 h1⟩,
    (data_theory_iff hS k _).mpr ⟨fun _ _ h => .inl h, ?_⟩, hx.1, .inr rfl, fun y hy => by simp [hy]⟩
  rintro _ y h1 (h0 | rfl)
  · exact hS.not_both h0 h1
  · exact hx.2 h1

/-- For the machine there are such models. -/
theorem machine_two_models : ∃ x : BTree, ∃ sep sep' : BTree → Prop,
    Theory machine ⟨true, true, true⟩ (data machine sep) ∧
    Theory machine ⟨true, true, true⟩ (data machine sep') ∧
    (∀ t y, (data machine sep).run t y = (data machine sep').run t y) ∧
    ¬ sep x ∧ sep' x ∧ ∀ y, y ≠ x → (sep y ↔ sep' y) := by
  obtain ⟨c, hc⟩ := exists_hard_queries
  obtain ⟨e, he⟩ := exists_silent machine_deterministic (primrec_query c).to_comp hc
  obtain ⟨sep, sep', h, h', h0, h1, h2⟩ :=
    differ_at_one_query machine_deterministic ⟨true, true, true⟩ he
  exact ⟨_, sep, sep', h, h', fun _ _ => rfl, h0, h1, h2⟩

/-! ## The answers as a resumable search -/

/-- The forced answers to `sep x`, offered by running `x` for `n` steps. -/
def answers (hS : S.Deterministic) (x : BTree) : Presentation Unit Bool (Forced S x) where
  offer _ n := (readout S n x).toList
  sound _ n b h := (readout_iff_forced hS x b).mp ⟨n, Option.mem_toList.mp h⟩
  complete b h := by
    obtain ⟨n, hn⟩ := (readout_iff_forced hS x b).mpr h
    exact ⟨(), n, Option.mem_toList.mpr hn⟩

/-- Round `n` runs for `n` steps. -/
def steps : Schedule Unit := fun n => [((), n)]

theorem steps_covers : steps.Covers := fun _ n => ⟨n, by simp [steps]⟩

/-- Every published answer holds in all models, and every answer that holds in all models is
published after finitely many further rounds. -/
theorem published_iff_forced (hS : S.Deterministic) (x : BTree) (b : Bool)
    (c : Cursor (batchOf (answers hS x) steps)) :
    (∃ k, b ∈ (c.resume k).published) ↔ Forced S x b :=
  ⟨fun ⟨k, hk⟩ => Presentation.published_valid _ _ (c.resume k) hk,
    fun h => (answers hS x).eventually steps_covers c h⟩

/-- Before the first round everything has been published exactly for the silent queries. -/
theorem start_exhausts_iff (hS : S.Deterministic) (x : BTree) :
    (Cursor.start : Cursor (batchOf (answers hS x) steps)).Exhausts (Forced S x) ↔ Silent S x := by
  constructor
  · intro h
    exact ⟨fun h0 => by simpa [Cursor.start] using h true ((forced_true_iff hS x).mpr h0),
      fun h1 => by simpa [Cursor.start] using h false ((forced_false_iff hS x).mpr h1)⟩
  · rintro ⟨h0, h1⟩ b hb
    cases b with
    | true => exact (h0 ((forced_true_iff hS x).mp hb)).elim
    | false => exact (h1 ((forced_false_iff hS x).mp hb)).elim

/-- **No exhaustion test.** The search never says anything wrong and misses no forced answer, but no
algorithm tells for which queries nothing will come. -/
theorem no_exhaustion_test (hS : S.Deterministic) {q : ℕ → BTree} (hc : Computable q)
    (hq : InseparableAlong S q) : ¬ ComputablePred fun e =>
      (Cursor.start : Cursor (batchOf (answers hS (q e)) steps)).Exhausts (Forced S (q e)) := by
  intro h
  exact silent_not_computable hS hc hq (h.of_eq fun e => start_exhausts_iff hS (q e))

/-! ## Finite models for each choice of clauses -/

/-- If the equations have no finite model with `h0 ≠ h1`, a finite model exists exactly when both
that clause and one of the two clauses for `sep` are missing. -/
theorem finite_iff_of_no_finite_core
    (h : ∀ (I : Structure) [Finite I.D], Core S I → I.h0 = I.h1) (k : Switches) :
    (∃ I : Structure, Finite I.D ∧ Theory S k I) ↔ k.dist = false ∧ ¬ (k.c1 = true ∧ k.c2 = true) := by
  constructor
  · rintro ⟨I, hI, hT⟩
    have e := h I hT.toCore
    refine ⟨Bool.eq_false_iff.mpr fun hd => hT.dist hd e, fun ⟨h1, h2⟩ => ?_⟩
    exact hT.dist_of_separators h1 h2 e
  · obtain ⟨d, c1, c2⟩ := k
    rintro ⟨rfl, hk⟩
    exact ⟨_, inferInstanceAs (Finite Unit), onePoint_theory S hk⟩

theorem machine_finite_iff (k : Switches) : (∃ I : Structure, Finite I.D ∧ Theory machine k I) ↔
    k.dist = false ∧ ¬ (k.c1 = true ∧ k.c2 = true) :=
  finite_iff_of_no_finite_core (fun I _ h => machine_no_finite_core I h) k

theorem compare_finite_iff (k : Switches) : (∃ I : Structure, Finite I.D ∧ Theory compare k I) ↔
    k.dist = false ∧ ¬ (k.c1 = true ∧ k.c2 = true) :=
  finite_iff_of_no_finite_core (fun I _ h => compare_no_finite_core I h) k

theorem parity_finite_all (k : Switches) : ∃ I : Structure, Finite I.D ∧ Theory parity k I := by
  obtain ⟨I, hI, h⟩ := parity_finite
  exact ⟨I, hI, { h with
    dist := fun _ => h.dist rfl
    c1 := fun _ => h.c1 rfl
    c2 := fun _ => h.c2 rfl }⟩

#print axioms machine_two_models
#print axioms no_exhaustion_test
#print axioms published_iff_forced
#print axioms machine_finite_iff
#print axioms compare_finite_iff
#print axioms parity_finite_all

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
