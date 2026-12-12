module

public import Mettapedia.ProbabilityTheory.Hypercube.QualitativeFirstPassage
public import Mettapedia.ProbabilityTheory.Hypercube.MeasurableModels
public import Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel

/-! # Eventual detection under the canonical Markov trajectory measure

A finite prefix cylinder fixes the current state. Splitting it by its
next coordinate gives the first-passage recurrence. Continuity from below
then identifies the probability of the eventual-hit event on infinite
paths with the limit of the finite-horizon computations.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.FirstPassagePathLaw

open MeasureTheory Filter Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiHard
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiRecurrence (cylinder)
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel
open QualitativeFirstPassage
open scoped ENNReal

variable {k : Nat}
abbrev Path (k : Nat) := Nat → Fin k

noncomputable def model (K : Fin k → Prob (Fin k)) (s : Fin k) : MarkovParam k where
  init := ⟨Measure.dirac s, inferInstance⟩
  trans x := ⟨(MeasurableModels.toPMF (K x)).toMeasure,inferInstance⟩

private theorem measurable_cyl (w : List (Fin k)) : MeasurableSet (cylinder w) :=
  MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply i.val) measurable_const

private theorem cylinder_snoc (ω : Path k) (past : List (Fin k)) (x : Fin k) :
    ω ∈ cylinder (past ++ [x]) ↔ ω ∈ cylinder past ∧ ω past.length = x := by
  simp only [Exchangeability.MarkovDeFinettiRecurrence.cylinder,Set.mem_iInter,Set.mem_ofPred_eq]
  constructor
  · intro all
    constructor
    · intro i
      have h := all ⟨i.val,by simp⟩
      simpa [List.getElem_append_left i.isLt] using h
    · have h := all ⟨past.length,by simp⟩
      simpa using h
  · rintro ⟨before,last⟩ i
    by_cases earlier : i.val < past.length
    · simpa [List.getElem_append_left earlier] using before ⟨i.val,earlier⟩
    · have atEnd : i.val = past.length := by have hi := i.isLt; simp at hi; omega
      rw [List.getElem_concat_length atEnd,atEnd,last]

private theorem first_mass (K : Fin k → Prob (Fin k)) (s : Fin k) :
    markovSequenceMeasure (model K s) (cylinder [s]) = 1 := by
  rw [markovSequenceMeasure_cylinder_eq_wordProb]
  simp only [wordProb,wordProbNN,wordProbAux,mul_one,initProb,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact Measure.dirac_apply_of_mem (Set.mem_singleton s)

private theorem snoc_mass (K : Fin k → Prob (Fin k)) (s : Fin k) (past : List (Fin k)) (x y : Fin k) :
    let μ := markovSequenceMeasure (model K s)
    μ (cylinder ((past ++ [x]) ++ [y])) =
      μ (cylinder (past ++ [x])) * ENNReal.ofReal ((K x).1 y) := by
  simp only [markovSequenceMeasure_cylinder_eq_wordProb]
  rw [wordProb_append_singleton_of_ne_nil _ _ (by simp)]
  simp only [List.getLast_concat,stepProb, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  apply congrArg (_ * ·)
  exact PMF.toMeasure_apply_singleton (MeasurableModels.toPMF (K x)) y (MeasurableSet.singleton y)

def window (goal : Fin k → Bool) : Nat → List (Fin k) → Fin k → Set (Path k)
  | 0,past,x => if goal x then cylinder (past ++ [x]) else ∅
  | n+1,past,x => if goal x then cylinder (past ++ [x]) else ⋃ y, window goal n (past ++ [x]) y

theorem measurable_window (goal : Fin k → Bool) (n : Nat) (past : List (Fin k)) (x : Fin k) :
    MeasurableSet (window goal n past x) := by
  induction n generalizing past x with
  | zero => unfold window; split <;> first | exact measurable_cyl _ | exact MeasurableSet.empty
  | succ n ih => unfold window; split <;> first | exact measurable_cyl _ | exact MeasurableSet.iUnion (ih _)

theorem window_spec (goal : Fin k → Bool) (n : Nat) (past : List (Fin k)) (x : Fin k) (ω : Path k) :
    ω ∈ window goal n past x ↔ ω ∈ cylinder (past ++ [x]) ∧
      ∃ j ≤ n, goal (ω (past.length+j)) = true := by
  induction n generalizing past x with
  | zero =>
    rw [window]
    by_cases success : goal x = true
    · rw [ite_eq_left success]
      exact ⟨fun mem => ⟨mem,0,le_rfl,by simpa [(cylinder_snoc ω past x).mp mem |>.2] using success⟩,And.left⟩
    · rw [ite_eq_right success]
      refine ⟨False.elim,?_⟩
      rintro ⟨mem,j,hj,yes⟩
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact success (by simpa [((cylinder_snoc ω past x).mp mem).2] using yes)
  | succ n ih =>
    rw [window]
    by_cases success : goal x = true
    · rw [ite_eq_left success]
      exact ⟨fun mem => ⟨mem,0,Nat.zero_le _,by simpa [((cylinder_snoc ω past x).mp mem).2] using success⟩,And.left⟩
    · rw [ite_eq_right success, Set.mem_iUnion]
      constructor
      · rintro ⟨y,hit⟩
        obtain ⟨mem,j,hj,yes⟩ := (ih _ y).mp hit
        refine ⟨((cylinder_snoc ω _ y).mp mem).1,j+1,by omega,?_⟩
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using yes
      · rintro ⟨mem,j,hj,yes⟩
        cases j with
        | zero => exact (success (by simpa [((cylinder_snoc ω past x).mp mem).2] using yes)).elim
        | succ j =>
          let y := ω (past ++ [x]).length
          refine ⟨y,(ih _ y).mpr ⟨(cylinder_snoc ω _ y).mpr ⟨mem,rfl⟩,j,by omega,?_⟩⟩
          simpa [Nat.add_assoc,Nat.add_comm 1 j] using yes

theorem window_law (K : Fin k → Prob (Fin k)) (s : Fin k) (goal : Fin k → Bool)
    (n : Nat) (past : List (Fin k)) (x : Fin k) :
    let μ := markovSequenceMeasure (model K s)
    μ (window goal n past x) = μ (cylinder (past ++ [x])) * ENNReal.ofReal (byTime K goal n x) := by
  dsimp only
  induction n generalizing past x with
  | zero => cases h : goal x <;> simp [window,byTime_zero,h]
  | succ n ih =>
    cases h : goal x with
    | true => simp [window,byTime_successor,h]
    | false =>
      simp only [window, h, Bool.false_eq_true, ↓reduceIte, byTime_successor]
      rw [measure_iUnion _ (measurable_window goal n (past ++ [x])), tsum_fintype]
      · simp only [ih,snoc_mass]
        rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg ((K x).2.1 y) (byTime_range K goal n y).1),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [ENNReal.ofReal_mul ((K x).2.1 y),mul_assoc]
      · intro y z different
        apply Set.disjoint_left.mpr
        intro ω left right
        have a := ((cylinder_snoc ω _ y).mp ((window_spec goal n _ y ω).mp left).1).2
        have b := ((cylinder_snoc ω _ z).mp ((window_spec goal n _ z ω).mp right).1).2
        exact different (a.symm.trans b)

/-- Probability on full infinite paths, including processes which can
run forever. The measure here is constructed from K and the initial
point by the existing countable-time trajectory kernel. -/
theorem event_law (K : Fin k → Prob (Fin k)) (s : Fin k) (goal : Fin k → Bool) :
    markovSequenceMeasure (model K s) {ω | ∃ t, goal (ω t) = true} = ENNReal.ofReal (limit K goal s) := by
  let μ := markovSequenceMeasure (model K s)
  let windows := fun n => window goal n [] s
  let event : Set (Path k) := {ω | ∃ t, goal (ω t) = true}
  have increasing : Monotone windows := by
    intro n m le ω hit
    obtain ⟨starts,j,bound,success⟩ := (window_spec goal n [] s ω).mp hit
    exact (window_spec goal m [] s ω).mpr ⟨starts,j,bound.trans le,success⟩
  have union_eq : (⋃ n, windows n) = event ∩ cylinder [s] := by
    ext ω
    constructor
    · intro member
      obtain ⟨n,within⟩ := Set.mem_iUnion.mp member
      obtain ⟨starts,j,_,hit⟩ := (window_spec goal n [] s ω).mp within
      exact ⟨⟨j,by simpa using hit⟩,starts⟩
    · rintro ⟨⟨j,hit⟩,starts⟩
      exact Set.mem_iUnion.mpr ⟨j,(window_spec goal j [] s ω).mpr ⟨starts,j,le_rfl,by simpa using hit⟩⟩
  have one : μ (cylinder [s]) = 1 := first_mass K s
  have full : μ (cylinder [s])ᶜ = 0 := by rw [measure_compl (measurable_cyl _) (measure_ne_top _ _),one,measure_univ,tsub_self]
  have window_mass (n : Nat) : μ (windows n) = ENNReal.ofReal (byTime K goal n s) := by
    simpa only [μ,windows,List.nil_append, first_mass,one_mul] using window_law K s goal n [] s
  have toEvent := tendsto_measure_iUnion_atTop (μ := μ) increasing
  rw [union_eq, measure_inter_conull full] at toEvent
  have toLimit := ENNReal.tendsto_ofReal (tends K goal s)
  have same : (μ ∘ windows) = fun n => ENNReal.ofReal (byTime K goal n s) := funext window_mass
  rw [same] at toEvent
  exact tendsto_nhds_unique toEvent toLimit

theorem almost_sure_iff (K : Fin k → Prob (Fin k)) (s : Fin k) (goal : Fin k → Bool) :
    markovSequenceMeasure (model K s) {ω | ∃ t, goal (ω t) = true} = 1 ↔
      ∀ u, Reach K goal s u → ∃ t, Reach K goal u t ∧ goal t = true := by
  rw [event_law, ENNReal.ofReal_eq_one, one_iff]

theorem decision_iff (rows : Fin k → Finset (Fin k)) (K : Fin k → Prob (Fin k))
    (support : ∀ x y, y ∈ rows x ↔ 0 < (K x).1 y) (s : Fin k) (goal : Fin k → Bool) :
    certain rows goal s = true ↔ markovSequenceMeasure (model K s) {ω | ∃ t, goal (ω t) = true} = 1 := by
  rw [event_law, ENNReal.ofReal_eq_one, certain_iff K goal rows support]

end Mettapedia.ProbabilityTheory.Hypercube.FirstPassagePathLaw
