module

public import Mettapedia.ProbabilityTheory.Hypercube.ObserverPathMeasure
public import Mettapedia.ProbabilityTheory.Hypercube.FirstPassagePathLaw
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # A finite Markov chain paired with an observer

The observer reads the initial state and each later destination. The
resulting path law is the ordinary Markov law on the product. Thus the
chance that a history monitor ever accepts is a first-passage probability
even when the original state's present value cannot answer the question.
-/

@[expose] public section
namespace Mettapedia.ProbabilityTheory.Hypercube.MarkovObserverProduct

open MeasureTheory Mettapedia.InformationTheory
open RectangularPathLaw.Stream (law cylinder cylinder_measurable cylinder_nil)
open ObserverPathMeasure (recorded annotate)
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open scoped ENNReal

variable {X Y Q : Type*}

noncomputable def homogeneous [Fintype X] [DecidableEq X] (K : X → Prob X) (s : X) (w : List X) : Prob X :=
  w.getLast?.elim (Prob.dirac s) K

@[simp] theorem homogeneous_nil [Fintype X] [DecidableEq X] (K : X → Prob X) (s : X) :
    homogeneous K s [] = Prob.dirac s := rfl

@[simp] theorem homogeneous_snoc [Fintype X] [DecidableEq X] (K : X → Prob X) (s x : X) (w : List X) :
    homogeneous K s (w++[x]) = K x := by simp [homogeneous]

section Equality
variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Transition laws need only agree at prefixes with positive probability. -/
theorem law_congr (K L : List X → Prob X)
    (agree : ∀ w, law K (cylinder w) ≠ 0 → K w = L w) : law K = law L := by
  apply ObserverPathMeasure.ext_cylinders
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [cylinder_nil]
  | append_singleton w x ih =>
    rw [RectangularPathLaw.Stream.extend,RectangularPathLaw.Stream.extend,← ih]
    by_cases zero : law K (cylinder w) = 0
    · simp [zero]
    · rw [agree w zero]

end Equality

section Renaming
variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

def rename (e : X ≃ Y) (path : Nat → X) (n : Nat) := e (path n)

omit [Fintype Y] [DecidableEq Y] [MeasurableSingletonClass Y] in
theorem measurable_rename (e : X ≃ Y) : Measurable (rename e) :=
  Measurable.of_eval fun t =>
    (show Measurable (e : X → Y) from measurable_of_countable _).comp (measurable_pi_apply t)

noncomputable def renamed (e : X ≃ Y) (K : List X → Prob X) (w : List Y) :=
  Prob.coarsen (K (w.map e.symm)) e

omit [Fintype X] [Fintype Y] [DecidableEq Y] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem rename_preimage (e : X ≃ Y) (w : List Y) :
    rename e ⁻¹' cylinder w = cylinder (w.map e.symm) := by
  ext path
  change (∀ i : Fin w.length, e (path i.val) = w.get i) ↔ _
  constructor
  · intro h i
    have eq := congrArg e.symm (h ⟨i.val,by simpa using i.isLt⟩)
    simpa using eq
  · intro h i
    have eq := congrArg e (h ⟨i.val,by simp⟩)
    simpa using eq

theorem rename_law (e : X ≃ Y) (K : List X → Prob X) :
    (law K).map (rename e) = law (renamed e K) := by
  have meas := measurable_rename e
  let _ : IsProbabilityMeasure ((law K).map (rename e)) := inferInstance
  apply ObserverPathMeasure.ext_cylinders
  intro w
  rw [Measure.map_apply meas (cylinder_measurable _),rename_preimage]
  induction w using List.reverseRecOn with
  | nil => simp [cylinder_nil]
  | append_singleton w y ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,RectangularPathLaw.Stream.extend,ih]
    have projection := FiniteRV.pushforward_of_injective (K (w.map e.symm)).1 e e.injective (e.symm y)
    rw [e.apply_symm_apply] at projection
    rw [show (renamed e K w).1 y = (K (w.map e.symm)).1 (e.symm y) from projection]

/-- Bijective changes of the state codes preserve the entire homogeneous
trajectory law, including its initial distribution. -/
theorem rename_homogeneous [DecidableEq X] (e : X ≃ Y) (K : X → Prob X) (s : X) :
    (law (homogeneous K s)).map (rename e) =
      law (homogeneous (fun y => Prob.coarsen (K (e.symm y)) e) (e s)) := by
  rw [rename_law]
  apply congrArg law
  funext w
  induction w using List.reverseRecOn with
  | nil => simp [renamed,Prob.coarsen_dirac]
  | append_singleton w y _ => simp [renamed]

end Renaming

section Product
variable [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable [Fintype Q] [DecidableEq Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]

noncomputable def productRows (δ : Q → X → Q) (K : X → Prob X) (z : X × Q) : Prob (X × Q) :=
  Prob.coarsen (K z.1) (fun y => (y,δ z.2 y))

theorem product_law (δ : Q → X → Q) (q : Q) (K : X → Prob X) (s : X) :
    (law (homogeneous K s)).map (recorded δ q) = law (homogeneous (productRows δ K) (s,δ q s)) := by
  rw [ObserverPathMeasure.recorded_law]
  apply law_congr
  intro w possible
  have form : annotate δ q (w.map Prod.fst) = w := by
    by_contra bad
    rw [ObserverPathMeasure.cylinder_law,ite_eq_right bad] at possible
    contradiction
  induction w using List.reverseRecOn with
  | nil => simp [ObserverPathMeasure.rows,Prob.coarsen_dirac]
  | append_singleton w z _ =>
    obtain ⟨x,t⟩ := z
    simp only [List.map_append,List.map_cons,List.map_nil,ObserverPathMeasure.annotate_snoc] at form
    have last := List.append_inj_right' form (by simp)
    have update : δ ((w.map Prod.fst).foldl δ q) x = t := congrArg Prod.snd (List.cons.inj last).1
    simp [ObserverPathMeasure.rows,productRows,update]

end Product

section FiniteChain
open Mettapedia.ProbabilityTheory.Exchangeability
open MarkovDeFinettiHard (wordProb wordProbNN wordProbAux initProb stepProb)
open MarkovDeFinettiSequenceKernel (markovSequenceMeasure_cylinder_eq_wordProb wordProb_append_singleton_of_ne_nil)
variable {k : Nat}

private theorem same_cylinder (w : List (Fin k)) : cylinder w = MarkovDeFinettiRecurrence.cylinder w := by
  ext path
  change (∀ i : Fin w.length, _) ↔ _
  simp only [MarkovDeFinettiRecurrence.cylinder,Set.mem_iInter,Set.mem_ofPred_eq]
  rfl

/-- The homogeneous history kernel agrees, as a measure, with the
Markov chain used by the finite first-passage arithmetic. -/
theorem chain_law (K : Fin k → Prob (Fin k)) (s : Fin k) :
    law (homogeneous K s) = markovSequenceMeasure (FirstPassagePathLaw.model K s) := by
  apply ObserverPathMeasure.ext_cylinders
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [cylinder_nil]
  | append_singleton w x ih =>
    rw [RectangularPathLaw.Stream.extend,ih,same_cylinder,same_cylinder,
      markovSequenceMeasure_cylinder_eq_wordProb,markovSequenceMeasure_cylinder_eq_wordProb]
    cases w using List.reverseRecOn with
    | nil =>
      by_cases eq : x = s
      · subst x
        simp [wordProb,wordProbNN,wordProbAux,initProb,FirstPassagePathLaw.model]
        simp [Set.indicator,Set.singleton]
      · simp [wordProb,wordProbNN,wordProbAux,initProb,FirstPassagePathLaw.model,eq]
        simp [Set.indicator,Set.singleton,Ne.symm eq]
    | append_singleton w y _ =>
      rw [wordProb_append_singleton_of_ne_nil _ (w++[y]) (by simp) x]
      simp only [List.getLast_concat,homogeneous_snoc,stepProb,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      apply congrArg (_ * ·)
      exact (PMF.toMeasure_apply_singleton (MeasurableModels.toPMF (K y)) x (MeasurableSet.singleton x)).symm

end FiniteChain
end Mettapedia.ProbabilityTheory.Hypercube.MarkovObserverProduct
