module

public import Mettapedia.Logic.FutureLTL
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Measurable temporal truth and the canonical tableau run

Every future-LTL property is a measurable event on infinite paths when
its atoms are measurable. The full word fixes the unique recurrent,
locally consistent tableau history. Its probability law is obtained by
pushing forward the original law. Its first state can depend on a later
letter even when the present letter is fully observed.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.Hypercube.TemporalPathMeasure

open MeasureTheory Mettapedia.Logic.FutureLTL
variable {A P : Type} [MeasurableSpace A]
variable (read : A → P → Bool) (atoms : ∀ p, MeasurableSet {a | read a p = true})

include atoms in
theorem measurable_holds (f : Formula P) (t : Nat) : MeasurableSet {w : Nat → A | Holds read w f t} := by
  induction f generalizing t with
  | top => exact MeasurableSet.univ
  | atom p => exact (atoms p).preimage (measurable_pi_apply t)
  | neg p ih => exact (ih t).compl
  | conj p q ih jh => exact (ih t).inter (jh t)
  | next p ih => exact ih _
  | untilF p q ih jh =>
    change MeasurableSet {w : Nat → A | ∃ d, Holds read w q (t+d) ∧ ∀ i < d, Holds read w p (t+i)}
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun d => (jh (t+d)).inter (by
      change MeasurableSet {w : Nat → A | ∀ i, ∀ _ : i < d, Holds read w p (t+i)}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ih (t+i))

variable [DecidableEq P]

/-- Fairness here is the discharge condition for each until formula. -/
def Legal (f : Formula P) (w : Nat → A) (run : Nat → State f) :=
  (∀ t, edge read f (run t) (w t) (run (t+1)) = true) ∧
  (∀ j : Obligation f, ∀ N, ∃ t ≥ N, accepting f j (run t) = true)

omit [MeasurableSpace A] in
theorem unique_run (f : Formula P) (w : Nat → A) : ∃! run, Legal read f w run := by
  refine ⟨truth read w f,⟨truth_legal read w f,truth_fair read w f⟩,?_⟩
  intro other ok
  funext t
  apply Subtype.ext
  ext p
  by_cases belongs : p ∈ f.subformulas
  · exact (truth_lemma read w f other ok.1 ok.2 p belongs t).trans (in_truth read w belongs t).symm
  · have outside (s : State f) : p ∉ s.val := fun h => belongs (Finset.mem_powerset.mp s.property h)
    simp [outside]

include atoms in
theorem measurable_truth (f : Formula P) [MeasurableSpace (State f)] :
    Measurable (fun (w : Nat → A) t => truth read w f t) := by
  apply Measurable.of_eval
  intro t
  apply measurable_to_countable'
  intro s
  classical
  let test (p : ↥f.subformulas) := {w : Nat → A | Holds read w p.val t}
  have identity : (fun w => truth read w f t) ⁻¹' {s} =
      ⋂ p : ↥f.subformulas, if p.val ∈ s.val then test p else (test p)ᶜ := by
    ext w
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iInter]
    constructor
    · intro same p
      have eq := in_truth read w (f := f) p.property t
      rw [same] at eq
      split
      · rename_i mem; exact eq.mp mem
      · rename_i miss; exact fun h => miss (eq.mpr h)
    · intro all
      apply Subtype.ext
      ext p
      by_cases inF : p ∈ f.subformulas
      · rw [in_truth read w inF t]
        have hp := all ⟨p,inF⟩
        by_cases inside : p ∈ s.val
        · have yes : w ∈ test ⟨p,inF⟩ := by simpa only [ite_eq_left inside] using hp
          exact ⟨fun _ => inside,fun _ => yes⟩
        · have no : w ∈ (test ⟨p,inF⟩)ᶜ := by simpa only [ite_eq_right inside] using hp
          exact ⟨fun h => (no h).elim,fun h => (inside h).elim⟩
      · have outside (v : State f) : p ∉ v.val := fun h => inF (Finset.mem_powerset.mp v.property h)
        simp [outside]
  rw [identity]
  apply MeasurableSet.iInter
  intro p
  split <;> first | exact measurable_holds read atoms p.val t | exact (measurable_holds read atoms p.val t).compl

include atoms in
theorem truth_law (f : Formula P) [MeasurableSpace (State f)] [MeasurableSingletonClass (State f)]
    (μ : Measure (Nat → A)) :
    (μ.map (fun w t => truth read w f t)) {r | initial f (r 0) = true} =
      μ {w | Holds read w f 0} := by
  have ev : MeasurableSet {r : Nat → State f | initial f (r 0) = true} :=
    (Set.toFinite {s : State f | initial f s = true}).measurableSet.preimage (measurable_pi_apply 0)
  rw [Measure.map_apply (measurable_truth read atoms f) ev]
  congr 1
  ext w
  exact decide_eq_true_iff.trans (in_truth read w f.member_self 0)

/-- The current letter cannot in general select the legal initial
tableau state. Strong next already separates two such continuations. -/
theorem next_depends_on_future :
    ∃ w v : Nat → Bool, w 0 = v 0 ∧
      truth (fun b (_ : Unit) => b) w (.next (.atom ())) 0 ≠
      truth (fun b (_ : Unit) => b) v (.next (.atom ())) 0 := by
  let bit := fun (b : Bool) (_ : Unit) => b
  let f : Formula Unit := .next (.atom ())
  let w := fun t : Nat => decide (t = 1)
  let v := fun _ : Nat => false
  refine ⟨w,v,rfl,?_⟩
  intro identical
  have inside : f ∈ (truth bit w f 0).val := (in_truth bit w f.member_self 0).mpr rfl
  rw [show truth bit w f 0 = truth bit v f 0 from identical] at inside
  exact Bool.noConfusion ((in_truth bit v f.member_self 0).mp inside)

end Mettapedia.ProbabilityTheory.Hypercube.TemporalPathMeasure
