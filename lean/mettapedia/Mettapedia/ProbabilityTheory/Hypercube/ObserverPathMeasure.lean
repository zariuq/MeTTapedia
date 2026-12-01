import Mettapedia.ProbabilityTheory.Hypercube.RectangularPathLaw
import Mettapedia.Logic.StreamPrefix

/-! # Deterministic observers of stochastic histories

Attaching a monitor state to each letter pushes the original trajectory
measure forward along deterministic annotation. The kernel may depend on
the entire observed history. Each mass is sampled just once, including
when several histories reach the same monitor state.
-/
namespace Mettapedia.ProbabilityTheory.Hypercube.ObserverPathMeasure

open Mettapedia.InformationTheory MeasureTheory
open RectangularPathLaw.Stream (law cylinder cylinder_nil cylinder_measurable)
open scoped ENNReal

variable {X Q : Type*}

export Mettapedia.Logic.StreamPrefix (wordAt prefix_length prefix_succ)

theorem cylinder_prefix (path : Nat → X) (w : List X) :
    path ∈ cylinder w ↔ wordAt path w.length = w := by
  refine Iff.trans ?_ (Mettapedia.Logic.StreamPrefix.completes_iff path w)
  exact ⟨fun agrees i hi => agrees ⟨i,hi⟩,fun agrees i => agrees i.val i.isLt⟩

section Measures
variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Initial-word cylinders determine a probability law even though a
measurable query can examine arbitrarily late coordinates. -/
theorem ext_cylinders {μ ν : Measure (Nat → X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (agree : ∀ w, μ (cylinder w) = ν (cylinder w)) : μ = ν := by
  let P := fun I : Finset Nat => μ.map (I.restrict (π := fun _ => X))
  apply (show IsProjectiveLimit μ P from fun _ => rfl).unique
  intro I
  let n := I.sup id + 1
  let cls := fun (p : Nat → X) (i : Fin n) => p i.val
  have mcls : Measurable cls := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have equal : ν.map cls = μ.map cls := by
    apply Measure.ext_of_singleton
    intro a
    have layout : cls ⁻¹' {a} = cylinder (List.ofFn a) := by
      ext p
      rw [cylinder_prefix]
      simp only [Set.mem_preimage,Set.mem_singleton_iff,List.length_ofFn,wordAt]
      exact ⟨fun h => congrArg List.ofFn h,fun h => List.ofFn_injective h⟩
    rw [Measure.map_apply mcls (MeasurableSet.singleton _),Measure.map_apply mcls (MeasurableSet.singleton _),
      layout,agree]
  let project := fun (v : Fin n → X) (i : I) => v ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have mp : Measurable project := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have reduced := congrArg (Measure.map project) equal
  have factor : project ∘ cls = I.restrict (π := fun _ => X) := rfl
  simpa only [Measure.map_map mp mcls,factor] using reduced

end Measures

variable (δ : Q → X → Q)

def annotate (q : Q) : List X → List (X × Q)
  | [] => []
  | x::xs => (x,δ q x) :: annotate (δ q x) xs

@[simp] theorem annotate_fst (q : Q) (w : List X) : (annotate δ q w).map Prod.fst = w := by
  induction w generalizing q with
  | nil => rfl
  | cons x xs ih => simp [annotate,ih]

theorem annotate_snoc (q : Q) (w : List X) (x : X) :
    annotate δ q (w++[x]) = annotate δ q w ++ [(x,δ (w.foldl δ q) x)] := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [annotate,ih]

def recorded (q : Q) (path : Nat → X) (n : Nat) : X × Q :=
  (path n,δ ((wordAt path n).foldl δ q) (path n))

theorem recorded_prefix (q : Q) (path : Nat → X) (n : Nat) :
    wordAt (recorded δ q path) n = annotate δ q (wordAt path n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefix_succ,prefix_succ,ih,annotate_snoc]; rfl

section Laws
variable [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable [Fintype Q] [DecidableEq Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]

/-- The physical history is the first projection. Given the next letter,
the next monitor state is determined by the prefix already observed. -/
noncomputable def rows (q : Q) (K : List X → Prob X) (w : List (X × Q)) : Prob (X × Q) :=
  let xs := w.map Prod.fst
  Prob.coarsen (K xs) fun x => (x,δ (xs.foldl δ q) x)

omit [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Q] [MeasurableSingletonClass Q] in
theorem rows_apply (q : Q) (K : List X → Prob X) (w : List (X × Q)) (x : X) (z : Q) :
    (rows δ q K w).1 (x,z) = if δ ((w.map Prod.fst).foldl δ q) x = z then (K (w.map Prod.fst)).1 x else 0 := by
  simp [rows,Prob.coarsen_apply,FiniteRV.pushforward_eq_sum_ite,Prod.mk.injEq,ite_and]

omit [DecidableEq X] [DecidableEq Q] [Fintype Q] [MeasurableSingletonClass Q] in
theorem measurable_recorded (q : Q) : Measurable (recorded δ q) := by
  apply measurable_pi_lambda
  intro n
  let observe (v : Fin (n+1) → X) := (v (Fin.last n),δ ((List.ofFn (fun i : Fin n => v i.castSucc)).foldl δ q) (v (Fin.last n)))
  have finiteMap : Measurable observe := measurable_of_countable _
  have take : Measurable (fun (path : Nat → X) (i : Fin (n+1)) => path i.val) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  exact finiteMap.comp take

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] in
private theorem pull (q : Q) (w : List (X × Q)) :
    (recorded δ q) ⁻¹' cylinder w = if annotate δ q (w.map Prod.fst) = w then cylinder (w.map Prod.fst) else ∅ := by
  ext path
  simp only [Set.mem_preimage,cylinder_prefix,recorded_prefix]
  by_cases valid : annotate δ q (w.map Prod.fst) = w
  · rw [if_pos valid,cylinder_prefix,List.length_map]
    constructor
    · intro h
      simpa using congrArg (List.map Prod.fst) h
    · intro h
      rwa [h]
  · rw [if_neg valid]
    refine ⟨?_,False.elim⟩
    intro h
    have projection : wordAt path w.length = w.map Prod.fst := by simpa using congrArg (List.map Prod.fst) h
    exact valid (projection ▸ h)

theorem cylinder_law (q : Q) (K : List X → Prob X) (w : List (X × Q)) :
    law (rows δ q K) (cylinder w) = if annotate δ q (w.map Prod.fst) = w then law K (cylinder (w.map Prod.fst)) else 0 := by
  induction w using List.reverseRecOn with
  | nil => simp [annotate,cylinder_nil,measure_univ]
  | append_singleton w z ih =>
    obtain ⟨x,t⟩ := z
    rw [RectangularPathLaw.Stream.extend,ih,rows_apply]
    simp only [List.map_append,List.map_cons,List.map_nil,annotate_snoc]
    rw [RectangularPathLaw.Stream.extend]
    by_cases before : annotate δ q (w.map Prod.fst) = w <;>
      by_cases update : δ ((w.map Prod.fst).foldl δ q) x = t <;>
      simp [before,update]

/-- Equality of measures, so every measurable future observation has
the same probability on either presentation of the monitored path. -/
theorem recorded_law (q : Q) (K : List X → Prob X) :
    (law K).map (recorded δ q) = law (rows δ q K) := by
  let _ : IsProbabilityMeasure ((law K).map (recorded δ q)) :=
    Measure.isProbabilityMeasure_map (measurable_recorded δ q).aemeasurable
  apply ext_cylinders
  intro w
  rw [Measure.map_apply (measurable_recorded δ q) (cylinder_measurable _),pull,cylinder_law]
  split <;> simp

end Laws
end Mettapedia.ProbabilityTheory.Hypercube.ObserverPathMeasure
