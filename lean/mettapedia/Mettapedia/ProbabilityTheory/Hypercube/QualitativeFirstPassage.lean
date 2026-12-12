module

public import Mettapedia.ProbabilityTheory.Hypercube.FiniteStopping
public import Mettapedia.Logic.Relation.FiniteReachability

/-! # Qualitative first passage in a finite Markov chain

The probability of hitting by time n increases to a harmonic limit off
the target. Its values zero and one can be detected from the positive
edges of the stopped chain. Only states visited before a hit matter.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.QualitativeFirstPassage

open Mettapedia.InformationTheory
open Filter
variable {X : Type*} [Fintype X] (K : X → Prob X) (goal : X → Bool)

noncomputable def byTime (n : Nat) (s : X) :=
  (FiniteStopping.seek goal (List.replicate n K) s).1 true

theorem byTime_zero (s : X) : byTime K goal 0 s = if goal s then 1 else 0 := by
  cases h : goal s <;> simp [byTime,FiniteStopping.seek,h]

theorem byTime_successor (n : Nat) (s : X) :
    byTime K goal (n+1) s = if goal s then 1 else ∑ y, (K s).1 y * byTime K goal n y := by
  cases h : goal s <;> simp [byTime,FiniteStopping.seek,List.replicate_succ,h]

theorem byTime_range (n : Nat) (s : X) : 0 ≤ byTime K goal n s ∧ byTime K goal n s ≤ 1 := by
  let p := FiniteStopping.seek goal (List.replicate n K) s
  refine ⟨p.2.1 true,?_⟩
  have total := p.2.2
  rw [Fintype.sum_bool] at total
  change p.1 true ≤ 1
  linarith [p.2.1 false]

theorem byTime_mono (s : X) : Monotone (fun n => byTime K goal n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    rw [byTime_zero,byTime_successor]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg ((K s).2.1 y) (byTime_range K goal 0 y).1
  | succ n ih =>
    simp only [byTime_successor K goal (n+1), byTime_successor K goal n s]
    split
    · exact le_rfl
    · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) ((K s).2.1 y)

private theorem bounded (s : X) : BddAbove (Set.range (fun n => byTime K goal n s)) :=
  ⟨1, fun _ ⟨n,eq⟩ => eq ▸ (byTime_range K goal n s).2⟩

noncomputable def limit (s : X) : ℝ := ⨆ n, byTime K goal n s

theorem tends (s : X) : Tendsto (fun n => byTime K goal n s) atTop (nhds (limit K goal s)) :=
  tendsto_atTop_ciSup (byTime_mono K goal s) (bounded K goal s)

theorem limit_range (s : X) : 0 ≤ limit K goal s ∧ limit K goal s ≤ 1 :=
  ⟨(byTime_range K goal 0 s).1.trans (le_ciSup (bounded K goal s) 0),
    ciSup_le fun n => (byTime_range K goal n s).2⟩

theorem at_goal {s : X} (hit : goal s = true) : limit K goal s = 1 := by
  apply le_antisymm (limit_range K goal s).2
  have first : byTime K goal 0 s = 1 := by simp [byTime_zero,hit]
  exact first ▸ le_ciSup (bounded K goal s) 0

theorem harmonic {s : X} (miss : goal s = false) :
    limit K goal s = ∑ y, (K s).1 y * limit K goal y := by
  have shifted := (tends K goal s).comp (tendsto_add_atTop_nat 1)
  have termwise : Tendsto (fun n => ∑ y, (K s).1 y * byTime K goal n y) atTop
      (nhds (∑ y, (K s).1 y * limit K goal y)) :=
    tendsto_finsetSum _ fun y _ => (tendsto_const_nhds (x := (K s).1 y)).mul (tends K goal y)
  apply tendsto_nhds_unique shifted
  simpa only [Function.comp_def,byTime_successor,miss,Bool.false_eq_true,↓reduceIte] using termwise

/-- An observed hit terminates the search, so outgoing edges of target
states are excluded when the pre-hit region is computed. -/
def Edge (s t : X) : Prop := goal s = false ∧ 0 < (K s).1 t

abbrev Reach := Relation.ReflTransGen (Edge K goal)

private theorem positive_successor (n : Nat) {s : X} (miss : goal s = false) :
    0 < byTime K goal (n+1) s ↔ ∃ t, Edge K goal s t ∧ 0 < byTime K goal n t := by
  rw [byTime_successor,ite_eq_right (by simp [miss]),Finset.sum_pos_iff_of_nonneg
    (fun y _ => mul_nonneg ((K s).2.1 y) (byTime_range K goal n y).1)]
  constructor
  · rintro ⟨t,_,both⟩
    exact ⟨t,⟨miss,pos_of_mul_pos_left both (byTime_range K goal n t).1⟩,
      pos_of_mul_pos_right both ((K s).2.1 t)⟩
  · rintro ⟨t,edge,pos⟩
    exact ⟨t,Finset.mem_univ _,mul_pos edge.2 pos⟩

theorem positive_iff (s : X) : 0 < limit K goal s ↔ ∃ t, Reach K goal s t ∧ goal t = true := by
  have horizon : 0 < limit K goal s ↔ ∃ n, 0 < byTime K goal n s := by
    constructor
    · intro pos
      by_contra! absent
      exact pos.not_ge (ciSup_le absent)
    · rintro ⟨n,pos⟩
      exact pos.trans_le (le_ciSup (bounded K goal s) n)
  rw [horizon]
  clear horizon
  constructor
  · rintro ⟨n,pos⟩
    induction n generalizing s with
    | zero =>
      cases h : goal s with
      | true => exact ⟨s,.refl,h⟩
      | false => simp [byTime_zero,h] at pos
    | succ n ih =>
      cases h : goal s with
      | true => exact ⟨s,.refl,h⟩
      | false =>
        obtain ⟨u,edge,alive⟩ := (positive_successor K goal n h).mp pos
        obtain ⟨t,rest,target⟩ := ih u alive
        exact ⟨t,rest.head edge,target⟩
  · rintro ⟨t,path,hit⟩
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,by simp [byTime_zero,hit]⟩
    | head edge _ ih =>
      obtain ⟨n,pos⟩ := ih
      exact ⟨n+1,(positive_successor K goal n edge.1).mpr ⟨_,edge,pos⟩⟩

/-- A convex average attains a lower bound only if every point of
positive weight attains it. The bound is required only on the support. -/
theorem support_minimum (p : Prob X) (f : X → ℝ) (a : ℝ)
    (low : ∀ y, 0 < p.1 y → a ≤ f y) (mean : (∑ y, p.1 y * f y) = a)
    {y : X} (positive : 0 < p.1 y) : f y = a := by
  have nonnegative (z : X) : 0 ≤ p.1 z * (f z - a) := by
    by_cases pos : 0 < p.1 z
    · exact mul_nonneg pos.le (sub_nonneg.mpr (low z pos))
    · rw [le_antisymm (le_of_not_gt pos) (p.2.1 z),zero_mul]
  have total : ∑ z, p.1 z * (f z - a) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.2.2, one_mul,mean,sub_self]
  have atY := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => nonnegative z)).mp total y (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp atY).resolve_left positive.ne')

private theorem one_persists {s t : X} (edge : Edge K goal s t) (one : limit K goal s = 1) :
    limit K goal t = 1 := by
  have negativeMean : (∑ z, (K s).1 z * (-limit K goal z)) = -1 := by
    simp only [mul_neg, Finset.sum_neg_distrib, ← harmonic K goal edge.1, one]
  have same := support_minimum (K s) (fun y => -limit K goal y) (-1)
    (fun y _ => neg_le_neg (limit_range K goal y).2) negativeMean edge.2
  exact neg_inj.mp same

/-- In a finite chain the hit probability tends to one exactly when
every state reachable before the hit still has a positive path to a hit.
This condition admits avoiding cycles that have exits. -/
theorem one_iff (s : X) : limit K goal s = 1 ↔
    ∀ u, Reach K goal s u → ∃ t, Reach K goal u t ∧ goal t = true := by
  constructor
  · intro one u path
    have certain : limit K goal u = 1 := by
      induction path with
      | refl => exact one
      | tail _ edge ih => exact one_persists K goal edge ih
    exact (positive_iff K goal u).mp (by rw [certain]; norm_num)
  · intro live
    classical
    let region := Finset.univ.filter (Reach K goal s)
    have member (x : X) : x ∈ region ↔ Reach K goal s x := by simp [region]
    obtain ⟨u, inside, minimal⟩ := Finset.exists_min_image region (limit K goal) ⟨s,(member s).mpr .refl⟩
    have minAt (v : X) (fromStart : Reach K goal s v) : limit K goal u ≤ limit K goal v :=
      minimal v ((member v).mpr fromStart)
    have first := (member u).mp inside
    obtain ⟨t,path,target⟩ := live u first
    have flat : limit K goal t = limit K goal u := by
      clear target
      induction path with
      | refl => rfl
      | @tail y z steps edge ih =>
        apply support_minimum (K y) (limit K goal) (limit K goal u) _ _ edge.2
        · intro v pos
          exact minAt v ((first.trans steps).tail ⟨edge.1,pos⟩)
        · exact (harmonic K goal edge.1).symm.trans ih
    apply le_antisymm (limit_range K goal s).2
    rw [← at_goal K goal target, flat]
    exact minAt s .refl

section Algorithm
variable [DecidableEq X]

/-- An exact support enumerator supplies the only numerical comparison
needed by the qualitative algorithm. -/
def region (rows : X → Finset X) (goal : X → Bool) (s : X) : Finset X :=
  Mettapedia.Logic.Relation.reachSet (fun x => if goal x then ∅ else rows x) {s}

def possible (rows : X → Finset X) (goal : X → Bool) (s : X) : Bool :=
  decide (((region rows goal s).filter (fun t => goal t = true)).Nonempty)

def certain (rows : X → Finset X) (goal : X → Bool) (s : X) : Bool :=
  decide (∀ u ∈ region rows goal s, possible rows goal u = true)

theorem mem_region (rows : X → Finset X) (support : ∀ s t, t ∈ rows s ↔ 0 < (K s).1 t) (s t : X) :
    t ∈ region rows goal s ↔ Reach K goal s t := by
  rw [region,Mettapedia.Logic.Relation.mem_reachSet_iff]
  simp only [Finset.mem_singleton,exists_eq_left]
  have same : (fun a b => b ∈ (if goal a then ∅ else rows a)) = Edge K goal := by
    funext a b
    apply propext
    cases h : goal a <;> simp [Edge,h,support]
  rw [same]

theorem possible_iff (rows : X → Finset X) (support : ∀ s t, t ∈ rows s ↔ 0 < (K s).1 t) (s : X) :
    possible rows goal s = true ↔ 0 < limit K goal s := by
  rw [possible, decide_eq_true_eq, positive_iff]
  simp only [Finset.Nonempty, Finset.mem_filter, mem_region K goal rows support]

theorem certain_iff (rows : X → Finset X) (support : ∀ s t, t ∈ rows s ↔ 0 < (K s).1 t) (s : X) :
    certain rows goal s = true ↔ limit K goal s = 1 := by
  rw [one_iff]
  simp only [certain, decide_eq_true_eq, mem_region K goal rows support,
    possible_iff K goal rows support,positive_iff K goal]

end Algorithm

/-- From 0 an optional exit reaches 1. Adding an edge to a trap preserves
possibility but loses probability one. Edges after a hit do not matter. -/
example : let g := fun x : Fin 3 => decide (x = 1)
    let escape := fun x : Fin 3 => if x = 0 then ({0,1} : Finset _) else {2}
    let trap := fun x : Fin 3 => if x = 0 then ({1,2} : Finset _) else {2}
    certain escape g 0 = true ∧ possible trap g 0 = true ∧ certain trap g 0 = false ∧
      certain trap g 1 = true ∧ possible trap g 2 = false := by decide

end Mettapedia.ProbabilityTheory.Hypercube.QualitativeFirstPassage
