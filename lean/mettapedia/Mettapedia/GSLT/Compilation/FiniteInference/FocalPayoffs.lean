module

public import Mettapedia.GSLT.Compilation.FiniteInference.Probability
public import Mettapedia.ProbabilityTheory.Hypercube.FocalExpectations

/-! # Sharp finite belief bounds as scalar programs

Each input row carries a finite list of states and a rational mass. Repeated
members describe the same focal set. Distinct rows describing that set
contribute all their weights. The two programs compute the least and
greatest expected payoff by taking an extremum within each focal row.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.FocalPayoffs

open Mettapedia.ProbabilityTheory.BeliefFunctions
open Mettapedia.ProbabilityTheory.Hypercube
variable {n : Nat}

structure Row (n : Nat) where
  members : List (Fin n)
  weight : ℚ
  deriving DecidableEq,Repr

def Valid (rows : List (Row n)) : Prop :=
  (∀ r ∈ rows, 0 ≤ r.weight ∧ (r.members = [] → r.weight = 0)) ∧ (rows.map Row.weight).sum = 1

instance (rows : List (Row n)) : Decidable (Valid rows) := by unfold Valid; infer_instance

def massAt : List (Row n) → Finset (Fin n) → ℚ
  | [],_ => 0
  | r::rs,a => (if r.members.toFinset = a then r.weight else 0) + massAt rs a

private theorem weighted_sum (rows : List (Row n)) (f : Finset (Fin n) → ℝ) :
    ∑ a, (massAt rows a : ℝ) * f a = (rows.map fun r => (r.weight : ℝ) * f r.members.toFinset).sum := by
  induction rows with
  | nil => simp [massAt]
  | cons r rs ih =>
    simp only [massAt,Rat.cast_add,add_mul,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons]
    congr 1
    simp [apply_ite (fun v : ℚ => (v : ℝ)),ite_mul]

theorem mass_nonneg (rows : List (Row n)) (good : ∀ r ∈ rows, 0 ≤ r.weight) (a : Finset (Fin n)) :
    0 ≤ massAt rows a := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    apply add_nonneg _ (ih (fun v h => good v (.tail _ h)))
    split
    next => exact good r (.head _)
    next => exact le_rfl

private theorem mass_empty (rows : List (Row n)) (proper : ∀ r ∈ rows, r.members = [] → r.weight = 0) :
    massAt rows ∅ = 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [massAt,ih (fun v h => proper v (.tail _ h)),add_zero]
    split
    next h => exact proper r (.head _) ((List.toFinset_eq_empty_iff _).mp h)
    next => rfl

/-- Aggregate the sparse input into the independently defined mass function. -/
def assignment (rows : List (Row n)) (h : Valid rows) : MassFunction (Fin n) where
  m := fun a => (massAt rows a : ℝ)
  m_nonneg a := Rat.cast_nonneg.mpr (mass_nonneg rows (fun r hr => (h.1 r hr).1) a)
  m_empty := by rw [mass_empty rows (fun r hr => (h.1 r hr).2),Rat.cast_zero]
  m_sum_one := by
    rw [Finset.powerset_univ]
    have equation := weighted_sum rows (fun _ => 1)
    simp only [mul_one] at equation
    rw [equation]
    simpa only [Rat.cast_list_sum,Rat.cast_one,List.map_map,Function.comp_def] using
      congrArg (fun q : ℚ => (q : ℝ)) h.2

/-- When every listed set is nonempty, the sparse interpretation agrees
with the existing finite focal table indexed by row position. -/
theorem assignment_focalTable (rows : List (Row n)) (h : Valid rows)
    (weights : Mettapedia.InformationTheory.Prob (Fin rows.length))
    (reads : ∀ i, weights.1 i = ((rows.get i).weight : ℝ))
    (nonempty : ∀ i : Fin rows.length, (rows.get i).members.toFinset.Nonempty) :
    assignment rows h = focalTable (fun i : Fin rows.length => (rows.get i).members.toFinset) weights nonempty := by
  apply MassFunction.extensional
  funext a
  let contribution := fun r : Row n => if r.members.toFinset = a then (r.weight : ℝ) else 0
  have listMass (xs : List (Row n)) : (massAt xs a : ℝ) = (xs.map contribution).sum := by
    induction xs with
    | nil => simp [massAt]
    | cons r rs ih =>
      by_cases member : r.members.toFinset = a <;> simp [massAt,contribution,member,ih]
  change (massAt rows a : ℝ) = (Mettapedia.InformationTheory.Prob.coarsen weights _).1 a
  rw [listMass,Mettapedia.InformationTheory.Prob.coarsen_apply,Mettapedia.InformationTheory.FiniteRV.pushforward_eq_sum_ite]
  have table : rows.map contribution = List.ofFn (contribution ∘ rows.get) := by
    rw [← List.map_ofFn,List.ofFn_get]
  rw [table,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [reads]
  rfl

inductive Bound
  | lower | upper
  deriving DecidableEq,Repr

def Bound.operation : Bound → Operation | .lower => .min | .upper => .max

/-- Empty rows have weighted contribution zero on every admitted input. -/
def focal {X : Type*} (bound : Bound) (scores : X → Scalar ℚ) : List X → Scalar ℚ
  | [] => .literal 0
  | x::xs => extremum bound.operation (fun i : Fin (xs.length+1) => scores ((x::xs).get i))

def numeric {X : Type*} (bound : Bound) (score : X → ℚ) (xs : List X) : ℚ :=
  match bound with
  | .lower => ((xs.map score).min?).getD 0
  | .upper => ((xs.map score).max?).getD 0

theorem focal_value {X : Type*} (bound : Bound) (scores : X → Scalar ℚ) (pay : X → ℚ)
    (ok : ∀ x, (scores x).value = some (pay x)) (xs : List X) :
    (focal bound scores xs).value = some (numeric bound pay xs) := by
  cases xs with
  | nil => cases bound <;> rfl
  | cons x xs =>
    have tail : (List.ofFn fun i : Fin xs.length => pay ((x::xs).get i.succ)) = xs.map pay := by
      change (List.ofFn fun i : Fin xs.length => pay (xs.get i)) = _
      change List.ofFn (pay ∘ xs.get) = _
      rw [← List.map_ofFn,List.ofFn_get]
    have first : (x::xs).get (0 : Fin (xs.length+1)) = x := by simp
    cases bound with
    | lower =>
      have evaluated := extremum_value (R := ℚ) .min min (fun _ _ => rfl)
        (fun i : Fin (xs.length+1) => scores ((x::xs).get i)) (fun i => pay ((x::xs).get i)) (fun i => ok _)
      simpa only [focal,Bound.operation,tail,first,numeric,List.map_cons,List.min?_cons',Option.getD_some] using evaluated
    | upper =>
      have evaluated := extremum_value (R := ℚ) .max max (fun _ _ => rfl)
        (fun i : Fin (xs.length+1) => scores ((x::xs).get i)) (fun i => pay ((x::xs).get i)) (fun i => ok _)
      simpa only [focal,Bound.operation,tail,first,numeric,List.map_cons,List.max?_cons',Option.getD_some] using evaluated

/-- Each positive row requests the payoff at its own focal states. -/
def request (bound : Bound) (scores : Fin n → Scalar ℚ) (rows : List (Row n)) :=
  Scalar.sum (rows.map fun r => if r.weight = 0 then .literal 0 else .apply .mul (.literal r.weight) (focal bound scores r.members))

def total (bound : Bound) (pay : Fin n → ℚ) (rows : List (Row n)) :=
  (rows.map fun r => r.weight * numeric bound pay r.members).sum

theorem request_value (bound : Bound) (scores : Fin n → Scalar ℚ) (pay : Fin n → ℚ)
    (ok : ∀ x, (scores x).value = some (pay x)) (rows : List (Row n)) :
    (request bound scores rows).value = some (total bound pay rows) := by
  apply Scalar.value_sum
  simp only [List.map_map]
  apply List.map_congr_left
  intro r _
  by_cases zero : r.weight = 0
  · simp [zero,Scalar.value]
  · simp [zero,Scalar.value,focal_value bound scores pay ok,Operation.execute]

private noncomputable def extremal (bound : Bound) (f : Fin n → ℝ) (a : Finset (Fin n)) :=
  if h : a.Nonempty then match bound with
    | .lower => f (FocalExpectations.leastPoint f a h)
    | .upper => f (FocalExpectations.leastPoint (fun i => -f i) a h)
  else 0

/-- Min and max over the actual list agree with extrema on its underlying
set. Repetitions inside a row do not create additional mass. -/
private theorem numeric_exact (bound : Bound) (pay : Fin n → ℚ) (f : Fin n → ℝ)
    (hpay : ∀ x, (pay x : ℝ) = f x) (xs : List (Fin n)) :
    ((numeric bound pay xs : ℚ) : ℝ) = extremal bound f xs.toFinset := by
  cases xs with
  | nil => cases bound <;> simp [numeric,extremal]
  | cons x xs =>
    let members := x::xs
    have live : members.toFinset.Nonempty := ⟨x,List.mem_toFinset.mpr (.head _)⟩
    change _ = extremal bound f members.toFinset
    rw [extremal,dite_eq_left live]
    cases bound with
    | lower =>
      let chosen := FocalExpectations.leastPoint f members.toFinset live
      have minimal := List.min?_eq_some_iff.mp (show (members.map pay).min? = some (numeric .lower pay members) from rfl)
      obtain ⟨i,member,hit⟩ := List.mem_map.mp minimal.1
      have cand := minimal.2 (pay chosen) (List.mem_map_of_mem (List.mem_toFinset.mp chosen.property))
      have best := FocalExpectations.least_point_le f _ live (List.mem_toFinset.mpr member)
      change (numeric .lower pay members : ℝ) = f chosen
      apply le_antisymm
      · rw [← hpay chosen]; exact_mod_cast cand
      · rw [← hit,hpay]; exact best
    | upper =>
      let chosen := FocalExpectations.leastPoint (fun i => -f i) members.toFinset live
      have maximal := List.max?_eq_some_iff.mp (show (members.map pay).max? = some (numeric .upper pay members) from rfl)
      obtain ⟨i,member,hit⟩ := List.mem_map.mp maximal.1
      have cand := maximal.2 (pay chosen) (List.mem_map_of_mem (List.mem_toFinset.mp chosen.property))
      have best := FocalExpectations.least_point_le (fun i => -f i) _ live (List.mem_toFinset.mpr member)
      change (numeric .upper pay members : ℝ) = f chosen
      apply le_antisymm
      · rw [← hit,hpay]; exact neg_le_neg_iff.mp best
      · rw [← hpay chosen]; exact_mod_cast cand

noncomputable def endpoint (bound : Bound) (m : MassFunction (Fin n)) (f : Fin n → ℝ) : ℝ :=
  match bound with | .lower => FocalExpectations.lower m f | .upper => FocalExpectations.upper m f

private theorem endpoint_eq (bound : Bound) (m : MassFunction (Fin n)) (f : Fin n → ℝ) :
    endpoint bound m f = ∑ a, m.m a * extremal bound f a := by
  cases bound with
  | lower =>
    unfold endpoint FocalExpectations.lower FocalExpectations.cost
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a.Nonempty <;> simp [extremal,h]
  | upper =>
    unfold endpoint FocalExpectations.upper FocalExpectations.lower FocalExpectations.cost
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a.Nonempty <;> simp [extremal,h]

theorem total_exact (bound : Bound) (pay : Fin n → ℚ) (f : Fin n → ℝ) (ok : ∀ x, (pay x : ℝ) = f x)
    (rows : List (Row n)) (valid : Valid rows) : (total bound pay rows : ℝ) = endpoint bound (assignment rows valid) f := by
  rw [endpoint_eq]
  change _ = ∑ a, (massAt rows a : ℝ) * extremal bound f a
  rw [weighted_sum,total,Rat.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  simp [Rat.cast_mul,numeric_exact bound pay f ok]

end Mettapedia.GSLT.Compilation.FiniteInference.FocalPayoffs
