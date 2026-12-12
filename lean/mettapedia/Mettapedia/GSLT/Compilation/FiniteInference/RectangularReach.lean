module

public import Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage
public import Mettapedia.GSLT.Compilation.FiniteInference.FocalPayoffs
public import Mettapedia.ProbabilityTheory.Hypercube.RectangularEventualMixtures
public import Mettapedia.ProbabilityTheory.Hypercube.RectangularPathLaw

/-! # Exact arithmetic queries for unbounded rectangular reachability

Enumerate the finitely many deterministic stationary policies, compile
the exact first-passage query for each resulting rational chain, and
take their minimum or maximum. Stationary extremality certifies these
endpoints even against randomized policies depending on the whole past.
The exhaustive program is a reference implementation.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.RectangularReach

open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.Hypercube
open RectangularFirstPassage (Policy stationary)
open RectangularEventual (value)
open ExactFirstPassage (Table Represents)
open FocalPayoffs (Bound)

def strategies (m : Nat) : (n : Nat) → List (Fin n → Fin m)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange m).flatMap fun i => (strategies m n).map fun tail => Fin.cons i tail

theorem covers {m n : Nat} (σ : Fin n → Fin m) : σ ∈ strategies m n := by
  induction n with
  | zero =>
    have eq : σ = Fin.elim0 := funext fun x => x.elim0
    simp [strategies,eq]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    exact ⟨σ 0,List.mem_finRange _,List.mem_map.mpr ⟨Fin.tail σ,ih _,Fin.cons_self_tail σ⟩⟩

variable {n m : Nat}
abbrev Tables (n m : Nat) := Fin n → Fin m → Fin n → ℚ

def selectTable (a : Tables n m) (σ : Fin n → Fin m) : Table n := Matrix.of fun x => a x (σ x)

def Valid (a : Tables n m) := ∀ x i, (∀ y, 0 ≤ a x i y) ∧ (∑ y, a x i y) = 1

instance (a : Tables n m) : Decidable (Valid a) := by
  letI (x : Fin n) (i : Fin m) : Decidable (∀ y, 0 ≤ a x i y) := Fintype.decidableForallFintype
  letI (x : Fin n) : Decidable (∀ i : Fin m, (∀ y, 0 ≤ a x i y) ∧ (∑ y, a x i y) = 1) :=
    Fintype.decidableForallFintype
  exact Fintype.decidableForallFintype

def request (a : Tables n m) (goal : Fin n → Bool) (s : Fin n) (side : Bound) : Scalar ℚ :=
  FocalPayoffs.focal side (fun σ => ExactFirstPassage.request (selectTable a σ) goal s) (strategies m n)

def compile? (a : Tables n m) (goal : Fin n → Bool) (s : Fin n) (side : Bound) : Option (List (Instruction ℚ)) :=
  if m ≠ 0 ∧ Valid a then some (Instruction.compile (request a goal s side)) else none

theorem accepted_iff (a : Tables n m) (goal : Fin n → Bool) (s : Fin n) (side : Bound) :
    (compile? a goal s side).isSome = true ↔ m ≠ 0 ∧ Valid a := by
  unfold compile?
  split <;> simp_all

noncomputable def kernel (a : Tables n m) (valid : Valid a) (x : Fin n) (i : Fin m) : Prob (Fin n) :=
  ⟨fun y => (a x i y : ℝ), fun y => Rat.cast_nonneg.mpr ((valid x i).1 y), by
    change (∑ y, (a x i y : ℝ)) = 1
    rw [← Rat.cast_sum, (valid x i).2, Rat.cast_one]⟩

variable (a : Tables n (m+1)) (goal : Fin n → Bool) (s : Fin n)
variable (rows : Fin n → Fin (m+1) → Prob (Fin n))
variable (represented : ∀ x i y, ((a x i y : ℚ) : ℝ) = (rows x i).1 y)
include represented

theorem endpoint_programs :
    ∃ lo hi : ℚ, (request a goal s .lower).value = some lo ∧ (request a goal s .upper).value = some hi ∧
      IsLeast (Set.range fun π : Policy (Fin n) (Fin (m+1)) => value rows goal π [] s) (lo : ℝ) ∧
      IsGreatest (Set.range fun π : Policy (Fin n) (Fin (m+1)) => value rows goal π [] s) (hi : ℝ) := by
  let scores := fun σ => ExactFirstPassage.ratio (selectTable a σ) goal s
  have tables (σ) : Represents (selectTable a σ) (RectangularEventual.selected rows σ) :=
    fun x y => represented x _ y
  have computed (σ) := ExactFirstPassage.evaluated (selectTable a σ) goal _ (tables σ) s
  have real (σ) : (scores σ : ℝ) = value rows goal (stationary σ) [] s :=
    (ExactFirstPassage.ratio_exact _ goal _ (tables σ) s).trans
      (RectangularEventual.value_stationary rows goal σ [] s).symm
  obtain ⟨leastPolicy,least⟩ := RectangularEventual.minimal rows goal
  obtain ⟨greatestPolicy,greatest⟩ := RectangularEventual.maximal rows goal
  have low : ((strategies (m+1) n).map scores).min? = some (scores leastPolicy) := by
    apply List.min?_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨_,covers leastPolicy,rfl⟩,?_⟩
    rintro _ mem
    obtain ⟨τ,_,rfl⟩ := List.mem_map.mp mem
    exact Rat.cast_le (K := ℝ) |>.mp (by rw [real,real]; exact least (stationary τ) [] s)
  have high : ((strategies (m+1) n).map scores).max? = some (scores greatestPolicy) := by
    apply List.max?_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨_,covers greatestPolicy,rfl⟩,?_⟩
    rintro _ mem
    obtain ⟨τ,_,rfl⟩ := List.mem_map.mp mem
    exact Rat.cast_le (K := ℝ) |>.mp (by rw [real,real]; exact greatest (stationary τ) [] s)
  refine ⟨scores leastPolicy,scores greatestPolicy,?_,?_,?_,?_⟩
  · simpa only [request,FocalPayoffs.numeric,low,Option.getD_some] using FocalPayoffs.focal_value
      .lower _ scores computed (strategies (m+1) n)
  · simpa only [request,FocalPayoffs.numeric,high,Option.getD_some] using FocalPayoffs.focal_value
      .upper _ scores computed (strategies (m+1) n)
  · rw [real]
    exact ⟨⟨stationary leastPolicy,rfl⟩,fun _ ⟨π,eq⟩ => eq ▸ least π [] s⟩
  · rw [real]
    exact ⟨⟨stationary greatestPolicy,rfl⟩,fun _ ⟨π,eq⟩ => eq ▸ greatest π [] s⟩

omit rows represented in
theorem compiled_endpoints (valid : Valid a) :
    ∃ (lowCode highCode : List (Instruction ℚ)) (lo hi : ℚ), compile? a goal s .lower = some lowCode ∧ compile? a goal s .upper = some highCode ∧
      (∀ q : ℚ, Relation.ReflTransGen Transform.Firing {Transform.Fact.running lowCode []} {.answer (.value q)} ↔ q = lo) ∧
      (∀ q : ℚ, Relation.ReflTransGen Transform.Firing {Transform.Fact.running highCode []} {.answer (.value q)} ↔ q = hi) ∧
      IsLeast (Set.range fun π => value (kernel a valid) goal π [] s) (lo : ℝ) ∧
      IsGreatest (Set.range fun π => value (kernel a valid) goal π [] s) (hi : ℝ) := by
  obtain ⟨lo,hi,small,big,minimal,maximal⟩ := endpoint_programs a goal s (kernel a valid) (fun _ _ _ => rfl)
  exact ⟨Instruction.compile (request a goal s .lower), Instruction.compile (request a goal s .upper),
    lo,hi,by simp [compile?,valid],by simp [compile?,valid],
    fun q => by simp only [Transform.compiled_answer_iff,small,Transform.answerOf,Transform.Answer.value.injEq],
    fun q => by simp only [Transform.compiled_answer_iff,big,Transform.answerOf,Transform.Answer.value.injEq],minimal,maximal⟩

omit rows represented in
/-- Every real probability between the two rational machine answers
is attained on infinite state paths under a behavioral policy. -/
theorem path_range_from_runs (valid : Valid a) {loCode hiCode : List (Instruction ℚ)} {lo hi : ℚ}
    (compiledLo : compile? a goal s .lower = some loCode) (compiledHi : compile? a goal s .upper = some hiCode)
    (ranLo : Relation.ReflTransGen Transform.Firing {Transform.Fact.running loCode []} {.answer (.value lo)})
    (ranHi : Relation.ReflTransGen Transform.Firing {Transform.Fact.running hiCode []} {.answer (.value hi)}) :
    Set.range (fun π : Policy (Fin n) (Fin (m+1)) =>
      (RectangularPathLaw.stateLaw (kernel a valid) π [] s).real {ω | ∃ t, goal (ω t) = true}) =
      Set.Icc (lo : ℝ) (hi : ℝ) := by
  let K := kernel a valid
  have reads (π : Policy (Fin n) (Fin (m+1))) :
      (RectangularPathLaw.stateLaw K π [] s).real {ω | ∃ t, goal (ω t) = true} = value K goal π [] s := by
    rw [MeasureTheory.Measure.real,RectangularPathLaw.state_eventual,
      ENNReal.toReal_ofReal (RectangularEventual.value_range ..).1]
  change Set.range (fun π => (RectangularPathLaw.stateLaw K π [] s).real _) = _
  simp only [reads]
  obtain ⟨lc,hc,l,u,leq,heq,low,high,left,right⟩ := compiled_endpoints a goal s valid
  obtain rfl := Option.some.inj (leq.symm.trans compiledLo)
  obtain rfl := Option.some.inj (heq.symm.trans compiledHi)
  obtain rfl := (low lo).mp ranLo
  obtain rfl := (high hi).mp ranHi
  obtain ⟨first,last,ranges⟩ := RectangularEventualMixtures.range_interval K goal
  have interval := ranges s
  change IsLeast (Set.range (fun π => value K goal π [] s)) _ at left
  change IsGreatest (Set.range (fun π => value K goal π [] s)) _ at right
  rw [interval] at left right ⊢
  have order := left.1.1.trans left.1.2
  rw [left.unique (isLeast_Icc order),right.unique (isGreatest_Icc order)]

namespace Controls
/-- Wait or exit. The stationary policies have probabilities zero and one. -/
def exits : Tables 2 2 := fun x i y => if y = (if x = 1 ∨ i = 1 then 1 else 0) then 1 else 0
def done (x : Fin 2) := decide (x = 1)

example : Valid exits := by decide +kernel
example : (request exits done 0 .lower).value = some 0 ∧
    (request exits done 0 .upper).value = some 1 := by decide +kernel
example : (compile? (fun _ : Fin 2 => Fin.elim0) done 0 .lower).isNone = true := by decide +kernel

end Controls
end Mettapedia.GSLT.Compilation.FiniteInference.RectangularReach
