module

public import Mettapedia.GSLT.Compilation.FiniteInference.GaussianFirstPassage
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact first passage for a deterministic finite-word observer

The initial source state is the first letter. Each source transition
then updates the memory once with its destination. Rational transition
weights are routed to the unique resulting memory state. Hitting an
accepting memory becomes ordinary first passage on this finite product.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.RegularFirstPassage
open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open ExactFirstPassage (Table Stochastic Represents)
open scoped ENNReal Matrix
variable {n m : Nat}

def table (a : Table n) (δ : Fin m → Fin n → Fin m) : Table (n*m) := fun z z' =>
  let (x,q) := finProdFinEquiv.symm z
  let (y,r) := finProdFinEquiv.symm z'
  if r = δ q y then a x y else 0

@[simp] theorem table_at (a : Table n) (δ : Fin m → Fin n → Fin m) (x : Fin n) (q : Fin m) (y : Fin n) (r : Fin m) :
    table a δ (finProdFinEquiv (x,q)) (finProdFinEquiv (y,r)) = if r = δ q y then a x y else 0 := by
  simp [table]

def start (δ : Fin m → Fin n → Fin m) (q₀ : Fin m) (x : Fin n) : Fin (n*m) := finProdFinEquiv (x,δ q₀ x)

def goal (accept : Fin m → Bool) (z : Fin (n*m)) : Bool := accept (finProdFinEquiv.symm z).2

theorem read_initial (δ : Fin m → Fin n → Fin m) (q₀ : Fin m) (x : Fin n) (accept : Fin m → Bool) :
    goal accept (start δ q₀ x) = accept (δ q₀ x) := by simp [goal,start]

theorem row_sum (a : Table n) (δ : Fin m → Fin n → Fin m) (x : Fin n) (q : Fin m) :
    ∑ t, table a δ (finProdFinEquiv (x,q)) t = ∑ y, a x y := by
  rw [← finProdFinEquiv.sum_comp (fun z => table a δ (finProdFinEquiv (x,q)) z),Fintype.sum_prod_type]
  simp

theorem stochastic (a : Table n) (δ : Fin m → Fin n → Fin m) (valid : Stochastic a) : Stochastic (table a δ) := by
  intro z
  obtain ⟨⟨x,q⟩,rfl⟩ := finProdFinEquiv.surjective z
  refine ⟨?_,(row_sum a δ x q).trans (valid x).2⟩
  intro t
  obtain ⟨⟨y,r⟩,rfl⟩ := finProdFinEquiv.surjective t
  simp only [table_at]
  split <;> simp [* ,(valid x).1 y]

theorem stochastic_iff_at (a : Table n) (δ : Fin m → Fin n → Fin m) (q : Fin m) :
    Stochastic (table a δ) ↔ Stochastic a := by
  refine ⟨?_,stochastic a δ⟩
  intro valid x
  refine ⟨fun y => ?_,(row_sum a δ x q).symm.trans (valid _).2⟩
  simpa using (valid (finProdFinEquiv (x,q))).1 (finProdFinEquiv (y,δ q y))

/-- With no memory states the product has no rows to check. -/
theorem stochastic_iff (a : Table n) (δ : Fin m → Fin n → Fin m) :
    Stochastic (table a δ) ↔ m = 0 ∨ Stochastic a := by
  cases m with
  | zero =>
    simp only [true_or,iff_true]
    intro z
    exact (Nat.not_lt_zero z.val (by simpa using z.isLt)).elim
  | succ m => simpa using stochastic_iff_at a δ 0

/-- The finite Markov row is the pushforward of a source row by its
deterministic update of the observer memory. -/
noncomputable def rows (K : Fin n → Prob (Fin n)) (δ : Fin m → Fin n → Fin m) (z : Fin (n*m)) : Prob (Fin (n*m)) :=
  Prob.coarsen (K (finProdFinEquiv.symm z).1) (fun y => finProdFinEquiv (y,δ (finProdFinEquiv.symm z).2 y))

theorem represents (a : Table n) (K : Fin n → Prob (Fin n)) (rep : Represents a K) (δ : Fin m → Fin n → Fin m) :
    Represents (table a δ) (rows K δ) := by
  intro z t
  obtain ⟨⟨x,q⟩,rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨⟨y,r⟩,rfl⟩ := finProdFinEquiv.surjective t
  simp only [table_at,rows,Equiv.symm_apply_apply,Prob.coarsen_apply,FiniteRV.pushforward_eq_sum_ite]
  rw [Finset.sum_eq_single y]
  · by_cases eq : r = δ q y
    · simpa [eq] using rep x y
    · simp [eq,eq_comm]
  · intro b _ other
    simp [other]
  · simp

def compile? (a : Table n) (δ : Fin m → Fin n → Fin m) (q₀ : Fin m) (x : Fin n) (accept : Fin m → Bool) :=
  ExactFirstPassage.compile? (table a δ) (goal accept) (start δ q₀ x)

theorem accepts_iff (a : Table n) (δ : Fin m → Fin n → Fin m) (q₀ : Fin m) (x : Fin n) (accept : Fin m → Bool) :
    (compile? a δ q₀ x accept).isSome = true ↔ Stochastic a :=
  (ExactFirstPassage.accepts_iff ..).trans (stochastic_iff_at a δ q₀)

/-- Equality on the standard real-valued reading of the event retains the
sign of the rational answer and excludes every extraneous answer. -/
theorem trajectory (a : Table n) (K : Fin n → Prob (Fin n)) (rep : Represents a K)
    (δ : Fin m → Fin n → Fin m) (q₀ : Fin m) (x : Fin n) (accept : Fin m → Bool) :
    ∃ code, compile? a δ q₀ x accept = some code ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running code []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model (rows K δ) (start δ q₀ x))
        {ω | ∃ t, goal accept (ω t) = true}).toReal := by
  have valid := ExactFirstPassage.stochastic_of_represents rep
  refine ⟨Instruction.compile (ExactFirstPassage.request (table a δ) (goal accept) (start δ q₀ x)),?_,?_⟩
  · simp [compile?,ExactFirstPassage.compile?,stochastic a δ valid]
  · intro v
    rw [FirstPassagePathLaw.event_law,ENNReal.toReal_ofReal (QualitativeFirstPassage.limit_range ..).1]
    exact ExactFirstPassage.transform_answer _ _ _ (represents a K rep δ) _ v

theorem gaussian_agrees (a : Table n) (valid : Stochastic a) (δ : Fin m → Fin n → Fin m)
    (q₀ : Fin m) (x : Fin n) (accept : Fin m → Bool) (v : ℚ) :
    (GaussianFirstPassage.answer? (table a δ) (goal accept)).map (fun result => result.get (start δ q₀ x)) = some v ↔
    Relation.ReflTransGen Transform.Firing
      {Transform.Fact.running (Instruction.compile (ExactFirstPassage.request (table a δ) (goal accept) (start δ q₀ x))) []}
      {.answer (.value v)} :=
  GaussianFirstPassage.agrees_transform _ _ (stochastic a δ valid) _ _

namespace Controls
open ExactFirstPassage.Controls (retry)

/-- Wait for the first specified source state and subsequently the second.
Memory two records success permanently. -/
def ordered (first second : Fin 3) (q : Fin 3) (x : Fin 3) : Fin 3 :=
  if q = 0 then (if x = first then 1 else 0)
  else if q = 1 then (if x = second then 2 else 1) else 2

def accepted (q : Fin 3) := decide (q = 2)

def score (first second : Fin 3) :=
  let δ := ordered first second
  (GaussianFirstPassage.answer? (table retry δ) (goal accepted)).map (fun v => v.get (start δ 0 0))

set_option maxRecDepth 8192 in
/-- On the retry chain, reading zero and then one has probability 2/3.
Once the chain reaches one it cannot return to zero. -/
theorem order_sensitive : score 0 1 = some (2/3) ∧ score 1 0 = some 0 := by decide +kernel

/-- Both rational verdicts are realized by the emitted Transform arithmetic. -/
theorem ordered_firings :
    let fires (first second : Fin 3) (v : ℚ) := Relation.ReflTransGen Transform.Firing
      {Transform.Fact.running (Instruction.compile (ExactFirstPassage.request (table retry (ordered first second))
        (goal accepted) (start (ordered first second) 0 0))) []} {.answer (.value v)}
    fires 0 1 (2/3) ∧ fires 1 0 0 :=
  ⟨(gaussian_agrees retry ExactFirstPassage.Controls.valid (ordered 0 1) 0 0 accepted (2/3)).mp order_sensitive.1,
    (gaussian_agrees retry ExactFirstPassage.Controls.valid (ordered 1 0) 0 0 accepted 0).mp order_sensitive.2⟩

theorem refuses_invalid :
    (compile? (0 : Table 3) (ordered 0 1) 0 0 accepted).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have row := ((accepts_iff ..).mp ok 0).2
  simp at row

end Controls
end Mettapedia.GSLT.Compilation.FiniteInference.RegularFirstPassage
