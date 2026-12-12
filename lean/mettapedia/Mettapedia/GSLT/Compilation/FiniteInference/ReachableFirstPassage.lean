module

public import Mettapedia.GSLT.Compilation.FiniteInference.RegularObservationLaw
public import Mettapedia.Logic.Relation.BoundedReachability
public import Mathlib.Data.List.NodupEquivFin

/-! # First passage on the reachable support

Validate the entire rational table, enumerate every state reachable by
positive edges from the requested start, and copy the entries on those
states. The reduced table represents all finite hitting horizons and
the same eventual probability on the original Markov trajectories.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.ReachableFirstPassage
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.Logic.Relation (saturateNames saturateNames_unique saturateNames_refines reachSet mem_reachSet_iff)
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open ExactFirstPassage (Table Stochastic Represents realRows)
open QualitativeFirstPassage (byTime limit)
open scoped BigOperators ENNReal

variable {n : Nat} (a : Table n) (s : Fin n)

def successors (x : Fin n) := (List.finRange n).filter (fun y => decide (0 < a x y))
def names : List (Fin n) := saturateNames (successors a) n [s]

theorem nodup : (names a s).Nodup := saturateNames_unique _ _ _ (by simp)

theorem mem_names (x : Fin n) : x ∈ names a s ↔ Relation.ReflTransGen (fun u v => 0 < a u v) s x := by
  have eq : (names a s).toFinset = reachSet (fun x => (successors a x).toFinset) {s} := by
    simpa [names,reachSet] using saturateNames_refines (successors a) n [s] (by simp)
  rw [← List.mem_toFinset,eq,mem_reachSet_iff]
  simp only [Finset.mem_singleton,exists_eq_left,List.mem_toFinset,List.mem_filter,successors,
    List.mem_finRange,true_and,decide_eq_true_eq]

def indices := List.Nodup.getEquiv (names a s) (nodup a s)

def key (i : Fin (names a s).length) : Fin n := (indices a s i).val
def initial : Fin (names a s).length := (indices a s).symm ⟨s,(mem_names a s s).mpr .refl⟩

@[simp] theorem key_initial : key a s (initial a s) = s :=
  congrArg Subtype.val ((indices a s).apply_symm_apply _)

def table : Table (names a s).length := fun i j => a (key a s i) (key a s j)

theorem closed (i : Fin (names a s).length) (y : Fin n) (pos : 0 < a (key a s i) y) : y ∈ names a s :=
  (mem_names a s y).mpr (((mem_names a s _).mp (indices a s i).property).tail pos)

private theorem sum_keys {M : Type*} [AddCommMonoid M] (f : Fin n → M) (absent : ∀ j ∉ names a s, f j = 0) :
    ∑ i, f (key a s i) = ∑ j, f j := by
  let inc : Fin (names a s).length ↪ Fin n := (indices a s).toEmbedding.trans (Function.Embedding.subtype _)
  have image : Finset.univ.map inc = (names a s).toFinset := by
    ext y
    simp only [Finset.mem_map,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact (indices a s i).property
    · intro member
      exact ⟨(indices a s).symm ⟨y,member⟩,congrArg Subtype.val ((indices a s).apply_symm_apply _)⟩
  calc
    _ = ∑ j ∈ Finset.univ.map inc, f j := (Finset.sum_map ..).symm
    _ = ∑ j ∈ (names a s).toFinset, f j := by rw [image]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun j _ missing => absent j (by simpa using missing)

private theorem weight_zero (valid : Stochastic a) (i : Fin (names a s).length) (y : Fin n)
    (missing : y ∉ names a s) : a (key a s i) y = 0 :=
  le_antisymm (le_of_not_gt (fun pos => missing (closed a s i y pos))) ((valid _).1 _)

theorem stochastic (valid : Stochastic a) : Stochastic (table a s) := by
  intro i
  exact ⟨fun j => (valid _).1 _,(sum_keys a s _ (weight_zero a s valid i)).trans (valid _).2⟩

variable (goal : Fin n → Bool) (K : Fin n → Prob (Fin n)) (rep : Represents a K)
include rep

theorem horizon (valid : Stochastic a) (h : Nat) (i : Fin (names a s).length) :
    byTime (realRows (table a s) (stochastic a s valid)) (goal ∘ key a s) h i = byTime K goal h (key a s i) := by
  induction h generalizing i with
  | zero => simp [QualitativeFirstPassage.byTime_zero]
  | succ h ih =>
    rw [QualitativeFirstPassage.byTime_successor,QualitativeFirstPassage.byTime_successor]
    simp only [Function.comp_apply,ih]
    split <;> first | rfl | skip
    have copy (j : Fin (names a s).length) : (realRows (table a s) (stochastic a s valid) i).1 j =
        (K (key a s i)).1 (key a s j) := rep _ _
    simp_rw [copy]
    apply sum_keys a s (fun y => (K (key a s i)).1 y * byTime K goal h y)
    intro y missing
    rw [← rep,weight_zero a s valid i y missing,Rat.cast_zero,zero_mul]

theorem eventual (valid : Stochastic a) (i : Fin (names a s).length) :
    limit (realRows (table a s) (stochastic a s valid)) (goal ∘ key a s) i = limit K goal (key a s i) := by
  unfold limit
  exact congrArg iSup (funext (fun h => horizon a s goal K rep valid h i))

theorem source_event (valid : Stochastic a) :
    markovSequenceMeasure (FirstPassagePathLaw.model (realRows (table a s) (stochastic a s valid)) (initial a s))
      {w | ∃ t, goal (key a s (w t)) = true} = markovSequenceMeasure (FirstPassagePathLaw.model K s) {w | ∃ t, goal (w t) = true} := by
  change markovSequenceMeasure _ {w | ∃ t, (goal ∘ key a s) (w t) = true} = _
  rw [FirstPassagePathLaw.event_law,FirstPassagePathLaw.event_law,eventual a s goal K rep valid,key_initial]

omit rep
def compile? : Option (List (Instruction ℚ)) :=
  if Stochastic a then some (Instruction.compile (ExactFirstPassage.request (table a s) (goal ∘ key a s) (initial a s))) else none

theorem accepts_iff : (compile? a s goal).isSome = true ↔ Stochastic a := by
  rw [compile?]
  split <;> simp_all

include rep
theorem compiled :
    ∃ program, compile? a s goal = some program ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model K s) {w | ∃ t, goal (w t) = true}).toReal := by
  have valid := ExactFirstPassage.stochastic_of_represents rep
  refine ⟨Instruction.compile (ExactFirstPassage.request (table a s) (goal ∘ key a s) (initial a s)),
    by simp [compile?,valid],?_⟩
  intro v
  rw [FirstPassagePathLaw.event_law,ENNReal.toReal_ofReal (QualitativeFirstPassage.limit_range ..).1]
  have same := eventual a s goal K rep valid (initial a s)
  rw [key_initial] at same
  rw [← same]
  exact ExactFirstPassage.transform_answer _ _ (realRows _ (stochastic a s valid)) (fun _ _ => rfl) _ v

omit rep

/-- Restricting the monitor product preserves the eventual accepted-prefix
probability on the original source stream, with its initial letter read. -/
theorem compiled_regular {d m : Nat} (base : Table d) (source : Fin d → Prob (Fin d)) (represented : Represents base source)
    (δ : Fin m → Fin d → Fin m) (q : Fin m) (x : Fin d) (accept : Fin m → Bool) :
    ∃ program, compile? (RegularFirstPassage.table base δ) (RegularFirstPassage.start δ q x) (RegularFirstPassage.goal accept) =
        some program ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model source x)
        {w | ∃ t, accept ((ObserverPathMeasure.wordAt w (t+1)).foldl δ q) = true}).toReal := by
  simpa only [RegularObservationLaw.event] using compiled (RegularFirstPassage.table base δ)
    (RegularFirstPassage.start δ q x) (RegularFirstPassage.goal accept) (RegularFirstPassage.rows source δ)
    (RegularFirstPassage.represents base source represented δ)

/-- Instruction count for one Laplace determinant of the given size.
Counting never materializes the factorial-sized expression. -/
def determinantCount : Nat → Nat
  | 0 => 1
  | n+1 => 1 + (n+1) * (determinantCount n + 3)

private theorem sum_code (terms : List (Scalar ℚ)) (width : Nat)
    (uniform : ∀ t ∈ terms, (Instruction.compile t).length = width) :
    (Instruction.compile (Scalar.sum terms)).length = 1 + terms.length * (width+1) := by
  induction terms with
  | nil => simp [Scalar.sum,Instruction.compile]
  | cons t rest ih =>
    change (Instruction.compile (.apply .add t (Scalar.sum rest))).length = _
    simp only [Instruction.compile,List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
    rw [uniform t (.head _),ih (fun x hx => uniform x (.tail _ hx))]
    omega

theorem determinant_length (n : Nat) (a : Table n) :
    (Instruction.compile (ExactFirstPassage.determinant n a)).length = determinantCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let terms (j : Fin (n+1)) : Scalar ℚ := .apply .mul (.literal ((-1)^(j : Nat) * a 0 j))
      (ExactFirstPassage.determinant n (a.submatrix Fin.succ j.succAbove))
    have widths (t : Scalar ℚ) (member : t ∈ List.ofFn terms) : (Instruction.compile t).length = determinantCount n+2 := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
      simp [terms,Instruction.compile,ih]
    change (Instruction.compile (Scalar.sum (List.ofFn terms))).length = _
    rw [sum_code _ _ widths,List.length_ofFn]
    rfl

theorem request_length {d : Nat} (a : Table d) (goal : Fin d → Bool) (start : Fin d) :
    (Instruction.compile (ExactFirstPassage.request a goal start)).length = 2*determinantCount d + 1 := by
  simp [ExactFirstPassage.request,Instruction.compile,determinant_length,two_mul,Nat.add_assoc]

namespace Controls
open RegularFirstPassage.Controls (ordered accepted)
open ExactFirstPassage.Controls (retry)

def product (first second : Fin 3) := RegularFirstPassage.table retry (ordered first second)
def seed (first second : Fin 3) := RegularFirstPassage.start (ordered first second) 0 0
def target := RegularFirstPassage.goal (n := 3) accepted

/-- Execute the concrete bytecode instruction by instruction. -/
def run (first second : Fin 3) : Option (Nat × Option (List ℚ)) :=
  (compile? (product first second) (seed first second) target).map fun code =>
    (code.length,code.foldl Instruction.execute (some []))

theorem reached_dimensions :
    (names (product 0 1) (seed 0 1)).length = 3 ∧ (names (product 1 0) (seed 1 0)).length = 3 := by decide +kernel

set_option maxRecDepth 8192 in
theorem executed_orders : run 0 1 = some (123,some [2/3]) ∧ run 1 0 = some (123,some [0]) := by decide +kernel

/-- The original program's length follows from the proved symbolic count. -/
theorem full_length (x y : Fin 3) :
    (Instruction.compile (ExactFirstPassage.request (product x y) target (seed x y))).length = 7891275 := by
  rw [request_length]
  decide +kernel

/-- A malformed row outside the chosen start's component still rejects
the whole input. The reduced row by itself is stochastic. -/
def invalid : Table 2 := !![1,0;0,0]

theorem global_validation :
    names invalid 0 = [0] ∧ Stochastic (table invalid 0) ∧ compile? invalid 0 (fun _ => true) = none := by decide +kernel

end Controls
end Mettapedia.GSLT.Compilation.FiniteInference.ReachableFirstPassage
