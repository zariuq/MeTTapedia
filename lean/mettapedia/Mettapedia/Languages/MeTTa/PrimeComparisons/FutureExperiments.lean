module

public import Mettapedia.Logic.Metaphysics.CommitmentDepth
public import Mettapedia.ProbabilityTheory.BayesianInference.Coarsening
public import Mettapedia.Computability.ContextualExperiments
public import Mettapedia.TypeTheory.SetFamilyComprehensionMap

/-!
# Realization at a finite observation horizon

A request fixes both observed words; the hidden commitment is not part
of the request. A certificate stops at the first discrepancy. A family
of such readings varies over external input environments. A likelihood
is neither a name of the transcript nor authority to copy a world.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.FutureExperiments
open Mettapedia.Logic.Metaphysics PairedShadows CommitmentDepth
open _root_.CategoryTheory Mettapedia.Computability.ComputationalTrinity

inductive Checks : Path → Path → ℕ → Prop
  | endLeft (y) : Checks [] y 0
  | endRight (i x) : Checks (i::x) [] 0
  | apart {i j} (x y) : i ≠ j → Checks (i::x) (j::y) 0
  | pass {x y n} (i) : Checks x y n → Checks (i::x) (i::y) (n+1)

theorem sound {x y n} (d : Checks x y n) : n = common x y := by
  induction d with
  | endLeft => rfl
  | endRight => rfl
  | apart _ _ ne => simp [common, ne]
  | pass _ _ ih => simp [common,ih]

theorem check (x y : Path) : Checks x y (common x y) := by
  induction x generalizing y with
  | nil => exact .endLeft _
  | cons i x ih =>
    cases y with
    | nil => exact .endRight _ _
    | cons j y =>
      by_cases eq : i = j
      · subst j; simpa [common] using Checks.pass i (ih y)
      · simpa [common,eq] using Checks.apart x y eq

variable {k : ℕ}

abbrev Derivation (k : ℕ) := Σ p : Twins k, {n // Checks p.val.1 p.val.2 n}

def certify (p : Twins k) : Derivation k := ⟨p,_,check ..⟩
def interpret (r : Derivation k) (d : ℕ) :=
  if min k d ≤ r.2.val then (1/2 : ℚ)^k * (1/2 : ℚ)^(k-d) else 0

def realization (k : ℕ) : Twins k ≃ Derivation k where
  toFun := certify
  invFun := Sigma.fst
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p,n,h⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (sound h).symm))

theorem routes (k : ℕ) :
    (TypeCat.ofHom (@certify k)) ≫ TypeCat.ofHom interpret =
      TypeCat.ofHom (@likelihoodAt k) := by
  apply ConcreteCategory.hom_ext
  intro p
  funext d
  exact (point_law k d _ _ p.property.1 p.property.2).symm

def comparison (k : ℕ) : Comparison (Type) where
  program := yoneda.obj (Twins k)
  logic := yoneda.obj (Derivation k)
  space := yoneda.obj (ℕ → ℚ)
  programToLogic := yoneda.map (TypeCat.ofHom certify)
  logicToSpace := yoneda.map (TypeCat.ofHom interpret)
  programToSpace := yoneda.map (TypeCat.ofHom likelihoodAt)
  coherence := by rw [← Functor.map_comp, routes]

/-- A proof accepted at every possible hypothesis can omit the
specific letters only if its client is invariant under relabelling. -/
theorem anonymous_iff {V : Type} (client : Twins k → V) :
    (∀ p q, likelihoodAt p = likelihoodAt q → client p = client q) ↔
      ∃! f : Fin (k+1) → V, ∀ p, f (rank p) = client p := by
  rw [compress_iff]
  simp only [← exact_key, likelihood_iff]

def black : Twins 1 := ⟨([false],[false]),rfl,rfl⟩
def white : Twins 1 := ⟨([true],[true]),rfl,rfl⟩

theorem naming :
    likelihoodAt black = likelihoodAt white ∧
    ¬ ∃ decode : (ℕ → ℚ) → Option Bool,
      ∀ p : Twins 1, decode (likelihoodAt p) = p.val.1.head? := by
  have eq := (likelihood_iff black white).mpr rfl
  refine ⟨eq, ?_⟩
  rintro ⟨decode, h⟩
  have bad : some false = some true :=
    (h black).symm.trans ((congrArg decode eq).trans (h white))
  contradiction

section Learning
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BayesianInference
noncomputable section

def score (p : Twins k) (d : ℕ) := (likelihoodAt p d : ℝ)

theorem score_nonneg (p : Twins k) (d : ℕ) : 0 ≤ score p d := by
  unfold score likelihoodAt
  rw [point_law k d _ _ p.property.1 p.property.2]
  split <;> positivity

def clipped (k : ℕ) (d : ℕ) : Fin (k+1) := ⟨min k d, by omega⟩

theorem clip_exact (p : Twins k) (d : ℕ) : score p d = score p (clipped k d).val := by
  by_cases h : k ≤ d
  · simp only [score,clipped,min_eq_left h,likelihoodAt, ceiling k d h]
  · simp [clipped, min_eq_right (by omega : d ≤ k)]

variable {I : Type} [Fintype I]

/-- Every prior over a finite population of worlds can be compressed
before the evidence arrives. The last bin includes deeper commitments. -/
theorem update (p : Twins k) (μ : Prob I) (depthOf : I → ℕ)
    (possible : 0 < evidence μ (score p ∘ depthOf)) :
    let view := clipped k ∘ depthOf
    let row := fun d : Fin (k+1) => score p d
    ∃ hp : 0 < evidence (Prob.coarsen μ view) row,
      Prob.coarsen (posterior μ (score p ∘ depthOf)
        (fun i => score_nonneg p (depthOf i)) possible) view =
        posterior (Prob.coarsen μ view) row (fun d => score_nonneg p d) hp := by
  intro view row
  have eq : score p ∘ depthOf = row ∘ view := funext fun _ => clip_exact ..
  have h := eq ▸ possible
  refine ⟨by rw [evidence_coarsen]; exact h, ?_⟩
  refine Eq.trans ?_ (coarsen_posterior μ view row (fun d => score_nonneg p d) h)
  apply congrArg (fun x => Prob.coarsen x view)
  apply Subtype.ext
  funext i
  simp only [posterior_apply, eq]

end
end Learning

/- A request for a proof of agreement through m has witnesses
depending on the transcript. A request to identify its first bit does
not descend, even though its numerical likelihood descends. -/
section Witnesses

open Mettapedia.TypeTheory.DependentFamilyObserverFactorization

theorem through_iff (m : ℕ) (x y : Path) :
    (m ≤ x.length ∧ x.take m = y.take m) ↔ m ≤ common x y := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    cases x <;> cases y <;> simp [common]
    split
    · simp_all
    · simp_all

abbrev Through (m : ℕ) (p : Twins k) :=
  PLift (m ≤ p.val.1.length ∧ p.val.1.take m = p.val.2.take m)
def StartsBlack (p : Twins 1) := PLift (p.val.1.head? = some false)

def threshold (m : ℕ) :
    FamilyFactorization (@rank k) (Through m) where
  targetFamily i := PLift (m ≤ i.val)
  identify _ :=
    { toFun := fun h => ⟨(through_iff m _ _).mp h.down⟩
      invFun := fun h => ⟨(through_iff m _ _).mpr h.down⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }

theorem cannot_transport_name :
    ¬ Nonempty (FamilyFactorization (@rank 1) StartsBlack) := by
  rintro ⟨f⟩
  have wrong : StartsBlack white :=
    f.fibreEquiv (left := black) (right := white) rfl ⟨rfl⟩
  have bad : some true = some false := wrong.down
  contradiction

theorem no_inverse (k : ℕ) : ¬ Function.Surjective (@interpret k) := by
  intro ontoAll
  obtain ⟨⟨p,n,h⟩,eq⟩ := ontoAll (fun _ => 0)
  have impossible := congrFun eq 0
  simp [interpret] at impossible

end Witnesses

end Mettapedia.Languages.MeTTa.PrimeComparisons.FutureExperiments
