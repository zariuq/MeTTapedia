module

public import Mettapedia.GSLT.Compilation.BottomUp.RankedEmbedding

/-!
# Comparing questions during specialization

Local unfolding stops on embedding, including equality. Discovery of
new functions first recognizes an exact memo key. It refuses growth only
on *strict* embedding. For this second policy finitely many exact keys
per normalized shape suffice. A new variable name on every visit can
invalidate precisely that condition.

See Michael Leuschel, *On the Power of Homeomorphic Embedding for Online
Termination* (1998), on the use of embedding in controlling specialization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Ranked

universe u v w
variable {L : Type u} {J : Type v}

/-- Top-level comparisons stay at the same judgment. Only its arguments
may descend. -/
inductive Question (arity : L → ℕ) (inputs : J → ℕ) where
  | ask (judgment : J) (args : Fin (inputs judgment) → Tree arity)

variable {arity : L → ℕ} {inputs : J → ℕ}

namespace Question

def head : Question arity inputs → J
  | ask j _ => j

def nodes : Question arity inputs → ℕ
  | ask _ args => ∑ i, (args i).nodes

inductive Fits : Question arity inputs → Question arity inputs → Prop where
  | args {j} {a b : Fin (inputs j) → Tree arity} :
      (∀ i, Tree.Inside (a i) (b i)) → Fits (ask j a) (ask j b)

instance : IsPreorder (Question arity inputs) Fits where
  refl q := by cases q; exact .args fun i => .self _
  trans _ _ _ ab bc := by
    cases ab with
    | args h =>
      cases bc with
      | args k => exact .args fun i => (h i).chain (k i)

theorem Fits.sizes {a b : Question arity inputs} (h : Fits a b) :
    nodes a ≤ nodes b ∧ (nodes a = nodes b → a = b) := by
  cases h with
  | @args j x y parts =>
    have le : ∀ i ∈ Finset.univ, (x i).nodes ≤ (y i).nodes :=
      fun i _ => (parts i).sizes.1
    refine ⟨Finset.sum_le_sum le, fun eq => ?_⟩
    have same := (Finset.sum_eq_sum_iff_of_le le).mp eq
    exact congrArg (ask j) (funext fun i => (parts i).sizes.2 (same i (Finset.mem_univ _)))

theorem ordered [Finite L] [Finite J] :
    WellQuasiOrdered (Fits (arity := arity) (inputs := inputs)) := by
  intro f
  obtain ⟨g, hg⟩ := (Finite.wellQuasiOrdered (@Eq J)).exists_monotone_subseq
    (fun n => (f n).head)
  let j := (f (g 0)).head
  have expose (n : ℕ) : ∃ a : Fin (inputs j) → Tree arity, f (g n) = ask j a := by
    have eq : j = (f (g n)).head := hg 0 n (Nat.zero_le _)
    generalize f (g n) = q at eq ⊢
    cases q with
    | ask k a =>
      change j = k at eq
      subst k
      exact ⟨a, rfl⟩
  choose a eq using expose
  obtain ⟨m, n, mn, parts⟩ := WellQuasiOrdered.pi (ι := Fin (inputs j))
    (r := fun _ => Tree.Inside (arity := arity)) (fun _ => Tree.ordered) a
  refine ⟨_, _, g.strictMono mn, ?_⟩
  rw [eq, eq]
  exact .args parts

variable {K : Type w} (shape : K → Question arity inputs)

/-- The local size guard is a cheap rejection. -/
def Local (x y : K) : Prop :=
  (shape x).nodes ≤ (shape y).nodes ∧ Fits (shape x) (shape y)

/-- Checking exact names and checking strict growth are distinct tests. -/
def Stop (x y : K) : Prop :=
  x = y ∨ (shape x).nodes < (shape y).nodes ∧ Fits (shape x) (shape y)

theorem local_ordered [Finite L] [Finite J] : WellQuasiOrdered (Local shape) := by
  intro f
  obtain ⟨i, j, ij, h⟩ := ordered (shape ∘ f)
  exact ⟨i, j, ij, h.sizes.1, h⟩

/-- Canonically numbering the retained holes gives the special case of
one exact key at each shape. Finitely many renamings work as well. -/
theorem stop_ordered [Finite L] [Finite J]
    (keys : ∀ q, {k | shape k = q}.Finite) : WellQuasiOrdered (Stop shape) := by
  intro f
  obtain ⟨g, mon⟩ := ordered.exists_monotone_subseq (shape ∘ f)
  by_cases grows : ∃ n, (shape (f (g 0))).nodes < (shape (f (g n))).nodes
  · obtain ⟨n, lt⟩ := grows
    have pos : 0 < n := Nat.pos_of_ne_zero (fun eq => lt.ne (by rw [eq]))
    exact ⟨_, _, g.strictMono pos, Or.inr ⟨lt, mon 0 n pos.le⟩⟩
  have fixed (n : ℕ) : shape (f (g n)) = shape (f (g 0)) := by
    have fits := mon 0 n (Nat.zero_le _)
    exact (fits.sizes.2 (le_antisymm fits.sizes.1 (le_of_not_gt (fun h => grows ⟨n, h⟩)))).symm
  obtain ⟨m, n, mn, eq⟩ := (keys _).exists_lt_map_eq_of_forall_mem (f := f ∘ g) fixed
  exact ⟨_, _, g.strictMono mn, Or.inl eq⟩

theorem canonical [Finite L] [Finite J] (one : Function.Injective shape) :
    WellQuasiOrdered (Stop shape) :=
  stop_ordered shape (fun _ =>
    Set.Subsingleton.finite fun _ hx _ hy => one (Eq.trans hx (Eq.symm hy)))

end Question
end Mettapedia.GSLT.Compilation.BottomUp.Ranked
