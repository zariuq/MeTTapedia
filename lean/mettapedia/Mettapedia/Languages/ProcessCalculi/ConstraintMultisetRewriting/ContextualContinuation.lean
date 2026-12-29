module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualBinding
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualResidual

/-!
# Separating the continuation of a scoped call

A rigid head has a question and a slot applied to every parameter in its
context. A matching subject supplies the continuation. Bind that slot once
and solve just the question. The question and continuation may share other
unknowns. The reduction factors assignments into arbitrary later signatures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualContinuation

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualResidual ContextualBinding

variable {S : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}
  {Γ : Ctx S} {p q r : S.Srt} {bs : Ctx S}

/-- A rigid binary operation. Its second field may open a telescope. -/
def node (op : S.Op r) (shape : S.arity op = [([], p), (bs, q)])
    (x : Term (signature S d) Γ p) (y : Term (signature S d) (bs ++ Γ) q) :
    Term (signature S d) Γ r :=
  let fields : Args (signature S d) [([], p), (bs, q)] Γ := .cons x (.cons y .nil)
  .op (.inl op) (shape.symm ▸ fields)

private theorem args_cast (ρ : Assignment d e)
    {a b : List (Ctx S × S.Srt)} (h : a = b) (xs : Args (signature S d) a Γ) :
    instantiateArgs ρ (h ▸ xs : Args (signature S d) b Γ) =
      (h ▸ instantiateArgs ρ xs : Args (signature S e) b Γ) := by
  subst b
  rfl

private theorem args_injective {a b : List (Ctx S × S.Srt)} (h : a = b)
    {xs ys : Args (signature S e) a Γ}
    (same : (h ▸ xs : Args (signature S e) b Γ) = (h ▸ ys : Args (signature S e) b Γ)) :
    xs = ys := by
  subst b
  exact same

theorem node_iff (ρ : Assignment d e)
    (op : S.Op r) (shape : S.arity op = [([], p), (bs, q)])
    (x x' : Term (signature S d) Γ p) (y y' : Term (signature S d) (bs ++ Γ) q) :
    instantiate ρ (node op shape x y) = instantiate ρ (node op shape x' y') ↔
      instantiate ρ x = instantiate ρ x' ∧ instantiate ρ y = instantiate ρ y' := by
  simp only [node, instantiate, args_cast, instantiateArgs]
  constructor
  · intro h
    have same := eq_of_heq (Term.op.inj h).2
    have fields := Args.cons.inj (args_injective shape.symm same)
    exact ⟨fields.1, (Args.cons.inj fields.2).1⟩
  · rintro ⟨first, second⟩
    rw [first, second]

/-- At every enclosing head the label is the same on the two sides.
The context may grow by a different list of sorts at each level. -/
inductive Encloses (x y : Term (signature S d) Γ p) :
    {Δ : Ctx S} → {s : S.Srt} → Term (signature S d) Δ s → Term (signature S d) Δ s → Prop where
  | here : Encloses x y x y
  | under {Δ : Ctx S} {a b c : S.Srt} {bind : Ctx S}
      (op : S.Op c) (shape : S.arity op = [([], a), (bind, b)])
      (label : Term (signature S d) Δ a)
      {u v : Term (signature S d) (bind ++ Δ) b} :
      Encloses x y u v → Encloses x y (node op shape label u) (node op shape label v)

theorem Encloses.models_iff {x y : Term (signature S d) Γ p}
    {Δ : Ctx S} {s : S.Srt} {u v : Term (signature S d) Δ s}
    (h : Encloses x y u v) (ρ : Assignment d e) :
    Models ρ [(observe u, observe v)] ↔ instantiate ρ x = instantiate ρ y := by
  rw [models_observed_iff]
  induction h with
  | here => rfl
  | under op shape label _ ih => rw [node_iff, and_iff_right rfl, ih]

/-- The selected slot has no other occurrence, even inside the proposed
continuation. No independence of the other unknowns is needed. -/
theorem separate [DecidableEq V] (k : V)
    (op : S.Op r) (shape : S.arity op = [([], p), ([], (d k).2)])
    (x y : Term (signature S d) (d k).1 p)
    (tail : Term (signature S d) (d k).1 (d k).2)
    (hx : k ∉ support x) (hy : k ∉ support y) (ht : k ∉ support tail)
    {u v : Term (signature S d) Γ q}
    (wrap : Encloses (node op shape x (generator d k)) (node op shape y tail) u v) :
    Reduction [(observe u, observe v)] (answer k tail) [(observe x, observe y)] := by
  constructor
  · intro Next next ρ solved
    rw [wrap.models_iff, node_iff, instantiate_generator]
    change _ ∧ instantiate ρ (answer k tail k) = _
    rw [answer_same, Assignment.instantiate_compose, Assignment.instantiate_compose,
      Assignment.instantiate_compose, instantiate_answer_of_absent k tail x hx,
      instantiate_answer_of_absent k tail y hy, instantiate_answer_of_absent k tail tail ht]
    exact ⟨(models_observed_iff ρ x y).mp solved, rfl⟩
  · intro Next next ρ solved
    rw [wrap.models_iff, node_iff, instantiate_generator] at solved
    exact ⟨ρ, (models_observed_iff ρ x y).mpr solved.1,
      fun i => congrFun (candidate_factors k tail ρ solved.2) i⟩

/-- A slot occurring in both positions cannot be projected away. If the
subject's two fields always differ, the first equation alone has a solution
but the full equation has none, even with fresh unknowns. -/
theorem repeated [DecidableEq V] (k : V)
    (op : S.Op r) (shape : S.arity op = [([], (d k).2), ([], (d k).2)])
    (x y : Term (signature S d) (d k).1 (d k).2) (hx : k ∉ support x)
    (apart : ∀ {U : Type} {t : U → MetaArity S} (ρ : Assignment d t),
      instantiate ρ x ≠ instantiate ρ y) :
    Models (answer k x) [(observe (generator d k), observe x)] ∧
    ∀ {U : Type} {t : U → MetaArity S} (ρ : Assignment d t),
      ¬ Models ρ [(observe (node op shape (generator d k) (generator d k)),
        observe (node op shape x y))] := by
  constructor
  · rw [models_observed_iff, instantiate_generator, answer_same, instantiate_answer_of_absent k x x hx]
  · intro U t ρ h
    rw [models_observed_iff, node_iff] at h
    exact apart ρ (h.1.symm.trans h.2)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualContinuation
