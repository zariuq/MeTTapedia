module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationBudget
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationPreservation

/-!
# When the result of a scoped call may be replaced by a convertible term

The two executions share a typed syntax and a target context. They
may use different state carriers and different environments, related
pointwise by conversion. A primitive must respect that relation on
typed requests, as well as preserve typing in its own implementation.
Only then may its answer be substituted under arbitrary later binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.TypedSimulation

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

variable {H O : Type} {S T I : Type*} {m n : ℕ}

theorem strengthen {α β : Type*} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) :
    List.Forall₂ (fun x y => x ∈ xs ∧ y ∈ ys ∧ r x y) xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons ⟨List.mem_cons_self ..,List.mem_cons_self ..,h⟩
      (ih.imp fun _ _ z => ⟨List.mem_cons_of_mem _ z.1,List.mem_cons_of_mem _ z.2.1,z.2.2⟩)

variable (R : Rules H) (sig : OperationSignature H O) (Δ : Ctx H m)
  (L : S → T → Prop) (left : Worlds H O S I m) (right : Worlds H O T I m)

def Outcome (u : WorldResult S (Tm H m) I) (v : WorldResult T (Tm H m) I) :=
  u.branch = v.branch ∧ Conv R.headEq u.answer v.answer R.computation ∧
  u.intents = v.intents ∧ L u.state v.state

def Primitives :=
  ∀ (op : O) (x y : Tm H m) (s : S) (t : T) (path : BranchTrace),
    OperationFormation R sig op →
    FormationSensitive.Typing R Δ x (liftClosed (sig.input op)) →
    FormationSensitive.Typing R Δ y (liftClosed (sig.input op)) →
    Conv R.headEq x y R.computation → L s t →
    List.Forall₂ (Outcome R L) (left op x s path) (right op y t path)

def Programs :=
  ∀ {k : ℕ} {Γ : Ctx H k} {A : Tm H k} (p : Code H O k) (σ τ : Sub H k m)
    (s : S) (t : T) (path : BranchTrace),
    Typing R sig Γ p A →
    FormationSensitive.CtxMor R Γ Δ σ →
    FormationSensitive.CtxMor R Γ Δ τ →
    (∀ i, Conv R.headEq (σ i) (τ i) R.computation) → L s t →
    List.Forall₂ (Outcome R L) (p.worlds left σ s path) (p.worlds right τ t path)

theorem lift (pL : PrimitivePreserves R sig Δ left) (pR : PrimitivePreserves R sig Δ right)
    (h : Primitives R sig Δ L left right) : Programs R sig Δ L left right := by
  intro k Γ A p σ τ s t path admissible typL typR vary states
  induction admissible generalizing s t path with
  | returnValue _ => exact .cons ⟨rfl,Conv.substitutePointwise vary _,rfl,states⟩ .nil
  | conv _ _ _ _ ih => exact ih σ τ s t path typL typR vary states
  | call ok arg =>
    have u := arg.substitute typL
    have v := arg.substitute typR
    rw [subst_liftClosed] at u v
    exact h _ _ _ _ _ _ ok u v (Conv.substitutePointwise vary _) states
  | choose _ _ l r =>
    rw [Code.worlds,Code.worlds]
    exact List.rel_append (l σ τ s t _ typL typR vary states)
      (r σ τ s t _ typL typR vary states)
  | sequence _ _ _ _ first _ u v | sequenceSigma _ _ first _ u v =>
    rw [Code.worlds,Code.worlds]
    refine List.rel_flatMap (strengthen (u σ τ s t path typL typR vary states)) ?_
    intro x y w
    obtain ⟨hx,hy,hp,ha,hi,hs⟩ := w
    dsimp only
    rw [← hp, ← hi]
    have a := extendEnvironment typL (first.worlds_preserve typL pL hx)
    have b := extendEnvironment typR (first.worlds_preserve typR pR hy)
    have tail := v _ _ _ _ x.branch a b (Fin.cases ha (fun i => vary i)) hs
    refine List.rel_map ?_ tail
    intro w z e
    refine ⟨e.1,?_,by simp only [e.2.2.1],e.2.2.2⟩
    first | exact e.2.1 | exact Conv.congPair ha e.2.1

/-- A single variable carrying the closed request type suffices to
    test the primitive condition, including two distinct environments. -/
theorem iff_programs (pL : PrimitivePreserves R sig Δ left) (pR : PrimitivePreserves R sig Δ right) :
    Primitives R sig Δ L left right ↔ Programs R sig Δ L left right := by
  refine ⟨lift R sig Δ L left right pL pR,?_⟩
  intro all op x y s t path ok tx ty conv r
  let Γ : Ctx H 1 := .snoc .nil (liftClosed (sig.input op))
  have raw : FormationSensitive.Typing R Γ (.var 0) (liftClosed (sig.input op)) := by
    simpa only [Γ,Ctx.lookup_snoc_zero,rename_liftClosed] using
      FormationSensitive.Typing.var (Γ := Γ) (R := R) (0 : Fin 1)
  have env (z : Tm H m) (tz : FormationSensitive.Typing R Δ z (liftClosed (sig.input op))) :
      FormationSensitive.CtxMor R Γ Δ (fun _ => z) := by
    intro i
    have e : i = 0 := Subsingleton.elim _ _
    simpa only [Γ,e,Ctx.lookup_snoc_zero,rename_liftClosed,subst_liftClosed] using tz
  exact all _ _ _ _ _ _ (.call ok raw) (env x tx) (env y ty) (fun _ => conv) r

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.TypedSimulation
