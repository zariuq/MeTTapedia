module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality

/-!
# Equal terms in a set of sequents

This file is about any definition with judgments, and any set `D` of its sequents that has the inferences of equality.
`EqualIn D l r` says that the equation `l == r` is in `D` after every substitution and under all hypotheses. This
relation is respected by substitution in both arguments (`EqualIn.bind`, `bind_equal`) and by the terms that are
supplied for the unknowns of a line (`act_equal`). So a line can be read with equal terms for its unknowns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (relationTable ParameterTerms)
open GuardedPremises (Query Facts)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {js : List (Scheme H ParametricDecode.Judgment)}
  {B : Frame (Constructor.signature cs V)} {D : Query (relationTable js) B → Prop} {Γ Δ : List (Ty H V)} {a b : Ty H V}

/-- **The two terms are equal in `D`**, after every substitution and under all hypotheses. -/
def EqualIn (D : Query (relationTable js) B → Prop) (l r : Term (ParameterTerms cs B) Γ a) : Prop :=
  ∀ (Δ : List (Ty H V)) (κ : Sub (ParameterTerms cs B) Γ Δ) (hs : Facts (relationTable js) B Δ),
    D ⟨Δ, hs, equation (js := js) (bind κ l) (bind κ r)⟩

/-- Equal arguments, each below the binders of its place. -/
inductive EqualArgs (D : Query (relationTable js) B → Prop) {Γ : List (Ty H V)} :
    {places : List (List (Ty H V) × Ty H V)} → Args (ParameterTerms cs B) places Γ →
      Args (ParameterTerms cs B) places Γ → Prop
  | nil : EqualArgs D .nil .nil
  | cons {bs : List (Ty H V)} {s : Ty H V} {places : List (List (Ty H V) × Ty H V)}
      {x y : Term (ParameterTerms cs B) (bs ++ Γ) s} {xs ys : Args (ParameterTerms cs B) places Γ} :
      EqualIn D x y → EqualArgs D xs ys → EqualArgs D (.cons x xs) (.cons y ys)

namespace EqualIn
variable {l m r : Term (ParameterTerms cs B) Γ a}

/-- The equation itself. -/
theorem here (h : EqualIn D l r) (hs : Facts (relationTable js) B Γ) : D ⟨Γ, hs, equation (js := js) l r⟩ := by
  have own := h Γ (fun _ v => .var v) hs
  rwa [bind_id, bind_id] at own

theorem bind (h : EqualIn D l r) (σ : Sub (ParameterTerms cs B) Γ Δ) :
    EqualIn D (Mettapedia.OSLF.Binding.bind σ l) (Mettapedia.OSLF.Binding.bind σ r) := by
  intro Θ κ hs
  rw [bind_comp, bind_comp]
  exact h Θ _ hs

theorem rename (h : EqualIn D l r) (ρ : Ren (ParameterTerms cs B) Γ Δ) :
    EqualIn D (Mettapedia.OSLF.Binding.rename ρ l) (Mettapedia.OSLF.Binding.rename ρ r) := by
  rw [← bind_var_eq_rename, ← bind_var_eq_rename]
  exact h.bind _

theorem weaken (h : EqualIn D l r) (c : Ty H V) :
    EqualIn D (Mettapedia.OSLF.Binding.weaken (S := ParameterTerms cs B) (t := c) l)
      (Mettapedia.OSLF.Binding.weaken (S := ParameterTerms cs B) (t := c) r) := h.rename _

variable (equality : Equality (js := js) D)
include equality

theorem refl (t : Term (ParameterTerms cs B) Γ a) : EqualIn D t t := fun _ _ hs => equality.refl hs _

theorem symm (h : EqualIn D l r) : EqualIn D r l := fun Δ κ hs => equality.symm (h Δ κ hs)

theorem trans (h : EqualIn D l m) (k : EqualIn D m r) : EqualIn D l r :=
  fun Δ κ hs => equality.trans (h Δ κ hs) (k Δ κ hs)
end EqualIn

theorem EqualArgs.equations_bind {places : List (List (Ty H V) × Ty H V)} {xs ys : Args (ParameterTerms cs B) places Γ}
    (h : EqualArgs D xs ys) (κ : Sub (ParameterTerms cs B) Γ Δ) (hs : Facts (relationTable js) B Δ) :
    ∀ q ∈ equations hs (bindArgs κ xs) (bindArgs κ ys), D q := by
  induction h with
  | nil => exact fun _ mem => nomatch mem
  | cons first _ ih => exact List.forall_mem_cons.mpr ⟨first _ _ _, ih⟩

theorem EqualArgs.refl (equality : Equality (js := js) D) :
    ∀ {places : List (List (Ty H V) × Ty H V)} (xs : Args (ParameterTerms cs B) places Γ), EqualArgs D xs xs
  | _, .nil => .nil
  | _, .cons x xs => .cons (.refl equality x) (EqualArgs.refl equality xs)

/-- **Every operation respects equality.** -/
theorem EqualIn.op (equality : Equality (js := js) D) {s : Ty H V} (o : (ParameterTerms cs B).Op s)
    {xs ys : Args (ParameterTerms cs B) ((ParameterTerms cs B).arity o) Γ} (h : EqualArgs D xs ys) :
    EqualIn D (.op o xs) (.op o ys) := fun _ κ hs => equality.congr o (h.equations_bind κ hs)

theorem lift_equal (equality : Equality (js := js) D) {σ σ' : Sub (ParameterTerms cs B) Γ Δ}
    (h : ∀ s v, EqualIn D (σ s v) (σ' s v)) :
    ∀ (bs : List (Ty H V)) (s : Ty H V) (v : Var (bs ++ Γ) s), EqualIn D (liftSub σ bs s v) (liftSub σ' bs s v)
  | [], s, v => h s v
  | _ :: bs, s, v => by
    cases v with
    | zero => exact .refl equality _
    | succ v => exact (lift_equal equality h bs s v).weaken _

mutual
/-- **Substitution of equal terms gives equal terms.** -/
theorem bind_equal (equality : Equality (js := js) D) {Γ Δ : List (Ty H V)} {σ σ' : Sub (ParameterTerms cs B) Γ Δ}
    (h : ∀ s v, EqualIn D (σ s v) (σ' s v)) {s : Ty H V} :
    (t : Term (ParameterTerms cs B) Γ s) → EqualIn D (bind σ t) (bind σ' t)
  | .var v => h _ v
  | .op o xs => .op equality o (bindArgs_equal equality h xs)

theorem bindArgs_equal (equality : Equality (js := js) D) {Γ Δ : List (Ty H V)}
    {σ σ' : Sub (ParameterTerms cs B) Γ Δ} (h : ∀ s v, EqualIn D (σ s v) (σ' s v))
    {places : List (List (Ty H V) × Ty H V)} :
    (xs : Args (ParameterTerms cs B) places Γ) → EqualArgs D (bindArgs σ xs) (bindArgs σ' xs)
  | .nil => .nil
  | .cons (bs := bs) x xs =>
    .cons (bind_equal equality (lift_equal equality h bs) x) (bindArgs_equal equality h xs)
end

theorem join_equal {σ σ' : Sub (ParameterTerms cs B) Γ Δ} (h : ∀ s v, EqualIn D (σ s v) (σ' s v)) :
    ∀ (ds : List (Ty H V)) {κ κ' : Sub (ParameterTerms cs B) ds Δ}, (∀ s v, EqualIn D (κ s v) (κ' s v)) →
      ∀ s v, EqualIn D (joinSub κ σ s v) (joinSub κ' σ' s v)
  | [], _, _, _ => h
  | _ :: ds, _, _, k => fun s v => by
    cases v with
    | zero => exact k _ .zero
    | succ v => exact join_equal h ds (fun s v => k s (.succ v)) s v

theorem argsToSub_equal : ∀ {ds : List (Ty H V)}
    {xs ys : Args (ParameterTerms cs B) (ds.map fun s => ([], s)) Γ}, EqualArgs D xs ys →
      ∀ s v, EqualIn D (argsToSub (S := ParameterTerms cs B) xs s v) (argsToSub (S := ParameterTerms cs B) ys s v)
  | [], _, _, _ => fun _ v => nomatch v
  | _ :: _, _, _, .cons first rest => fun s v => by
    cases v with
    | zero => exact first
    | succ v => exact argsToSub_equal rest s v

section
variable {X : Type} {d : X → MetaArity (Constructor.signature cs V)} {θ θ' : OpenAssignment d B.arity Γ}

mutual
/-- **A term in which equal terms are supplied for the unknowns.** -/
theorem act_equal (equality : Equality (js := js) D) (h : ∀ i, EqualIn D (θ i) (θ' i)) {Ξ Δ : List (Ty H V)}
    {s : Ty H V} (ρ : Sub (ParameterTerms cs B) Γ Δ) (σ : Sub (ParameterTerms cs B) Ξ Δ) :
    (t : Term (ContextualFamily.signature (Constructor.signature cs V) d) Ξ s) →
      EqualIn D (θ.act ρ σ t) (θ'.act ρ σ t)
  | .var _ => .refl equality _
  | .op (.inl o) xs => .op equality (.inl o) (actArgs_equal equality h ρ σ xs)
  | .op (.inr (.mk i)) xs => .trans equality
      (bind_equal equality (join_equal (fun _ _ => .refl equality _) (d i).1
        (argsToSub_equal (actArgs_equal equality h ρ σ xs))) (θ i))
      ((h i).bind _)

theorem actArgs_equal (equality : Equality (js := js) D) (h : ∀ i, EqualIn D (θ i) (θ' i)) {Ξ Δ : List (Ty H V)}
    {places : List (List (Ty H V) × Ty H V)}
    (ρ : Sub (ParameterTerms cs B) Γ Δ) (σ : Sub (ParameterTerms cs B) Ξ Δ) :
    (xs : Args (ContextualFamily.signature (Constructor.signature cs V) d) places Ξ) →
      EqualArgs D (θ.actArgs ρ σ xs) (θ'.actArgs ρ σ xs)
  | .nil => .nil
  | .cons (bs := bs) x xs => .cons
      (act_equal equality h (weakenSub (S := ParameterTerms cs B) bs ρ) (liftSub σ bs) x)
      (actArgs_equal equality h ρ σ xs)
end
end

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
