module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq
public import ConLeche.SetModel

/-!
# The set semantics of Lean's typed specification

The specification's terms (`Spec.Expr`, with `let`, literals and projections) denote values of a
model `V` of `ConLeche.SetTheory` directly, under universe values `ns` and a valuation `ρ` of the
bound variables, innermost first (`SModel.evalS`):

* a sort `Sort l` is the universe `univ l`, a product the function space `piV`, an abstraction
  `lamV`, an application `app`;
* a constant is the model's value for it at the evaluated universe arguments, and a projection is
  the model's reading of the field;
* `let x := v; b` is `b` at the value of `v`;
* a natural-number literal `n` is `Nat.succ` applied `n` times to `Nat.zero`, and a string literal
  is its expansion: `String.ofList` of the list of its characters, each `Char.ofNat` of its code
  (`Spec.strLitToConstructor`).

A term is **well denoted** at a valuation (`SModel.WD`) when every binder domain met is evaluated
where its binder ranges, and the fibres of every product are types. A valuation **satisfies** a
context (`SModel.SatS`) when the value of each hypothesis is a member of its type and the value of
each `let` variable is the value of its definition, each type well denoted and a type.

The structural lemmas carry the denotation and well-denotedness along lifting, instantiation,
universe instantiation and closed terms, evaluate the literal expansions, and read a context's
types and definitions off a satisfying valuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel liftVar)

universe u

/-- A model of the specification's constants and projections: the value of each constant at
evaluated universe arguments, and the reading of field `i` of a value of the structure `tn`. -/
structure SModel (V : Type u) [SetTheory V] where
  const : Lean.Name → List Nat → V
  proj : Lean.Name → Nat → V → V

namespace SModel

variable {V : Type u} [SetTheory V] (M : SModel V)

/-! ## 1. The denotation -/

/-- The natural-number literal `n`: `Nat.succ` applied `n` times to `Nat.zero`. -/
noncomputable def natVal : Nat → V
  | 0 => M.const natZeroName []
  | n + 1 => app (M.const natSuccName []) (natVal n)

/-- The characters `cs` as `List.cons.{0} Char (Char.ofNat c) … (List.nil.{0} Char)`. -/
noncomputable def charListVal : List Char → V
  | [] => app (M.const listNilName [0]) (M.const charName [])
  | c :: cs => app (app (app (M.const listConsName [0]) (M.const charName []))
      (app (M.const charOfNatName []) (M.natVal c.toNat))) (charListVal cs)

/-- The string literal `s`: `String.ofList` of its characters. -/
noncomputable def strVal (s : String) : V :=
  app (M.const stringOfListName []) (M.charListVal s.toList)

/-- **The denotation** of a term under the universe values `ns` and the valuation `ρ` of its
loose bound variables, innermost first. -/
noncomputable def evalS (ns : List Nat) : List V → Expr → V
  | ρ, .bvar i => ρ.getD i SetTheory.empty
  | _, .sort l => univ (l.eval ns)
  | _, .const c ls => M.const c (ls.map (VLevel.eval ns))
  | ρ, .app f a => app (evalS ns ρ f) (evalS ns ρ a)
  | ρ, .lam A b => lamV (evalS ns ρ A) (fun x => evalS ns (x :: ρ) b)
  | ρ, .forallE A B => piV (evalS ns ρ A) (fun x => evalS ns (x :: ρ) B)
  | ρ, .letE _ v b => evalS ns (evalS ns ρ v :: ρ) b
  | _, .lit (.natVal n) => M.natVal n
  | _, .lit (.strVal s) => M.strVal s
  | ρ, .proj tn i s => M.proj tn i (evalS ns ρ s)

/-- **Well-denotedness** at the valuation `ρ`: the parts of the term are well denoted, the body of
a binder at every member of its domain, and the fibres of a product over its domain are types. -/
def WD (ns : List Nat) : List V → Expr → Prop
  | _, .bvar _ | _, .sort _ | _, .const _ _ | _, .lit _ => True
  | ρ, .app f a => WD ns ρ f ∧ WD ns ρ a
  | ρ, .lam A b => WD ns ρ A ∧ ∀ x, x ∈ˢ M.evalS ns ρ A → WD ns (x :: ρ) b
  | ρ, .forallE A B => WD ns ρ A ∧
      ∀ x, x ∈ˢ M.evalS ns ρ A → WD ns (x :: ρ) B ∧ IsTy (M.evalS ns (x :: ρ) B)
  | ρ, .letE A v b => WD ns ρ A ∧ WD ns ρ v ∧ WD ns (M.evalS ns ρ v :: ρ) b
  | ρ, .proj _ _ s => WD ns ρ s

/-- **Satisfaction of a context**: the value of a hypothesis is a member of its type, and the
value of a `let` variable is the value of its definition, a member of its type; each type and
definition is well denoted at the values below it, and each type is a type. -/
inductive SatS (ns : List Nat) : List LocalDecl → List V → Prop where
  | nil : SatS ns [] []
  | cdecl {Γ : List LocalDecl} {ρ : List V} {A : Expr} {x : V} :
      SatS ns Γ ρ → M.WD ns ρ A → IsTy (M.evalS ns ρ A) → x ∈ˢ M.evalS ns ρ A →
      SatS ns (.cdecl A :: Γ) (x :: ρ)
  | ldecl {Γ : List LocalDecl} {ρ : List V} {A v : Expr} :
      SatS ns Γ ρ → M.WD ns ρ A → IsTy (M.evalS ns ρ A) → M.WD ns ρ v →
      M.evalS ns ρ v ∈ˢ M.evalS ns ρ A → SatS ns (.ldecl A v :: Γ) (M.evalS ns ρ v :: ρ)

/-! ## 2. Lifting, instantiation, universe instantiation, closed terms -/

private theorem getD_append_of_lt {α : Type _} (l₁ l₂ : List α) {i : Nat} (d : α)
    (h : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private theorem getD_append_of_le {α : Type _} (l₁ l₂ : List α) {i : Nat} (d : α)
    (h : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD, List.getElem?_append_right h]

theorem evalS_liftN (ns : List Nat) (δ ρ₂ : List V) :
    ∀ (e : Expr) (ρ₁ : List V),
      M.evalS ns (ρ₁ ++ δ ++ ρ₂) (e.liftN δ.length ρ₁.length) = M.evalS ns (ρ₁ ++ ρ₂) e
  | .bvar i, ρ₁ => by
    simp only [Expr.liftN, liftVar, evalS]
    split
    · next hlt =>
      rw [List.append_assoc, getD_append_of_lt ρ₁ (δ ++ ρ₂) _ hlt, getD_append_of_lt ρ₁ ρ₂ _ hlt]
    · next hge =>
      have hle : ρ₁.length ≤ i := Nat.le_of_not_lt hge
      have hle' : (ρ₁ ++ δ).length ≤ δ.length + i := by
        simp only [List.length_append]; omega
      rw [getD_append_of_le (ρ₁ ++ δ) ρ₂ _ hle', getD_append_of_le ρ₁ ρ₂ _ hle]
      congr 1; simp only [List.length_append]; omega
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, ρ₁ => by
    simp only [Expr.liftN, evalS, evalS_liftN ns δ ρ₂ f ρ₁, evalS_liftN ns δ ρ₂ a ρ₁]
  | .lam A b, ρ₁ => by
    simp only [Expr.liftN, evalS, evalS_liftN ns δ ρ₂ A ρ₁]
    exact lamV_congr fun x _ => evalS_liftN ns δ ρ₂ b (x :: ρ₁)
  | .forallE A B, ρ₁ => by
    simp only [Expr.liftN, evalS, evalS_liftN ns δ ρ₂ A ρ₁]
    exact piV_congr fun x _ => evalS_liftN ns δ ρ₂ B (x :: ρ₁)
  | .letE _ v b, ρ₁ => by
    simp only [Expr.liftN, evalS, evalS_liftN ns δ ρ₂ v ρ₁]
    exact evalS_liftN ns δ ρ₂ b (M.evalS ns (ρ₁ ++ ρ₂) v :: ρ₁)
  | .lit (.natVal _), _ => rfl
  | .lit (.strVal _), _ => rfl
  | .proj _ _ s, ρ₁ => by
    simp only [Expr.liftN, evalS, evalS_liftN ns δ ρ₂ s ρ₁]

theorem evalS_lift (ns : List Nat) (x : V) (ρ : List V) (e : Expr) :
    M.evalS ns (x :: ρ) e.lift = M.evalS ns ρ e :=
  M.evalS_liftN ns [x] ρ e []

theorem evalS_inst (ns : List Nat) (ρ₂ : List V) (e₀ : Expr) :
    ∀ (e : Expr) (ρ₁ : List V),
      M.evalS ns (ρ₁ ++ ρ₂) (e.inst e₀ ρ₁.length) = M.evalS ns (ρ₁ ++ M.evalS ns ρ₂ e₀ :: ρ₂) e
  | .bvar i, ρ₁ => by
    simp only [Expr.inst, Expr.instVar]
    by_cases hlt : i < ρ₁.length
    · rw [ite_eq_left hlt]; simp only [evalS]
      rw [getD_append_of_lt ρ₁ ρ₂ _ hlt, getD_append_of_lt ρ₁ _ _ hlt]
    · rw [ite_eq_right hlt]
      by_cases heq : i = ρ₁.length
      · rw [ite_eq_left heq]
        subst heq
        have hlift := M.evalS_liftN ns ρ₁ ρ₂ e₀ []
        simp only [List.nil_append, List.length_nil] at hlift
        rw [hlift]
        simp [evalS, List.getD]
      · rw [ite_eq_right heq]
        have hgt : ρ₁.length < i := by omega
        simp only [evalS]
        rw [getD_append_of_le ρ₁ ρ₂ _ (by omega), getD_append_of_le ρ₁ _ _ (by omega)]
        have hsub : i - ρ₁.length = (i - 1 - ρ₁.length) + 1 := by omega
        rw [hsub]; rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, ρ₁ => by
    simp only [Expr.inst, evalS, evalS_inst ns ρ₂ e₀ f ρ₁, evalS_inst ns ρ₂ e₀ a ρ₁]
  | .lam A b, ρ₁ => by
    simp only [Expr.inst, evalS, evalS_inst ns ρ₂ e₀ A ρ₁]
    exact lamV_congr fun x _ => evalS_inst ns ρ₂ e₀ b (x :: ρ₁)
  | .forallE A B, ρ₁ => by
    simp only [Expr.inst, evalS, evalS_inst ns ρ₂ e₀ A ρ₁]
    exact piV_congr fun x _ => evalS_inst ns ρ₂ e₀ B (x :: ρ₁)
  | .letE _ v b, ρ₁ => by
    simp only [Expr.inst, evalS, evalS_inst ns ρ₂ e₀ v ρ₁]
    exact evalS_inst ns ρ₂ e₀ b (M.evalS ns (ρ₁ ++ M.evalS ns ρ₂ e₀ :: ρ₂) v :: ρ₁)
  | .lit (.natVal _), _ => rfl
  | .lit (.strVal _), _ => rfl
  | .proj _ _ s, ρ₁ => by
    simp only [Expr.inst, evalS, evalS_inst ns ρ₂ e₀ s ρ₁]

theorem evalS_inst_zero (ns : List Nat) (ρ : List V) (e e₀ : Expr) :
    M.evalS ns ρ (e.inst e₀) = M.evalS ns (M.evalS ns ρ e₀ :: ρ) e :=
  M.evalS_inst ns ρ e₀ e []

theorem evalS_instL (ns : List Nat) (ls : List VLevel) :
    ∀ (e : Expr) (ρ : List V),
      M.evalS ns ρ (e.instL ls) = M.evalS (ls.map (VLevel.eval ns)) ρ e
  | .bvar _, _ => rfl
  | .sort _, _ => by simp only [Expr.instL, evalS, VLevel.eval_inst]
  | .const _ _, _ => by
    simp only [Expr.instL, evalS, List.map_map]
    congr 1; apply List.map_congr_left; intro u _; exact VLevel.eval_inst
  | .app f a, ρ => by
    simp only [Expr.instL, evalS, evalS_instL ns ls f ρ, evalS_instL ns ls a ρ]
  | .lam A b, ρ => by
    simp only [Expr.instL, evalS, evalS_instL ns ls A ρ]
    exact lamV_congr fun x _ => evalS_instL ns ls b (x :: ρ)
  | .forallE A B, ρ => by
    simp only [Expr.instL, evalS, evalS_instL ns ls A ρ]
    exact piV_congr fun x _ => evalS_instL ns ls B (x :: ρ)
  | .letE _ v b, ρ => by
    simp only [Expr.instL, evalS, evalS_instL ns ls v ρ]
    exact evalS_instL ns ls b _
  | .lit (.natVal _), _ => rfl
  | .lit (.strVal _), _ => rfl
  | .proj _ _ s, ρ => by
    simp only [Expr.instL, evalS, evalS_instL ns ls s ρ]

theorem evalS_closedN (ns : List Nat) (ρ₂ ρ₂' : List V) :
    ∀ (e : Expr) (ρ₁ : List V), e.ClosedN ρ₁.length →
      M.evalS ns (ρ₁ ++ ρ₂) e = M.evalS ns (ρ₁ ++ ρ₂') e
  | .bvar _, ρ₁, h => by
    simp only [evalS]
    rw [getD_append_of_lt ρ₁ ρ₂ _ h, getD_append_of_lt ρ₁ ρ₂' _ h]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, ρ₁, h => by
    simp only [evalS, evalS_closedN ns ρ₂ ρ₂' f ρ₁ h.1, evalS_closedN ns ρ₂ ρ₂' a ρ₁ h.2]
  | .lam A b, ρ₁, h => by
    simp only [evalS, evalS_closedN ns ρ₂ ρ₂' A ρ₁ h.1]
    exact lamV_congr fun x _ => evalS_closedN ns ρ₂ ρ₂' b (x :: ρ₁) h.2
  | .forallE A B, ρ₁, h => by
    simp only [evalS, evalS_closedN ns ρ₂ ρ₂' A ρ₁ h.1]
    exact piV_congr fun x _ => evalS_closedN ns ρ₂ ρ₂' B (x :: ρ₁) h.2
  | .letE _ v b, ρ₁, h => by
    simp only [evalS, evalS_closedN ns ρ₂ ρ₂' v ρ₁ h.2.1]
    exact evalS_closedN ns ρ₂ ρ₂' b (_ :: ρ₁) h.2.2
  | .lit (.natVal _), _, _ => rfl
  | .lit (.strVal _), _, _ => rfl
  | .proj _ _ s, ρ₁, h => by
    simp only [evalS, evalS_closedN ns ρ₂ ρ₂' s ρ₁ h]

theorem evalS_closed (ns : List Nat) (ρ : List V) {e : Expr} (h : e.ClosedN 0) :
    M.evalS ns ρ e = M.evalS ns [] e :=
  M.evalS_closedN ns ρ [] e [] h

theorem WD_liftN (ns : List Nat) (δ ρ₂ : List V) :
    ∀ (e : Expr) (ρ₁ : List V),
      M.WD ns (ρ₁ ++ δ ++ ρ₂) (e.liftN δ.length ρ₁.length) ↔ M.WD ns (ρ₁ ++ ρ₂) e
  | .bvar _, _ => by simp only [Expr.liftN, WD]
  | .sort _, _ => Iff.rfl
  | .const _ _, _ => Iff.rfl
  | .app f a, ρ₁ => by
    simp only [Expr.liftN, WD]
    exact and_congr (WD_liftN ns δ ρ₂ f ρ₁) (WD_liftN ns δ ρ₂ a ρ₁)
  | .lam A b, ρ₁ => by
    simp only [Expr.liftN, WD]
    rw [M.evalS_liftN ns δ ρ₂ A ρ₁]
    exact and_congr (WD_liftN ns δ ρ₂ A ρ₁)
      (forall_congr' fun x => imp_congr_right fun _ => WD_liftN ns δ ρ₂ b (x :: ρ₁))
  | .forallE A B, ρ₁ => by
    simp only [Expr.liftN, WD]
    rw [M.evalS_liftN ns δ ρ₂ A ρ₁]
    refine and_congr (WD_liftN ns δ ρ₂ A ρ₁)
      (forall_congr' fun x => imp_congr_right fun _ => and_congr (WD_liftN ns δ ρ₂ B (x :: ρ₁)) ?_)
    exact iff_of_eq (congrArg IsTy (M.evalS_liftN ns δ ρ₂ B (x :: ρ₁)))
  | .letE A v b, ρ₁ => by
    simp only [Expr.liftN, WD]
    rw [M.evalS_liftN ns δ ρ₂ v ρ₁]
    exact and_congr (WD_liftN ns δ ρ₂ A ρ₁)
      (and_congr (WD_liftN ns δ ρ₂ v ρ₁) (WD_liftN ns δ ρ₂ b (M.evalS ns (ρ₁ ++ ρ₂) v :: ρ₁)))
  | .lit _, _ => Iff.rfl
  | .proj _ _ s, ρ₁ => by
    simp only [Expr.liftN, WD]
    exact WD_liftN ns δ ρ₂ s ρ₁

theorem WD_lift (ns : List Nat) (x : V) (ρ : List V) (e : Expr) :
    M.WD ns (x :: ρ) e.lift ↔ M.WD ns ρ e :=
  M.WD_liftN ns [x] ρ e []

theorem WD_inst (ns : List Nat) (ρ₂ : List V) {e₀ : Expr} (h₀ : M.WD ns ρ₂ e₀) :
    ∀ (e : Expr) (ρ₁ : List V),
      M.WD ns (ρ₁ ++ M.evalS ns ρ₂ e₀ :: ρ₂) e → M.WD ns (ρ₁ ++ ρ₂) (e.inst e₀ ρ₁.length)
  | .bvar i, ρ₁, _ => by
    simp only [Expr.inst, Expr.instVar]
    split
    · exact True.intro
    · split
      · exact (M.WD_liftN ns ρ₁ ρ₂ e₀ []).2 h₀
      · exact True.intro
  | .sort _, _, _ => True.intro
  | .const _ _, _, _ => True.intro
  | .app f a, ρ₁, h => ⟨WD_inst ns ρ₂ h₀ f ρ₁ h.1, WD_inst ns ρ₂ h₀ a ρ₁ h.2⟩
  | .lam A b, ρ₁, h => by
    simp only [Expr.inst, WD] at h ⊢
    rw [M.evalS_inst ns ρ₂ e₀ A ρ₁]
    exact ⟨WD_inst ns ρ₂ h₀ A ρ₁ h.1, fun x hx => WD_inst ns ρ₂ h₀ b (x :: ρ₁) (h.2 x hx)⟩
  | .forallE A B, ρ₁, h => by
    simp only [Expr.inst, WD] at h ⊢
    rw [M.evalS_inst ns ρ₂ e₀ A ρ₁]
    refine ⟨WD_inst ns ρ₂ h₀ A ρ₁ h.1, fun x hx => ⟨WD_inst ns ρ₂ h₀ B (x :: ρ₁) (h.2 x hx).1, ?_⟩⟩
    have := M.evalS_inst ns ρ₂ e₀ B (x :: ρ₁)
    simp only [List.cons_append, List.length_cons] at this
    rw [this]
    exact (h.2 x hx).2
  | .letE A v b, ρ₁, h => by
    simp only [Expr.inst, WD] at h ⊢
    rw [M.evalS_inst ns ρ₂ e₀ v ρ₁]
    exact ⟨WD_inst ns ρ₂ h₀ A ρ₁ h.1, WD_inst ns ρ₂ h₀ v ρ₁ h.2.1,
      WD_inst ns ρ₂ h₀ b (_ :: ρ₁) h.2.2⟩
  | .lit _, _, _ => True.intro
  | .proj _ _ s, ρ₁, h => WD_inst ns ρ₂ h₀ s ρ₁ h

theorem WD_inst_zero (ns : List Nat) (ρ : List V) {e e₀ : Expr} (h₀ : M.WD ns ρ e₀)
    (h : M.WD ns (M.evalS ns ρ e₀ :: ρ) e) : M.WD ns ρ (e.inst e₀) :=
  M.WD_inst ns ρ h₀ e [] h

theorem WD_instL (ns : List Nat) (ls : List VLevel) :
    ∀ (e : Expr) (ρ : List V), M.WD ns ρ (e.instL ls) ↔ M.WD (ls.map (VLevel.eval ns)) ρ e
  | .bvar _, _ => Iff.rfl
  | .sort _, _ => Iff.rfl
  | .const _ _, _ => Iff.rfl
  | .app f a, ρ => by
    simp only [Expr.instL, WD]
    exact and_congr (WD_instL ns ls f ρ) (WD_instL ns ls a ρ)
  | .lam A b, ρ => by
    simp only [Expr.instL, WD]
    rw [M.evalS_instL ns ls A ρ]
    exact and_congr (WD_instL ns ls A ρ)
      (forall_congr' fun x => imp_congr_right fun _ => WD_instL ns ls b (x :: ρ))
  | .forallE A B, ρ => by
    simp only [Expr.instL, WD]
    rw [M.evalS_instL ns ls A ρ]
    refine and_congr (WD_instL ns ls A ρ)
      (forall_congr' fun x => imp_congr_right fun _ => and_congr (WD_instL ns ls B (x :: ρ)) ?_)
    rw [M.evalS_instL ns ls B (x :: ρ)]
  | .letE A v b, ρ => by
    simp only [Expr.instL, WD]
    rw [M.evalS_instL ns ls v ρ]
    exact and_congr (WD_instL ns ls A ρ) (and_congr (WD_instL ns ls v ρ) (WD_instL ns ls b _))
  | .lit _, _ => Iff.rfl
  | .proj _ _ s, ρ => by
    simp only [Expr.instL, WD]
    exact WD_instL ns ls s ρ

theorem WD_closedN (ns : List Nat) (ρ₂ ρ₂' : List V) :
    ∀ (e : Expr) (ρ₁ : List V), e.ClosedN ρ₁.length →
      (M.WD ns (ρ₁ ++ ρ₂) e ↔ M.WD ns (ρ₁ ++ ρ₂') e)
  | .bvar _, _, _ => Iff.rfl
  | .sort _, _, _ => Iff.rfl
  | .const _ _, _, _ => Iff.rfl
  | .app f a, ρ₁, h => and_congr (WD_closedN ns ρ₂ ρ₂' f ρ₁ h.1) (WD_closedN ns ρ₂ ρ₂' a ρ₁ h.2)
  | .lam A b, ρ₁, h => by
    simp only [WD]
    rw [M.evalS_closedN ns ρ₂ ρ₂' A ρ₁ h.1]
    exact and_congr (WD_closedN ns ρ₂ ρ₂' A ρ₁ h.1)
      (forall_congr' fun x => imp_congr_right fun _ => WD_closedN ns ρ₂ ρ₂' b (x :: ρ₁) h.2)
  | .forallE A B, ρ₁, h => by
    simp only [WD]
    rw [M.evalS_closedN ns ρ₂ ρ₂' A ρ₁ h.1]
    refine and_congr (WD_closedN ns ρ₂ ρ₂' A ρ₁ h.1)
      (forall_congr' fun x => imp_congr_right fun _ =>
        and_congr (WD_closedN ns ρ₂ ρ₂' B (x :: ρ₁) h.2) ?_)
    exact iff_of_eq (congrArg IsTy (M.evalS_closedN ns ρ₂ ρ₂' B (x :: ρ₁) h.2))
  | .letE A v b, ρ₁, h => by
    simp only [WD]
    rw [M.evalS_closedN ns ρ₂ ρ₂' v ρ₁ h.2.1]
    exact and_congr (WD_closedN ns ρ₂ ρ₂' A ρ₁ h.1)
      (and_congr (WD_closedN ns ρ₂ ρ₂' v ρ₁ h.2.1) (WD_closedN ns ρ₂ ρ₂' b (_ :: ρ₁) h.2.2))
  | .lit _, _, _ => Iff.rfl
  | .proj _ _ s, ρ₁, h => WD_closedN ns ρ₂ ρ₂' s ρ₁ h

theorem WD_closed (ns : List Nat) (ρ : List V) {e : Expr} (h : e.ClosedN 0) :
    M.WD ns ρ e ↔ M.WD ns [] e :=
  M.WD_closedN ns ρ [] e [] h

/-! ## 3. Literals -/

theorem evalS_natLitToConstructor (ns : List Nat) (ρ : List V) (n : Nat) :
    M.evalS ns ρ (natLitToConstructor n) = M.natVal n := by
  cases n with
  | zero => rfl
  | succ _ => rfl

theorem evalS_charListToConstructor (ns : List Nat) (ρ : List V) (cs : List Char) :
    M.evalS ns ρ (charListToConstructor cs) = M.charListVal cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show app _ (M.evalS ns ρ (charListToConstructor cs)) = app _ (M.charListVal cs)
    rw [ih]
    rfl

theorem evalS_strLitToConstructor (ns : List Nat) (ρ : List V) (s : String) :
    M.evalS ns ρ (strLitToConstructor s) = M.strVal s := by
  show app _ (M.evalS ns ρ (charListToConstructor s.toList)) = app _ (M.charListVal s.toList)
  rw [M.evalS_charListToConstructor]
  rfl

theorem WD_natLitToConstructor (ns : List Nat) (ρ : List V) (n : Nat) :
    M.WD ns ρ (natLitToConstructor n) := by
  cases n with
  | zero => exact True.intro
  | succ _ => exact ⟨True.intro, True.intro⟩

theorem WD_charListToConstructor (ns : List Nat) (ρ : List V) (cs : List Char) :
    M.WD ns ρ (charListToConstructor cs) := by
  induction cs with
  | nil => exact ⟨True.intro, True.intro⟩
  | cons _ _ ih => exact ⟨⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩, ih⟩

theorem WD_strLitToConstructor (ns : List Nat) (ρ : List V) (s : String) :
    M.WD ns ρ (strLitToConstructor s) :=
  ⟨True.intro, M.WD_charListToConstructor ns ρ s.toList⟩

/-! ## 4. Reading a context off a satisfying valuation -/

/-- A hypothesis or `let` variable of a satisfied context: its type, lifted to the context, is
well denoted and a type, and the variable's value is a member of it. -/
theorem SatS.tyLookup {ns : List Nat} {Γ : List LocalDecl} {ρ : List V} {i : Nat} {A : Expr}
    (hs : M.SatS ns Γ ρ) (hl : LocalTyLookup Γ i A) :
    M.WD ns ρ A ∧ IsTy (M.evalS ns ρ A) ∧ ρ.getD i SetTheory.empty ∈ˢ M.evalS ns ρ A := by
  induction hl generalizing ρ with
  | zeroC =>
    cases hs with
    | cdecl _ hA hT hx =>
      refine ⟨(M.WD_lift ns _ _ _).2 hA, ?_, ?_⟩
      · rw [M.evalS_lift]; exact hT
      · rw [M.evalS_lift]; exact hx
  | zeroL =>
    cases hs with
    | ldecl _ hA hT _ hvA =>
      refine ⟨(M.WD_lift ns _ _ _).2 hA, ?_, ?_⟩
      · rw [M.evalS_lift]; exact hT
      · rw [M.evalS_lift]; exact hvA
  | succ _ ih =>
    cases hs with
    | cdecl hs _ _ _ =>
      obtain ⟨h1, h2, h3⟩ := ih hs
      exact ⟨(M.WD_lift ns _ _ _).2 h1, by rw [M.evalS_lift]; exact h2,
        by rw [M.evalS_lift]; exact h3⟩
    | ldecl hs _ _ _ _ =>
      obtain ⟨h1, h2, h3⟩ := ih hs
      exact ⟨(M.WD_lift ns _ _ _).2 h1, by rw [M.evalS_lift]; exact h2,
        by rw [M.evalS_lift]; exact h3⟩

/-- A `let` variable of a satisfied context: its definition and type, lifted to the context, are
well denoted, the type is a type, and the variable's value is the definition's, a member of the
type. -/
theorem SatS.valLookup {ns : List Nat} {Γ : List LocalDecl} {ρ : List V} {i : Nat}
    {val ty : Expr} (hs : M.SatS ns Γ ρ) (hl : LocalValLookup Γ i val ty) :
    M.WD ns ρ val ∧ M.WD ns ρ ty ∧ IsTy (M.evalS ns ρ ty) ∧
      ρ.getD i SetTheory.empty = M.evalS ns ρ val ∧ M.evalS ns ρ val ∈ˢ M.evalS ns ρ ty := by
  induction hl generalizing ρ with
  | zero =>
    cases hs with
    | ldecl _ hA hT hv hvA =>
      refine ⟨(M.WD_lift ns _ _ _).2 hv, (M.WD_lift ns _ _ _).2 hA, ?_, ?_, ?_⟩
      · rw [M.evalS_lift]; exact hT
      · rw [M.evalS_lift]; rfl
      · rw [M.evalS_lift, M.evalS_lift]; exact hvA
  | succ _ ih =>
    cases hs with
    | cdecl hs _ _ _ =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hs
      refine ⟨(M.WD_lift ns _ _ _).2 h1, (M.WD_lift ns _ _ _).2 h2, ?_, ?_, ?_⟩
      · rw [M.evalS_lift]; exact h3
      · rw [M.evalS_lift]; exact h4
      · rw [M.evalS_lift, M.evalS_lift]; exact h5
    | ldecl hs _ _ _ _ =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hs
      refine ⟨(M.WD_lift ns _ _ _).2 h1, (M.WD_lift ns _ _ _).2 h2, ?_, ?_, ?_⟩
      · rw [M.evalS_lift]; exact h3
      · rw [M.evalS_lift]; exact h4
      · rw [M.evalS_lift, M.evalS_lift]; exact h5

end SModel

end Mettapedia.Languages.Lean.ConLecheModel
