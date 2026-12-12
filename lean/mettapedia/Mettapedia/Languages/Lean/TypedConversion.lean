module

public import Lean4Lean.Theory.Typing.Basic
public import Mettapedia.Logic.Relation.GuardedConversion

/-!
# Lean's definitional equality is a guarded conversion

Lean's typed definitional equality (`Lean4Lean.VEnv.IsDefEq`, Carneiro's thirteen rules) is the
guarded conversion of its own laws over terms in context with their types (`isDefEq_iff`). Each
face of a conversion fibred over formation has its witness here:

* **Guard: the formation-blind collapse.** Two proofs of one proposition are definitionally equal
  (`choose_irrelevant`), yet any formation-blind congruence that contains beta and Lean's typed
  equalities proves `Prop ≡ Type` (`formation_blind_collapse`): an unguarded application puts the
  two proofs where beta reads them apart. Lean's conversion is therefore not the conversion of any
  formation-blind declared step that contains beta.
* **Partiality: typing is the diagonal** (`hasType_iff`).
* **Dependency: no frames.** Every congruence of the judgment moves the type index (the type of
  `f a` is `B[a]`) and is a law that reads the relation, and the conversion rule (`Law.defeqDF`)
  ties typing and conversion into one fixed point.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Languages.Lean.TypedConversion

open Lean4Lean
open Mettapedia.Logic.Relation.DeclaredConversion
  (Frames ConditionalConversion conditionalConversion_equivalence conditionalConversion_congruent
    conditionalConversion_contains)
open Mettapedia.Logic.Relation.Guarded

/-- A term in its context, with its type. -/
abbrev Typed := List VExpr × VExpr × VExpr

/-- Lean's judgment needs no frames: each of its congruences is a law. -/
def noFrames : Frames Typed where
  Frame := Empty
  plug f _ := f.elim

section
variable (env : VEnv) (U : Nat)

/-- **The laws of Lean's judgment**, each reading the current relation `R` for its premises. -/
inductive Law (R : Typed → Typed → Prop) : Typed → Typed → Prop
  | bvar {Γ : List VExpr} {i : Nat} {A : VExpr} :
      Lookup Γ i A → Law R (Γ, .bvar i, A) (Γ, .bvar i, A)
  | sortDF {Γ : List VExpr} {l l' : VLevel} :
      l.WF U → l'.WF U → l ≈ l' →
      Law R (Γ, .sort l, .sort (.succ l)) (Γ, .sort l', .sort (.succ l))
  | constDF {Γ : List VExpr} {c : Name} {ci : VConstant} {ls ls' : List VLevel} :
      env.constants c = some ci → (∀ l ∈ ls, l.WF U) → (∀ l ∈ ls', l.WF U) →
      ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ls' →
      Law R (Γ, .const c ls, ci.type.instL ls) (Γ, .const c ls', ci.type.instL ls)
  | appDF {Γ : List VExpr} {f f' a a' A B : VExpr} :
      R (Γ, f, .forallE A B) (Γ, f', .forallE A B) → R (Γ, a, A) (Γ, a', A) →
      Law R (Γ, .app f a, B.inst a) (Γ, .app f' a', B.inst a)
  | lamDF {Γ : List VExpr} {A A' body body' B : VExpr} {u : VLevel} :
      R (Γ, A, .sort u) (Γ, A', .sort u) → R (A :: Γ, body, B) (A :: Γ, body', B) →
      Law R (Γ, .lam A body, .forallE A B) (Γ, .lam A' body', .forallE A B)
  | forallEDF {Γ : List VExpr} {A A' body body' : VExpr} {u v : VLevel} :
      R (Γ, A, .sort u) (Γ, A', .sort u) → R (A :: Γ, body, .sort v) (A :: Γ, body', .sort v) →
      Law R (Γ, .forallE A body, .sort (.imax u v)) (Γ, .forallE A' body', .sort (.imax u v))
  | defeqDF {Γ : List VExpr} {A B e₁ e₂ : VExpr} {u : VLevel} :
      R (Γ, A, .sort u) (Γ, B, .sort u) → R (Γ, e₁, A) (Γ, e₂, A) →
      Law R (Γ, e₁, B) (Γ, e₂, B)
  | beta {Γ : List VExpr} {A e e' B : VExpr} :
      R (A :: Γ, e, B) (A :: Γ, e, B) → R (Γ, e', A) (Γ, e', A) →
      Law R (Γ, .app (.lam A e) e', B.inst e') (Γ, e.inst e', B.inst e')
  | eta {Γ : List VExpr} {A B e : VExpr} :
      R (Γ, e, .forallE A B) (Γ, e, .forallE A B) →
      Law R (Γ, .lam A (.app e.lift (.bvar 0)), .forallE A B) (Γ, e, .forallE A B)
  | proofIrrel {Γ : List VExpr} {p h h' : VExpr} :
      R (Γ, p, .sort .zero) (Γ, p, .sort .zero) → R (Γ, h, p) (Γ, h, p) → R (Γ, h', p) (Γ, h', p) →
      Law R (Γ, h, p) (Γ, h', p)
  | extra {Γ : List VExpr} {df : VDefEq} {ls : List VLevel} :
      env.defeqs df → (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      Law R (Γ, df.lhs.instL ls, df.type.instL ls) (Γ, df.rhs.instL ls, df.type.instL ls)

theorem Law.mono {R R' : Typed → Typed → Prop} (more : ∀ x y, R x y → R' x y) {x y : Typed}
    (holds : Law env U R x y) : Law env U R' x y := by
  cases holds with
  | bvar look => exact .bvar look
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ => exact .constDF h₁ h₂ h₃ h₄ h₅
  | appDF h₁ h₂ => exact .appDF (more _ _ h₁) (more _ _ h₂)
  | lamDF h₁ h₂ => exact .lamDF (more _ _ h₁) (more _ _ h₂)
  | forallEDF h₁ h₂ => exact .forallEDF (more _ _ h₁) (more _ _ h₂)
  | defeqDF h₁ h₂ => exact .defeqDF (more _ _ h₁) (more _ _ h₂)
  | beta h₁ h₂ => exact .beta (more _ _ h₁) (more _ _ h₂)
  | eta h₁ => exact .eta (more _ _ h₁)
  | proofIrrel h₁ h₂ h₃ => exact .proofIrrel (more _ _ h₁) (more _ _ h₂) (more _ _ h₃)
  | extra h₁ h₂ h₃ => exact .extra h₁ h₂ h₃

/-- **Lean's judgment as a declaration**: its laws, and no frames. -/
def declaration : Declaration noFrames where
  laws :=
    { toFun := Law env U
      monotone' := fun _ _ le _ _ holds => Law.mono env U (fun x y related => le x y related) holds }
  fits := OrderHom.const _ (fun _ _ => True)

/-- **Lean's definitional equality is the guarded conversion of its laws.** -/
theorem isDefEq_iff {Γ : List VExpr} {e e' A : VExpr} :
    env.IsDefEq U Γ e e' A ↔ GuardedConversion (declaration env U) (Γ, e, A) (Γ, e', A) := by
  constructor
  · intro derived
    induction derived with
    | bvar look => exact contains (.bvar look)
    | symm _ ih => exact symm ih
    | trans _ _ first second => exact trans first second
    | sortDF h₁ h₂ h₃ => exact contains (.sortDF h₁ h₂ h₃)
    | constDF h₁ h₂ h₃ h₄ h₅ => exact contains (.constDF h₁ h₂ h₃ h₄ h₅)
    | appDF _ _ ih₁ ih₂ => exact contains (.appDF ih₁ ih₂)
    | lamDF _ _ ih₁ ih₂ => exact contains (.lamDF ih₁ ih₂)
    | forallEDF _ _ ih₁ ih₂ => exact contains (.forallEDF ih₁ ih₂)
    | defeqDF _ _ ih₁ ih₂ => exact contains (.defeqDF ih₁ ih₂)
    | beta _ _ ih₁ ih₂ => exact contains (.beta ih₁ ih₂)
    | eta _ ih => exact contains (.eta ih)
    | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact contains (.proofIrrel ih₁ ih₂ ih₃)
    | extra h₁ h₂ h₃ => exact contains (.extra h₁ h₂ h₃)
  · intro related
    let S : Typed → Typed → Prop := fun x y =>
      x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ env.IsDefEq U x.1 x.2.1 y.2.1 x.2.2
    have closed : S (Γ, e, A) (Γ, e', A) := by
      refine least (D := declaration env U) (R := S) ?_ ?_ ?_ ?_ related
      · rintro ⟨Γ₁, e₁, A₁⟩ ⟨Γ₂, e₂, A₂⟩ ⟨rfl, rfl, derived⟩
        exact ⟨rfl, rfl, derived.symm⟩
      · rintro ⟨Γ₁, e₁, A₁⟩ ⟨Γ₂, e₂, A₂⟩ ⟨Γ₃, e₃, A₃⟩ ⟨rfl, rfl, first⟩ ⟨rfl, rfl, second⟩
        exact ⟨rfl, rfl, first.trans second⟩
      · intro x y holds
        change Law env U S x y at holds
        cases holds with
        | bvar look => exact ⟨rfl, rfl, .bvar look⟩
        | sortDF h₁ h₂ h₃ => exact ⟨rfl, rfl, .sortDF h₁ h₂ h₃⟩
        | constDF h₁ h₂ h₃ h₄ h₅ => exact ⟨rfl, rfl, .constDF h₁ h₂ h₃ h₄ h₅⟩
        | appDF h₁ h₂ => exact ⟨rfl, rfl, .appDF h₁.2.2 h₂.2.2⟩
        | lamDF h₁ h₂ => exact ⟨rfl, rfl, .lamDF h₁.2.2 h₂.2.2⟩
        | forallEDF h₁ h₂ => exact ⟨rfl, rfl, .forallEDF h₁.2.2 h₂.2.2⟩
        | defeqDF h₁ h₂ => exact ⟨rfl, rfl, .defeqDF h₁.2.2 h₂.2.2⟩
        | beta h₁ h₂ => exact ⟨rfl, rfl, .beta h₁.2.2 h₂.2.2⟩
        | eta h₁ => exact ⟨rfl, rfl, .eta h₁.2.2⟩
        | proofIrrel h₁ h₂ h₃ => exact ⟨rfl, rfl, .proofIrrel h₁.2.2 h₂.2.2 h₃.2.2⟩
        | extra h₁ h₂ h₃ => exact ⟨rfl, rfl, .extra h₁ h₂ h₃⟩
      · intro f
        exact f.elim
    exact closed.2.2

/-- **Typing is the diagonal** of the conversion. -/
theorem hasType_iff {Γ : List VExpr} {e A : VExpr} :
    env.HasType U Γ e A ↔ Formed (declaration env U) (Γ, e, A) :=
  isDefEq_iff env U

end

/-! ## Why the guard is needed -/

section Collapse

/-- `Prop`. -/
def prop : VExpr := .sort .zero

/-- `Type`. -/
def type1 : VExpr := .sort (.succ .zero)

/-- `∀ (p : Prop), p → p → p`, a proposition. -/
def scheme : VExpr := .forallE prop (.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2)))

/-- `fun p x y => x` (`b = 1`) and `fun p x y => y` (`b = 0`): two proofs of `scheme`. -/
def choose (b : Nat) : VExpr :=
  .lam prop (.lam (.bvar 0) (.lam (.bvar 1) (.bvar b)))

/-- Each `choose` applied, ill-typedly, to `Prop`, `Prop` and `Type`. -/
def misuse (b : Nat) : VExpr := .app (.app (.app (choose b) prop) prop) type1

variable (env : VEnv) (U : Nat)

private theorem prop_type : env.HasType U [] prop (.sort (.succ .zero)) :=
  .sortDF trivial trivial rfl

private theorem scheme_type : env.HasType U [] scheme prop := by
  have inner : env.HasType U [.bvar 0, prop] (.forallE (.bvar 1) (.bvar 2))
      (.sort (.imax .zero .zero)) :=
    .forallEDF (.bvar (.succ .zero)) (.bvar (.succ (.succ .zero)))
  have middle : env.HasType U [prop] (.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2)))
      (.sort (.imax .zero (.imax .zero .zero))) :=
    .forallEDF (.bvar .zero) inner
  have whole : env.HasType U [] scheme
      (.sort (.imax (.succ .zero) (.imax .zero (.imax .zero .zero)))) :=
    .forallEDF (prop_type env U) middle
  have toProp : env.IsDefEq U [] (.sort (.imax (.succ .zero) (.imax .zero (.imax .zero .zero))))
      prop (.sort (.succ (.imax (.succ .zero) (.imax .zero (.imax .zero .zero))))) :=
    .sortDF (by simp [VLevel.WF]) trivial
      (VLevel.imax_eq_zero.mpr (VLevel.imax_eq_zero.mpr VLevel.imax_zero))
  exact .defeqDF toProp whole

private theorem choose_type (b : Nat) (hb : b = 0 ∨ b = 1) :
    env.HasType U [] (choose b) scheme := by
  have body : env.HasType U [.bvar 1, .bvar 0, prop] (.bvar b) (.bvar 2) := by
    rcases hb with rfl | rfl
    · exact .bvar .zero
    · exact .bvar (.succ .zero)
  exact .lamDF (prop_type env U) (.lamDF (.bvar .zero) (.lamDF (.bvar (.succ .zero)) body))

/-- In Lean the two proofs are equal: proof irrelevance. -/
theorem choose_irrelevant : env.IsDefEq U [] (choose 1) (choose 0) scheme :=
  .proofIrrel (scheme_type env U) (choose_type env U 1 (.inr rfl)) (choose_type env U 0 (.inl rfl))

/-- **Irrelevance read apart.** A congruence that ignores formation and contains beta identifies
`Prop` and `Type` as soon as it relates the two proofs `choose 1` and `choose 0`: unguarded
application puts them in front of ill-typed arguments, where beta reads them apart. -/
theorem collapse_of_irrelevant {R : VExpr → VExpr → Prop}
    (refl : ∀ e, R e e) (symm : ∀ {a b}, R a b → R b a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (app : ∀ {f f' a a'}, R f f' → R a a' → R (.app f a) (.app f' a'))
    (beta : ∀ A e e', R (.app (.lam A e) e') (e.inst e'))
    (irrelevant : R (choose 1) (choose 0)) :
    R prop type1 := by
  have eval (b : Nat) (result : VExpr)
      (first : (VExpr.lam (.bvar 0) (.lam (.bvar 1) (.bvar b))).inst prop =
        .lam prop (.lam prop (.bvar b)))
      (second : (VExpr.lam prop (.bvar b)).inst prop = .lam prop ((VExpr.bvar b).inst prop 1))
      (third : ((VExpr.bvar b).inst prop 1).inst type1 = result) :
      R (misuse b) result := by
    have step₁ : R (.app (choose b) prop) (.lam prop (.lam prop (.bvar b))) := by
      have := beta prop (.lam (.bvar 0) (.lam (.bvar 1) (.bvar b))) prop
      rwa [first] at this
    have step₂ : R (.app (.app (choose b) prop) prop) (.lam prop ((VExpr.bvar b).inst prop 1)) := by
      have := beta prop (.lam prop (.bvar b)) prop
      rw [second] at this
      exact trans (app step₁ (refl prop)) this
    have step₃ := beta prop ((VExpr.bvar b).inst prop 1) type1
    rw [third] at step₃
    exact trans (app step₂ (refl type1)) step₃
  have one : R (misuse 1) prop := eval 1 prop rfl rfl rfl
  have zero : R (misuse 0) type1 := eval 0 type1 rfl rfl rfl
  have apart : R (misuse 1) (misuse 0) :=
    app (app (app irrelevant (refl prop)) (refl prop)) (refl type1)
  exact trans (symm one) (trans apart zero)

/-- **The formation-blind collapse.** A congruence that ignores formation, contains beta and
contains Lean's typed equalities identifies `Prop` and `Type`. -/
theorem formation_blind_collapse {R : VExpr → VExpr → Prop}
    (refl : ∀ e, R e e) (symm : ∀ {a b}, R a b → R b a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (app : ∀ {f f' a a'}, R f f' → R a a' → R (.app f a) (.app f' a'))
    (beta : ∀ A e e', R (.app (.lam A e) e') (e.inst e'))
    (erasure : ∀ {Γ e e' A}, env.IsDefEq U Γ e e' A → R e e') :
    R prop type1 :=
  collapse_of_irrelevant refl symm trans app beta (erasure (choose_irrelevant env U))

/-- The application frames of `VExpr`: the hole left or right of an application. -/
def appFrames : Frames VExpr where
  Frame := VExpr ⊕ VExpr
  plug
    | .inl a, e => .app e a
    | .inr f, e => .app f e

/-- **The declared conversion cannot host Lean.** Its formation-blind form, a conditional
conversion closed under application frames, identifies `Prop` and `Type` as soon as its laws
contain beta and one instance of proof irrelevance. -/
theorem conditionalConversion_collapses
    (laws : (VExpr → VExpr → Prop) →o (VExpr → VExpr → Prop))
    (beta : ∀ A e e', laws (ConditionalConversion appFrames laws) (.app (.lam A e) e') (e.inst e'))
    (irrelevant : laws (ConditionalConversion appFrames laws) (choose 1) (choose 0)) :
    ConditionalConversion appFrames laws prop type1 := by
  have equivalence := conditionalConversion_equivalence (F := appFrames) laws
  have congruent := conditionalConversion_congruent (F := appFrames) laws
  refine collapse_of_irrelevant equivalence.refl equivalence.symm equivalence.trans ?_
    (fun A e e' => conditionalConversion_contains (F := appFrames) laws (beta A e e'))
    (conditionalConversion_contains (F := appFrames) laws irrelevant)
  intro f f' a a' sameF sameA
  exact equivalence.trans (congruent (.inl a) sameF) (congruent (.inr f') sameA)

end Collapse

/-! ## Axiom audit -/

#print axioms isDefEq_iff
#print axioms hasType_iff
#print axioms choose_irrelevant
#print axioms collapse_of_irrelevant
#print axioms formation_blind_collapse
#print axioms conditionalConversion_collapses

end Mettapedia.Languages.Lean.TypedConversion
