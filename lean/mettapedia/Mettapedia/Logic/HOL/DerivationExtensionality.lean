module

public import Mettapedia.Logic.HOL.Derivation
public import Mettapedia.Logic.HOL.Syntax.ConstMap

/-!
# Extensional Higher-Order Logic Derivations & Functorial Syntax Transport

Extensional overlay `ExtDerivation` of the core HOL natural deduction calculus
in `Mettapedia.Logic.HOL.Derivation`, adding argument congruence (`eqAppArg`)
and propositional extensionality (`eqPropI`, `eqPropEL`, `eqPropER`) alongside
functional extensionality (`funExt`) and β/η equality.

All signature- and context-preserving syntax translations (`mapConst`,
`substConst`, `rename`, and constant abstraction `abstractConstAt`) are unified
through a single typed syntactic-action functoriality theorem
`ExtDerivation.mapSyntax`.

## References

- Church, "A Formulation of the Simple Theory of Types", *J. Symbolic Logic*
  5(2):56–68 (1940); Andrews, *An Introduction to Mathematical Logic and Type
  Theory: To Truth Through Proof* (2nd ed., 2002) (extensional higher-order
  logic).
- Fiore, Plotkin & Turi, "Abstract Syntax and Variable Binding", *LICS* (1999);
  Benton, Hur, Kennedy & McBride, "Strongly Typed Term Representations in Coq",
  *J. Automated Reasoning* 49(2):141–159 (2012) (context-indexed traversals and
  functoriality over typed syntax).
-/

@[expose] public section

namespace Mettapedia.Logic.HOL

universe u v w

variable {Base : Type u}
variable {Const : Ty Base → Type v} {Const' : Ty Base → Type w}

/--
An extensional overlay of the small HOL derivation core.

This keeps the original calculus in `Mettapedia.Logic.HOL.Derivation` intact,
while adding the missing argument-congruence strength needed by standard
extensional HOL equality.
-/
inductive ExtDerivation (Const : Ty Base → Type v) :
    {Γ : Ctx Base} → List (Formula Const Γ) → Formula Const Γ → Prop where
  | hyp {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ : Formula Const Γ} :
      φ ∈ Δ → ExtDerivation Const Δ φ
  | topI {Γ : Ctx Base} {Δ : List (Formula Const Γ)} :
      ExtDerivation Const Δ .top
  | botE {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ : Formula Const Γ} :
      ExtDerivation Const Δ .bot → ExtDerivation Const Δ φ
  | andI {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ} :
      ExtDerivation Const Δ φ → ExtDerivation Const Δ ψ →
        ExtDerivation Const Δ (.and φ ψ)
  | andEL {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ} :
      ExtDerivation Const Δ (.and φ ψ) → ExtDerivation Const Δ φ
  | andER {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ} :
      ExtDerivation Const Δ (.and φ ψ) → ExtDerivation Const Δ ψ
  | orIL {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ} :
      ExtDerivation Const Δ φ → ExtDerivation Const Δ (.or φ ψ)
  | orIR {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ} :
      ExtDerivation Const Δ ψ → ExtDerivation Const Δ (.or φ ψ)
  | orE {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ χ : Formula Const Γ} :
      ExtDerivation Const Δ (.or φ ψ) →
      ExtDerivation Const (φ :: Δ) χ →
      ExtDerivation Const (ψ :: Δ) χ →
      ExtDerivation Const Δ χ
  | impI {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ} :
      ExtDerivation Const (φ :: Δ) ψ → ExtDerivation Const Δ (.imp φ ψ)
  | impE {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ} :
      ExtDerivation Const Δ (.imp φ ψ) →
      ExtDerivation Const Δ φ →
      ExtDerivation Const Δ ψ
  | notI {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ : Formula Const Γ} :
      ExtDerivation Const (φ :: Δ) .bot → ExtDerivation Const Δ (.not φ)
  | notE {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ : Formula Const Γ} :
      ExtDerivation Const Δ (.not φ) →
      ExtDerivation Const Δ φ →
      ExtDerivation Const Δ .bot
  | allI {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ : Ty Base} {φ : Formula Const (σ :: Γ)} :
      ExtDerivation Const (weakenHyps (Base := Base) (σ := σ) Δ) φ →
      ExtDerivation Const Δ (.all φ)
  | allE {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ : Ty Base} {φ : Formula Const (σ :: Γ)} (t : Term Const Γ σ) :
      ExtDerivation Const Δ (.all φ) →
      ExtDerivation Const Δ (instantiate (Base := Base) t φ)
  | exI {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ : Ty Base} {φ : Formula Const (σ :: Γ)} (t : Term Const Γ σ) :
      ExtDerivation Const Δ (instantiate (Base := Base) t φ) →
      ExtDerivation Const Δ (.ex φ)
  | exE {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ : Ty Base} {φ : Formula Const (σ :: Γ)} {ψ : Formula Const Γ} :
      ExtDerivation Const Δ (.ex φ) →
      ExtDerivation Const (φ :: weakenHyps (Base := Base) (σ := σ) Δ)
        (weaken (Base := Base) (σ := σ) ψ) →
      ExtDerivation Const Δ ψ
  | eqRefl {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {τ : Ty Base} (t : Term Const Γ τ) :
      ExtDerivation Const Δ (.eq t t)
  | eqSymm {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {τ : Ty Base} {t u : Term Const Γ τ} :
      ExtDerivation Const Δ (.eq t u) → ExtDerivation Const Δ (.eq u t)
  | eqTrans {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {τ : Ty Base} {t u v : Term Const Γ τ} :
      ExtDerivation Const Δ (.eq t u) →
      ExtDerivation Const Δ (.eq u v) →
      ExtDerivation Const Δ (.eq t v)
  | eqPropI {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {p q : Formula Const Γ} :
      ExtDerivation Const Δ (.imp p q) →
      ExtDerivation Const Δ (.imp q p) →
      ExtDerivation Const Δ (.eq p q)
  | eqPropEL {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {p q : Formula Const Γ} :
      ExtDerivation Const Δ (.eq p q) → ExtDerivation Const Δ (.imp p q)
  | eqPropER {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {p q : Formula Const Γ} :
      ExtDerivation Const Δ (.eq p q) → ExtDerivation Const Δ (.imp q p)
  | eqApp {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ τ : Ty Base} {f g : Term Const Γ (σ ⇒ τ)} (t : Term Const Γ σ) :
      ExtDerivation Const Δ (.eq f g) →
      ExtDerivation Const Δ (.eq (.app f t) (.app g t))
  | eqAppArg {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ τ : Ty Base} (f : Term Const Γ (σ ⇒ τ)) {t u : Term Const Γ σ} :
      ExtDerivation Const Δ (.eq t u) →
      ExtDerivation Const Δ (.eq (.app f t) (.app f u))
  | eqLam {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ τ : Ty Base} {t u : Term Const (σ :: Γ) τ} :
      ExtDerivation Const (weakenHyps (Base := Base) (σ := σ) Δ) (.eq t u) →
      ExtDerivation Const Δ (.eq (.lam t) (.lam u))
  | funExt {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ τ : Ty Base} {f g : Term Const Γ (σ ⇒ τ)} :
      ExtDerivation Const Δ
        (.all (.eq (.app (weaken (Base := Base) (σ := σ) f) (.var .vz))
                   (.app (weaken (Base := Base) (σ := σ) g) (.var .vz)))) →
      ExtDerivation Const Δ (.eq f g)
  | beta {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ τ : Ty Base} (t : Term Const Γ σ) (u : Term Const (σ :: Γ) τ) :
      ExtDerivation Const Δ (.eq (.app (.lam u) t) (instantiate (Base := Base) t u))
  | eta {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
      {σ τ : Ty Base} (f : Term Const Γ (σ ⇒ τ)) :
      ExtDerivation Const Δ (.eq (.lam (.app (weaken (Base := Base) (σ := σ) f) (.var .vz))) f)

namespace ExtDerivation

variable {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ ψ : Formula Const Γ}

abbrev Theorem (Const : Ty Base → Type v) (φ : ClosedFormula Const) : Prop :=
  ExtDerivation Const ([] : List (ClosedFormula Const)) φ

/-! ## Commutation laws for weakening, instantiation, and constant abstraction -/

@[simp] theorem mapConst_weakenHyps
    (f : ∀ {τ : Ty Base}, Const τ → Const' τ) (Δ : List (Formula Const Γ)) :
    weakenHyps (Base := Base) (Const := Const') (σ := σ)
        (Δ.map (Mettapedia.Logic.HOL.mapConst f)) =
      (weakenHyps (Base := Base) (Const := Const) (σ := σ) Δ).map
        (Mettapedia.Logic.HOL.mapConst f) := by
  simp [weakenHyps, List.map_map, Function.comp, Mettapedia.Logic.HOL.mapConst_weaken]

@[simp] theorem rename_weaken
    {Γ' : Ctx Base} (ρ : Rename Base Γ Γ') (t : Term Const Γ τ) :
    Mettapedia.Logic.HOL.rename (Rename.lift (Base := Base) (σ := σ) ρ)
        (weaken (Base := Base) (Const := Const) (σ := σ) t) =
      weaken (Base := Base) (Const := Const) (σ := σ)
        (Mettapedia.Logic.HOL.rename ρ t) := by
  simp only [weaken, rename_comp]
  exact rename_ext (fun _ => rfl) t

@[simp] theorem rename_weakenHyps
    {Γ' : Ctx Base} (ρ : Rename Base Γ Γ') (Δ : List (Formula Const Γ)) :
    weakenHyps (Base := Base) (Const := Const) (σ := σ)
        (Δ.map (Mettapedia.Logic.HOL.rename ρ)) =
      (weakenHyps (Base := Base) (Const := Const) (σ := σ) Δ).map
        (Mettapedia.Logic.HOL.rename (Rename.lift (Base := Base) (σ := σ) ρ)) := by
  simp [weakenHyps, List.map_map, Function.comp, rename_weaken]

theorem abstractConstAt_weakenHyps
    {ρ : Ty Base} {c : Const ρ} (Ξ : Ctx Base) (Δ : List (Formula Const (Ξ ++ Γ))) :
    weakenHyps (Base := Base) (Const := Const) (σ := σ)
        (Δ.map (abstractConstAt (Base := Base) (Γ := Γ) (τ := .prop) c Ξ)) =
      (weakenHyps (Base := Base) (Const := Const) (σ := σ) Δ).map
        (abstractConstAt (Base := Base) (Γ := Γ) (τ := .prop) c (σ :: Ξ)) := by
  simp [weakenHyps, List.map_map, Function.comp]

/-- Push `abstractConstAt` through the `eq` constructor (explicit non-`simp` rewrite). -/
theorem abstractConstAt_eq
    {ρ : Ty Base} {c : Const ρ} (Ξ : Ctx Base) {τ : Ty Base}
    (t u : Term Const (Ξ ++ Γ) τ) :
    abstractConstAt (Base := Base) (Γ := Γ) c Ξ (.eq t u) =
      .eq (abstractConstAt (Base := Base) (Γ := Γ) c Ξ t)
        (abstractConstAt (Base := Base) (Γ := Γ) c Ξ u) := by
  rw [abstractConstAt]

/-- Push `abstractConstAt` through the `app` constructor (explicit rewrite). -/
theorem abstractConstAt_app
    {ρ : Ty Base} {c : Const ρ} (Ξ : Ctx Base) {α β : Ty Base}
    (f : Term Const (Ξ ++ Γ) (α ⇒ β)) (t : Term Const (Ξ ++ Γ) α) :
    abstractConstAt (Base := Base) (Γ := Γ) c Ξ (.app f t) =
      .app (abstractConstAt (Base := Base) (Γ := Γ) c Ξ f)
        (abstractConstAt (Base := Base) (Γ := Γ) c Ξ t) := by
  rw [abstractConstAt]

/-- Push `abstractConstAt` through the `var` constructor (explicit rewrite). -/
theorem abstractConstAt_var
    {ρ : Ty Base} {c : Const ρ} (Ξ : Ctx Base) {τ : Ty Base} (v : Var (Ξ ++ Γ) τ) :
    abstractConstAt (Base := Base) (Γ := Γ) c Ξ (.var v) =
      .var (insertRen (Γ := Γ) (σ := ρ) Ξ v) := by
  rw [abstractConstAt]

/-- Push `abstractConstAt` through the `lam` constructor (explicit rewrite). -/
theorem abstractConstAt_lam
    {ρ : Ty Base} {c : Const ρ} (Ξ : Ctx Base) {α β : Ty Base}
    (b : Term Const (α :: (Ξ ++ Γ)) β) :
    abstractConstAt (Base := Base) (Γ := Γ) c Ξ (.lam b) =
      .lam (abstractConstAt (Base := Base) (Γ := Γ) c (α :: Ξ) b) := by
  rw [abstractConstAt]

/-- Push `abstractConstAt` through the `all` constructor (explicit rewrite). -/
theorem abstractConstAt_all
    {ρ : Ty Base} {c : Const ρ} (Ξ : Ctx Base) {α : Ty Base}
    (b : Formula Const (α :: (Ξ ++ Γ))) :
    abstractConstAt (Base := Base) (Γ := Γ) (τ := .prop) c Ξ (.all b) =
      .all (abstractConstAt (Base := Base) (Γ := Γ) (τ := .prop) c (α :: Ξ) b) := by
  rw [abstractConstAt]

/-- Push `abstractConstAt` through a two-sided `eq` of `weaken`-then-`var` applications. -/
theorem abstractConstAt_eqAppWeaken
    {ρ σ τ : Ty Base} (c : Const ρ) (Ξ : Ctx Base)
    (f g : Term Const (Ξ ++ Γ) (σ ⇒ τ)) :
    abstractConstAt (Base := Base) (Γ := Γ) (τ := .prop) c (σ :: Ξ)
        (.eq (.app (weaken (Base := Base) (σ := σ) f) (.var .vz))
             (.app (weaken (Base := Base) (σ := σ) g) (.var .vz))) =
      .eq (.app (weaken (Base := Base) (σ := σ)
              (abstractConstAt (Base := Base) (Γ := Γ) c Ξ f)) (.var .vz))
          (.app (weaken (Base := Base) (σ := σ)
              (abstractConstAt (Base := Base) (Γ := Γ) c Ξ g)) (.var .vz)) := by
  rw [abstractConstAt_eq (Γ := Γ) (c := c) (σ :: Ξ),
    abstractConstAt_app (Γ := Γ) (c := c) (σ :: Ξ),
    abstractConstAt_app (Γ := Γ) (c := c) (σ :: Ξ),
    abstractConstAt_weaken Ξ f, abstractConstAt_weaken Ξ g,
    abstractConstAt_var (Γ := Γ) (c := c) (σ :: Ξ) Var.vz, insertRen, Rename.lift]

/-- One-sided variant of `abstractConstAt_eqAppWeaken` for the `eta` body. -/
theorem abstractConstAt_appWeaken
    {ρ σ τ : Ty Base} (c : Const ρ) (Ξ : Ctx Base)
    (f : Term Const (Ξ ++ Γ) (σ ⇒ τ)) :
    abstractConstAt (Base := Base) (Γ := Γ) (τ := τ) c (σ :: Ξ)
        (.app (weaken (Base := Base) (σ := σ) f) (.var .vz)) =
      .app (weaken (Base := Base) (σ := σ)
          (abstractConstAt (Base := Base) (Γ := Γ) c Ξ f)) (.var .vz) := by
  rw [abstractConstAt_app (Γ := Γ) (c := c) (σ :: Ξ), abstractConstAt_weaken Ξ f,
    abstractConstAt_var (Γ := Γ) (c := c) (σ :: Ξ) Var.vz, insertRen, Rename.lift]

/-- Push `abstractConstAt` through the closed `funExt`-premise body in one step. -/
theorem abstractConstAt_funextBody
    {ρ σ τ : Ty Base} (c : Const ρ) (Ξ : Ctx Base)
    (f g : Term Const (Ξ ++ Γ) (σ ⇒ τ)) :
    abstractConstAt (Base := Base) (Γ := Γ) (τ := .prop) c Ξ
        (.all (.eq (.app (weaken (Base := Base) (σ := σ) f) (.var .vz))
                   (.app (weaken (Base := Base) (σ := σ) g) (.var .vz)))) =
      .all (.eq (.app (weaken (Base := Base) (σ := σ)
                  (abstractConstAt (Base := Base) (Γ := Γ) c Ξ f)) (.var .vz))
                (.app (weaken (Base := Base) (σ := σ)
                  (abstractConstAt (Base := Base) (Γ := Γ) c Ξ g)) (.var .vz))) := by
  rw [abstractConstAt_all (Γ := Γ) (c := c) Ξ, abstractConstAt_eqAppWeaken (Γ := Γ) (c := c) Ξ f g]

/-- Push `abstractConstAt` through the closed `eta`-equation body in one step. -/
theorem abstractConstAt_etaBody
    {ρ σ τ : Ty Base} (c : Const ρ) (Ξ : Ctx Base)
    (f : Term Const (Ξ ++ Γ) (σ ⇒ τ)) :
    abstractConstAt (Base := Base) (Γ := Γ) (τ := .prop) c Ξ
        (.eq (.lam (.app (weaken (Base := Base) (σ := σ) f) (.var .vz))) f) =
      .eq (.lam (.app (weaken (Base := Base) (σ := σ)
              (abstractConstAt (Base := Base) (Γ := Γ) c Ξ f)) (.var .vz)))
          (abstractConstAt (Base := Base) (Γ := Γ) c Ξ f) := by
  rw [abstractConstAt_eq (Γ := Γ) (c := c) Ξ, abstractConstAt_lam (Γ := Γ) (c := c) Ξ,
    abstractConstAt_appWeaken (Γ := Γ) (c := c) Ξ f]

@[simp] theorem rename_instantiate
    {Γ' : Ctx Base} (ρ : Rename Base Γ Γ')
    (t : Term Const Γ σ) (u : Term Const (σ :: Γ) τ) :
    Mettapedia.Logic.HOL.rename ρ (instantiate (Base := Base) t u) =
      instantiate (Base := Base)
        (Mettapedia.Logic.HOL.rename ρ t)
        (Mettapedia.Logic.HOL.rename (Rename.lift (Base := Base) (σ := σ) ρ) u) := by
  unfold instantiate
  rw [rename_subst, subst_rename]
  exact subst_ext (fun v => by cases v <;> rfl) u

@[simp] theorem substConst_weakenHyps
    (f : ∀ {τ : Ty Base}, Const τ → ClosedTerm Const' τ) (Δ : List (Formula Const Γ)) :
    weakenHyps (Base := Base) (Const := Const') (σ := σ)
        (Δ.map (Mettapedia.Logic.HOL.substConst f)) =
      (weakenHyps (Base := Base) (Const := Const) (σ := σ) Δ).map
        (Mettapedia.Logic.HOL.substConst f) := by
  simp [weakenHyps, List.map_map, Function.comp, Mettapedia.Logic.HOL.substConst_weaken]

/-! ## Embedding of base derivations and functorial syntax transport -/

theorem ofBase {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {φ : Formula Const Γ} :
    Derivation Const Δ φ → ExtDerivation Const Δ φ
  | .hyp h => .hyp h
  | .topI => .topI
  | .botE h => .botE (ofBase h)
  | .andI hφ hψ => .andI (ofBase hφ) (ofBase hψ)
  | .andEL h => .andEL (ofBase h)
  | .andER h => .andER (ofBase h)
  | .orIL h => .orIL (ofBase h)
  | .orIR h => .orIR (ofBase h)
  | .orE hor hφ hψ => .orE (ofBase hor) (ofBase hφ) (ofBase hψ)
  | .impI h => .impI (ofBase h)
  | .impE hφψ hφ => .impE (ofBase hφψ) (ofBase hφ)
  | .notI h => .notI (ofBase h)
  | .notE hnot hφ => .notE (ofBase hnot) (ofBase hφ)
  | .allI h => .allI (ofBase h)
  | .allE t h => .allE t (ofBase h)
  | .exI t h => .exI t (ofBase h)
  | .exE hex hbody => .exE (ofBase hex) (ofBase hbody)
  | .eqRefl t => .eqRefl t
  | .eqSymm h => .eqSymm (ofBase h)
  | .eqTrans htu huv => .eqTrans (ofBase htu) (ofBase huv)
  | .eqApp t h => .eqApp t (ofBase h)
  | .eqLam h => .eqLam (ofBase h)
  | .funExt h => .funExt (ofBase h)
  | .beta t u => .beta t u
  | .eta f => .eta f

/-- A context-indexed syntactic action between HOL signatures that commutes
with logical connectives, binders, equality, weakening, and single-variable
instantiation (Fiore, Plotkin & Turi 1999; Benton, Hur, Kennedy & McBride 2012). -/
structure SyntaxAction (Base : Type u) (Const : Ty Base → Type v) (Const' : Ty Base → Type w) where
  Hom : Ctx Base → Ctx Base → Type u
  lift : ∀ {Γ Γ' : Ctx Base} (σ : Ty Base), Hom Γ Γ' → Hom (σ :: Γ) (σ :: Γ')
  act : ∀ {Γ Γ' : Ctx Base} {τ : Ty Base}, Hom Γ Γ' → Term Const Γ τ → Term Const' Γ' τ
  map_top : ∀ {Γ Γ'} (h : Hom Γ Γ'), act h .top = .top
  map_bot : ∀ {Γ Γ'} (h : Hom Γ Γ'), act h .bot = .bot
  map_and : ∀ {Γ Γ'} (h : Hom Γ Γ') (φ ψ : Formula Const Γ),
    act h (.and φ ψ) = .and (act h φ) (act h ψ)
  map_or : ∀ {Γ Γ'} (h : Hom Γ Γ') (φ ψ : Formula Const Γ),
    act h (.or φ ψ) = .or (act h φ) (act h ψ)
  map_imp : ∀ {Γ Γ'} (h : Hom Γ Γ') (φ ψ : Formula Const Γ),
    act h (.imp φ ψ) = .imp (act h φ) (act h ψ)
  map_not : ∀ {Γ Γ'} (h : Hom Γ Γ') (φ : Formula Const Γ),
    act h (.not φ) = .not (act h φ)
  map_all : ∀ {Γ Γ'} {σ} (h : Hom Γ Γ') (φ : Formula Const (σ :: Γ)),
    act h (.all φ) = .all (act (lift σ h) φ)
  map_ex : ∀ {Γ Γ'} {σ} (h : Hom Γ Γ') (φ : Formula Const (σ :: Γ)),
    act h (.ex φ) = .ex (act (lift σ h) φ)
  map_eq : ∀ {Γ Γ'} {τ} (h : Hom Γ Γ') (t u : Term Const Γ τ),
    act h (.eq t u) = .eq (act h t) (act h u)
  map_app : ∀ {Γ Γ'} {σ τ} (h : Hom Γ Γ') (f : Term Const Γ (σ ⇒ τ)) (t : Term Const Γ σ),
    act h (.app f t) = .app (act h f) (act h t)
  map_lam : ∀ {Γ Γ'} {σ τ} (h : Hom Γ Γ') (t : Term Const (σ :: Γ) τ),
    act h (.lam t) = .lam (act (lift σ h) t)
  map_vz : ∀ {Γ Γ'} {σ} (h : Hom Γ Γ'),
    act (lift σ h) (.var .vz) = .var .vz
  map_weaken : ∀ {Γ Γ'} {σ τ} (h : Hom Γ Γ') (t : Term Const Γ τ),
    act (lift σ h) (weaken (Base := Base) (σ := σ) t) =
      weaken (Base := Base) (σ := σ) (act h t)
  map_instantiate : ∀ {Γ Γ'} {σ τ} (h : Hom Γ Γ')
      (t : Term Const Γ σ) (u : Term Const (σ :: Γ) τ),
    act h (instantiate (Base := Base) t u) =
      instantiate (Base := Base) (act h t) (act (lift σ h) u)

theorem SyntaxAction.map_weakenHyps (S : SyntaxAction Base Const Const')
    {Γ Γ' : Ctx Base} {σ : Ty Base} (h : S.Hom Γ Γ') (Δ : List (Formula Const Γ)) :
    weakenHyps (Base := Base) (Const := Const') (σ := σ) (Δ.map (S.act h)) =
      (weakenHyps (Base := Base) (Const := Const) (σ := σ) Δ).map (S.act (S.lift σ h)) := by
  simp [weakenHyps, List.map_map, Function.comp, S.map_weaken]

/-- Generic functoriality of `ExtDerivation` under any `SyntaxAction`.
Unifies constant renaming, constant substitution, variable renaming, and
constant abstraction into a single structural induction. -/
theorem mapSyntax (S : SyntaxAction Base Const Const')
    {Γ Γ' : Ctx Base} (h : S.Hom Γ Γ')
    {Δ : List (Formula Const Γ)} {φ : Formula Const Γ}
    (d : ExtDerivation Const Δ φ) :
    ExtDerivation Const' (Δ.map (S.act h)) (S.act h φ) := by
  induction d generalizing Γ' with
  | hyp hmem => exact .hyp (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  | topI => rw [S.map_top]; exact .topI
  | botE _ ih => exact .botE (by rw [← S.map_bot h]; exact ih h)
  | andI _ _ ihφ ihψ => rw [S.map_and]; exact .andI (ihφ h) (ihψ h)
  | andEL _ ih => exact .andEL (by rw [← S.map_and h]; exact ih h)
  | andER _ ih => exact .andER (by rw [← S.map_and h]; exact ih h)
  | orIL _ ih => rw [S.map_or]; exact .orIL (ih h)
  | orIR _ ih => rw [S.map_or]; exact .orIR (ih h)
  | orE _ _ _ ihor ihφ ihψ =>
      exact .orE (by rw [← S.map_or h]; exact ihor h) (ihφ h) (ihψ h)
  | impI _ ih => rw [S.map_imp]; exact .impI (ih h)
  | impE _ _ ihimp ihφ => exact .impE (by rw [← S.map_imp h]; exact ihimp h) (ihφ h)
  | notI _ ih =>
      rw [S.map_not]
      exact .notI (by rw [← S.map_bot h]; exact ih h)
  | notE _ _ ihnot ihφ =>
      rw [S.map_bot]
      exact .notE (by rw [← S.map_not h]; exact ihnot h) (ihφ h)
  | @allI _ _ σ _ _ ih =>
      rw [S.map_all]
      exact .allI (by rw [S.map_weakenHyps]; exact ih (S.lift σ h))
  | allE t _ ih =>
      rw [S.map_instantiate]
      exact .allE (S.act h t) (by rw [← S.map_all h]; exact ih h)
  | exI t _ ih =>
      rw [S.map_ex]
      exact .exI (S.act h t) (by rw [← S.map_instantiate h]; exact ih h)
  | @exE _ _ σ _ _ _ _ ihex ihbody =>
      refine .exE (by rw [← S.map_ex h]; exact ihex h) ?_
      have hb := ihbody (S.lift σ h)
      rw [List.map_cons, ← S.map_weakenHyps, S.map_weaken] at hb
      exact hb
  | eqRefl t => rw [S.map_eq]; exact .eqRefl (S.act h t)
  | eqSymm _ ih => rw [S.map_eq]; exact .eqSymm (by rw [← S.map_eq h]; exact ih h)
  | eqTrans _ _ ihtu ihuv =>
      rw [S.map_eq]
      exact .eqTrans (by rw [← S.map_eq h]; exact ihtu h) (by rw [← S.map_eq h]; exact ihuv h)
  | eqPropI _ _ ihpq ihqp =>
      rw [S.map_eq]
      exact .eqPropI (by rw [← S.map_imp h]; exact ihpq h) (by rw [← S.map_imp h]; exact ihqp h)
  | eqPropEL _ ihpq => rw [S.map_imp]; exact .eqPropEL (by rw [← S.map_eq h]; exact ihpq h)
  | eqPropER _ ihpq => rw [S.map_imp]; exact .eqPropER (by rw [← S.map_eq h]; exact ihpq h)
  | eqApp t _ ih =>
      rw [S.map_eq, S.map_app, S.map_app]
      exact .eqApp (S.act h t) (by rw [← S.map_eq h]; exact ih h)
  | eqAppArg f _ ih =>
      rw [S.map_eq, S.map_app, S.map_app]
      exact .eqAppArg (S.act h f) (by rw [← S.map_eq h]; exact ih h)
  | @eqLam _ _ σ _ _ _ _ ih =>
      rw [S.map_eq, S.map_lam, S.map_lam]
      refine .eqLam ?_
      have hb := ih (S.lift σ h)
      rw [← S.map_weakenHyps, S.map_eq] at hb
      exact hb
  | @funExt _ _ σ _ _ _ _ ih =>
      rw [S.map_eq]
      refine .funExt ?_
      have hb := ih h
      rw [S.map_all, S.map_eq, S.map_app, S.map_app, S.map_weaken, S.map_weaken, S.map_vz] at hb
      exact hb
  | beta t u =>
      rw [S.map_eq, S.map_app, S.map_lam, S.map_instantiate]
      exact .beta (S.act h t) (S.act (S.lift _ h) u)
  | eta f =>
      rw [S.map_eq, S.map_lam, S.map_app, S.map_weaken, S.map_vz]
      exact .eta (S.act h f)

private def mapConstAction (f : ∀ {τ : Ty Base}, Const τ → Const' τ) :
    SyntaxAction Base Const Const' where
  Hom Γ Γ' := ULift.{u} (PLift (Γ = Γ'))
  lift _ h := ⟨⟨congrArg _ h.down.down⟩⟩
  act h t := h.down.down ▸ Mettapedia.Logic.HOL.mapConst f t
  map_top := by rintro _ _ ⟨⟨rfl⟩⟩; rfl
  map_bot := by rintro _ _ ⟨⟨rfl⟩⟩; rfl
  map_and := by rintro _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_or := by rintro _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_imp := by rintro _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_not := by rintro _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_all := by rintro _ _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_ex := by rintro _ _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_eq := by rintro _ _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_app := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_lam := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_vz := by rintro _ _ _ ⟨⟨rfl⟩⟩; rfl
  map_weaken := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ t; exact Mettapedia.Logic.HOL.mapConst_weaken f t
  map_instantiate := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ t u; exact Mettapedia.Logic.HOL.mapConst_instantiate f t u

theorem mapConst
    (f : ∀ {τ : Ty Base}, Const τ → Const' τ) :
    ExtDerivation Const Δ φ →
      ExtDerivation Const'
        (Δ.map (Mettapedia.Logic.HOL.mapConst f))
        (Mettapedia.Logic.HOL.mapConst f φ) :=
  mapSyntax (mapConstAction f) ⟨⟨rfl⟩⟩

private def substConstAction (f : ∀ {τ : Ty Base}, Const τ → ClosedTerm Const' τ) :
    SyntaxAction Base Const Const' where
  Hom Γ Γ' := ULift.{u} (PLift (Γ = Γ'))
  lift _ h := ⟨⟨congrArg _ h.down.down⟩⟩
  act h t := h.down.down ▸ Mettapedia.Logic.HOL.substConst f t
  map_top := by rintro _ _ ⟨⟨rfl⟩⟩; rfl
  map_bot := by rintro _ _ ⟨⟨rfl⟩⟩; rfl
  map_and := by rintro _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_or := by rintro _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_imp := by rintro _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_not := by rintro _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_all := by rintro _ _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_ex := by rintro _ _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_eq := by rintro _ _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_app := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ _ _; rfl
  map_lam := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ _; rfl
  map_vz := by rintro _ _ _ ⟨⟨rfl⟩⟩; rfl
  map_weaken := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ t; exact Mettapedia.Logic.HOL.substConst_weaken f t
  map_instantiate := by rintro _ _ _ _ ⟨⟨rfl⟩⟩ t u; exact Mettapedia.Logic.HOL.substConst_instantiate f t u

theorem substConst_derivation
    (f : ∀ {τ : Ty Base}, Const τ → ClosedTerm Const' τ) :
    ExtDerivation Const Δ φ →
      ExtDerivation Const'
        (Δ.map (Mettapedia.Logic.HOL.substConst f))
        (Mettapedia.Logic.HOL.substConst f φ) :=
  mapSyntax (substConstAction f) ⟨⟨rfl⟩⟩

private def renameAction : SyntaxAction Base Const Const where
  Hom Γ Γ' := Rename Base Γ Γ'
  lift σ ρ := Rename.lift (Base := Base) (σ := σ) ρ
  act ρ t := Mettapedia.Logic.HOL.rename ρ t
  map_top _ := rfl
  map_bot _ := rfl
  map_and _ _ _ := rfl
  map_or _ _ _ := rfl
  map_imp _ _ _ := rfl
  map_not _ _ := rfl
  map_all _ _ := rfl
  map_ex _ _ := rfl
  map_eq _ _ _ := rfl
  map_app _ _ _ := rfl
  map_lam _ _ := rfl
  map_vz _ := rfl
  map_weaken ρ t := rename_weaken ρ t
  map_instantiate ρ t u := rename_instantiate ρ t u

theorem rename
    {Γ' : Ctx Base} (ρ : Rename Base Γ Γ') :
    ExtDerivation Const Δ φ →
      ExtDerivation Const
        (Δ.map (Mettapedia.Logic.HOL.rename ρ))
        (Mettapedia.Logic.HOL.rename ρ φ) :=
  mapSyntax renameAction ρ

private noncomputable def abstractConstAtAction {Γ : Ctx Base} {ρ : Ty Base} (c : Const ρ) :
    SyntaxAction Base Const Const where
  Hom Γ₀ Γ₁ := { Ξ : Ctx Base // Γ₀ = Ξ ++ Γ ∧ Γ₁ = Ξ ++ ρ :: Γ }
  lift σ h := ⟨σ :: h.1, congrArg (σ :: ·) h.2.1, congrArg (σ :: ·) h.2.2⟩
  act h t := h.2.2 ▸ abstractConstAt (Base := Base) (Γ := Γ) c h.1 (h.2.1 ▸ t)
  map_top := by rintro _ _ ⟨Ξ, rfl, rfl⟩; rw [abstractConstAt]
  map_bot := by rintro _ _ ⟨Ξ, rfl, rfl⟩; rw [abstractConstAt]
  map_and := by rintro _ _ ⟨Ξ, rfl, rfl⟩ _ _; rw [abstractConstAt]
  map_or := by rintro _ _ ⟨Ξ, rfl, rfl⟩ _ _; rw [abstractConstAt]
  map_imp := by rintro _ _ ⟨Ξ, rfl, rfl⟩ _ _; rw [abstractConstAt]
  map_not := by rintro _ _ ⟨Ξ, rfl, rfl⟩ _; rw [abstractConstAt]
  map_all := by rintro _ _ _ ⟨Ξ, rfl, rfl⟩ _; rw [abstractConstAt_all]
  map_ex := by rintro _ _ _ ⟨Ξ, rfl, rfl⟩ _; rw [abstractConstAt]
  map_eq := by rintro _ _ _ ⟨Ξ, rfl, rfl⟩ _ _; rw [abstractConstAt_eq]
  map_app := by rintro _ _ _ _ ⟨Ξ, rfl, rfl⟩ _ _; rw [abstractConstAt_app]
  map_lam := by rintro _ _ _ _ ⟨Ξ, rfl, rfl⟩ _; rw [abstractConstAt_lam]
  map_vz := by
    rintro _ _ σ ⟨Ξ, rfl, rfl⟩
    rw [abstractConstAt_var (Γ := Γ) (c := c) (σ :: Ξ) Var.vz, insertRen, Rename.lift]
  map_weaken := by rintro _ _ _ _ ⟨Ξ, rfl, rfl⟩ t; exact abstractConstAt_weaken Ξ t
  map_instantiate := by rintro _ _ _ _ ⟨Ξ, rfl, rfl⟩ t u; exact abstractConstAt_instantiate Ξ t u

/-- The theorem on constants: abstracting a constant from a derivation.
Transforms a derivation by replacing constant `c` with a bound variable at depth `|Ξ|`. -/
theorem abstractConstAt_deriv
    {Γ : Ctx Base} {Ξ : Ctx Base} {ρ : Ty Base} (c : Const ρ)
    {Δ : List (Formula Const (Ξ ++ Γ))} {φ : Formula Const (Ξ ++ Γ)}
    (d : ExtDerivation Const Δ φ) :
    ExtDerivation Const
      (Δ.map (abstractConstAt (Base := Base) (Γ := Γ) c Ξ))
      (abstractConstAt (Base := Base) (Γ := Γ) c Ξ φ) :=
  mapSyntax (abstractConstAtAction (Γ := Γ) c) ⟨Ξ, rfl, rfl⟩ d

/-! ## Closed-theory transport, monotonicity, and derived structural rules -/

theorem closedTheory_mapConst
    (f : ∀ {τ : Ty Base}, Const τ → Const' τ)
    {Δ : List (ClosedFormula Const)} {φ : ClosedFormula Const}
    (h : ExtDerivation Const Δ φ) :
    ExtDerivation Const'
      (Δ.map (Mettapedia.Logic.HOL.mapClosedFormula f))
      (Mettapedia.Logic.HOL.mapClosedFormula f φ) :=
  mapConst (Base := Base) (Const := Const) (Const' := Const') f h

theorem theorem_mapConst
    (f : ∀ {τ : Ty Base}, Const τ → Const' τ)
    {φ : ClosedFormula Const} (h : Theorem Const φ) :
    Theorem Const' (Mettapedia.Logic.HOL.mapClosedFormula f φ) :=
  mapConst (Base := Base) (Const := Const) (Const' := Const') f h

theorem imp_mp
    (hImp : ExtDerivation Const Δ (.imp φ ψ)) (hφ : ExtDerivation Const Δ φ) :
    ExtDerivation Const Δ ψ :=
  .impE hImp hφ

theorem not_bot_of
    (hNot : ExtDerivation Const Δ (.not φ)) (hφ : ExtDerivation Const Δ φ) :
    ExtDerivation Const Δ .bot :=
  .notE hNot hφ

private theorem mem_cons_mono {α : Type _} {a : α} {l l' : List α}
    (hsub : ∀ {x : α}, x ∈ l → x ∈ l') {x : α} (hx : x ∈ a :: l) : x ∈ a :: l' := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hsub hx)

private theorem mem_weakenHyps_mono {Γ : Ctx Base} {σ : Ty Base}
    {Δ Δ' : List (Formula Const Γ)}
    (hsub : ∀ {χ : Formula Const Γ}, χ ∈ Δ → χ ∈ Δ') {χ : Formula Const (σ :: Γ)}
    (hχ : χ ∈ weakenHyps (Base := Base) (σ := σ) Δ) :
    χ ∈ weakenHyps (Base := Base) (σ := σ) Δ' := by
  rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
  exact List.mem_map.mpr ⟨ψ, hsub hψ, rfl⟩

theorem mono {Γ : Ctx Base} {Δ Δ' : List (Formula Const Γ)} {φ : Formula Const Γ}
    (hsub : ∀ {χ : Formula Const Γ}, χ ∈ Δ → χ ∈ Δ') :
    ExtDerivation Const Δ φ → ExtDerivation Const Δ' φ := by
  intro d
  induction d with
  | hyp hmem => exact .hyp (hsub hmem)
  | topI => exact .topI
  | botE _ ih => exact .botE (ih hsub)
  | andI _ _ ihφ ihψ => exact .andI (ihφ hsub) (ihψ hsub)
  | andEL _ ih => exact .andEL (ih hsub)
  | andER _ ih => exact .andER (ih hsub)
  | orIL _ ih => exact .orIL (ih hsub)
  | orIR _ ih => exact .orIR (ih hsub)
  | orE _ _ _ ihor ihφ ihψ =>
      exact .orE (ihor hsub) (ihφ (mem_cons_mono hsub)) (ihψ (mem_cons_mono hsub))
  | impI _ ih => exact .impI (ih (mem_cons_mono hsub))
  | impE _ _ ihimp ihφ => exact .impE (ihimp hsub) (ihφ hsub)
  | notI _ ih => exact .notI (ih (mem_cons_mono hsub))
  | notE _ _ ihnot ihφ => exact .notE (ihnot hsub) (ihφ hsub)
  | allI _ ih => exact .allI (ih (mem_weakenHyps_mono hsub))
  | allE t _ ih => exact .allE t (ih hsub)
  | exI t _ ih => exact .exI t (ih hsub)
  | exE _ _ ihex ihbody =>
      exact .exE (ihex hsub) (ihbody (mem_cons_mono (mem_weakenHyps_mono hsub)))
  | eqRefl t => exact .eqRefl t
  | eqSymm _ ih => exact .eqSymm (ih hsub)
  | eqTrans _ _ ihtu ihuv => exact .eqTrans (ihtu hsub) (ihuv hsub)
  | eqPropI _ _ ihpq ihqp => exact .eqPropI (ihpq hsub) (ihqp hsub)
  | eqPropEL _ ihpq => exact .eqPropEL (ihpq hsub)
  | eqPropER _ ihpq => exact .eqPropER (ihpq hsub)
  | eqApp t _ ih => exact .eqApp t (ih hsub)
  | eqAppArg f _ ih => exact .eqAppArg f (ih hsub)
  | eqLam _ ih => exact .eqLam (ih (mem_weakenHyps_mono hsub))
  | funExt _ ih => exact .funExt (ih hsub)
  | beta t u => exact .beta t u
  | eta f => exact .eta f

theorem ofTheorem {φ : ClosedFormula Const} {Δ : List (ClosedFormula Const)}
    (d : Theorem Const φ) : ExtDerivation Const Δ φ :=
  mono (fun h => absurd h List.not_mem_nil) d

theorem theorem_imp_refl (φ : ClosedFormula Const) : Theorem Const (.imp φ φ) :=
  .impI (.hyp (by simp))

theorem theorem_imp_top (φ : ClosedFormula Const) : Theorem Const (.imp φ .top) :=
  .impI .topI

theorem theorem_imp_trans {φ ψ χ : ClosedFormula Const}
    (hφψ : Theorem Const (.imp φ ψ)) (hψχ : Theorem Const (.imp ψ χ)) :
    Theorem Const (.imp φ χ) :=
  .impI (.impE (ofTheorem (Δ := [φ]) hψχ) (.impE (ofTheorem (Δ := [φ]) hφψ) (.hyp (by simp))))

theorem eqProp_mp_left {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
    {p q : Formula Const Γ}
    (hpq : ExtDerivation Const Δ (.eq p q)) (hp : ExtDerivation Const Δ p) :
    ExtDerivation Const Δ q :=
  .impE (.eqPropEL hpq) hp

theorem eqProp_mp_right {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
    {p q : Formula Const Γ}
    (hpq : ExtDerivation Const Δ (.eq p q)) (hq : ExtDerivation Const Δ q) :
    ExtDerivation Const Δ p :=
  .impE (.eqPropER hpq) hq

theorem eqAppCongr {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
    {σ τ : Ty Base} {f g : Term Const Γ (σ ⇒ τ)} {t u : Term Const Γ σ}
    (hfg : ExtDerivation Const Δ (.eq f g)) (htu : ExtDerivation Const Δ (.eq t u)) :
    ExtDerivation Const Δ (.eq (.app f t) (.app g u)) :=
  .eqTrans (.eqApp t hfg) (.eqAppArg g htu)

theorem eqAppCongrSelf {Γ : Ctx Base} {Δ : List (Formula Const Γ)}
    {σ τ : Ty Base} {f : Term Const Γ (σ ⇒ τ)} {t u : Term Const Γ σ}
    (htu : ExtDerivation Const Δ (.eq t u)) :
    ExtDerivation Const Δ (.eq (.app f t) (.app f u)) :=
  .eqAppArg f htu

/-- Discharge a theorem assumption from the head of the context.
If `χ` is provable from nothing, any derivation using `χ` as an assumption
can eliminate it. -/
theorem discharge_head_theorem
    {Γ : Ctx Base} {Δ : List (Formula Const Γ)} {χ φ : Formula Const Γ}
    (hχ : ExtDerivation Const [] χ) (d : ExtDerivation Const (χ :: Δ) φ) :
    ExtDerivation Const Δ φ :=
  .impE (.impI d) (mono (fun h => absurd h List.not_mem_nil) hχ)

/-- Discharge a list of theorem assumptions from the front of the context. -/
theorem discharge_theorem_list
    {Γ : Ctx Base} {Θ Δ : List (Formula Const Γ)} {φ : Formula Const Γ}
    (hΘ : ∀ {χ : Formula Const Γ}, χ ∈ Θ → ExtDerivation Const [] χ)
    (d : ExtDerivation Const (Θ ++ Δ) φ) :
    ExtDerivation Const Δ φ := by
  induction Θ with
  | nil => simpa using d
  | cons χ Θ ih =>
      exact ih (fun hψ => hΘ (List.mem_cons_of_mem _ hψ))
        (discharge_head_theorem (hΘ List.mem_cons_self) (by simpa [List.cons_append] using d))

end ExtDerivation

end Mettapedia.Logic.HOL
