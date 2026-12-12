module

public import Mettapedia.Logic.TierZero.Certification.Framework

/-!
# Hypothetical judgments: substitution, and adequacy natural in contexts

A **hypothetical signature** (`HSignature`) lets a premise assume new hypotheses, discharged by
the rule, as implication introduction discharges its antecedent. A derivation from a context of
hypotheses (`HSignature.Deriv Γ j`) is either a hypothesis of `Γ`, named by its position (`Var`,
well-scoped variables), or a rule whose premises are derived from `Γ` extended by what each
premise assumes.

## Results

* **Derivations from hypotheses are generated derivations.** The judgments in context `(Γ, j)`
  carry a judgment signature (`HSignature.flat`, a `JudgmentDerivation.Signature`) whose rules are
  the hypotheses of `Γ` and the rules of `σ` with their premises in extended contexts. Reading a
  generated derivation back is its interpretation in the algebra of derivations from hypotheses
  (`HSignature.derivAlgebra`); reading a derivation from hypotheses forward is a homomorphism to
  the generated algebra (`HSignature.toFlatHom`); the two are inverse
  (`HSignature.derivEquiv : σ.Deriv Γ j ≃ Derivation σ.flat (Γ, j)`). So every result about rule
  algebras (LCF kernels) and de Bruijn checkers applies to hypothetical judgments. A judgment
  signature has one universe, so this bridge is stated for judgments, rules and premise slots in
  one universe; everything else is universe polymorphic.
* **Renaming and substitution of hypotheses**, with their laws: `Deriv.rename_id`,
  `Deriv.rename_rename`; `Deriv.subst_hyp` (a substitution by hypotheses is a renaming),
  `Deriv.subst_rename`, `Deriv.rename_subst`, and associativity `Deriv.subst_subst`. Substituting
  derivations for hypotheses is the cut of natural deduction, and the multiplication of a monad on
  derivations.
* **Adequacy natural in contexts** (Harper, Honsell and Plotkin's compositional bijection, for
  hypothetical signatures). A morphism of hypothetical signatures along an encoding of judgments
  (`Morphism`) maps derivations along any map of hypotheses (`Morphism.map`). It commutes with
  renaming on both sides (`map_rename`, `rename_map`) and with substitution
  (`map_subst`: if the substitutions correspond on hypotheses, the encodings correspond). It is
  injective when rules are mapped injectively, every object slot is read and the map of
  hypotheses is injective (`map_injective`), and onto when the encoding of judgments is injective,
  rules are mapped onto, slots correspond one to one and every framework hypothesis of an encoded
  judgment comes from an object hypothesis (`map_surjective`). With the canonical encoding of
  contexts (`encVar`), an adequate morphism gives `σ.Deriv Γ j ≃ τ.Deriv (Γ.map e) (e j)` for
  every context (`Morphism.equiv`).

Controls (`Controls`): minimal implication with discharge; two different derivations of
`A → (A → A)` from the empty context, kept apart by `Var` (`outer_ne_inner`) and so by their
generated derivations (`flat_outer_ne_inner`); `A → A` is provable from no hypotheses in the
judgment signature (`identity_provable`) and `A` is not, refuted by induction over its provability
(`atom_unprovable`); cut of a derivation of `B` into `A → B`, weakened under the discharged `A`
(`cut_example`); an encoding into a framework with an extra rule is not onto
(`intoPlus_not_onto`); the identity is adequate; and the encoding of formulas as framework
judgments `truth A` (LF's `true : o → type`) is adequate in every context (`truthEquiv`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification

open Mettapedia.TypeTheory

universe u v w u' v' w'

/-! ## Hypotheses by position -/

/-- A hypothesis of a context, named by its position: well-scoped variables. -/
inductive Var {J : Type u} : List J → J → Type u
  | here {Γ : List J} {j : J} : Var (j :: Γ) j
  | there {Γ : List J} {j k : J} : Var Γ j → Var (k :: Γ) j

namespace Var

variable {J : Type u}

/-- A hypothesis is a member of its context. -/
theorem mem : {Γ : List J} → {j : J} → Var Γ j → j ∈ Γ
  | _, _, .here => .head _
  | _, _, .there x => .tail _ x.mem

/-- A **renaming** sends each hypothesis of `Γ` to one of `Δ` with the same judgment. -/
abbrev Ren (Γ Δ : List J) := ∀ {k : J}, Var Γ k → Var Δ k

/-- A renaming extended by one new hypothesis in front. -/
def lift1 {Γ Δ : List J} {a : J} (ρ : Ren Γ Δ) : {k : J} → Var (a :: Γ) k → Var (a :: Δ) k
  | _, .here => .here
  | _, .there x => .there (ρ x)

/-- A renaming extended under new hypotheses in front. -/
def lift {Γ Δ : List J} : (B : List J) → Ren Γ Δ → Ren (B ++ Γ) (B ++ Δ)
  | [], ρ => ρ
  | _ :: B, ρ => lift1 (lift B ρ)

theorem lift1_congr {Γ Δ : List J} {a : J} {ρ ρ' : Ren Γ Δ} (h : ∀ {k} (x : Var Γ k), ρ x = ρ' x)
    {k : J} (x : Var (a :: Γ) k) : lift1 ρ x = lift1 ρ' x := by
  cases x with
  | here => rfl
  | there x => exact congrArg Var.there (h x)

theorem lift_congr {Γ Δ : List J} {ρ ρ' : Ren Γ Δ} (h : ∀ {k} (x : Var Γ k), ρ x = ρ' x) :
    ∀ (B : List J) {k : J} (x : Var (B ++ Γ) k), lift B ρ x = lift B ρ' x
  | [], _, x => h x
  | _ :: B, _, x => lift1_congr (lift_congr h B) x

theorem lift1_id {Γ : List J} {a : J} {ρ : Ren Γ Γ} (h : ∀ {k} (x : Var Γ k), ρ x = x) {k : J}
    (x : Var (a :: Γ) k) : lift1 ρ x = x := by
  cases x with
  | here => rfl
  | there x => exact congrArg Var.there (h x)

theorem lift_id {Γ : List J} {ρ : Ren Γ Γ} (h : ∀ {k} (x : Var Γ k), ρ x = x) :
    ∀ (B : List J) {k : J} (x : Var (B ++ Γ) k), lift B ρ x = x
  | [], _, x => h x
  | _ :: B, _, x => lift1_id (lift_id h B) x

theorem lift1_comp {Γ Δ Θ : List J} {a : J} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) {k : J}
    (x : Var (a :: Γ) k) : lift1 ρ' (lift1 ρ x) = lift1 (fun y => ρ' (ρ y)) x := by
  cases x <;> rfl

theorem lift_comp {Γ Δ Θ : List J} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    ∀ (B : List J) {k : J} (x : Var (B ++ Γ) k),
      lift B ρ' (lift B ρ x) = lift B (fun y => ρ' (ρ y)) x
  | [], _, _ => rfl
  | _ :: B, _, x =>
      (lift1_comp (lift B ρ) (lift B ρ') x).trans (lift1_congr (lift_comp ρ ρ' B) x)

end Var

/-! ## Hypothetical signatures and their derivations -/

/-- A **hypothetical signature**: rules whose premises may assume new hypotheses. -/
structure HSignature (J : Type u) where
  Rule : J → Type v
  Slot : {j : J} → Rule j → Type w
  premise : {j : J} → (r : Rule j) → Slot r → J
  /-- The hypotheses a premise assumes, discharged by the rule. -/
  binds : {j : J} → (r : Rule j) → Slot r → List J

namespace HSignature

section Substitution

variable {J : Type u} (σ : HSignature.{u, v, w} J)

/-- **Derivations from hypotheses.** -/
inductive Deriv : List J → J → Type (max u v w)
  | hyp {Γ : List J} {j : J} : Var Γ j → Deriv Γ j
  | node {Γ : List J} {j : J} (r : σ.Rule j) :
      ((s : σ.Slot r) → Deriv (σ.binds r s ++ Γ) (σ.premise r s)) → Deriv Γ j

/-- A **substitution**: a derivation from `Δ` for each hypothesis of `Γ`. -/
abbrev Sub (Γ Δ : List J) := ∀ {k : J}, Var Γ k → σ.Deriv Δ k

variable {σ}

/-! ### Renaming -/

/-- Rename the hypotheses of a derivation. -/
def Deriv.rename : {Γ Δ : List J} → Var.Ren Γ Δ → {j : J} → σ.Deriv Γ j → σ.Deriv Δ j
  | _, _, ρ, _, .hyp x => .hyp (ρ x)
  | _, _, ρ, _, .node r ch => .node r fun s => (ch s).rename (Var.lift (σ.binds r s) ρ)

theorem Deriv.rename_congr {Γ Δ : List J} {ρ ρ' : Var.Ren Γ Δ}
    (h : ∀ {k} (x : Var Γ k), ρ x = ρ' x) {j : J} (d : σ.Deriv Γ j) :
    d.rename ρ = d.rename ρ' := by
  have : (fun {k} (x : Var Γ k) => ρ x) = fun {k} (x : Var Γ k) => ρ' x := by
    funext k x
    exact h x
  exact congrArg (fun r : Var.Ren Γ Δ => d.rename r) this

theorem Deriv.rename_id : ∀ {Γ : List J} {ρ : Var.Ren Γ Γ}, (∀ {k} (x : Var Γ k), ρ x = x) →
    ∀ {j : J} (d : σ.Deriv Γ j), d.rename ρ = d
  | _, _, h, _, .hyp x => congrArg Deriv.hyp (h x)
  | _, ρ, h, _, .node r ch => by
      change Deriv.node r (fun s => (ch s).rename (Var.lift (σ.binds r s) ρ)) = _
      congr 1
      funext s
      exact Deriv.rename_id (Var.lift_id h (σ.binds r s)) (ch s)

theorem Deriv.rename_rename : ∀ {Γ Δ Θ : List J} (ρ : Var.Ren Γ Δ) (ρ' : Var.Ren Δ Θ) {j : J}
    (d : σ.Deriv Γ j), (d.rename ρ).rename ρ' = d.rename (fun y => ρ' (ρ y))
  | _, _, _, _, _, _, .hyp _ => rfl
  | _, _, _, ρ, ρ', _, .node r ch => by
      change Deriv.node r (fun s => ((ch s).rename (Var.lift (σ.binds r s) ρ)).rename
        (Var.lift (σ.binds r s) ρ')) = Deriv.node r (fun s => (ch s).rename
          (Var.lift (σ.binds r s) fun y => ρ' (ρ y)))
      congr 1
      funext s
      rw [Deriv.rename_rename]
      exact Deriv.rename_congr (Var.lift_comp ρ ρ' (σ.binds r s)) (ch s)

/-! ### Substitution -/

/-- A substitution extended by one new hypothesis in front. -/
def Sub.lift1 {Γ Δ : List J} {a : J} (θ : σ.Sub Γ Δ) :
    {k : J} → Var (a :: Γ) k → σ.Deriv (a :: Δ) k
  | _, .here => .hyp .here
  | _, .there x => (θ x).rename Var.there

/-- A substitution extended under new hypotheses in front. -/
def Sub.lift {Γ Δ : List J} : (B : List J) → σ.Sub Γ Δ → σ.Sub (B ++ Γ) (B ++ Δ)
  | [], θ => θ
  | _ :: B, θ => Sub.lift1 (Sub.lift B θ)

/-- Substitute derivations for the hypotheses of a derivation: cut. -/
def Deriv.subst : {Γ Δ : List J} → σ.Sub Γ Δ → {j : J} → σ.Deriv Γ j → σ.Deriv Δ j
  | _, _, θ, _, .hyp x => θ x
  | _, _, θ, _, .node r ch => .node r fun s => (ch s).subst (Sub.lift (σ.binds r s) θ)

theorem Deriv.subst_congr {Γ Δ : List J} {θ θ' : σ.Sub Γ Δ}
    (h : ∀ {k} (x : Var Γ k), θ x = θ' x) {j : J} (d : σ.Deriv Γ j) :
    d.subst θ = d.subst θ' := by
  have : (fun {k} (x : Var Γ k) => θ x) = fun {k} (x : Var Γ k) => θ' x := by
    funext k x
    exact h x
  exact congrArg (fun t : σ.Sub Γ Δ => d.subst t) this

theorem Sub.lift1_congr {Γ Δ : List J} {a : J} {θ θ' : σ.Sub Γ Δ}
    (h : ∀ {k} (x : Var Γ k), θ x = θ' x) {k : J} (x : Var (a :: Γ) k) :
    Sub.lift1 θ x = Sub.lift1 θ' x := by
  cases x with
  | here => rfl
  | there x => exact congrArg (fun d => Deriv.rename Var.there d) (h x)

theorem Sub.lift_congr {Γ Δ : List J} {θ θ' : σ.Sub Γ Δ}
    (h : ∀ {k} (x : Var Γ k), θ x = θ' x) :
    ∀ (B : List J) {k : J} (x : Var (B ++ Γ) k), Sub.lift B θ x = Sub.lift B θ' x
  | [], _, x => h x
  | _ :: B, _, x => Sub.lift1_congr (Sub.lift_congr h B) x

theorem Sub.lift_hyp {Γ Δ : List J} (ρ : Var.Ren Γ Δ) : ∀ (B : List J) {k : J}
    (x : Var (B ++ Γ) k),
    Sub.lift B (fun y => (Deriv.hyp (ρ y) : σ.Deriv Δ _)) x = .hyp (Var.lift B ρ x)
  | [], _, _ => rfl
  | _ :: B, _, x => by
      refine (Sub.lift1_congr (Sub.lift_hyp ρ B) x).trans ?_
      cases x <;> rfl

/-- **A substitution by hypotheses is a renaming.** -/
theorem Deriv.subst_hyp : ∀ {Γ Δ : List J} (ρ : Var.Ren Γ Δ) {j : J} (d : σ.Deriv Γ j),
    d.subst (fun y => .hyp (ρ y)) = d.rename ρ
  | _, _, _, _, .hyp _ => rfl
  | _, _, ρ, _, .node r ch => by
      change Deriv.node r (fun s => (ch s).subst (Sub.lift (σ.binds r s) fun y => .hyp (ρ y))) =
        Deriv.node r (fun s => (ch s).rename (Var.lift (σ.binds r s) ρ))
      congr 1
      funext s
      rw [Deriv.subst_congr (Sub.lift_hyp ρ (σ.binds r s))]
      exact Deriv.subst_hyp (Var.lift (σ.binds r s) ρ) (ch s)

/-- Substituting every hypothesis by itself changes nothing. -/
theorem Deriv.subst_id {Γ : List J} {j : J} (d : σ.Deriv Γ j) :
    d.subst (fun y => .hyp y) = d := by
  rw [Deriv.subst_hyp (fun y => y) d]
  exact Deriv.rename_id (fun _ => rfl) d

theorem Sub.lift_ren {Γ Δ Θ : List J} (ρ : Var.Ren Γ Δ) (θ : σ.Sub Δ Θ) : ∀ (B : List J) {k : J}
    (x : Var (B ++ Γ) k), Sub.lift B θ (Var.lift B ρ x) = Sub.lift B (fun y => θ (ρ y)) x
  | [], _, _ => rfl
  | _ :: B, _, x => by
      refine Eq.trans ?_ (Sub.lift1_congr (Sub.lift_ren ρ θ B) x)
      cases x <;> rfl

/-- Renaming, then substituting, is substituting along the composite. -/
theorem Deriv.subst_rename : ∀ {Γ Δ Θ : List J} (ρ : Var.Ren Γ Δ) (θ : σ.Sub Δ Θ) {j : J}
    (d : σ.Deriv Γ j), (d.rename ρ).subst θ = d.subst (fun y => θ (ρ y))
  | _, _, _, _, _, _, .hyp _ => rfl
  | _, _, _, ρ, θ, _, .node r ch => by
      change Deriv.node r (fun s => ((ch s).rename (Var.lift (σ.binds r s) ρ)).subst
        (Sub.lift (σ.binds r s) θ)) = Deriv.node r (fun s => (ch s).subst
          (Sub.lift (σ.binds r s) fun y => θ (ρ y)))
      congr 1
      funext s
      rw [Deriv.subst_rename]
      exact Deriv.subst_congr (Sub.lift_ren ρ θ (σ.binds r s)) (ch s)

theorem Sub.rename_lift1 {Γ Δ Θ : List J} {a : J} (θ : σ.Sub Γ Δ) (ρ : Var.Ren Δ Θ) {k : J}
    (x : Var (a :: Γ) k) :
    (Sub.lift1 θ x).rename (Var.lift1 ρ) = Sub.lift1 (fun y => (θ y).rename ρ) x := by
  cases x with
  | here => rfl
  | there x =>
      change ((θ x).rename Var.there).rename (Var.lift1 ρ) = ((θ x).rename ρ).rename Var.there
      rw [Deriv.rename_rename, Deriv.rename_rename]
      rfl

theorem Sub.rename_lift {Γ Δ Θ : List J} (θ : σ.Sub Γ Δ) (ρ : Var.Ren Δ Θ) : ∀ (B : List J)
    {k : J} (x : Var (B ++ Γ) k),
      (Sub.lift B θ x).rename (Var.lift B ρ) = Sub.lift B (fun y => (θ y).rename ρ) x
  | [], _, _ => rfl
  | _ :: B, _, x =>
      (Sub.rename_lift1 (Sub.lift B θ) (Var.lift B ρ) x).trans
        (Sub.lift1_congr (Sub.rename_lift θ ρ B) x)

/-- Substituting, then renaming, is substituting renamed derivations. -/
theorem Deriv.rename_subst : ∀ {Γ Δ Θ : List J} (θ : σ.Sub Γ Δ) (ρ : Var.Ren Δ Θ) {j : J}
    (d : σ.Deriv Γ j), (d.subst θ).rename ρ = d.subst (fun y => (θ y).rename ρ)
  | _, _, _, _, _, _, .hyp _ => rfl
  | _, _, _, θ, ρ, _, .node r ch => by
      change Deriv.node r (fun s => ((ch s).subst (Sub.lift (σ.binds r s) θ)).rename
        (Var.lift (σ.binds r s) ρ)) = Deriv.node r (fun s => (ch s).subst
          (Sub.lift (σ.binds r s) fun y => (θ y).rename ρ))
      congr 1
      funext s
      rw [Deriv.rename_subst]
      exact Deriv.subst_congr (Sub.rename_lift θ ρ (σ.binds r s)) (ch s)

theorem Sub.subst_lift1 {Γ Δ Θ : List J} {a : J} (θ : σ.Sub Γ Δ) (θ' : σ.Sub Δ Θ) {k : J}
    (x : Var (a :: Γ) k) :
    (Sub.lift1 θ x).subst (Sub.lift1 θ') = Sub.lift1 (fun y => (θ y).subst θ') x := by
  cases x with
  | here => rfl
  | there x =>
      change ((θ x).rename Var.there).subst (Sub.lift1 θ') = ((θ x).subst θ').rename Var.there
      rw [Deriv.subst_rename, Deriv.rename_subst]
      rfl

theorem Sub.subst_lift {Γ Δ Θ : List J} (θ : σ.Sub Γ Δ) (θ' : σ.Sub Δ Θ) : ∀ (B : List J)
    {k : J} (x : Var (B ++ Γ) k),
      (Sub.lift B θ x).subst (Sub.lift B θ') = Sub.lift B (fun y => (θ y).subst θ') x
  | [], _, _ => rfl
  | _ :: B, _, x =>
      (Sub.subst_lift1 (Sub.lift B θ) (Sub.lift B θ') x).trans
        (Sub.lift1_congr (Sub.subst_lift θ θ' B) x)

/-- **Associativity of substitution**: cut composes. -/
theorem Deriv.subst_subst : ∀ {Γ Δ Θ : List J} (θ : σ.Sub Γ Δ) (θ' : σ.Sub Δ Θ) {j : J}
    (d : σ.Deriv Γ j), (d.subst θ).subst θ' = d.subst (fun y => (θ y).subst θ')
  | _, _, _, _, _, _, .hyp _ => rfl
  | _, _, _, θ, θ', _, .node r ch => by
      change Deriv.node r (fun s => ((ch s).subst (Sub.lift (σ.binds r s) θ)).subst
        (Sub.lift (σ.binds r s) θ')) = Deriv.node r (fun s => (ch s).subst
          (Sub.lift (σ.binds r s) fun y => (θ y).subst θ'))
      congr 1
      funext s
      rw [Deriv.subst_subst]
      exact Deriv.subst_congr (Sub.subst_lift θ θ' (σ.binds r s)) (ch s)

/-- A change of the judgment index commutes with renaming. -/
theorem Deriv.rename_cast {Γ Δ : List J} (ρ : Var.Ren Γ Δ) {j j' : J} (h : j = j')
    (d : σ.Deriv Γ j) :
    (cast (congrArg (σ.Deriv Γ) h) d).rename ρ = cast (congrArg (σ.Deriv Δ) h) (d.rename ρ) := by
  subst h
  rfl

/-- A change of the judgment index commutes with substitution. -/
theorem Deriv.subst_cast {Γ Δ : List J} (θ : σ.Sub Γ Δ) {j j' : J} (h : j = j')
    (d : σ.Deriv Γ j) :
    (cast (congrArg (σ.Deriv Γ) h) d).subst θ = cast (congrArg (σ.Deriv Δ) h) (d.subst θ) := by
  subst h
  rfl

end Substitution

/-! ### Derivations from hypotheses are generated derivations -/

section Flat

open JudgmentDerivation (Algebra Hom generated interpret interpret_naturality interpret_generated)

variable {J : Type u} (σ : HSignature.{u, u, u} J)

/-- **The judgment signature of judgments in context** `(Γ, j)`: a rule concluding `(Γ, j)` is a
hypothesis of `Γ`, with no premise, or a rule of `σ` concluding `j`, whose premises live in `Γ`
extended by what they assume. -/
def flat : JudgmentDerivation.Signature.{u} where
  Judgment := List J × J
  Rule p := Var p.1 p.2 ⊕ σ.Rule p.2
  Premise
    | .inl _ => PEmpty
    | .inr r => σ.Slot r
  hypothesis {p} r s := match r, s with
    | .inl _, e => e.elim
    | .inr r, s => (σ.binds r s ++ p.1, σ.premise r s)

/-- The algebra of the judgment signature whose theorems are the derivations from hypotheses. -/
def derivAlgebra : Algebra.{u, u} σ.flat where
  Carrier p := σ.Deriv p.1 p.2
  conclude
    | .inl x, _ => .hyp x
    | .inr r, premises => .node r premises

variable {σ}

/-- Read a derivation from hypotheses as a generated derivation. -/
def Deriv.toFlat : {Γ : List J} → {j : J} → σ.Deriv Γ j →
    JudgmentDerivation.Derivation σ.flat (Γ, j)
  | _, _, .hyp x => .node (S := σ.flat) (judgment := (_, _)) (.inl x) fun e => e.elim
  | _, _, .node r ch => .node (S := σ.flat) (judgment := (_, _)) (.inr r) fun s => (ch s).toFlat

/-- Read a generated derivation as a derivation from hypotheses: its interpretation in the
algebra of derivations from hypotheses. -/
def Deriv.ofFlat {p : List J × J} (d : JudgmentDerivation.Derivation σ.flat p) :
    σ.Deriv p.1 p.2 :=
  interpret σ.derivAlgebra d

theorem Deriv.ofFlat_toFlat :
    ∀ {Γ : List J} {j : J} (d : σ.Deriv Γ j), Deriv.ofFlat d.toFlat = d
  | _, _, .hyp _ => rfl
  | _, _, .node r ch => by
      change Deriv.node r (fun s => Deriv.ofFlat (ch s).toFlat) = _
      congr 1
      funext s
      exact Deriv.ofFlat_toFlat (ch s)

variable (σ) in
/-- Reading derivations from hypotheses as generated derivations preserves the rules. -/
def toFlatHom : Hom σ.derivAlgebra (generated σ.flat) where
  map d := Deriv.toFlat d
  map_conclude := by
    rintro ⟨Γ, j⟩ (x | r) premises
    · exact congrArg (JudgmentDerivation.Derivation.node (S := σ.flat) (judgment := (Γ, j))
        (.inl x)) (funext fun e => e.elim)
    · rfl

theorem Deriv.toFlat_ofFlat {p : List J × J} (d : JudgmentDerivation.Derivation σ.flat p) :
    (Deriv.ofFlat d).toFlat = d :=
  (interpret_naturality (toFlatHom σ) d).trans (interpret_generated d)

/-- **Derivations from hypotheses are the generated derivations of the judgment signature**, so
the results on rule algebras and de Bruijn checkers apply to hypothetical judgments. -/
def derivEquiv (Γ : List J) (j : J) :
    σ.Deriv Γ j ≃ JudgmentDerivation.Derivation σ.flat (Γ, j) where
  toFun := Deriv.toFlat
  invFun := Deriv.ofFlat
  left_inv := Deriv.ofFlat_toFlat
  right_inv := Deriv.toFlat_ofFlat

end Flat

/-! ## Morphisms: adequacy natural in contexts -/

section Morphisms

variable {J : Type u} {K : Type u'}

/-- A **map of hypotheses** along an encoding of judgments. -/
abbrev VarMap (e : J → K) (Γ : List J) (Γ' : List K) := ∀ {k : J}, Var Γ k → Var Γ' (e k)

/-- A map of hypotheses extended by one encoded new hypothesis. -/
def liftMap1 {e : J → K} {Γ : List J} {Γ' : List K} {a : J} (ν : VarMap e Γ Γ') :
    {k : J} → Var (a :: Γ) k → Var (e a :: Γ') (e k)
  | _, .here => .here
  | _, .there x => .there (ν x)

/-- A map of hypotheses extended under the encodings of new hypotheses. -/
def liftMapAux {e : J → K} {Γ : List J} {Γ' : List K} :
    (B : List J) → VarMap e Γ Γ' → VarMap e (B ++ Γ) (B.map e ++ Γ')
  | [], ν => ν
  | _ :: B, ν => liftMap1 (liftMapAux B ν)

/-- A map of hypotheses extended under a list `B'` of framework hypotheses that encodes `B`. -/
def liftMap {e : J → K} {Γ : List J} {Γ' : List K} :
    (B : List J) → (B' : List K) → B' = B.map e → VarMap e Γ Γ' → VarMap e (B ++ Γ) (B' ++ Γ')
  | B, _, rfl, ν => liftMapAux B ν

theorem liftMap1_congr {e : J → K} {Γ : List J} {Γ' : List K} {a : J} {ν ν' : VarMap e Γ Γ'}
    (h : ∀ {k} (x : Var Γ k), ν x = ν' x) {k : J} (x : Var (a :: Γ) k) :
    liftMap1 ν x = liftMap1 ν' x := by
  cases x with
  | here => rfl
  | there x => exact congrArg Var.there (h x)

theorem liftMapAux_congr {e : J → K} {Γ : List J} {Γ' : List K} {ν ν' : VarMap e Γ Γ'}
    (h : ∀ {k} (x : Var Γ k), ν x = ν' x) :
    ∀ (B : List J) {k : J} (x : Var (B ++ Γ) k), liftMapAux B ν x = liftMapAux B ν' x
  | [], _, x => h x
  | _ :: B, _, x => liftMap1_congr (liftMapAux_congr h B) x

/-- The **canonical encoding** of the hypotheses of a context. -/
def encVar {e : J → K} : {Γ : List J} → VarMap e Γ (Γ.map e)
  | [] => fun x => nomatch x
  | _ :: _ => liftMap1 encVar

theorem liftMap1_injective {e : J → K} {Γ : List J} {Γ' : List K} {a : J} (ν : VarMap e Γ Γ')
    (inj : ∀ {k} (x x' : Var Γ k), ν x = ν x' → x = x') {k : J} (x x' : Var (a :: Γ) k)
    (same : liftMap1 ν x = liftMap1 ν x') : x = x' := by
  cases x with
  | here =>
      cases x' with
      | here => rfl
      | there x' => cases same
  | there x =>
      cases x' with
      | here => cases same
      | there x' => exact congrArg Var.there (inj x x' (Var.there.inj same))

theorem liftMapAux_injective {e : J → K} {Γ : List J} {Γ' : List K} (ν : VarMap e Γ Γ')
    (inj : ∀ {k} (x x' : Var Γ k), ν x = ν x' → x = x') :
    ∀ (B : List J) {k : J} (x x' : Var (B ++ Γ) k),
      liftMapAux B ν x = liftMapAux B ν x' → x = x'
  | [], _, x, x', same => inj x x' same
  | _ :: B, _, x, x', same => liftMap1_injective _ (liftMapAux_injective ν inj B) x x' same

theorem liftMap1_onto {e : J → K} (injective : Function.Injective e) {Γ : List J} {Γ' : List K}
    {a : J} (ν : VarMap e Γ Γ') (onto : ∀ {k} (y : Var Γ' (e k)), ∃ x : Var Γ k, ν x = y)
    {k : J} (y : Var (e a :: Γ') (e k)) : ∃ x : Var (a :: Γ) k, liftMap1 ν x = y := by
  suffices all : ∀ {k'} (y : Var (e a :: Γ') k') {k : J} (hk : e k = k'),
      ∃ x : Var (a :: Γ) k, HEq (liftMap1 ν x) y by
    obtain ⟨x, hx⟩ := all y rfl
    exact ⟨x, eq_of_heq hx⟩
  intro k' y
  cases y with
  | here =>
      intro k hk
      obtain rfl := injective hk
      exact ⟨.here, HEq.rfl⟩
  | there y =>
      intro k hk
      subst hk
      obtain ⟨x, rfl⟩ := onto y
      exact ⟨.there x, HEq.rfl⟩

theorem liftMapAux_onto {e : J → K} (injective : Function.Injective e) {Γ : List J}
    {Γ' : List K} (ν : VarMap e Γ Γ') (onto : ∀ {k} (y : Var Γ' (e k)), ∃ x : Var Γ k, ν x = y) :
    ∀ (B : List J) {k : J} (y : Var (B.map e ++ Γ') (e k)), ∃ x : Var (B ++ Γ) k,
      liftMapAux B ν x = y
  | [], _, y => onto y
  | _ :: B, _, y => liftMap1_onto injective _ (liftMapAux_onto injective ν onto B) y

theorem encVar_injective {e : J → K} : ∀ {Γ : List J} {k : J} (x x' : Var Γ k),
    (encVar (e := e) x : Var (Γ.map e) (e k)) = encVar x' → x = x'
  | [], _, x, _, _ => nomatch x
  | _ :: _, _, x, x', same => liftMap1_injective _ encVar_injective x x' same

theorem encVar_onto {e : J → K} (injective : Function.Injective e) :
    ∀ {Γ : List J} {k : J} (y : Var (Γ.map e) (e k)), ∃ x : Var Γ k, encVar x = y
  | [], _, y => nomatch y
  | _ :: _, _, y => liftMap1_onto injective _ (encVar_onto injective) y

/-- A **morphism of hypothetical signatures** along an encoding of judgments. -/
structure Morphism (σ : HSignature.{u, v, w} J) (τ : HSignature.{u', v', w'} K) (e : J → K) where
  rule : {j : J} → σ.Rule j → τ.Rule (e j)
  slot : {j : J} → (r : σ.Rule j) → τ.Slot (rule r) → σ.Slot r
  premise_eq : ∀ {j : J} (r : σ.Rule j) (y : τ.Slot (rule r)),
    τ.premise (rule r) y = e (σ.premise r (slot r y))
  binds_eq : ∀ {j : J} (r : σ.Rule j) (y : τ.Slot (rule r)),
    τ.binds (rule r) y = (σ.binds r (slot r y)).map e

namespace Morphism

variable {σ : HSignature.{u, v, w} J} {τ : HSignature.{u', v', w'} K} {e : J → K}
  (φ : Morphism σ τ e)

/-- **The induced map of derivations**, along a map of hypotheses. -/
def map : {Γ : List J} → {Γ' : List K} → VarMap e Γ Γ' → {j : J} → σ.Deriv Γ j →
    τ.Deriv Γ' (e j)
  | _, _, ν, _, .hyp x => .hyp (ν x)
  | _, _, ν, _, .node r ch => .node (φ.rule r) fun y =>
      cast (congrArg (τ.Deriv _) (φ.premise_eq r y).symm)
        (map (liftMap (σ.binds r (φ.slot r y)) _ (φ.binds_eq r y) ν) (ch (φ.slot r y)))

theorem map_congr {Γ : List J} {Γ' : List K} {ν ν' : VarMap e Γ Γ'}
    (h : ∀ {k} (x : Var Γ k), ν x = ν' x) {j : J} (d : σ.Deriv Γ j) :
    φ.map ν d = φ.map ν' d := by
  have : (fun {k} (x : Var Γ k) => ν x) = fun {k} (x : Var Γ k) => ν' x := by
    funext k x
    exact h x
  exact congrArg (fun m : VarMap e Γ Γ' => φ.map m d) this

theorem liftMap_lift {Γ Δ : List J} {Γ' : List K} (ρ : Var.Ren Γ Δ) (ν : VarMap e Δ Γ') :
    ∀ (B : List J) (B' : List K) (hB : B' = B.map e) {k} (x : Var (B ++ Γ) k),
      liftMap B B' hB ν (Var.lift B ρ x) = liftMap B B' hB (fun y => ν (ρ y)) x := by
  intro B B' hB
  subst hB
  induction B with
  | nil => intro k x; rfl
  | cons b B ih =>
      intro k x
      change liftMap1 (liftMapAux B ν) (Var.lift1 (Var.lift B ρ) x) =
        liftMap1 (liftMapAux B fun y => ν (ρ y)) x
      cases x with
      | here => rfl
      | there x => exact congrArg Var.there (ih x)

theorem lift_liftMap {Γ : List J} {Γ' Δ' : List K} (ν : VarMap e Γ Γ') (ρ : Var.Ren Γ' Δ') :
    ∀ (B : List J) (B' : List K) (hB : B' = B.map e) {k} (x : Var (B ++ Γ) k),
      Var.lift B' ρ (liftMap B B' hB ν x) = liftMap B B' hB (fun y => ρ (ν y)) x := by
  intro B B' hB
  subst hB
  induction B with
  | nil => intro k x; rfl
  | cons b B ih =>
      intro k x
      change Var.lift1 (Var.lift (B.map e) ρ) (liftMap1 (liftMapAux B ν) x) =
        liftMap1 (liftMapAux B fun y => ρ (ν y)) x
      cases x with
      | here => rfl
      | there x => exact congrArg Var.there (ih x)

/-- **Encoding commutes with object renaming.** -/
theorem map_rename : ∀ {Γ Δ : List J} {Γ' : List K} (ρ : Var.Ren Γ Δ) (ν : VarMap e Δ Γ')
    {j : J} (d : σ.Deriv Γ j), φ.map ν (d.rename ρ) = φ.map (fun y => ν (ρ y)) d
  | _, _, _, _, _, _, .hyp _ => rfl
  | _, _, _, ρ, ν, _, .node r ch => by
      change Deriv.node (φ.rule r) (fun y => cast _ (φ.map _ ((ch (φ.slot r y)).rename
        (Var.lift _ ρ)))) = Deriv.node (φ.rule r) fun y => cast _ (φ.map _ (ch (φ.slot r y)))
      congr 1
      funext y
      rw [map_rename, φ.map_congr (liftMap_lift ρ ν _ _ (φ.binds_eq r y))]

/-- **Encoding commutes with framework renaming.** -/
theorem rename_map : ∀ {Γ : List J} {Γ' Δ' : List K} (ν : VarMap e Γ Γ') (ρ : Var.Ren Γ' Δ')
    {j : J} (d : σ.Deriv Γ j), (φ.map ν d).rename ρ = φ.map (fun y => ρ (ν y)) d
  | _, _, _, _, _, _, .hyp _ => rfl
  | _, _, _, ν, ρ, _, .node r ch => by
      change Deriv.node (φ.rule r) (fun y => Deriv.rename (Var.lift _ ρ)
        (cast _ (φ.map _ (ch (φ.slot r y))))) = Deriv.node (φ.rule r) fun y =>
          cast _ (φ.map _ (ch (φ.slot r y)))
      congr 1
      funext y
      rw [Deriv.rename_cast _ (φ.premise_eq r y).symm, rename_map,
        φ.map_congr (lift_liftMap ν ρ _ _ (φ.binds_eq r y))]

theorem lift_sub {Γ Δ : List J} {Γ' Δ' : List K} (ν : VarMap e Γ Γ') (νΔ : VarMap e Δ Δ')
    (θ : σ.Sub Γ Δ) (θ' : τ.Sub Γ' Δ')
    (agree : ∀ {k} (x : Var Γ k), θ' (ν x) = φ.map νΔ (θ x)) : ∀ (B : List J) (B' : List K)
    (hB : B' = B.map e) {k} (x : Var (B ++ Γ) k),
      Sub.lift B' θ' (liftMap B B' hB ν x) = φ.map (liftMap B B' hB νΔ) (Sub.lift B θ x) := by
  intro B B' hB
  subst hB
  induction B with
  | nil => intro k x; exact agree x
  | cons b B ih =>
      intro k x
      change Sub.lift1 (Sub.lift (B.map e) θ') (liftMap1 (liftMapAux B ν) x) =
        φ.map (liftMap1 (liftMapAux B νΔ)) (Sub.lift1 (Sub.lift B θ) x)
      cases x with
      | here => rfl
      | there x =>
          change (Sub.lift (B.map e) θ' (liftMapAux B ν x)).rename Var.there =
            φ.map (liftMap1 (liftMapAux B νΔ)) ((Sub.lift B θ x).rename Var.there)
          rw [show Sub.lift (B.map e) θ' (liftMapAux B ν x) =
              φ.map (liftMapAux B νΔ) (Sub.lift B θ x) from ih x, rename_map, map_rename]
          rfl

/-- **Encoding commutes with substitution** (compositionality): if two substitutions correspond on
hypotheses, the encoding of a substitution instance is the substitution instance of the
encoding. -/
theorem map_subst : ∀ {Γ Δ : List J} {Γ' Δ' : List K} (ν : VarMap e Γ Γ') (νΔ : VarMap e Δ Δ')
    (θ : σ.Sub Γ Δ) (θ' : τ.Sub Γ' Δ'), (∀ {k} (x : Var Γ k), θ' (ν x) = φ.map νΔ (θ x)) →
    ∀ {j : J} (d : σ.Deriv Γ j), φ.map νΔ (d.subst θ) = (φ.map ν d).subst θ'
  | _, _, _, _, _, _, _, _, agree, _, .hyp x => (agree x).symm
  | _, _, _, _, ν, νΔ, θ, θ', agree, _, .node r ch => by
      change Deriv.node (φ.rule r) (fun y => cast _ (φ.map _ ((ch (φ.slot r y)).subst
        (Sub.lift _ θ)))) = Deriv.node (φ.rule r) fun y => Deriv.subst
          (Sub.lift (τ.binds (φ.rule r) y) θ') (cast _ (φ.map _ (ch (φ.slot r y))))
      congr 1
      funext y
      rw [Deriv.subst_cast _ (φ.premise_eq r y).symm]
      exact congrArg (cast _)
        (map_subst _ _ _ _ (φ.lift_sub ν νΔ θ θ' agree _ _ (φ.binds_eq r y)) _)

/-! ### Injectivity and surjectivity -/

theorem liftMap_injective {Γ : List J} {Γ' : List K} (ν : VarMap e Γ Γ')
    (inj : ∀ {k} (x x' : Var Γ k), ν x = ν x' → x = x') (B : List J) (B' : List K)
    (hB : B' = B.map e) {k : J} (x x' : Var (B ++ Γ) k)
    (same : liftMap B B' hB ν x = liftMap B B' hB ν x') : x = x' := by
  subst hB
  exact liftMapAux_injective ν inj B x x' same

/-- The map is injective when rules are mapped injectively, every object slot is read, and the
map of hypotheses is injective. -/
theorem map_injective (rules : ∀ j, Function.Injective (φ.rule (j := j)))
    (slots : ∀ j (r : σ.Rule j), Function.Surjective (φ.slot r)) :
    ∀ {Γ : List J} {Γ' : List K} (ν : VarMap e Γ Γ'),
      (∀ {k} (x x' : Var Γ k), ν x = ν x' → x = x') →
      ∀ {j : J} (d d' : σ.Deriv Γ j), φ.map ν d = φ.map ν d' → d = d'
  | _, _, ν, inj, _, .hyp x, .hyp x', same => by
      have := Deriv.hyp.inj same
      rw [inj x x' this]
  | _, _, _, _, _, .hyp _, .node _ _, same => by cases same
  | _, _, _, _, _, .node _ _, .hyp _, same => by cases same
  | _, _, ν, inj, j, .node r ch, .node r' ch', same => by
      obtain ⟨sameRule, sameChildren⟩ := Deriv.node.inj same
      obtain rfl := rules j sameRule
      have children := eq_of_heq sameChildren
      congr 1
      funext s
      obtain ⟨y, rfl⟩ := slots j r s
      have at_y := congrFun children y
      exact map_injective rules slots _
        (fun x x' => liftMap_injective ν inj _ _ (φ.binds_eq r y) x x') _ _
        ((cast_inj _).mp at_y)

theorem liftMap_surjective (injective : Function.Injective e) {Γ : List J} {Γ' : List K}
    (ν : VarMap e Γ Γ') (onto : ∀ {k} (y : Var Γ' (e k)), ∃ x : Var Γ k, ν x = y) (B : List J)
    (B' : List K) (hB : B' = B.map e) {k : J} (y : Var (B' ++ Γ') (e k)) :
    ∃ x : Var (B ++ Γ) k, liftMap B B' hB ν x = y := by
  subst hB
  exact liftMapAux_onto injective ν onto B y

/-- The map is onto the framework's derivations of encoded judgments when, moreover, the encoding
of judgments is injective, rules are mapped onto, slots correspond one to one, and every framework
hypothesis of an encoded judgment comes from an object hypothesis. -/
theorem map_surjective (injective : Function.Injective e)
    (rules : ∀ j, Function.Surjective (φ.rule (j := j)))
    (slots : ∀ j (r : σ.Rule j), Function.Bijective (φ.slot r)) {Γ : List J} {Γ' : List K}
    (ν : VarMap e Γ Γ') (onto : ∀ {k} (y : Var Γ' (e k)), ∃ x : Var Γ k, ν x = y) {j : J}
    (t : τ.Deriv Γ' (e j)) : ∃ d : σ.Deriv Γ j, φ.map ν d = t := by
  suffices all : ∀ {Γ' : List K} {k' : K} (t : τ.Deriv Γ' k') {Γ : List J} (ν : VarMap e Γ Γ'),
      (∀ {k} (y : Var Γ' (e k)), ∃ x : Var Γ k, ν x = y) →
      ∀ {j : J} (h : e j = k'), ∃ d : σ.Deriv Γ j, HEq (φ.map ν d) t by
    obtain ⟨d, hd⟩ := all t ν onto rfl
    exact ⟨d, eq_of_heq hd⟩
  intro Γ' k' t
  induction t with
  | hyp y =>
      intro Γ ν onto j h
      subst h
      obtain ⟨x, rfl⟩ := onto y
      exact ⟨.hyp x, HEq.rfl⟩
  | node s ch ih =>
      intro Γ ν onto j h
      subst h
      obtain ⟨r, rfl⟩ := rules j s
      have each : ∀ x : σ.Slot r, ∃ dx : σ.Deriv (σ.binds r x ++ Γ) (σ.premise r x),
          ∀ y (hy : φ.slot r y = x), HEq (φ.map (liftMap _ _ (φ.binds_eq r y) ν)
            (cast (congrArg (fun x => σ.Deriv (σ.binds r x ++ Γ) (σ.premise r x)) hy.symm) dx))
            (ch y) := by
        intro x
        obtain ⟨y₀, rfl⟩ := (slots j r).2 x
        obtain ⟨d₀, hd₀⟩ := ih y₀ (liftMap _ _ (φ.binds_eq r y₀) ν)
          (fun y => liftMap_surjective injective ν onto _ _ (φ.binds_eq r y₀) y)
          (φ.premise_eq r y₀).symm
        refine ⟨d₀, fun y hy => ?_⟩
        obtain rfl := (slots j r).1 hy
        rw [cast_eq]
        exact hd₀
      choose ds hds using each
      refine ⟨.node r ds, heq_of_eq ?_⟩
      change Deriv.node (φ.rule r) (fun y => cast _ (φ.map _ (ds (φ.slot r y)))) = _
      congr 1
      funext y
      have := hds _ y rfl
      rw [cast_eq] at this
      exact cast_eq_iff_heq.mpr this

/-- The conditions of an **adequate** morphism of hypothetical signatures. -/
structure Adequate : Prop where
  encoding : Function.Injective e
  rules : ∀ j, Function.Bijective (φ.rule (j := j))
  slots : ∀ j (r : σ.Rule j), Function.Bijective (φ.slot r)

/-- **Adequacy natural in contexts**: an adequate morphism is a bijection between the derivations
from every context and the framework's derivations from its encoding. -/
noncomputable def equiv (adequate : φ.Adequate) (Γ : List J) (j : J) :
    σ.Deriv Γ j ≃ τ.Deriv (Γ.map e) (e j) :=
  Equiv.ofBijective (φ.map encVar)
    ⟨fun d d' => φ.map_injective (fun j => (adequate.rules j).1)
        (fun j r => (adequate.slots j r).2) encVar (encVar_injective) d d',
      fun t => φ.map_surjective adequate.encoding (fun j => (adequate.rules j).2) adequate.slots
        encVar (encVar_onto adequate.encoding) t⟩

theorem equiv_apply (adequate : φ.Adequate) {Γ : List J} {j : J} (d : σ.Deriv Γ j) :
    φ.equiv adequate Γ j d = φ.map encVar d :=
  rfl

end Morphism

/-- The identity morphism of a hypothetical signature. -/
def Morphism.id (σ : HSignature.{u, v, w} J) : Morphism σ σ _root_.id where
  rule r := r
  slot _ y := y
  premise_eq _ _ := rfl
  binds_eq _ _ := (List.map_id _).symm

theorem Morphism.id_adequate (σ : HSignature.{u, v, w} J) : (Morphism.id σ).Adequate where
  encoding := Function.injective_id
  rules _ := Function.bijective_id
  slots _ _ := Function.bijective_id

end Morphisms

/-! ## Controls -/

namespace Controls

/-- Formulas: atoms and implication. -/
inductive F where
  | atom (n : ℕ)
  | imp (a b : F)
  deriving DecidableEq

/-- Implication introduction and elimination, with their formulas. -/
inductive ImpR where
  | intro (a b : F)
  | elim (a b : F)

/-- The conclusion of a rule. -/
def ImpR.concl : ImpR → F
  | .intro a b => .imp a b
  | .elim _ b => b

/-- The premise slots: one for introduction, two for elimination. -/
def ImpR.Slot : ImpR → Type
  | .intro _ _ => Unit
  | .elim _ _ => Bool

/-- Introduction asks for the consequent; elimination for the implication and its antecedent. -/
def ImpR.premise : (r : ImpR) → r.Slot → F
  | .intro _ b, _ => b
  | .elim a b, true => .imp a b
  | .elim a _, false => a

/-- Introduction assumes the antecedent in its premise. -/
def ImpR.binds : (r : ImpR) → r.Slot → List F
  | .intro a _, _ => [a]
  | .elim _ _, _ => []

/-- Minimal implicational logic as a hypothetical signature. -/
abbrev imp : HSignature.{0, 0, 0} F where
  Rule f := {r : ImpR // r.concl = f}
  Slot r := r.1.Slot
  premise r s := r.1.premise s
  binds r s := r.1.binds s

def A : F := .atom 0
def B : F := .atom 1

/-- `⊢ A → A`: discharge `A` and use it. -/
def identity : imp.Deriv [] (.imp A A) :=
  Deriv.node ⟨.intro A A, rfl⟩ fun _ => Deriv.hyp Var.here

/-- `⊢ A → (A → A)` using the outer hypothesis. -/
def outer : imp.Deriv [] (.imp A (.imp A A)) :=
  Deriv.node ⟨.intro A (.imp A A), rfl⟩ fun _ =>
    Deriv.node ⟨.intro A A, rfl⟩ fun _ => Deriv.hyp (Var.there Var.here)

/-- The same judgment using the inner hypothesis. -/
def inner : imp.Deriv [] (.imp A (.imp A A)) :=
  Deriv.node ⟨.intro A (.imp A A), rfl⟩ fun _ =>
    Deriv.node ⟨.intro A A, rfl⟩ fun _ => Deriv.hyp Var.here

/-- **Hypotheses by position**: the two derivations differ although both use an `A`. -/
theorem outer_ne_inner : outer ≠ inner := by
  intro h
  have h1 := congrFun (eq_of_heq (Deriv.node.inj h).2) ()
  have h2 := congrFun (eq_of_heq (Deriv.node.inj h1).2) ()
  cases Deriv.hyp.inj h2

/-- The generated derivations keep the two hypotheses apart as well: one judgment in context,
two derivations. -/
theorem flat_outer_ne_inner : outer.toFlat ≠ inner.toFlat :=
  fun h => outer_ne_inner ((derivEquiv _ _).injective h)

/-- `A → A` is provable from no hypotheses in the judgment signature. -/
theorem identity_provable : imp.flat.Provable ([], .imp A A) :=
  ⟨identity.toFlat⟩

/-- The truth value of a formula when every atom is false. -/
def F.value : F → Bool
  | .atom _ => false
  | .imp a b => !a.value || b.value

/-- **Soundness for the valuation**, by induction over provability in the judgment signature: a
provable judgment in context is true whenever its hypotheses are. -/
theorem value_sound {p : List F × F} (h : imp.flat.Provable p) :
    (∀ a ∈ p.1, a.value = true) → p.2.value = true := by
  refine JudgmentDerivation.Signature.Provable.induction imp.flat
    (motive := fun p : List F × F => (∀ a ∈ p.1, a.value = true) → p.2.value = true) ?_ h
  rintro p (x | ⟨r, concl⟩) ih hyps
  · exact hyps _ x.mem
  · rw [← concl]
    cases r with
    | intro a b =>
        change (!a.value || b.value) = true
        cases ha : a.value
        · rfl
        · have hb : b.value = true := ih () fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ha
            · exact hyps c hc
          rw [hb, Bool.or_true]
    | elim a b =>
        have himp : (!a.value || b.value) = true := ih true hyps
        have ha : a.value = true := ih false hyps
        rw [ha] at himp
        exact himp

/-- **`A` is not provable from no hypotheses**: the valuation refutes it. -/
theorem atom_unprovable : ¬ imp.flat.Provable ([], A) :=
  fun h => Bool.false_ne_true (value_sound h fun _ mem => nomatch mem)

/-- From the hypotheses `A → B` and `A`, `B`. -/
def modusPonens : imp.Deriv [.imp A B, A] B :=
  Deriv.node ⟨.elim A B, rfl⟩ fun s => match s with
    | true => Deriv.hyp Var.here
    | false => Deriv.hyp (Var.there Var.here)

/-- From the hypothesis `B`, `A → B`. -/
def constB : imp.Deriv [B] (.imp A B) :=
  Deriv.node ⟨.intro A B, rfl⟩ fun _ => Deriv.hyp (Var.there Var.here)

/-- The substitution of `modusPonens` for the hypothesis `B`. -/
def useMP : {k : F} → Var [B] k → imp.Deriv [.imp A B, A] k
  | _, .here => modusPonens

/-- **Cut**: the substituted derivation is weakened under the discharged `A`. -/
theorem cut_example :
    constB.subst useMP = (Deriv.node ⟨.intro A B, rfl⟩ fun _ => modusPonens.rename Var.there :
      imp.Deriv [.imp A B, A] (.imp A B)) :=
  rfl

/-- The slots of a framework with one more rule. -/
def plusSlot {f : F} : {r : ImpR // r.concl = f} ⊕ Unit → Type
  | .inl r => r.1.Slot
  | .inr _ => Empty

/-- A framework with one more rule: a premise-free rule at every formula. -/
abbrev impPlus : HSignature.{0, 0, 0} F where
  Rule f := {r : ImpR // r.concl = f} ⊕ Unit
  Slot r := plusSlot r
  premise r s := match r, s with
    | .inl r, s => r.1.premise s
    | .inr _, e => e.elim
  binds r s := match r, s with
    | .inl r, s => r.1.binds s
    | .inr _, e => e.elim

/-- The inclusion of the logic into the framework with one more rule. -/
def intoPlus : Morphism imp impPlus _root_.id where
  rule r := .inl r
  slot _ y := y
  premise_eq _ _ := rfl
  binds_eq _ _ := (List.map_id _).symm

/-- **The extra rule's derivation has no preimage**: adequacy fails when the framework has more
rules at an encoded judgment. -/
theorem intoPlus_not_onto :
    ¬ ∃ d : imp.Deriv [] A,
      intoPlus.map encVar d = (Deriv.node (Sum.inr ()) (fun e => e.elim) : impPlus.Deriv [] A) := by
  rintro ⟨d, hd⟩
  cases d with
  | hyp x => exact nomatch x
  | node r ch =>
      have := (Deriv.node.inj hd).1
      cases this

/-- The identity is adequate, so derivations from every context correspond. -/
noncomputable example : imp.Deriv [A] A ≃ imp.Deriv ([A].map _root_.id) A :=
  (Morphism.id imp).equiv (Morphism.id_adequate imp) [A] A

/-- Framework judgments `truth A`, as LF's `true : o → type`. -/
inductive Truth where
  | truth (f : F)

/-- The framework: one rule per object rule, at the judgments `truth A`. -/
abbrev framework : HSignature.{0, 0, 0} Truth where
  Rule t := match t with
    | .truth f => {r : ImpR // r.concl = f}
  Slot {t} r := match t, r with
    | .truth _, r => r.1.Slot
  premise {t} r s := match t, r, s with
    | .truth _, r, s => .truth (r.1.premise s)
  binds {t} r s := match t, r, s with
    | .truth _, r, s => (r.1.binds s).map Truth.truth

/-- The encoding of the logic in the framework: `A` becomes `truth A`. -/
def encodeTruth : Morphism imp framework Truth.truth where
  rule r := r
  slot _ y := y
  premise_eq _ _ := rfl
  binds_eq _ _ := rfl

theorem encodeTruth_adequate : encodeTruth.Adequate where
  encoding := fun _ _ h => by cases h; rfl
  rules _ := Function.bijective_id
  slots _ _ := Function.bijective_id

/-- **Adequacy natural in contexts for a genuine encoding**: derivations of `A` from hypotheses
`Γ` correspond to framework derivations of `truth A` from `truth Γ`. -/
noncomputable def truthEquiv (Γ : List F) (f : F) :
    imp.Deriv Γ f ≃ framework.Deriv (Γ.map Truth.truth) (.truth f) :=
  encodeTruth.equiv encodeTruth_adequate Γ f

end Controls

end HSignature

end Mettapedia.Logic.TierZero.Certification
