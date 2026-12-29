module

public import Mettapedia.Languages.Lean.Spec.Versions.DependentSpine

/-!
# Changing a demanded subterm in a dependent application

A demand can occur in both operands of an application or in the body
of a function. The domain of the function stays fixed. A plan records
which occurrences are used and the types along these paths, before
the answer to the demand is known. A single answer can fill more than
one occurrence at different binder depths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.DemandImage

open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)

/-- The highest matching occurrence wins. A replacement is not
traversed again, including when it mentions the original subterm. -/
def image (x y : Expr) (e : Expr) : Expr :=
  if e = x then y else
    match e with
    | .app f a => .app (image x y f) (image x y a)
    | .lam A b => .lam A (image x.lift y.lift b)
    | _ => e

def uses (x e : Expr) : Bool :=
  if e = x then true else
    match e with
    | .app f a => uses x f || uses x a
    | .lam _ b => uses x.lift b
    | _ => false

/-- A plan contains no replacement and no judgment about a proposed
image. Its application rule uses the original argument in the result
type, as does typed conversion. -/
inductive Plan (t : Theory) (U : Nat) (s : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Expr → Expr → Prop where
  | focus {Γ x D} : Plan t U s Γ x D x D
  | keep {Γ x D e A} : uses x e = false → Derives t U s Γ e e A → Plan t U s Γ x D e A
  | app {Γ x D f a A B} : Expr.app f a ≠ x →
      Plan t U s Γ x D f (.forallE A B) → Plan t U s Γ x D a A →
      Plan t U s Γ x D (.app f a) (B.inst a)
  | lam {Γ x D A b B u} : Expr.lam A b ≠ x →
      Derives t U s Γ A A (.sort u) →
      Plan t U s (.cdecl A :: Γ) x.lift D.lift b B →
      Plan t U s Γ x D (.lam A b) (.forallE A B)
  | cast {Γ x D e A B u} : Derives t U s Γ A B (.sort u) →
      Plan t U s Γ x D e A → Plan t U s Γ x D e B

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y e f a b D T A B : Expr}

theorem untouched (miss : uses x e = false) : image x y e = e := by
  induction e generalizing x y with
  | app f a ihf iha =>
    rw [uses.eq_def] at miss
    rw [image.eq_def]
    split <;> rename_i eq
    · simp [eq] at miss
    rw [ite_eq_right eq,Bool.or_eq_false_iff] at miss
    simp only [ihf miss.1,iha miss.2]
  | lam A b _ ih =>
    rw [uses.eq_def] at miss
    rw [image.eq_def]
    split <;> rename_i eq
    · simp [eq] at miss
    rw [ite_eq_right eq] at miss
    simp only [ih miss]
  | bvar | const | sort | forallE | letE | lit | proj =>
    rw [image.eq_def]
    split
    · subst x
      simp [uses] at miss
    · rfl

theorem Plan.apply (plan : Plan t U s Γ x D e T)
    (closed : EnvClosed t.visible t.equations) (checked : Derives t U s Γ x y D) :
    Derives t U s Γ e (image x y e) T := by
  induction plan generalizing y with
  | focus => rw [image.eq_def,ite_eq_left rfl]; exact checked
  | keep miss ty => rw [untouched miss]; exact ty
  | app ne _ _ fn arg =>
    rw [image.eq_def,ite_eq_right ne]
    exact .appDF (fn checked) (arg checked)
  | lam ne dom _ body =>
    rw [image.eq_def,ite_eq_right ne]
    exact .lamDF dom (body (checked.weak closed _))
  | cast eq _ ih => exact .defeqDF eq (ih checked)

/-- A positive answer to the new question suffices for the old one.
Conversely no established answer is lost. A search limit on either
representation carries no assertion of inequality. -/
theorem Plan.equivalent (plan : Plan t U s Γ x D e T)
    (closed : EnvClosed t.visible t.equations) (checked : Derives t U s Γ x y D) :
    Derives t U s Γ (image x y e) f T ↔ Derives t U s Γ e f T :=
  let step := plan.apply closed checked
  ⟨fun answer => .trans step answer,fun answer => .trans (.symm step) answer⟩

/-- A closed demand admits the same key and answer under each binder. -/
def fixed (x y e : Expr) : Expr :=
  if e = x then y else
    match e with
    | .app f a => .app (fixed x y f) (fixed x y a)
    | .lam A b => .lam A (fixed x y b)
    | _ => e

theorem closed_image (hx : x.ClosedN 0) (hy : y.ClosedN 0) (term : Expr) :
    fixed x y term = image x y term := by
  have lx : x.lift = x := hx.liftN_eq (Nat.le_refl 0)
  have ly : y.lift = y := hy.liftN_eq (Nat.le_refl 0)
  induction term with
  | app f a ihf iha => rw [fixed.eq_def,image.eq_def]; simp only [ihf,iha]
  | lam A b _ ih => rw [fixed.eq_def,image.eq_def]; simp only [lx,ly,ih]
  | bvar | const | sort | forallE | letE | lit | proj => rw [fixed.eq_def,image.eq_def]

theorem Plan.closed_equivalent (plan : Plan t U s Γ x D e T)
    (closed : EnvClosed t.visible t.equations) (checked : Derives t U s [] x y D) :
    Derives t U s Γ (fixed x y e) f T ↔ Derives t U s Γ e f T := by
  obtain ⟨hx,hy,hD⟩ := TypedDefEq.closedN closed (checked.forget (fun _ => closed)) trivial
  have here := checked.weakN closed (LiftCtx.zero Γ rfl)
  rw [List.append_nil,hx.liftN_eq (Nat.le_refl 0),hy.liftN_eq (Nat.le_refl 0),
    hD.liftN_eq (Nat.le_refl 0)] at here
  rw [closed_image hx hy]
  exact plan.equivalent closed here

namespace Controls

def prop := Expr.sort .zero
def identity := Expr.lam prop (.bvar 0)
def repeated := Expr.app (.lam prop (.bvar 1)) (.bvar 0)
def answer := Expr.app identity (.bvar 0)

theorem two_depths (closed : EnvClosed t.visible t.equations) :
    Derives t U s [.cdecl prop] repeated
      (.app (.lam prop (.app identity (.bvar 1))) answer) prop := by
  have p : Plan t U s [.cdecl prop] (.bvar 0) prop repeated prop :=
    .app (B := prop) (A := prop) (by nofun)
      (.lam (by nofun) (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) .focus) .focus
  have h : Derives t U s [.cdecl prop] (.bvar 0) answer prop :=
    .symm (.beta (A := prop) (B := prop) (.bvar (.zeroC (ty := prop))) (.bvar .zeroC))
  exact p.apply closed h

theorem capture :
    fixed (.bvar 0) answer repeated ≠ image (.bvar 0) answer repeated ∧
    image (.bvar 0) answer identity = identity ∧
    fixed (.bvar 0) answer identity ≠ identity := by decide +kernel

theorem fixed_domain :
    image prop (.sort (.succ .zero)) identity = identity := by decide +kernel

end Controls

end Mettapedia.Languages.Lean.Spec.Revision.DemandImage
