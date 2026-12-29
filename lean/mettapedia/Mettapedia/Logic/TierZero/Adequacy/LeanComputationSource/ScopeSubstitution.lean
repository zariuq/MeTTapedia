module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeShift
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Substitution under the expression reader

The two contexts can differ. The action on a variable is supplied by
the caller. Reaching a binder lifts that action, retaining its variable.
Applications, dependent products, lets and projections transport the
readings of their immediate terms. This applies both to opening a term
binder and to the parameter changes used to build recursors.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

open CodedDerivations
open scoped UnseenValues
open ParametricSource (ParameterTerms)
open FamilyIndices (R move outside)

namespace ContainerInstance

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

/-- The contexts of occurrences that are all beneath a binder.
An explicit dependency fixes the argument even when uses of the same
unknown have different local scopes. -/
def beneath {selection : List (Scheme H ParametricDecode.Rule)}
    (names : List (String × List (Ty H (Parameter []))))
    (env : ParametricSource.Environment (withRules logicText selection) (Parameter [])) :
    ParametricSource.Environment (withRules logicText selection) (Parameter []) :=
  { env with captures := env.context.map fun (entry : String × Ty H (Parameter [])) =>
      let binders := (names.lookup entry.1).getD []
      (entry.1, ⟨binders,binders,List.suffix_rfl⟩) }

abbrev substitute {a b : Ty H V} (body : T B (a :: Γ) b) (x : T B Γ a) : T B Γ b :=
  inst (S := ParametricSource.ParameterTerms Terms B) body x

abbrev shift (s : Ty H V) {b : Ty H V} (t : T B Γ b) : T B (s :: Γ) b :=
  weaken (S := ParametricSource.ParameterTerms Terms B) t

end
end ContainerInstance

namespace RecursorSubstitution

open ContainerInstance (substitute)
variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ Ω : List (Ty H V)} {s t : Ty H V}

abbrev Map (B : Frame (Constructor.signature Terms V)) (Γ Δ : List (Ty H V)) :=
  Sub (ParameterTerms Terms B) Γ Δ

noncomputable section

def apply (σ : Map B Γ Δ) (x : T B Γ s) : T B Δ s :=
  Mettapedia.OSLF.Binding.bind σ x

def insert (σ : Map B Γ Δ) (x : T B Δ expr) : Map B (expr :: Γ) Δ
  | _, .zero => x
  | _, .succ v => σ _ v

def renameTo (σ : Map B Γ Δ) (ρ : R B Δ Ω) : Map B Γ Ω :=
  fun _ v => rename ρ (σ _ v)

def push (σ : Map B Γ Δ) : Map B (expr :: Γ) (expr :: Δ) :=
  liftSub σ [expr]

end

theorem under_apply (σ : Map B Γ Δ) (a : T B Γ s) :
    apply (push σ) (under a) = under (apply σ a) := by
  unfold apply under weaken
  rw [bind_rename,rename_bind]
  rfl

theorem inserted (σ : Map B Γ Δ) (x : T B Δ expr) (a : T B Γ s) :
    apply (insert σ x) (under a) = apply σ a := by
  unfold apply under weaken
  rw [bind_rename]
  rfl

theorem moved (σ : Map B Γ Δ) (ρ : R B Δ Ω) (a : T B Γ s) :
    apply (renameTo σ ρ) a = rename ρ (apply σ a) :=
  (rename_bind _ _ _).symm

theorem instantiate (σ : Map B Γ Δ) (a : T B (expr :: Γ) s) (x : T B Δ expr) :
    substitute (apply (push σ) a) x = apply (insert σ x) a := by
  unfold substitute inst apply
  rw [bind_comp]
  refine congrArg (fun r => Mettapedia.OSLF.Binding.bind r a) ?_
  funext u v
  cases v with
  | zero => rfl
  | succ v => exact inst_weaken (σ _ v) x

theorem position (σ : Map B Γ Δ) (i : Nat) :
    apply σ (Scope.position i) = Scope.position i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg ConstructorLookup.following ih

theorem projected (σ : Map B Γ Δ) (x : T B Γ Articles.name) (i : T B Γ ConstructorLookup.pos)
    (n : Nat) (a : T B Γ expr) :
    apply σ (Scope.project (x,i) n a) = Scope.project (apply σ x,apply σ i) n (apply σ a) := by
  exact congrArg (fun j => (show T B Δ expr from
    .op (.inl ⟨.declared ⟨.inl (operation% "Field"),noSorts⟩,rfl⟩)
      (.cons (apply σ x) (.cons (apply σ i) (.cons j (.cons (apply σ a) .nil))))))
    (position σ n)

end RecursorSubstitution

namespace ScopeSubstitution

open RecursorSubstitution (Map apply projected under_apply)
open ContainerInstance (substitute)
variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ : List (Ty H V)} {src : Scope B Γ} {dst : Scope B Δ}
    {σ : Map B Γ Δ} {a a' b b' t t' v : Spec.Expr} {k : Nat}

def Carries (σ : Map B Γ Δ) (src : Scope B Γ) (dst : Scope B Δ) (a b : Spec.Expr) :=
  (src.write a).map (fun x => RecursorSubstitution.apply σ x) = dst.write b

theorem Carries.app (f : Carries σ src dst a a') (x : Carries σ src dst b b') :
    Carries σ src dst (.app a b) (.app a' b') := by
  unfold Carries at *
  rw [Scope.write, Scope.write, ← f, ← x]
  cases src.write a <;> cases src.write b <;> rfl

theorem Carries.lam (dom : Carries σ src dst a a')
    (body : Carries (RecursorSubstitution.push σ) src.push dst.push b b') :
    Carries σ src dst (.lam a b) (.lam a' b') := by
  unfold Carries at *
  rw [Scope.write, Scope.write, ← dom, ← body]
  cases src.write a <;> cases src.push.write b <;> rfl

theorem Carries.prod (dom : Carries σ src dst a a')
    (body : Carries (RecursorSubstitution.push σ) src.push dst.push b b') :
    Carries σ src dst (.forallE a b) (.forallE a' b') := by
  unfold Carries at *
  rw [Scope.write, Scope.write, ← dom, ← body]
  cases src.write a <;> cases src.push.write b <;> rfl

theorem Carries.letE (dom : Carries σ src dst a a') (value : Carries σ src dst t t')
    (body : Carries (RecursorSubstitution.push σ) src.push dst.push b b') :
    Carries σ src dst (.letE a t b) (.letE a' t' b') := by
  unfold Carries at *
  rw [Scope.write, Scope.write, ← dom, ← value, ← body]
  cases src.write a <;> cases src.write t <;> cases src.push.write b <;> rfl

theorem Carries.proj (x : Carries σ src dst a a') {c : Lean.Name} (i : Nat)
    (same : (apply σ (src.recordAt c).1, apply σ (src.recordAt c).2) = dst.recordAt c) :
    Carries σ src dst (.proj c i a) (.proj c i a') := by
  unfold Carries at *
  rw [Scope.write, Scope.write, ← x]
  cases src.write a with
  | none => rfl
  | some t =>
    have h := projected σ (src.recordAt c).1 (src.recordAt c).2 i t
    rw [same] at h
    exact congrArg some h

/-- At the substituted variable the target may have a compound term.
Earlier binders are left fixed and outer variables move down one. -/
structure Opens (σ : Map B Γ Δ) (src : Scope B Γ) (dst : Scope B Δ) (v : Spec.Expr) (k : Nat) : Prop where
  localAt : ∀ i, (src.localAt i).map (fun x => apply σ x) = dst.write ((Spec.Expr.bvar i).inst v k)
  levelAt : ∀ u, apply σ (src.universeAt u) = dst.universeAt u
  constant : ∀ c us, apply σ (src.constantAt c us) = dst.constantAt c us
  record : ∀ c, (apply σ (src.recordAt c).1, apply σ (src.recordAt c).2) = dst.recordAt c
  literal : ∀ l, apply σ (src.literalAt l) = dst.literalAt l

theorem Opens.lift (ok : Opens σ src dst v k) :
    Opens (RecursorSubstitution.push σ) src.push dst.push v (k+1) where
  localAt := by
    intro i
    cases i with
    | zero =>
      rw [Spec.Expr.inst_bvar_lt (Nat.zero_lt_succ k)]
      rfl
    | succ i =>
      have next : (Spec.Expr.bvar (i+1)).inst v (k+1) = ((Spec.Expr.bvar i).inst v k).liftN 1 :=
        by rw [Spec.Expr.liftN_inst_lo _ _ _ _ _ (Nat.zero_le k), Spec.Expr.liftN_bvar,
          ite_eq_right (Nat.not_lt_zero i)]
      rw [next, ScopeShift.push_write, ← ok.localAt]
      simp only [Scope.push, Option.map_map, Function.comp_def, under_apply]
  levelAt := by intro u; simp only [Scope.push, under_apply, ok.levelAt]
  constant := by intro c us; simp only [Scope.push, under_apply, ok.constant]
  record := by intro c; simp only [Scope.push, under_apply, ← ok.record c]
  literal := by intro l; simp only [Scope.push, under_apply, ok.literal]

theorem Opens.carries (ok : Opens σ src dst v k) (e : Spec.Expr) :
    Carries σ src dst e (e.inst v k) := by
  induction e generalizing Γ Δ k with
  | bvar i => exact ok.localAt i
  | sort l =>
    change some (UnseenValues.sortAt noSorts (apply σ (src.universeAt l))) = _
    rw [ok.levelAt]; rfl
  | const c us =>
    change some (UnseenValues.const (apply σ (src.constantAt c us))) = _
    rw [ok.constant]; rfl
  | lit l =>
    change some (Scope.literal (apply σ (src.literalAt l))) = _
    rw [ok.literal]; rfl
  | app _ _ f x => exact (f ok).app (x ok)
  | lam _ _ a b => exact (a ok).lam (b ok.lift)
  | forallE _ _ a b => exact (a ok).prod (b ok.lift)
  | letE _ _ _ a t b => exact (a ok).letE (t ok) (b ok.lift)
  | proj c i _ x => exact (x ok).proj i (ok.record c)


theorem binder {w : T B Δ expr} (written : dst.write v = some w) :
    Opens (extend (S := ParametricSource.ParameterTerms Terms B) w) dst.push dst v 0 where
  localAt := by
    intro i
    cases i with
    | zero =>
      rw [Spec.Expr.inst_bvar_self, Spec.Expr.liftN_zero, written]
      rfl
    | succ i =>
      rw [Spec.Expr.inst_bvar_succ, Scope.write]
      change ((dst.localAt i).map under).map _ = _
      cases dst.localAt i with
      | none => rfl
      | some x => exact congrArg some (inst_weaken (S := ParametricSource.ParameterTerms Terms B) x w)
  levelAt := fun _ => inst_weaken (S := ParametricSource.ParameterTerms Terms B) _ w
  constant := fun _ _ => inst_weaken (S := ParametricSource.ParameterTerms Terms B) _ w
  record := fun _ => congrArg₂ Prod.mk
    (inst_weaken (S := ParametricSource.ParameterTerms Terms B) _ w)
    (inst_weaken (S := ParametricSource.ParameterTerms Terms B) _ w)
  literal := fun _ => inst_weaken (S := ParametricSource.ParameterTerms Terms B) _ w

/-- Substitution commutes with the actual higher-order reading.
In particular, an out-of-scope occurrence stays out of scope. -/
theorem opening (body : Spec.Expr) {w : T B Δ expr} (written : dst.write v = some w) :
    dst.write (body.inst v) = (dst.push.write body).map (fun c => substitute c w) :=
  ((binder written).carries body).symm

theorem plug {body : Spec.Expr} {c : T B (expr :: Δ) expr} {w : T B Δ expr}
    (read : dst.push.write body = some c) (written : dst.write v = some w) :
    dst.write (body.inst v) = some (substitute c w) := by
  rw [opening body written, read]
  rfl


/-- The body mentions its argument at two depths. Opening it does
not capture the argument at the inner lambda. -/
theorem avoids_capture (env : Scope B Γ) :
    let a := Spec.Expr.bvar 1
    let body := Spec.Expr.lam (.bvar 0) (.app (.bvar 1) (.bvar 0))
    let safe := Spec.Expr.lam a (.app (.bvar 2) (.bvar 0))
    let caught := Spec.Expr.lam a (.app (.bvar 1) (.bvar 0))
    env.push.push.write (body.inst a) = env.push.push.write safe ∧
      env.push.push.write (body.inst a) ≠ env.push.push.write caught := by
  intro a body safe caught
  have value : env.push.push.write a = some (.var (.succ .zero)) := rfl
  rw [opening body value]
  exact ⟨rfl, by intro bad; cases bad⟩

theorem missing {i : Nat} (absent : dst.localAt i = none) {w : T B Δ expr}
    (given : dst.write v = some w) :
    dst.write ((Spec.Expr.bvar (i+1)).inst v) = none := by
  rw [opening _ given, Scope.write]
  simp only [Scope.push, absent, Option.map_none]

end ScopeSubstitution

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
