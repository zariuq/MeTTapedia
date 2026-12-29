module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldViews
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodTransport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A container argument can itself mention the new family

Reading List (Tree α) under the binder for Tree must use that binder.
Only the earlier name List can be looked up independently. The same
argument works inside an application, a projection or a telescope.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace ContainerExpressions

open Mettapedia.Languages.Lean
open Spec.Expr (instL appN instL_appN)
open AppliedFamily (field appAt)
open UnseenValues (head const)
open ContainerInstance (applyArgs)
open FieldIndices (Scope)
open ScopedConstructors (Owners liftOwners)
open RecursorViews (Views Related)
open MotiveTable (ArgsIn)
open FieldViews (OwnersAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}

/-- An owner denotes a family *at its parameters*. It can occur
under binders, which shift the arguments of that family. -/
inductive Spells (d : InductDecl) (hidden : List Lean.Name) :
    {Γ : List (Ty H V)} → Scope B Γ → Owners Γ → Nat → Spec.Expr → T B Γ expr → Prop
  | outside {Γ : List (Ty H V)} {src : Scope B Γ} {ns : Owners Γ} {k : Nat}
      {e : Spec.Expr} {t : T B Γ expr} :
      e.mentions hidden = false → src.write e = some t → Spells d hidden src ns k e t
  | member {Γ : List (Ty H V)} {src : Scope B Γ} {ns : Owners Γ} {k j : Nat}
      {x : Var Γ expr} :
      ns[j]? = some x → Spells d hidden src ns k ((d.typeApp j 0 []).liftN k) (.var x)
  | app {Γ : List (Ty H V)} {src : Scope B Γ} {ns : Owners Γ} {k : Nat}
      {f a : Spec.Expr} {g v : T B Γ expr} :
      Spells d hidden src ns k f g → Spells d hidden src ns k a v →
      Spells d hidden src ns k (.app f a) (appAt noSorts g v)
  | lam {Γ : List (Ty H V)} {src : Scope B Γ} {ns : Owners Γ} {k : Nat}
      {a b : Spec.Expr} {v : T B Γ expr} {w : T B (expr :: Γ) expr} :
      Spells d hidden src ns k a v →
      Spells d hidden src.push (liftOwners ns) (k+1) b w →
      Spells d hidden src ns k (.lam a b) (Scope.lam v w)
  | pi {Γ : List (Ty H V)} {src : Scope B Γ} {ns : Owners Γ} {k : Nat}
      {a b : Spec.Expr} {v : T B Γ expr} {w : T B (expr :: Γ) expr} :
      Spells d hidden src ns k a v →
      Spells d hidden src.push (liftOwners ns) (k+1) b w →
      Spells d hidden src ns k (.forallE a b) (field v w)
  | letE {Γ : List (Ty H V)} {src : Scope B Γ} {ns : Owners Γ} {k : Nat}
      {a u b : Spec.Expr} {v x : T B Γ expr} {w : T B (expr :: Γ) expr} :
      Spells d hidden src ns k a v → Spells d hidden src ns k u x →
      Spells d hidden src.push (liftOwners ns) (k+1) b w →
      Spells d hidden src ns k (.letE a u b) (Scope.bind v x w)
  | proj {Γ : List (Ty H V)} {src : Scope B Γ} {ns : Owners Γ} {k : Nat}
      {c : Lean.Name} {i : Nat} {e : Spec.Expr} {v : T B Γ expr} :
      Spells d hidden src ns k e v →
      Spells d hidden src ns k (.proj c i e) (Scope.project (src.recordAt c) i v)

variable {Γ Δ : List (Ty H V)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {base : Scope B Δ} {d : InductDecl}
    {hidden : List Lean.Name} {ps : ArgsIn B Δ} {j k : Nat} {x : Var Γ expr}
    {ns : Owners Γ} {e : Spec.Expr} {t : T B Γ expr}

theorem image (rel : Related d hidden θ src base) (known : OwnersAt d θ base ps k ns)
    (ok : Spells d hidden src ns k e t) :
    base.write (d.toRec e) = some (θ.read t) := by
  induction ok generalizing Δ with
  | outside free read => exact rel.right.image free read
  | member hit =>
    rw [InductDecl.toRec,Spec.Expr.instL_liftN]
    exact (known _ _ hit).applied
  | app _ _ ihf iha =>
    simp only [InductDecl.toRec] at *
    rw [instL,Scope.write,ihf rel known,iha rel known]
    rfl
  | lam _ _ iha ihb | pi _ _ iha ihb =>
    simp only [InductDecl.toRec] at *
    rw [instL,Scope.write,iha rel known,ihb rel.push known.push]
    rfl
  | letE _ _ _ iha ihv ihb =>
    simp only [InductDecl.toRec] at *
    rw [instL,Scope.write,iha rel known,ihv rel known,ihb rel.push known.push]
    rfl
  | @proj _ src _ _ c i _ v _ ih =>
    simp only [InductDecl.toRec] at *
    rw [instL,Scope.write,ih rel known]
    have same := RecursorSubstitution.projected θ.right (src.recordAt c).1 (src.recordAt c).2 i v
    rw [rel.right.record] at same
    exact congrArg some same.symm


variable {args : List Spec.Expr} {vs : ArgsIn B Γ} {C : Container} {n : Lean.Name}
    {us : List VLevel} {c : Spec.Constructor} {live : Scope B Δ}

theorem spine (root : Spells d hidden src ns k e t)
    (xs : List.Forall₂ (Spells d hidden src ns k) args vs) :
    Spells d hidden src ns k (appN e args) (applyArgs t vs) := by
  induction xs generalizing e t with
  | nil => exact root
  | cons h _ ih => exact ih (.app root h)

theorem prior (free : n ∉ hidden) :
    Spells d hidden src ns k (.const n us) (const (src.constantAt n us)) := by
  refine .outside ?_ rfl
  change hidden.any (nameEqB · n) = false
  rw [List.any_eq_false]
  intro y seen same
  have eq : y = n := nameEqB_iff.mp same
  exact free (eq ▸ seen)

noncomputable def instanceAt (src : Scope B Γ) (C : Container) (n : Lean.Name) (vs : ArgsIn B Γ) :=
  applyArgs (const (src.constantAt n C.levels)) vs

/-- The expected type head and each copied constructor head use
the same instances of the levels and parameters. -/
theorem subject (rel : Related d hidden θ src base) (known : OwnersAt d θ base ps 0 ns)
    (origin : d.containerOf j = some C) (free : C.name ∉ hidden)
    (values : List.Forall₂ (Spells d hidden src ns 0) C.args vs) :
    base.write (RecursorProducts.base d j) = some (θ.read (instanceAt src C C.name vs)) := by
  apply image rel known
  simp only [InductDecl.typeApp,origin,List.append_nil,Spec.Expr.liftN_zero]
  rw [show C.args.map (fun x => x) = C.args from List.map_id _]
  exact spine (prior free) values

theorem constructor (rel : Related d hidden θ src base) (known : OwnersAt d θ base ps 0 ns)
    (gap : ScopeShift.Gap base live d.ntypes 0) (origin : d.containerOf j = some C)
    (free : c.name ∉ hidden) (values : List.Forall₂ (Spells d hidden src ns 0) C.args vs) :
    live.write (FieldPrefix.constructor d j c d.ntypes 0) =
      some (θ.read (instanceAt src C c.name vs)) := by
  have move := MethodTransport.constructor_gap (j := j) (decl := d) (block := 0) (c := c) gap
  rw [Nat.zero_add] at move
  rw [move,FieldPrefix.constructor]
  apply image rel known
  simp only [InductDecl.ctorApp,origin,Nat.zero_add,Spec.Expr.bvarsFrom_zero,List.append_nil,
    Spec.Expr.liftN_zero]
  rw [show C.args.map (fun x => x) = C.args from List.map_id _]
  exact spine (prior free) values

end ContainerExpressions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
