module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Supplying parameters and families in a recursor

A parameter extends both scopes by one ordinary variable. A family
variable is replaced by a term. The new variable of the result is
then available for a motive. Both actions preserve the readings of
the external names and of the earlier parameters.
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

namespace RecursorSubstitution

open Elimination (under)
open ContainerInstance (shift substitute)
open UnseenValues (head)
open FamilyIndices (R move outside)
open FieldIndices (Scope)
open ParametricSource (ParameterTerms)
open Mettapedia.Languages.Lean
open Spec.Expr (instL mentions)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ Ω : List (Ty H V)} {s t : Ty H V}

/-- Only names available before the block opens are transported
as external constants. Local families have separate images. -/
structure Transfer (d : InductDecl) (hidden : List Lean.Name) (σ : Map B Γ Δ)
    (src : Scope B Γ) (dst : Scope B Δ) : Prop where
  localAt : ∀ i, (src.localAt i).map (fun x => apply σ x) = dst.localAt i
  levelAt : ∀ u, apply σ (src.universeAt u) = dst.universeAt (u.inst d.blockLevels)
  constant : ∀ c us, hidden.any (Spec.nameEqB · c) = false →
    apply σ (src.constantAt c us) = dst.constantAt c (us.map (VLevel.inst d.blockLevels))
  record : ∀ c, (apply σ (src.recordAt c).1,apply σ (src.recordAt c).2) = dst.recordAt c
  literal : ∀ l, apply σ (src.literalAt l) = dst.literalAt l

variable {d : InductDecl} {hidden : List Lean.Name} {σ : Map B Γ Δ}
    {src : Scope B Γ} {dst : Scope B Δ}

theorem Transfer.push (ok : Transfer d hidden σ src dst) :
    Transfer d hidden (RecursorSubstitution.push σ) src.push dst.push where
  localAt := by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Scope.push,← ok.localAt,Option.map_map,Function.comp_def,under_apply]
  levelAt := by intro u; simp only [Scope.push,under_apply,ok.levelAt]
  constant := by intro c us legal; simp only [Scope.push,under_apply,ok.constant c us legal]
  record := by
    intro c
    simp only [Scope.push,under_apply,← ok.record c]
  literal := by intro l; simp only [Scope.push,under_apply,ok.literal]

theorem Transfer.insert (ok : Transfer d hidden σ src dst) (x : T B Δ expr) :
    Transfer d hidden (RecursorSubstitution.insert σ x) (outside src) dst where
  localAt := by
    intro i
    change ((src.localAt i).map under).map _ = _
    simp only [Option.map_map,Function.comp_def,inserted,ok.localAt]
  levelAt := by
    intro u
    exact (inserted σ x _).trans (ok.levelAt u)
  constant := by
    intro c us allowed
    exact (inserted σ x _).trans (ok.constant c us allowed)
  record := by
    intro c
    change (apply (RecursorSubstitution.insert σ x) (under _),
      apply (RecursorSubstitution.insert σ x) (under _)) = _
    rw [inserted,inserted,ok.record]
  literal := by
    intro l
    exact (inserted σ x _).trans (ok.literal l)

theorem Transfer.rename (ok : Transfer d hidden σ src dst) (ρ : R B Δ Ω) :
    Transfer d hidden (renameTo σ ρ) src (move ρ dst) where
  localAt := by
    intro i
    simp only [move,← ok.localAt,Option.map_map,Function.comp_def,moved]
  levelAt := by intro u; rw [moved,ok.levelAt]; rfl
  constant := by intro c us legal; rw [moved,ok.constant c us legal]; rfl
  record := by
    intro c
    simp only [move,moved,← ok.record c]
  literal := by intro l; rw [moved,ok.literal]; rfl

/-- External data may include binders, private lets and projections.
A missing local stays missing. The name filter is applied only to
constants. Projections identify their owners separately. -/
theorem Transfer.write (ok : Transfer d hidden σ src dst) {e : Spec.Expr}
    (free : e.mentions hidden = false) :
    (src.write e).map (fun x => RecursorSubstitution.apply σ x) = dst.write (d.toRec e) := by
  unfold InductDecl.toRec
  change ScopeSubstitution.Carries σ src dst e (e.instL d.blockLevels)
  induction e generalizing Γ Δ with
  | bvar i => exact ok.localAt i
  | lit l =>
    change some (Scope.literal (RecursorSubstitution.apply σ (src.literalAt l))) = _
    rw [ok.literal]; rfl
  | const c us =>
    change some (UnseenValues.const (RecursorSubstitution.apply σ (src.constantAt c us))) = _
    rw [ok.constant c us free]; rfl
  | sort u =>
    change some (UnseenValues.sortAt noSorts (RecursorSubstitution.apply σ (src.universeAt u))) = _
    rw [ok.levelAt]; rfl
  | app _ _ f a =>
    simp only [mentions, Bool.or_eq_false_iff] at free
    exact (f ok free.1).app (a ok free.2)
  | lam _ _ a b =>
    simp only [mentions, Bool.or_eq_false_iff] at free
    exact (a ok free.1).lam (b ok.push free.2)
  | forallE _ _ a b =>
    simp only [mentions, Bool.or_eq_false_iff] at free
    exact (a ok free.1).prod (b ok.push free.2)
  | letE _ _ _ a v b =>
    simp only [mentions, Bool.or_eq_false_iff] at free
    exact (a ok free.1.1).letE (v ok free.1.2) (b ok.push free.2)
  | proj c i _ x => exact (x ok free).proj i (ok.record c)

theorem Transfer.image (ok : Transfer d hidden σ src dst) {e : Spec.Expr}
    (free : e.mentions hidden = false) {a : T B Γ expr} (written : src.write e = some a) :
    dst.write (d.toRec e) = some (RecursorSubstitution.apply σ a) := by
  rw [← ok.write free,written]
  rfl

theorem Transfer.arguments (ok : Transfer d hidden σ src dst) {xs : List Spec.Expr}
    (free : ∀ x ∈ xs, x.mentions hidden = false) {vs : List (T B Γ expr)}
    (written : ScopedConstructors.arguments src xs = some vs) :
    ScopedConstructors.arguments dst (xs.map d.toRec) =
      some (vs.map (fun x => RecursorSubstitution.apply σ x)) := by
  induction xs generalizing vs with
  | nil =>
    cases written
    rfl
  | cons x xs ih =>
    rw [ScopedConstructors.arguments] at written
    cases read : src.write x <;> simp [read] at written
    cases more : ScopedConstructors.arguments src xs <;> simp [more] at written
    subst vs
    rw [List.map_cons,ScopedConstructors.arguments,ok.image (free _ List.mem_cons_self) read,
      ih (fun y h => free y (List.mem_cons_of_mem _ h)) more]
    rfl

end RecursorSubstitution
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
