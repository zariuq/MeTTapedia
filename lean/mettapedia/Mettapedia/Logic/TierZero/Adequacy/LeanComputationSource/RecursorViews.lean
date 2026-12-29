module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorSubstitution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Two simultaneous readings of one family declaration

In one reading the family head is abstract. In the other the
head has been supplied. They agree on the external vocabulary.
Under a parameter, only the abstract reading needs an exchange.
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

namespace RecursorViews

open Elimination (under block)
open ContainerInstance (shift substitute)
open UnseenValues (head)
open FamilyIndices (R move outside)
open FieldIndices (Scope)
open ParametricSource (ParameterTerms)
open RecursionInstances (supply symbolic)
open Mettapedia.Languages.Lean
open Spec.Expr (instL mentions)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ Ω : List (Ty H V)} {s t : Ty H V}

structure Views (B : Frame (Constructor.signature Terms V)) (Γ Δ : List (Ty H V)) where
  left : RecursorSubstitution.Map B Γ (head :: Δ)
  right : RecursorSubstitution.Map B Γ Δ

noncomputable section

open RecursorSubstitution (renameTo)

def Views.inspect (θ : Views B Γ Δ) (a : T B Γ s) : T B (head :: Δ) s :=
  RecursorSubstitution.apply θ.left a

def Views.read (θ : Views B Γ Δ) (a : T B Γ s) : T B Δ s :=
  RecursorSubstitution.apply θ.right a

def Views.push (θ : Views B Γ Δ) : Views B (expr :: Γ) (expr :: Δ) :=
  ⟨renameTo (RecursorSubstitution.push θ.left) FamilyFormation.exchange,RecursorSubstitution.push θ.right⟩

def Views.former (θ : Views B Γ Δ) (f : T B (head :: Δ) expr) (a : T B Δ expr) :
    Views B (expr :: Γ) (expr :: Δ) :=
  ⟨renameTo (RecursorSubstitution.insert θ.left f) (liftRen (fun _ x => .succ x) [head]),
    renameTo (RecursorSubstitution.insert θ.right a) (fun _ x => .succ x)⟩

def across (env : Scope B Δ) : Scope B (head :: Δ) :=
  move (fun _ x => .succ x) env

def opening : Views B Γ (head :: Γ) :=
  ⟨fun _ x => .var (.succ (.succ x)),fun _ x => .var (.succ x)⟩

end

theorem initial_left (a : T B Γ s) :
    opening.inspect a = shift head (shift head a) := by
  unfold Views.inspect RecursorSubstitution.apply opening shift weaken
  rw [rename_comp]
  exact bind_var_eq_rename _ _

theorem initial_right (a : T B Γ s) :
    opening.read a = shift head a :=
  bind_var_eq_rename _ _

theorem combine (ρ : R B Γ Δ) (τ : R B Δ Ω) (env : Scope B Γ) :
    move τ (move ρ env) = move (fun _ x => τ _ (ρ _ x)) env := by
  unfold move
  simp only [Option.map_map,Function.comp_def,rename_comp]

theorem parameter_scope (env : Scope B Δ) :
    move FamilyFormation.exchange (across env).push = across env.push := by
  unfold across
  rw [← FamilyIndices.push,combine]
  refine congrArg (fun r => move r env.push) ?_
  funext u v
  cases v <;> rfl

theorem family_scope (env : Scope B Δ) :
    move (liftRen (fun _ x => .succ x) [head] : R B (head :: Δ) (head :: expr :: Δ)) (across env) = across (outside env) := by
  unfold across outside
  rw [combine,combine]
  rfl

variable {θ : Views B Γ Δ} {src : Scope B Γ} {dst : Scope B Δ}
    {d : InductDecl} {hidden : List Lean.Name}

open RecursorSubstitution (Transfer)

/-- The same external data in the two views. The left view keeps
one extra variable for the abstract family name. -/
structure Related (d : InductDecl) (hidden : List Lean.Name) (θ : Views B Γ Δ)
    (src : Scope B Γ) (dst : Scope B Δ) : Prop where
  left : Transfer d hidden θ.left src (across dst)
  right : Transfer d hidden θ.right src dst

theorem Related.push (ok : Related d hidden θ src dst) :
    Related d hidden θ.push src.push dst.push := by
  have move := ok.left.push.rename FamilyFormation.exchange
  rw [parameter_scope] at move
  exact ⟨move,ok.right.push⟩

theorem Related.former (ok : Related d hidden θ src dst)
    (f : T B (head :: Δ) expr) (a : T B Δ expr) :
    Related d hidden (θ.former f a) (outside src) (outside dst) := by
  have move := (ok.left.insert f).rename
    (liftRen (fun _ x => .succ x) [head] : R B (head :: Δ) (head :: expr :: Δ))
  rw [family_scope] at move
  exact ⟨move,(ok.right.insert a).rename (fun _ x => .succ x)⟩

theorem Related.external (ok : Related d hidden θ src dst) {e : Spec.Expr}
    (free : e.mentions hidden = false) {a : T B Γ expr} (written : src.write e = some a) :
    dst.write (d.toRec e) = some (θ.read a) ∧ θ.inspect a = shift head (θ.read a) := by
  have first := ok.left.image free written
  have second := ok.right.image free written
  refine ⟨second,?_⟩
  rw [across,FamilyIndices.natural,second,Option.map_some] at first
  exact (Option.some.inj first).symm

theorem older_left (θ : Views B Γ Δ) (a : T B Γ s) :
    θ.push.inspect (under a) = reopenUnder expr (θ.inspect a) := by
  unfold Views.inspect Views.push
  rw [RecursorSubstitution.moved,RecursorSubstitution.under_apply]
  exact swap_weaken _

theorem older_right (θ : Views B Γ Δ) (a : T B Γ s) :
    θ.push.read (under a) = under (θ.read a) :=
  RecursorSubstitution.under_apply _ _

theorem inspect_under (θ : Views B Γ Δ) (body : T B (expr :: Γ) s) :
    swapFirst (θ.push.inspect body) =
      RecursorSubstitution.apply (RecursorSubstitution.push θ.left) body := by
  unfold Views.inspect Views.push
  rw [RecursorSubstitution.moved]
  exact swap_twice _

theorem supply_left (θ : Views B Γ Δ) (body : T B (expr :: Γ) block)
    (p : T B (head :: Δ) expr) (k : T B Δ ConstructorLookup.pos) (w : T B Δ expr) :
    supply (θ.push.inspect body) p k = (θ.former (symbolic p k) w).inspect body := by
  rw [supply,inspect_under,RecursorSubstitution.instantiate]
  exact (RecursorSubstitution.moved _ _ _).symm

theorem supply_right (θ : Views B Γ Δ) (body : T B (expr :: Γ) block)
    (f : T B (head :: Δ) expr) (w : T B Δ expr) :
    under (substitute (θ.push.read body) w) = (θ.former f w).read body := by
  change under (substitute (RecursorSubstitution.apply (RecursorSubstitution.push θ.right) body) w) = _
  rw [RecursorSubstitution.instantiate]
  exact (RecursorSubstitution.moved _ _ _).symm

end RecursorViews
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
