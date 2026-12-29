module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedDomain
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublishedRecursion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Checking the earlier declaration of a major premise

The new recursor and the earlier block supply independent permissions.
The arity of that earlier block can be read before any one instance is
chosen. The permission follows the original head through application.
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

namespace ContainerAccess

open Elimination (block paramAt under)
open UnseenValues (head const headSays)
open ConstructorLookup (pos)
open ContainerInstance (Consumes applyArgs underHead substitute)
open InductiveAdmission (memberAt declaration)
open DeclaredFeatures (recTy)
open RecursorSubstitution (Map)
open Files (Names Issued)
open Ordinary (context)
open Mettapedia.Languages.Lean

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {A : ClosedJudgment Judged B → Prop}
    {hs : Facts Judged B Γ} {n i : Nat} {b : T B Γ block} {h : T B Γ head}

/-- A check on the parameter binders of a declaration. It does
not require a particular instantiation of any of them. -/
inductive Parameters : {Γ : List (Ty H Empty)} → Nat → T B Γ block → Prop
  | stop {Γ : List (Ty H Empty)} (b : T B Γ block) : Parameters 0 b
  | more {Γ : List (Ty H Empty)} {b : T B (expr :: Γ) block} {n : Nat}
      (a : T B Γ expr) : Parameters n b → Parameters (n+1) (paramAt noSorts a b)

theorem Parameters.map (ok : Parameters n b) (σ : Map B Γ Δ) :
    Parameters n (RecursorSubstitution.apply σ b) := by
  induction ok generalizing Δ with
  | stop => exact .stop _
  | more a _ ih => exact .more (RecursorSubstitution.apply σ a) (ih (RecursorSubstitution.push σ))

theorem Parameters.consume (ok : Parameters n b) (xs : List (T B Γ expr)) (size : xs.length = n) :
    ∃ tail, Consumes b xs tail := by
  induction xs generalizing n b with
  | nil =>
    subst n
    exact ⟨_,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at size
    subst n
    cases ok with
    | more a ok =>
      have deeper := ok.map (RecursorSubstitution.insert (fun _ x => .var x) x)
      obtain ⟨_,tail⟩ := ih deeper rfl
      exact ⟨_,a,_,rfl,tail⟩

theorem written {d : InductDecl} {mark : Nat → Option Bool} {types : List InductiveType}
    {src : FieldIndices.Scope B Γ} {args : List Spec.Expr}
    (found : NestedOpening.write d mark types src args = some b) :
    Parameters args.length b := by
  induction args generalizing Γ with
  | nil => exact .stop _
  | cons a xs ih =>
    rw [NestedOpening.write] at found
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
    obtain ⟨v,_,_,tail,rfl⟩ := found
    exact .more v (ih tail)

structure Clear (a : J B Γ) : Prop where
  major : MajorDerivations.Clear a
  container : ContainerInstance.Clear a

theorem clean {N : Type} (old : DeclarationOrder.Library N) :
    ∀ a, Issued old a → Clear a := by
  rintro _ ⟨_,_,rfl⟩
  constructor <;> nofun

theorem levels (N : Type) (n : Nat) : ∀ a ∈ context N n, Clear a := by
  induction n with
  | zero => exact fun _ h => (List.not_mem_nil h).elim
  | succ n ih =>
    intro _ present
    rcases List.mem_cons.mp present with rfl | old
    · constructor <;> nofun
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp old
    exact ⟨(ih a h).major,(ih a h).container⟩

theorem descend (quiet : ∀ a ∈ hs, Clear a) :
    ∀ a ∈ FamilyFormation.below expr hs, Clear a := by
  intro _ mem
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨(quiet a h).major,(quiet a h).container⟩

/-- Only the original header at the correct member may supply a
container. It must admit the parameter vector and authorize equations. -/
def Supplies (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (h : T B Γ head) (n : Nat) : Prop :=
  ∃ g k l e r initial, h = memberAt noSorts g k ∧ Parameters n initial ∧
    From A ⟨Γ,hs,headSays g (declaration l e r initial)⟩ ∧
    From A ⟨Γ,hs,EquationPermission.ask e⟩

/-- A public type introduces a fresh binder. Replacing a copied type
with its application does not increase this depth. -/
def After (A : ClosedJudgment Judged B → Prop) :
    {Γ : List (Ty H Empty)} → Nat → Facts Judged B Γ → T B Γ head → Nat → Prop
  | _,0,hs,h,n => Supplies A hs h n
  | _,i+1,hs,h,n => After A i (FamilyFormation.below expr hs) (under h) n

variable (prior : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
include prior quiet

theorem licensed (source : Supplies A hs h n) {xs : List (T B Γ expr)} (size : xs.length = n) :
    MajorSteps.Licensed A hs (applyArgs (const h) xs) := by
  obtain ⟨g,k,l,e,r,initial,rfl,depth,known,allows⟩ := source
  obtain ⟨tail,consumed⟩ := depth.consume xs size
  refine ⟨g,k,underHead xs,tail,l,e,r,initial,?_,known,allows⟩
  rw [ContainerInstance.spine_iff (fun a h => (prior a h).container)
    (fun a h => (quiet a h).container)]
  exact ⟨rfl,rfl,rfl,_,_,_,_,known,consumed⟩

theorem requires {g : T B Γ head} {k : T B Γ pos} (xs : List (T B Γ expr))
    (ok : MajorSteps.Licensed A hs (applyArgs (const (memberAt noSorts g k)) xs)) :
    ∃ l e r initial, From A ⟨Γ,hs,headSays g (declaration l e r initial)⟩ ∧
      From A ⟨Γ,hs,EquationPermission.ask e⟩ := by
  obtain ⟨g',k',q,b,l,e,r,initial,seen,known,allowed⟩ := ok
  have eq := (ContainerInstance.spine_iff (fun a h => (prior a h).container)
    (fun a h => (quiet a h).container) g g' k k' xs q b).mp seen
  exact ⟨l,e,r,initial,eq.1.symm ▸ known,allowed⟩

end ContainerAccess
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
