module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedConstructors
public import Mettapedia.Languages.Lean.Spec.Versions.ConstructorTelescopes
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Representing the recursor's field domains

The written domain and the type read for a recursive hypothesis may
be different expressions. Relate the two at every binder, and keep
the declared order when moving to the local family variables.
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

namespace FieldRepresentatives
open Mettapedia.Languages.Lean
open Spec.Expr (forallTel)
open Revision.ConstructorTelescopes (canonical domains)
open FieldIndices (Scope Indexed)
open ScopedConstructors (Owners Width liftOwners arguments product domain readFields)
open Determined (Telescope)
open AppliedFamily (field)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {env : Scope B Γ} {owners : Owners Γ}

/-- In a block with its parameters already supplied, a family at
those parameters is represented by its local variable. The offset
counts ordinary fields between the parameters and this reference.
An auxiliary family denotes its specialized container. -/
inductive Represents (d : InductDecl) : {Ω : List (Ty H V)} →
    Nat → Scope B Ω → Owners Ω → Spec.Expr → T B Ω expr → Prop
  | external {Ω k} {S : Scope B Ω} {ns a x} (ok : S.write a = some x) :
      Represents d k S ns a x
  | member {Ω k} {S : Scope B Ω} {ns : Owners Ω} {i x is js}
      (known : ns[i]? = some x)
      (passed : List.Forall₂ (fun e t => S.write e = some t) is js) :
      Represents d k S ns (d.typeApp i k is) (Returned.indices (.var x) js)
  | pi {Ω k} {S : Scope B Ω} {ns a x b y}
      (first : Represents d k S ns a x)
      (next : Represents d (k+1) S.push (liftOwners ns) b y) :
      Represents d k S ns (.forallE a b) (field x y)

theorem recursive_domain (d : InductDecl) (k : Nat) {xs is : List Spec.Expr}
    {ts : Telescope B Γ} {i : Nat} {x : Var Γ expr} (known : owners[i]? = some x)
    (ok : product is env xs = some ts) :
    Represents d k env owners (forallTel xs (d.typeApp i (k + xs.length) is)) (ts.expression x) := by
  induction xs generalizing Γ k with
  | nil =>
    rw [product] at ok
    cases actual : arguments env is <;> simp [actual] at ok
    subst ts
    exact .member known (ScopedConstructors.aligned actual)
  | cons a xs ih =>
    rw [product] at ok
    cases typed : env.write a <;> simp [typed] at ok
    cases more : product is env.push xs <;> simp [more] at ok
    subst ts
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k xs.length]
    exact .pi (.external typed) (ih (k+1) (owners := liftOwners owners) (x := .succ x)
      (by simp [liftOwners,known]) more)

theorem one (d : InductDecl) (k : Nat) {f : Spec.Field} {a : T B Γ expr}
    (ok : domain env owners f = some a) :
    Represents d k env owners (canonical d k f) a := by
  unfold domain at ok
  cases original : env.write f.type <;> simp [original] at ok
  cases shape : f.kind with
  | nonrecursive =>
    simp [shape] at ok
    subst a
    rw [canonical,shape]
    exact .external original
  | recursive xs j is =>
    rw [shape] at ok
    cases atIndex : owners[j]? <;> simp [atIndex] at ok
    cases rest : product is env xs <;> simp [rest] at ok
    subst a
    rw [canonical,shape]
    exact recursive_domain d k atIndex rest

theorem telescope (d : InductDecl) (k : Nat) {fs : List Spec.Field} {is : List Spec.Expr}
    {ts : Telescope B Γ} {i : Nat} {x : Var Γ expr} (known : owners[i]? = some x)
    (ok : readFields is env owners fs = some ts) :
    Represents d k env owners (forallTel (domains d k fs) (d.typeApp i (k + fs.length) is)) (ts.expression x) := by
  induction fs generalizing Γ k with
  | nil =>
    rw [readFields] at ok
    cases actual : arguments env is <;> simp [actual] at ok
    subst ts
    exact .member known (ScopedConstructors.aligned actual)
  | cons f fs ih =>
    rw [readFields] at ok
    cases dom : domain env owners f <;> simp [dom] at ok
    cases more : readFields is env.push (liftOwners owners) fs <;> simp [more] at ok
    subst ts
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k fs.length]
    exact .pi (one d k dom) (ih (k+1) (owners := liftOwners owners) (x := .succ x)
      (by simp [liftOwners,known]) more)

end FieldRepresentatives
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
