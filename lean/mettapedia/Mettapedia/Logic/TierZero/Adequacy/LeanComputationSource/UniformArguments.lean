module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedMethods
public import Mettapedia.Languages.Lean.Spec.Versions.ContainerParameters
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Uniform occurrences fit the family binders

The width counts ordinary parameters and local variables. The length
of the family vector counts a different kind of variable. All original
families are present by the time the first container argument is read.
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

namespace UniformArguments

open FieldIndices (Scope)
open ScopedConstructors (Owners liftOwners Width write_iff)
open ContainerExpressions (Spells)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.ContainerParameters (Allowed Available later)
open Spec.Nested (uniform)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope B Γ} {ns : Owners Γ} {k i j : Nat} {e : Spec.Expr}

abbrev Visible (d : InductDecl) (src : Scope B Γ) (ns : Owners Γ) (k : Nat) (e : Spec.Expr) :=
  ∃ t, Spells d (PublishedNames.names d) src ns k e t

theorem member (enough : d.norig ≤ ns.length) (early : i < d.norig)
    (matchAt : e = (d.typeApp i 0 []).liftN k) : Visible d src ns k e := by
  subst e
  have within := Nat.lt_of_lt_of_le early enough
  exact ⟨_,.member (List.getElem?_eq_getElem within)⟩

theorem external (width : Width src (d.nparams + k)) (valid : e.ClosedN (d.nparams + k))
    (free : e.mentions (PublishedNames.names d) = false) : Visible d src ns k e := by
  obtain ⟨t,read⟩ := Option.isSome_iff_exists.mp ((write_iff width e).mpr valid)
  exact ⟨t,.outside free read⟩

theorem pushed (width : Width src (d.nparams + k)) : Width src.push (d.nparams + (k+1)) := by
  rw [← Nat.add_assoc]
  exact width.push

theorem raised (enough : d.norig ≤ ns.length) : d.norig ≤ (liftOwners ns).length := by
  simpa only [liftOwners,List.length_map] using enough

theorem visible (width : Width src (d.nparams + k)) (enough : d.norig ≤ ns.length)
    (bound : e.ClosedN (d.nparams + k)) (ok : Allowed d k e) : Visible d src ns k e := by
  induction e generalizing Γ k with
  | bvar | lit | sort => exact external width bound rfl
  | const =>
    obtain (⟨j,early,matchAt⟩|free) := ContainerParameters.name ok
    · exact member enough early matchAt
    · exact external width bound free
  | app f a ihf iha =>
    obtain (⟨j,early,matchAt⟩|⟨fn,arg⟩) := ContainerParameters.application ok
    · exact member enough early matchAt
    · obtain ⟨v,left⟩ := ihf width enough bound.1 fn
      obtain ⟨w,right⟩ := iha width enough bound.2 arg
      exact ⟨_,.app left right⟩
  | lam a b iha ihb | forallE a b iha ihb =>
    rw [Spec.Expr.ClosedN,Nat.add_assoc] at bound
    simp only [Allowed,uniform,Nat.add_assoc,Bool.and_eq_true_iff,Spec.Expr.mentions,
      Bool.or_eq_false_iff] at ok
    obtain ⟨v,left⟩ := iha width enough bound.1 ⟨ok.1.1,ok.2.1⟩
    obtain ⟨w,right⟩ := ihb (pushed width) (raised enough) bound.2 ⟨ok.1.2,ok.2.2⟩
    first | exact ⟨_,.lam left right⟩ | exact ⟨_,.pi left right⟩
  | letE a u b iha ihu ihb =>
    rw [Spec.Expr.ClosedN,Nat.add_assoc] at bound
    simp only [Allowed,uniform,Nat.add_assoc,Bool.and_eq_true_iff,Spec.Expr.mentions,
      Bool.or_eq_false_iff] at ok
    obtain ⟨v,left⟩ := iha width enough bound.1 ⟨ok.1.1.1,ok.2.1.1⟩
    obtain ⟨x,value⟩ := ihu width enough bound.2.1 ⟨ok.1.1.2,ok.2.1.2⟩
    obtain ⟨w,right⟩ := ihb (pushed width) (raised enough) bound.2.2 ⟨ok.1.2,ok.2.2⟩
    exact ⟨_,.letE left value right⟩
  | proj c i a ih =>
    obtain ⟨_,found⟩ := ih width enough bound ⟨ok.1,ok.2⟩
    exact ⟨_,.proj found⟩

theorem arguments (well : d.Scoped) (enabled : Available d) (width : Width src d.nparams)
    (enough : d.norig ≤ ns.length) (j : Nat) : NestedMethods.Available src ns d j := by
  intro C origin e member
  obtain ⟨ty,atType,kind⟩ := Option.bind_eq_some_iff.mp origin
  have closed := well.container ty (List.mem_of_getElem? atType) C kind e member
  exact visible width enough closed (enabled j C origin e member)

theorem later_only {C : Container} (origin : d.containerOf j = some C) :
    d.norig ≤ j := by
  apply Nat.le_of_not_gt
  intro lt
  rw [d.containerOf_of_lt_norig lt] at origin
  contradiction

end UniformArguments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
