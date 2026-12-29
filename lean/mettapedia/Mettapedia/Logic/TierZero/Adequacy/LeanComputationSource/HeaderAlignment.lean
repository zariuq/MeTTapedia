module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderTelescope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryTerms
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicHeader
public import Mettapedia.Languages.Lean.Spec.FamilyDomains
import all Init.Data.Repr
import all Lean.Level

/-!
# The recovered telescope is the public telescope

A public type former introduces one local variable for later methods,
but not a new index in the arities of the other public types.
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

namespace HeaderAlignment

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OrdinaryTerms (Aligned Bound)
open Files (Names)
open HeaderTelescope (Spells)
open FormationSpine (Header)
open Spec (InductiveType)
open Spec.ProductFormation (signature)
open Spec.FamilyDomains (staged Uniform)
open _root_.Lean (Name)
open Lean4Lean (VLevel)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω Δ : List (Ty H Empty)} {source target : Scope (Names N) Ω}
    {U n : Nat} {ps xs Γ : List Spec.Expr} {ts : List InductiveType}
    {D : ConstantTable.Table} {t : Spec.Revision.Theory} {v : VLevel}
    {h : Header (Names N) Ω Δ}

/-- The source omits the variables standing for earlier public
families. The target has a place for each one. -/
theorem later (gap : ScopeShift.Gap source target n 0) :
    ScopeShift.Gap (FamilyIndices.outside source) target.push (n+1) 0 := by
  constructor
  · intro j
    rw [ite_eq_right (Nat.not_lt_zero _)]
    change (target.localAt (j+n)).map (fun x => under x) =
      (source.localAt j).map (fun x => under x)
    have hit := gap.position j
    rw [ite_eq_right (Nat.not_lt_zero _)] at hit
    rw [hit]
  all_goals simp only [FamilyIndices.outside,FamilyIndices.move,Scope.push,
    gap.universes,gap.constants,gap.records,gap.literals]; rfl

theorem no_gap (env : Scope (Names N) Ω) : ScopeShift.Gap env env 0 0 :=
  ⟨(fun _ => by simp),rfl,rfl,rfl,rfl⟩

theorem final_sort {as bs : List Spec.Expr} {u w : VLevel}
    (eq : Spec.Expr.forallTel as (.sort u) = Spec.Expr.forallTel bs (.sort w)) :
    as = bs ∧ u = w := by
  induction as generalizing bs with
  | nil => cases bs <;> cases eq; exact ⟨rfl,rfl⟩
  | cons a as ih =>
    cases bs with
    | nil => cases eq
    | cons b bs =>
      obtain ⟨rfl,tail⟩ := Spec.Expr.forallE.inj eq
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

set_option smartUnfolding true in
theorem formers (aligned : Aligned M external U Γ.length target)
    (gap : ScopeShift.Gap source target n 0)
    (known : ∀ ty ∈ ts, Bound M D external U (signature ty))
    (encoded : PublicHeader.formers source ts = some ⟨Δ,h⟩)
    (spell : Spells M D U v t Γ h xs) :
    xs = staged n ts ∧ Uniform U v ts := by
  induction ts generalizing Ω Δ n Γ xs with
  | nil =>
    rw [PublicHeader.formers] at encoded
    cases encoded
    cases spell
    exact ⟨rfl,fun _ miss => nomatch miss⟩
  | cons ty ts ih =>
    rw [PublicHeader.formers] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨a,atHead,⟨_,tail⟩,atTail,eq⟩ := encoded
    cases eq
    dsimp only at spell
    cases spell with
    | former read wf levelEq _ rest =>
      have exactType := OrdinaryTerms.agree M aligned
        (OrdinaryTerms.under_lift M (known ty List.mem_cons_self) n 0) ((gap.write _).trans atHead) read
      have form := exactType
      rw [signature,Spec.ProductFormation.shift_telescope] at form
      have final := (final_sort form).2
      obtain ⟨same,common⟩ := ih (Γ := _::_) (OrdinaryTerms.push M aligned) (later gap)
        (fun τ hit => known τ (List.mem_cons_of_mem _ hit)) atTail rest
      refine ⟨congrArg₂ List.cons exactType same,?_⟩
      exact List.forall_mem_cons.mpr ⟨final ▸ ⟨wf,levelEq⟩,common⟩

set_option smartUnfolding true in
theorem parameters (aligned : Aligned M external U Γ.length source)
    (plain : ∀ a ∈ ps, Bound M D external U a)
    (known : ∀ ty ∈ ts, Bound M D external U (signature ty))
    (encoded : PublicHeader.write source ps ts = some ⟨Δ,h⟩)
    (spell : Spells M D U v t Γ h xs) :
    xs = ps ++ staged 0 ts ∧ Uniform U v ts := by
  induction ps generalizing Ω Δ Γ xs with
  | nil => exact formers aligned (no_gap _) known encoded spell
  | cons A ps ih =>
    rw [PublicHeader.write] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨a,atHead,⟨_,tail⟩,atTail,eq⟩ := encoded
    cases eq
    dsimp only at spell
    cases spell with
    | parameter read _ rest =>
      have exactType := OrdinaryTerms.agree M aligned (plain _ List.mem_cons_self) atHead read
      obtain ⟨same,common⟩ := ih (Γ := _::_) (OrdinaryTerms.push M aligned)
        (fun a hit => plain a (List.mem_cons_of_mem _ hit)) atTail rest
      exact ⟨congrArg₂ List.cons exactType same,common⟩

end HeaderAlignment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
