module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursiveDomain
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicFormationSource
import all Init.Data.Repr
import all Lean.Level

/-!
# Returning to the constructor fields of the input

A row determines the terms of a constructor and the head at which
it ends. The computed universe annotation of each field is retained
separately from the expression.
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

namespace ConstructorRecovery

open CodedDerivations
open OrdinaryTerms (Bound)
open Files (Names)
open ConstructorPositions (depth Layout)
open ScopedConstructors (Owners liftOwners readFields)
open Spec (InductDecl)
open Spec.FamilyAssignment (Source headers)
open Spec.Revision (familyJ)
open Spec.Revision.ConstructorTelescopes (canonical)
open ConstructorTelescope (Domains Spelling Formed End)
open ConstructorSupport (Present)
open RecursiveDomain (External Supported)
open _root_.Lean (Name)
open Determined (Telescope)
open Lean4Lean (VLevel)

variable {N : Type} {M : Places N} {external : Name → N}
    {Ω : List (Ty H Empty)} {source : Scope (Names N) Ω} {ns : Owners Ω}
    {k j : Nat} {t : Spec.Revision.Theory} {D : ConstantTable.Table} {d : InductDecl}
    {is ys before : List Spec.Expr} {τ : Telescope (Names N) Ω}
    {v : VLevel} {fs : List Spec.Field} {cells : Domains}

inductive Corresponds (D : ConstantTable.Table) (d : InductDecl) (v : VLevel) :
    Nat → List Spec.Field → Domains → Prop
  | empty {k : Nat} : Corresponds D d v k [] []
  | next {k : Nat} {f : Spec.Field} {fs : List Spec.Field} {u : VLevel} {x : Spec.Expr} {rest : Domains} :
      x.substAll (Spec.ProductFormation.values d) 0 k = canonical d k f →
      u.WF d.uvars → (v ≈ VLevel.zero ∨ u ≤ v) → Supported D d f →
      Corresponds D d v (k+1) fs rest → Corresponds D d v k (f::fs) ((x,u)::rest)

theorem Corresponds.size (h : Corresponds D d v k fs cells) : cells.length = fs.length := by
  induction h with
  | empty => rfl
  | next _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Corresponds.domains (h : Corresponds D d v k fs cells) :
    Spec.ProductFormation.domains (Spec.ProductFormation.values d) k (cells.map Prod.fst) =
      Spec.Revision.ConstructorTelescopes.domains d k fs := by
  induction h with
  | empty => rfl
  | next eq _ _ _ _ ih => exact congrArg₂ List.cons eq ih

set_option smartUnfolding true in
theorem recover (layout : Layout M external d source ns k)
    (bounds : ∀ f ∈ fs, External M D external d.uvars f)
    (indices : ∀ arg ∈ is, Bound M D external d.uvars arg)
    (encoded : readFields is source ns fs = some τ)
    (read : Spelling M D d.uvars v (depth d k) τ cells ys) :
    Corresponds D d v k fs cells ∧
      ys.map (fun x => x.substAll (Spec.ProductFormation.values d) 0 (k+cells.length)) = is ∧
      ∀ arg ∈ is, arg.NamesIn (Present D) := by
  induction fs generalizing Ω k cells with
  | nil =>
    rw [readFields,Option.map_eq_some_iff] at encoded
    obtain ⟨words,ok,rfl⟩ := encoded
    cases read with
    | result parsed =>
      have actual := ScopedConstructors.aligned ok
      exact ⟨.empty,layout.inputs indices actual parsed,ConstructorSupport.inputs layout indices actual parsed⟩
  | cons f fs ih =>
    rw [readFields] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨a,atHead,tail,atTail,eq⟩ := encoded
    cases eq
    cases read with
    | add value wf level rest =>
      obtain ⟨domain,clean⟩ := RecursiveDomain.recover layout (bounds _ List.mem_cons_self) atHead value
      obtain ⟨related,returned,free⟩ :=
        ih layout.add (fun _ m => bounds _ (List.mem_cons_of_mem _ m)) atTail rest
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k _ 1]
      exact ⟨.next domain wf level clean related,returned,free⟩

/-- After replacing the family variables, the result belongs to
the correct member at exactly the indices written on the record. -/
theorem restored (src : Source t d) (available : ConstantTable.Available D t .safe)
    (related : Corresponds D d v 0 fs cells)
    (index : j < d.ntypes)
    (inputs : ys.map (fun x => x.substAll (Spec.ProductFormation.values d) 0 cells.length) = is)
    (proof : LocalJudgments.Typed D d.uvars
      ((End (PublicFormationSource.slots d).reverse cells).map .cdecl)
      (ConstructorTelescope.returned (d.ntypes-1-j) cells ys)
      (ConstructorTelescope.returned (d.ntypes-1-j) cells ys) (.sort v)) :
    (familyJ (headers t d) .safe).HasType d.uvars
      ((Spec.Revision.ConstructorTelescopes.domains d 0 fs).reverse ++ d.params.reverse)
      (d.typeApp j fs.length is) (.sort v) := by
  let before := (cells.map Prod.fst).reverse
  have length : before.length = cells.length := by simp [before]
  have result := src.result (before := before) (xs := ys) (v := v) index (by
    rw [length]
    exact proof t _ available)
  dsimp only at result
  rw [length,inputs,related.size] at result
  have region : Spec.ProductFormation.region d before =
      (Spec.Revision.ConstructorTelescopes.domains d 0 fs).reverse ++ d.params.reverse := by
    have move := Spec.ProductFormation.under_telescope (Spec.ProductFormation.values d)
      (cells.map Prod.fst) []
    simp only [List.append_nil,List.length_nil,related.domains,Spec.ProductFormation.under] at move
    rw [List.append_nil] at move
    exact congrArg (· ++ d.params.reverse) move
  rwa [region] at result

end ConstructorRecovery
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
