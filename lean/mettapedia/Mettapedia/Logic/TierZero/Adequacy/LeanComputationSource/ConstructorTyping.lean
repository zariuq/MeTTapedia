module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorRecovery
public import Mettapedia.Languages.Lean.Spec.ConstructorEvidence
import all Init.Data.Repr
import all Lean.Level

/-!
# Interpreting a constructor before it enters the signature

The new type names can be used as family heads. Other input terms
use only earlier names. The inferred universe of each domain must
satisfy the bound at the result of the entire block.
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

namespace ConstructorTyping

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


open PublicFormationSource (slots)
open ConstructorRecovery (Corresponds)
open Spec.ConstructorEvidence (Fields Row)
open Spec.ProductFormation (region)

theorem clean (available : ConstantTable.Available D t .safe)
    (src : Source t d) {x : Spec.Expr} (support : x.NamesIn (Present D)) :
    x.mentions d.typeNames = false :=
  ConstructorSupport.outside
    (support.mono (fun _ known => ConstructorSupport.absent available src.fresh known))

theorem outside (available : ConstantTable.Available D t .safe) (src : Source t d)
    {f : Spec.Field} (support : Supported D d f) :
    Spec.ConstructorEvidence.External d f := by
  unfold Supported at support
  unfold Spec.ConstructorEvidence.External
  cases shape : f.kind with
  | nonrecursive =>
    rw [shape] at support
    exact clean available src support
  | recursive =>
    rw [shape] at support
    exact ⟨support.1,fun _ m => clean available src (support.2.1 _ m),
      fun _ m => clean available src (support.2.2 _ m)⟩

theorem upper {u : VLevel} (common : d.resultLevel ≈ v)
    (legitimate : v ≈ VLevel.zero ∨ u ≤ v) :
    d.resultLevel ≈ VLevel.zero ∨ u ≤ d.resultLevel := by
  rcases legitimate with low | le
  · exact .inl (VLevel.equiv_def.mpr fun ρ =>
      (VLevel.equiv_def.mp common ρ).trans (VLevel.equiv_def.mp low ρ))
  · exact .inr fun ρ => (le ρ).trans (Nat.le_of_eq (VLevel.equiv_def.mp common ρ).symm)

theorem fields (available : ConstantTable.Available D t .safe) (src : Source t d)
    (common : d.resultLevel ≈ v)
    (related : Corresponds D d v k fs cells)
    (size : before.length = k)
    (typed : ConstructorTelescope.Formed D d.uvars (before ++ (slots d).reverse) cells) :
    Fields (headers t d) d k (region d before) fs (cells.map Prod.snd) := by
  induction related generalizing before with
  | empty => exact .empty
  | @next k f fs u x rest domain wf valid previous _ ih =>
    obtain ⟨first,tail⟩ := typed
    have mapped := src.substitute (before := before) (first t _ available)
    rw [size,domain] at mapped
    have later : region d (x::before) = canonical d k f :: region d before := by
      rw [region,Spec.ProductFormation.under,size,domain,List.cons_append]
      rfl
    refine .next wf mapped (upper common valid) (outside available src previous) ?_
    rw [← later]
    exact ih (before := x::before) (by rw [List.length_cons,size]) tail

theorem row (available : ConstantTable.Available D t .safe) (src : Source t d)
    (wf : v.WF d.uvars) (resultWF : d.resultLevel.WF d.uvars) (common : d.resultLevel ≈ v)
    {c : Spec.Constructor} (layout : Layout M external d source ns 0)
    (index : j < d.ntypes)
    (bounds : ∀ f ∈ c.fields, External M D external d.uvars f)
    (indices : ∀ arg ∈ c.ret, Bound M D external d.uvars arg)
    (encoded : readFields c.ret source ns c.fields = some τ)
    (read : Spelling M D d.uvars v (depth d 0) τ cells ys)
    (typed : ConstructorTelescope.Formed D d.uvars (slots d).reverse cells)
    (last : LocalJudgments.Typed D d.uvars ((End (slots d).reverse cells).map .cdecl)
      (ConstructorTelescope.returned (d.ntypes-1-j) cells ys)
      (ConstructorTelescope.returned (d.ntypes-1-j) cells ys) (.sort v)) :
    Row (headers t d) d j c (cells.map Prod.snd) := by
  obtain ⟨related,inputs,support⟩ := ConstructorRecovery.recover layout bounds indices encoded read
  rw [Nat.zero_add] at inputs
  have final := ConstructorRecovery.restored src available related index inputs last
  refine ⟨index,fields available src common related (before := []) rfl typed,
    fun _ m => clean available src (support _ m),?_⟩
  have same : v ≈ d.resultLevel := VLevel.equiv_def.mpr fun ρ => (VLevel.equiv_def.mp common ρ).symm
  exact Spec.Revision.Derives.defeqDF (.sortDF wf resultWF same) final

end ConstructorTyping
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
