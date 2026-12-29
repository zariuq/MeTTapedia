module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerCoverage
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberSlots
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordAssignment

/-!
# Supplying the public members under fresh parameters

A member type is read under a telescope of parameters, before any
actual arguments are supplied. Its variables remain bound throughout
the computation. Family binders use the corresponding public head
applied to the parameter variables in declaration order.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.ConstructorTelescopes (displayed)
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open RecursorSubstitution (Map apply)
open ArgumentSupply (Supplies specialize)
open ArgumentOwners (Assigned)
open UnseenValues (expr head level)
open ScopedConstructors (Owners Width)
open MotiveTable (member Positions ArgsIn)
open RecursorNames (parameters)
open Elimination (under block)
open GuardedPremises (unit)
open CodedDerivations (Places)

namespace MemberReferences

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope (Names N) Γ} {dst : Scope (Names N) Δ}
    {σ : Map (Names N) Γ Δ} {us : List VLevel} {h : T (Names N) Δ head}
    {ps : ArgsIn (Names N) Δ} {ns : Owners Γ} {j : Nat}

set_option smartUnfolding true in
theorem clear (e : Expr) : e.mentions [] = false := by
  induction e <;> simp [Expr.mentions, *]

theorem empty (us : List VLevel) (e : Expr) (k : Nat) :
    specialize us [] k e = e.instL us := by
  rw [specialize,Expr.substAll_nil,Expr.liftN_zero]

theorem opening (dst : Scope (Names N) Δ) (us : List VLevel) :
    Supplies (unit (Names N)) (reindex dst us) dst [] us [] 0 where
  localAt i w hit := by
    rw [Expr.substAll_nil,Expr.liftN_zero,Scope.write]
    unfold apply
    rw [Mettapedia.OSLF.Binding.bind_id]
    exact hit
  universeAt _ := Mettapedia.OSLF.Binding.bind_id _
  constantAt _ _ _ := Mettapedia.OSLF.Binding.bind_id _
  recordAt c := by
    change (apply (unit _) (dst.recordAt c).1,apply (unit _) (dst.recordAt c).2) = _
    unfold apply
    rw [Mettapedia.OSLF.Binding.bind_id,Mettapedia.OSLF.Binding.bind_id]
  literalAt _ := Mettapedia.OSLF.Binding.bind_id _

theorem pushed (names : RecordAssignment.Named d dst h us) : RecordAssignment.Named d dst.push (under h) us := by
  intro i bound bare
  exact (congrArg under (names i bound bare)).trans (MotiveTable.after_member h i)

theorem at_owner (names : RecordAssignment.Named d dst h us) (size : us.length = d.uvars)
    (arity : ps.length = d.nparams) (slots : Positions dst 0 ps)
    (inside : j < d.ntypes) (bare : d.containerOf j = none) :
    dst.write (specialize us [] 0 (d.typeApp j 0 [])) =
      some (ContainerInstance.substitute (parameters ps) (member h j)) := by
  have passed := PublicRecursors.supplied slots
  rw [arity] at passed
  rw [empty,InductDecl.typeApp,bare,List.append_nil,Expr.instL_appN,Expr.map_instL_bvarsFrom,
    Expr.instL,VLevel.inst_map_id size,RecursorNames.apply_head]
  exact FamilyViews.write_spine (by rw [Scope.write,names j inside bare]; rfl) passed

theorem assigned (names : RecordAssignment.Named d dst h us) (size : us.length = d.uvars)
    (arity : ps.length = d.nparams) (slots : Positions dst 0 ps)
    (own : Assigned d dst σ ns us [] 0) (count : ns.length = j)
    (inside : j < d.ntypes) (bare : d.containerOf j = none) :
    Assigned d dst (RecursorSubstitution.insert σ
      (ContainerInstance.substitute (parameters ps) (member h j))) (PublicMotives.introduced ns) us [] 0 :=
  own.next count (at_owner names size arity slots inside bare)

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
