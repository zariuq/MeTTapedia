module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchIndices
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchShape

/-!
# Looking up a family beneath an arbitrary number of local binders

The label sort is the single parameter. Every family signature
depends on this sort. When the family variables are in scope, their
indices appear in reverse order. A label below a constructor's
fields is typed at the same parameter, above all these variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory familyJ)
open ProductFormation (signature)
open FamilyDomains (staged)
open FamilyReading (binders localCall variable_type)
open Lean4Lean (VLevel)

namespace MutualBranches

variable {g : Graph} {levels : Levels} {i j : Nat} {before : List Expr}

theorem parameter (before : List Expr) :
    LocalTyLookup ((before ++ parameters.reverse).map LocalDecl.cdecl) before.length (.sort u) := by
  have found := (LocalTyLookup.zeroC (ty := .sort u) (Γ := [])).prepend (before.map LocalDecl.cdecl)
  rw [List.length_map,Nat.zero_add] at found
  rw [List.map_append]
  exact found

theorem formers_typed (t : Theory) (before : List Expr) (ts : List InductiveType)
    (all : ∀ ty ∈ ts, signature ty = .forallE (.bvar 0) (.sort v)) :
    (familyJ t .safe).TelWF 1 (before ++ parameters.reverse) (staged before.length ts) := by
  induction ts generalizing before with
  | nil => trivial
  | cons ty ts ih =>
    rw [staged,all ty List.mem_cons_self,Expr.liftN,Expr.liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
      Nat.zero_add,Expr.liftN]
    refine ⟨⟨.imax u (.succ v),.forallEDF (.bvar (parameter before)) (.sortDF (l := v) ?_ ?_ rfl)⟩,?_⟩
    · exact param0_wf
    · exact param0_wf
    · exact ih (.forallE (.bvar before.length) (.sort v) :: before) (fun _ m => all _ (.tail _ m))

theorem header (g : Graph) (levels : Levels) (t : Theory) :
    (familyJ t .safe).TelWF 1 [] (binders (group g levels)) := by
  refine ⟨⟨.succ u,.sortDF param0_wf param0_wf rfl⟩,?_⟩
  apply formers_typed t [] (group g levels).types
  intro ty mem
  obtain ⟨_,_,rfl⟩ := member mem
  rfl

theorem carrier (g : Graph) (levels : Levels) (before : List Expr) :
    LocalTyLookup ((before ++ (binders (group g levels)).reverse).map LocalDecl.cdecl)
      (before.length + g.size) (.sort u) := by
  rw [binders,FamilyAssignment.order,← List.append_assoc]
  have atSlot := parameter (before ++ ProductFormation.locals (group g levels))
  have length : (ProductFormation.locals (group g levels)).length = g.size := by
    simp [ProductFormation.locals,ProductFormation.independent_size,ProductFormation.parameters,group]
  rw [List.length_append,length] at atSlot
  exact atSlot

theorem call (t : Theory) (target : j < g.size) (bound : i < before.length)
    (label : LocalTyLookup ((before ++ (binders (group g levels)).reverse).map LocalDecl.cdecl) i
      (.bvar (before.length + g.size))) :
    (familyJ t .safe).HasType 1 (before ++ (binders (group g levels)).reverse)
      (localCall (group g levels) j before.length [.bvar i]) (.sort v) := by
  have inGroup : j < (group g levels).ntypes := by rwa [count]
  have level : ((group g levels).types[j]'inGroup).level = v := by
    obtain ⟨_,_,eq⟩ := member (List.getElem_mem (show j < (group g levels).types.length from inGroup))
    exact congrArg InductiveType.level eq
  have atSlot := variable_type (group g levels) before inGroup
  rw [level,(formers levels target).2.2,indices,Expr.liftTel_cons,Expr.liftN_bvar,
    ite_eq_right (Nat.not_lt_zero _),Nat.zero_add] at atSlot
  have same : before.length + g.size = before.length + (group g levels).ntypes := by rw [count]
  rw [same] at label
  rw [localCall,List.map_cons,Expr.liftN_bvar_lt bound,Expr.appN_cons]
  exact .appDF (A := .bvar _) (B := .sort v) (.bvar atSlot) (.bvar label)

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
