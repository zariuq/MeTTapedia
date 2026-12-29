module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalJudgments
public import Mettapedia.Languages.Lean.Spec.ProjectionFree
public import Mettapedia.Languages.Lean.Spec.FieldDeclarations
import Mathlib.Data.List.Forall2
import all Init.Data.Repr
import all Lean.Level

/-!
# The order of parameters in a declaration and at its caller

The newest binder has index zero. A caller supplies the first
parameter first. Storing both the type and the body in declaration
order makes an ordinary reference agree with the exported record.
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

namespace ExportOrder

open Lean4Lean (VLevel)
open Spec (Revision)
open Spec.Revision (Derives)
open ConstantTable (Available)
open LocalJudgments (Typed)
open LocalSyntax (Reads)
open CodedDerivations

variable {D : ConstantTable.Table} {U V n : Nat} {e f T : Spec.Expr}
    {us vs : List VLevel} {a : Tree}

/-- Entering the universe binders reverses their order. The
variables inside the term remain bound at their own depth. -/
def reverse (U : Nat) := (VLevel.params U).reverse
def turn (U : Nat) (e : Spec.Expr) := e.instL (reverse U)

theorem well_formed (U : Nat) : ∀ l ∈ reverse U, l.WF U :=
  fun _ h => VLevel.params_wf (List.mem_reverse.mp h)

theorem bounded (U : Nat) (e : Spec.Expr) : (turn U e).LevelWF U :=
  Spec.Expr.LevelWF.instL (well_formed _) _

theorem assigned (e : Spec.Expr) (len : us.length = U) :
    (turn U e).instL us = e.instL us.reverse := by
  rw [turn,reverse,Spec.Expr.instL_instL,List.map_reverse,VLevel.inst_map_id len]

theorem twice (ok : e.LevelWF U) : turn U (turn U e) = e := by
  unfold turn
  rw [Spec.Expr.instL_instL,reverse,List.map_reverse,
    VLevel.inst_map_id (show (VLevel.params U).reverse.length = U by simp),
    List.reverse_reverse,ok.instL_params]

theorem equivalent (eq : List.Forall₂ (· ≈ ·) us vs) :
    List.Forall₂ (· ≈ ·) us.reverse vs.reverse :=
  List.forall₂_reverse_iff.mpr eq

/-- A judgment obtained uniformly from the visible ordinary entries
survives level substitution. For the earlier editions one may first
derive it under the strict guard. For the revised edition take the
subtheory before granting any projection permissions. Both preserve
the same ordinary lookups. -/
theorem instantiate (proof : Typed D U [] e f T) (good : ∀ l ∈ us, l.WF V) :
    Typed D V [] (e.instL us) (f.instL us) (T.instL us) := by
  rintro ⟨rev,pg,E,index,laws⟩ s found
  cases rev with
  | v436 =>
    let base := Revision.Theory.legacy .strictNeverZero E (fun _ => False)
    have available : Available D base s := by
      intro i entry hit
      obtain ⟨ci,read⟩ := found hit
      exact ⟨ci,read.seen,read.safe,read.count,read.type,read.delta⟩
    have old := Derives.legacy_iff.mp (proof base s available)
    have specialized := Spec.TypedDefEq.instL_strict good old
    have checked : Spec.TypedDefEq true pg E (fun _ => False) V s [] (e.instL us) (f.instL us) (T.instL us) := by
      cases pg with
      | strictNeverZero => exact specialized
      | semEqZero => exact Spec.FieldDeclarations.semantic specialized
    have grows : Revision.Grows (.legacy pg E (fun _ => False)) ⟨.v436,pg,E,index,laws⟩ :=
      ⟨rfl,rfl,Spec.Env.LE.refl _,(fun _ _ h => nomatch h),fun _ _ h => h.2.elim⟩
    exact (Derives.ofEarlier checked).weakenTheory grows
  | v438 =>
    let base : Revision.Theory := ⟨.v438,pg,E,fun _ => none,fun _ _ => False⟩
    have available : Available D base s := by
      intro i entry hit
      obtain ⟨ci,read⟩ := found hit
      exact ⟨ci,read.seen,read.safe,read.count,read.type,read.delta⟩
    have quiet : Spec.ProjectionFree.Inactive base := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ h
      cases h
    have grows : Revision.Grows base ⟨.v438,pg,E,index,laws⟩ :=
      ⟨rfl,rfl,Spec.Env.LE.refl _,(fun _ _ h => nomatch h),fun _ _ h => h.elim⟩
    exact (Spec.ProjectionFree.specialize quiet good (proof base s available)).weakenTheory grows

theorem published (proof : Typed D U [] e f T) :
    Typed D U [] (turn U e) (turn U f) (turn U T) :=
  instantiate proof (well_formed U)

def Displays (D : ConstantTable.Table) (U : Nat) (a : Tree) (e : Spec.Expr) :=
  ∃ x, Reads D U 0 a x ∧ e = turn U x

end ExportOrder
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
