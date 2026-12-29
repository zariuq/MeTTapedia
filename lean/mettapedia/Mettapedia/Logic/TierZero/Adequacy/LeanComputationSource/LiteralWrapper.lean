module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Eliminating a proof argument at the correct binder depth

Two applications specialize the wrapper. The first carries the supplied list across one binder. The second requires an actual argument at the declared type even when the constructor ignores it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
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

namespace LiteralWrapper

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned Observation Under)
open Spec Spec.Revision
open Lean4Lean (VLevel)
open Elimination (inside)
open SelectedSpine (TermAt)
open MixedTransport (shift transitive)
open IndependentWitnesses (contraction)

variable {N : Type} {old : Library N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {M : Places N} {env : Scope (Names N) Ω}
    {f x L K P q : Expr} {u : VLevel}

noncomputable section

/-- A constructor that takes a list and ignores the proof argument
added by the shared literal interface. -/
def wrap (L P f : Expr) := Expr.lam L (.lam P.lift (.app f.lift.lift (.bvar 1)))

theorem apply (fn : Compared old env hs f f (.forallE L K.lift))
    (arg : Compared old env hs x x L) : Compared old env hs (.app f x) (.app f x) K := by
  have part := fn.app arg
  rw [Expr.inst_lift_self] at part
  exact part

theorem under_list (fn : Compared old env hs f f (.forallE L K.lift)) (d : TermAt N Ω) :
    Compared old env.push (inside hs d) f.lift f.lift (.forallE L.lift K.lift.lift) := by
  have move := shift fn d
  change Compared _ _ _ _ _ (.forallE L.lift (K.lift.liftN 1 1)) at move
  have eq : K.lift.liftN 1 1 = K.lift.lift := Expr.liftN_liftN_comm K 1 1 0 0 (Nat.zero_le _)
  rw [eq] at move
  exact move

theorem wait_for_proof (dom : Compared old env hs P P (.sort u))
    (val : Compared old env hs x x K) :
    Compared old env hs (.lam P x.lift) (.lam P x.lift) (.forallE P K.lift) := by
  obtain ⟨d,_,w,_⟩ := dom.at_sort
  exact dom.abstracted ⟨d,w,shift val d⟩

theorem discard (val : Compared old env hs x x K) (proof : Compared old env hs q q P) :
    Compared old env hs (.app (.lam P x.lift) q) x K := by
  have keep := proof
  obtain ⟨_,_,d,_,_,w,_⟩ := keep
  have body : Under old env hs P x.lift x.lift K.lift := ⟨d,w,shift val d⟩
  have beta := contraction body proof
  rw [Expr.inst_lift_self,Expr.inst_lift_self] at beta
  exact beta

/-- The wrapper can also carry a composition of constructors.
Its body refers to the list in slot zero before the proof is bound. -/
def withEvidence (L P b : Expr) := Expr.lam L (.lam P.lift b.lift)

theorem specialize_body {b : Expr} (member : Under old env hs L b b K.lift)
    (arg : Compared old env hs x x L) (dom : Compared old env hs P P (.sort u)) :
    Compared old env hs (.app (withEvidence L P b) x)
      (.lam P (b.inst x).lift) (.forallE P K.lift) := by
  obtain ⟨d,w,cell⟩ := member
  have ready := wait_for_proof (u := u) (shift dom d) cell
  have body : Under old env hs L (.lam P.lift b.lift) (.lam P.lift b.lift)
      (.forallE P.lift K.lift.lift) := ⟨d,w,ready⟩
  have beta := contraction body arg
  change Compared _ _ _ _ (.lam (P.lift.inst x) (b.lift.inst x 1))
      (.forallE (P.lift.inst x) (K.lift.lift.inst x 1)) at beta
  have law (e : Expr) : e.lift.inst x 1 = (e.inst x).lift :=
    (Expr.liftN_inst_lo e x 1 0 0 (Nat.zero_le _)).symm
  rw [Expr.inst_lift_self,law,law,Expr.inst_lift_self] at beta
  exact beta

theorem unpack_body {b : Expr} (member : Under old env hs L b b K.lift)
    (arg : Compared old env hs x x L) (dom : Compared old env hs P P (.sort u))
    (proof : Compared old env hs q q P) :
    Compared old env hs (.app (.app (withEvidence L P b) x) q) (b.inst x) K := by
  have used := contraction member arg
  rw [Expr.inst_lift_self] at used
  have val := transitive (MixedTransport.symmetric used) used
  have openOne := (specialize_body member arg dom).app proof
  rw [Expr.inst_lift_self] at openOne
  exact transitive openOne (discard val proof)

theorem specialize (ctx : Aligned N env hs Γ) (fn : Compared old env hs f f (.forallE L K.lift))
    (arg : Compared old env hs x x L) (dom : Compared old env hs P P (.sort u)) :
    Compared old env hs (.app (wrap L P f) x) (.lam P (Expr.app f x).lift) (.forallE P K.lift) := by
  have keep := arg
  obtain ⟨_,_,d,_,_,w,_⟩ := keep
  have var : Compared old env.push (inside hs d) (.bvar 0) (.bvar 0) L.lift :=
    (ctx.bind w).variableAt .zeroC
  have cell := apply (under_list fn d) var
  have step := specialize_body (b := .app f.lift (.bvar 0)) (K := K) ⟨d,w,cell⟩ arg dom
  rw [Expr.inst,Expr.inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero] at step
  exact step

theorem unpack (ctx : Aligned N env hs Γ) (fn : Compared old env hs f f (.forallE L K.lift))
    (arg : Compared old env hs x x L) (dom : Compared old env hs P P (.sort u))
    (proof : Compared old env hs q q P) :
    Compared old env hs (.app (.app (wrap L P f) x) q) (.app f x) K := by
  have openOne := (specialize ctx fn arg dom).app proof
  rw [Expr.inst_lift_self] at openOne
  exact transitive openOne (discard (apply fn arg) proof)

end

end LiteralWrapper
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
