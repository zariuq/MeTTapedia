module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordWireContracts
import all Mettapedia.GSLT.Compilation.EvaluationLocalWordWireContracts
import all Init.Data.Repr
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Multiset.Defs

/-! # Checking the physical register flow of the emitted substitution program

Every admitted transfer is closed under the conditional types of its reads.
The checker follows the written order of the read ports. Entry and demand
rows may contain arbitrary input atoms.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Frames (substitute substitute_form)
open Publication (form)
open Guest.Readback (portKind PortKind relationId)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Uniform.DemandTransformation (demand answer supplementary)

def Safe (n : Beta.Names) (a : Atom) := ∀ c, row n a = some c → c.valid onPort

def constraintAt (n : Beta.Names) (a : Atom) := row n a >>= constraints

def checkTransfer (n : Beta.Names) (reads : List Atom) (out : Atom) : Bool :=
  ((reads.mapM (constraintAt n)).bind fun cs => (constraintAt n out).map (sufficient cs)).getD false

def checkRule (n : Beta.Names) (a : Atom) : Bool :=
  match Publication.parse a with
  | some (.transfer _ reads out) => checkTransfer n reads out
  | _ => false

private theorem instance_iff {n a r} (parsed : constraintAt n a = some r) (σ : String → Atom) :
    Safe n (substitute σ a) ↔ r.valid (fun v => Fits v.2 (σ v.1)) := by
  obtain ⟨c,read,ok⟩ := Option.bind_eq_some_iff.mp parsed
  have ground := row_ground read σ
  constructor
  · intro valid; exact (constraints_iff ok σ).mp (valid _ ground)
  · intro known d h
    obtain rfl := Option.some.inj (h.symm.trans ground)
    exact (constraints_iff ok σ).mpr known

theorem transfer_preserves {n reads out} (check : checkTransfer n reads out = true) (σ : String → Atom)
    (ready : ∀ a ∈ reads, Safe n (substitute σ a)) : Safe n (substitute σ out) := by
  cases rs : reads.mapM (constraintAt n) with
  | none => simp [checkTransfer,rs] at check
  | some cs =>
    cases result : constraintAt n out with
    | none => simp [checkTransfer,rs,result] at check
    | some c =>
      apply (instance_iff result σ).mpr
      apply sufficient_sound (by simpa [checkTransfer,rs,result] using check : sufficient cs c = true)
      intro b member
      obtain ⟨a,listed,found⟩ := RawHelper.source_of_mapM rs member
      exact (instance_iff found σ).mp (ready a listed)

theorem safe_of_requests {n a} (onlyReq : ∀ v, RawHelper.row (Guest.program n) a = some v → ∃ r x, v = demand r x) :
    Safe n a := by
  intro c found
  unfold row at found; split at found <;> try contradiction
  rename_i h xs
  obtain ⟨k,parsed,ok⟩ := Option.bind_eq_some_iff.mp found
  cases k with
  | request =>
    cases ok
    intro _ port empty; cases empty
  | stage i j =>
    have got : RawHelper.row (Guest.program n) (form h xs) = some (supplementary (Nat.pair i j) ((xs.map RawHelper.project).foldr Expr.app (.sym 0))) := by
      simp [RawHelper.row,form,parsed,RawHelper.atKind]
    obtain ⟨r,x,eq⟩ := onlyReq _ got
    simp [supplementary,demand] at eq
  | reply =>
    simp only [rowAt] at ok; split at ok <;> try contradiction
    rename_i rel x y
    cases relOk : relationId rel with
    | none => simp [relOk] at ok
    | some r =>
      have got : RawHelper.row (Guest.program n) (form h [.symbol rel,x,y]) = some (answer r (RawHelper.project x) (RawHelper.project y)) := by
        simp [RawHelper.row,form,parsed,RawHelper.atKind,relOk]
      obtain ⟨id,arg,eq⟩ := onlyReq _ got
      simp [answer,demand] at eq

set_option cbv.maxSteps 3000000 in
set_option maxHeartbeats 1500000 in
/-- All 106 physical transfer templates pass for both orders of the
application fields. Checks include the complete intermediate stage key. -/
theorem scope_checks (layout : Bool) : ((Guest.Wire.rules (SestoftAgreement.names layout)).any
    (fun rs => rs.all (checkRule (SestoftAgreement.names layout)))) = true := by
  cases layout <;> decide_cbv

namespace Controls

def copy (x y : Atom) := Guest.Wire.transfer "test" [form "demand" [.symbol "w-guest",x]]
  (form "answer" [.symbol "w-guest",x,y])

/-- Copying an input preserves its physical type. An independent result
register or an empty list in a numeric slot has no such license. -/
theorem copy_and_corruptions :
    let n := SestoftAgreement.names false
    checkRule n (copy (.var "x") (.var "x")) = true ∧
      checkRule n (copy (.var "x") (.var "y")) = false ∧
      checkRule n (copy (.var "x") (form "bv" [.symbol "nil"])) = false := by decide_cbv

end Controls
end Mettapedia.GSLT.Compilation.EvaluationLocalWords.WireTypes
