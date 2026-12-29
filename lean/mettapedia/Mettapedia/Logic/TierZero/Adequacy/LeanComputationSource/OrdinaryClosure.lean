module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantSteps
import all Init.Data.Repr
import all Lean.Level

/-!
# An ordinary library cannot issue primitive equations

A conversion may use the complete logical presentation. Every
introduction relevant to an ordinary library is covered by the local
interpretation, the constant interpretation or an impossible premise.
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

namespace OrdinaryClosure

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers codeOfReading Scattered)
open ConstantInformation

def required (i : Nat) := Nat.blt i 4 || sensitive i

def entries : List (Nat × InferenceCode) := evaluated%
  ((((codes.take firstOwn).zipIdx).filter fun c =>
    (judgmentOf c.1.conclusion).any required).map Prod.swap)

def localPart := LocalSteps.termCodes ++ equations

def justified (c : InferenceCode) : Bool :=
  (judgmentOf c.conclusion).any fun i =>
    ((!sensitive i && localPart.any (·.same c)) ||
      (i != 2 && obstructed c) || ConstantSteps.introductions.any (·.same c))

theorem maintains {D : ConstantTable.Table} {c : InferenceCode} (ok : justified c = true) :
    c.Keeps (SupportedQuery D) := by
  obtain ⟨i,tag,kind⟩ := exists_judgment ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at kind
  rcases kind with ((⟨plain,base⟩ | ⟨term,blocked⟩) | imported)
  · obtain ⟨r,there,matched⟩ := List.any_eq_true.mp base
    obtain rfl := (InferenceCode.same_iff _ _).mp matched
    exact untouched tag plain (LocalSteps.all r there)
  · exact obstructed_keeps tag term blocked
  · obtain ⟨r,there,matched⟩ := List.any_eq_true.mp imported
    obtain rfl := (InferenceCode.same_iff _ _).mp matched
    exact ConstantSteps.all r there

theorem beyond {q : SequentCode} {i : Nat} {D : ConstantTable.Table}
    (tag : statedBy q.conclusion = some i) (other : required i = false) : SupportedQuery D q := by
  rw [required,Bool.or_eq_false_iff] at other
  exact regular tag other.2 (LocalJudgments.beyond tag
    (Nat.le_of_not_gt (fun tooLow => Bool.false_ne_true (other.1.symm.trans (Nat.blt_eq.mpr tooLow)))))

theorem kept {D : ConstantTable.Table} (c : InferenceCode) (mem : c ∈ entries.map Prod.snd) :
    c.Keeps (SupportedQuery D) :=
  maintains (List.all_eq_true.mp
    (show (entries.map Prod.snd).all justified = true by kernel_reflexivity) _ mem)

/-- A finite cover of the introductions that can affect the invariant. -/
def examine (k : Nat) : Bool := (List.range 5).all fun j =>
  match entries[k * 5 + j]? with
  | none => true
  | some (idx,r) => codedAt codeOfReading idx r

kernel_checks passed : examine below 20

theorem cover : Scattered required entries where
  read := by
    refine List.all_eq_true.mpr ?_
    rintro ⟨idx,r⟩ h
    obtain ⟨i,there,eq⟩ := List.getElem_of_mem h
    have small : i / 5 < 20 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.lt_of_lt_of_le there (by decide +kernel))
    have valid := List.all_eq_true.mp (passed _ small) (i % 5) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
    rw [Nat.mul_comm,Nat.div_add_mod, List.getElem?_eq_getElem there,eq] at valid
    exact valid
  only := by kernel_reflexivity

theorem closed {N : Type} (M : Places N) (D : ConstantTable.Table) :
    (pageOf logicText).Closed (Files.Names N) fun q =>
      SupportedQuery D (codeSequent noParameters M numbers (allProved q)) := by
  refine LogicRange.Exhausts.closed (B := Files.Names N) (P := SupportedQuery D)
    cover.contains noParameters M ?_ (fun _ _ _ mem => hypothesis mem)
    (fun _ _ => beyond) kept
  rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel

end OrdinaryClosure
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
