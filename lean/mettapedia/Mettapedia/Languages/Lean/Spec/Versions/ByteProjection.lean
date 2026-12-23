module

public import Mettapedia.Languages.Lean.Spec.Versions.Features
public import Mettapedia.Languages.Lean.Spec.Versions.Bytes

/-!
# The data projection of a byte array

This is a projection of the constructor expansion. The projection bit
is obtained from the supplied feature environment, which must be the
one established at block admission. Field zero returns the Array of
bytes. A literal signature alone does not grant projection permission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes

open _root_.Lean (Name)
open Lean4Lean Check

variable {E : Env} {k : Constructors} {flags : Name → Option Features}
    {pg : ProjGuardPolicy} {eqs : Equation → Prop} {Γ : List LocalDecl}

def family (k : Constructors) :=
  ConstInfo.inductInfo `ByteArray 0 kind 0 0 0 [`ByteArray] [k.pack] false false false

def packInfo (k : Constructors) :=
  ConstInfo.ctorInfo k.pack 0 (.forallE (array k) bytes) `ByteArray 0 0 1 false

def checkData (E : Env) (k : Constructors) (flags : Name → Option Features) (i : Nat) : Bool :=
  i == 0 && (flags `ByteArray).any Features.projections && Bytes.check E k &&
  foundB (E.lookup `ByteArray) (family k) && foundB (E.lookup k.pack) (packInfo k) &&
  decide (atByte E k.arrayName = some kind)

local notation "J" => TypedDefEq true pg E eqs 0 _root_.Lean.DefinitionSafety.safe Γ

private theorem field_ok (pg : ProjGuardPolicy) :
    projFieldAllowed pg (.succ .zero) (.succ .zero) := by
  left
  cases pg with
  | strictNeverZero => exact fun ρ => by simp [VLevel.eval]
  | semEqZero =>
    intro h
    cases VLevel.equiv_def.mp h []

theorem data_sound {i : Nat} (ok : checkData E k flags i = true) (xs : List UInt8) :
    (∃ f, flags `ByteArray = some f ∧ f.projections = true) ∧
    J (.proj `ByteArray i (expand k xs)) (data xs) (array k) := by
  simp only [checkData,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,
    check_iff,foundB_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl,allowed⟩,ready⟩,ind⟩,ctor⟩,arr⟩ := ok
  refine ⟨allowed,?_⟩
  have project : J (.proj `ByteArray 0 (expand k xs)) (.proj `ByteArray 0 (expand k xs)) (array k) := by
    refine TypedDefEq.projDF (ΓT := []) (ΔC := [array k]) (lT := .succ .zero)
      (ls := []) (params := []) (indices := []) (BC := bytes)
      (fieldLvl := .succ .zero) (rTys := [.forallE (array k) bytes])
      (stepDoms := []) (stepBodies := []) (finalBody := bytes) rfl ind ctor rfl rfl
      (by decide) rfl rfl rfl rfl (fun _ m => nomatch m) ?_
      (constJ_sound ready.result) (ready.typed xs) rfl rfl rfl rfl
      (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) rfl
      (ready.applied arr) (field_ok pg)
    simp [Expr.forallTel,array,byte,bytes,Expr.LevelWF,VLevel.WF]
  have only (j : Fin 1) : j = 0 := Fin.ext (by omega)
  refine TypedDefEq.projBeta (ΓT := []) (ΔC := [array k]) (lT := .succ .zero)
    (ls := []) (BC := bytes) (args := [data xs])
    (aTys := [.forallE (array k) bytes,bytes]) (aDoms := [array k]) (aBodies := [bytes])
    rfl ind ctor rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ project (ready.data xs)
  · intro j
    rw [only j]
    rfl
  · intro j
    rw [only j]
    rfl
  · intro j
    rw [only j]
    exact ready.data xs

end Mettapedia.Languages.Lean.Spec.Revision.Bytes
