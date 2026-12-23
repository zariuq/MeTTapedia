module

public import Mettapedia.Languages.Lean.Spec.Versions.ByteOperations
public import Mettapedia.Languages.Lean.Spec.Literals
public import Mettapedia.Languages.Lean.Spec.Versions.ByteProjection

/-!
# Controls for literal signatures and proposed byte operations

The small signature below is only a typing fixture. The two
definition bodies are deliberately wrong for general byte arrays.
They must fail their proposed equations even though the names,
arity and result types of the operations are right.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes.Controls

open NatLitArith (litE natE)

def ctors : Constructors := ⟨`Array,`ByteArray.mk⟩

def arrayMkType : Expr :=
  .forallE (.sort (.succ (.param 0)))
    (.forallE (.app (.const listName [.param 0]) (.bvar 0))
      (.app (.const `Array [.param 0]) (.bvar 1)))

def fixture (codomain : Expr) : Env := Env.ofInfos [
  natInductInfo,natZeroInfo,natSuccInfo,listInfo,listNilInfo,listConsInfo,
  .axiomInfo `UInt8 0 kind false,
  .axiomInfo `UInt8.ofNat 0 (.forallE natE codomain) false,
  .inductInfo `Array 1 listTyU 1 0 0 [`Array] [`Array.mk] false false false,
  .ctorInfo `Array.mk 1 arrayMkType `Array 0 1 1 false,
  .inductInfo `ByteArray 0 kind 0 0 0 [`ByteArray] [`ByteArray.mk] false false false,
  .ctorInfo `ByteArray.mk 0 (.forallE (array ctors) bytes) `ByteArray 0 0 1 false,
  .defnInfo `ByteArray.size 0 (.forallE bytes natE) (.lam bytes (litE 0)) .safe,
  .defnInfo `ByteArray.getAsNat! 0 lookupTy (.lam bytes (.lam natE (litE 0))) .safe]

theorem signatures : check (fixture byte) ctors = true := by decide +kernel

theorem bad_element_type : check (fixture natE) ctors = false := by decide +kernel

theorem empty_and_nonempty (xs : List UInt8) :
    elaborate .v438 (fixture byte) xs = some (expand ctors xs) :=
  elaborate_iff.mpr ⟨rfl,ctors,check_iff.mp signatures,rfl⟩

theorem legacy (E : Env) (xs : List UInt8) : elaborate .v436 E xs = none := by
  cases h : elaborate .v436 E xs with
  | none => rfl
  | some => cases (elaborate_iff.mp h).1

theorem typed (xs : List UInt8) (pg : ProjGuardPolicy) (Γ : List LocalDecl) :
    TypedHasType true pg (fixture byte) (fun _ => False) 0 .safe Γ
      (expand ctors xs) bytes :=
  elaborate_typed (empty_and_nonempty xs)

theorem wrong_size :
    checkSize .strictNeverZero (fixture byte) [] 24 ctors [] = true ∧
    checkSize .strictNeverZero (fixture byte) [] 24 ctors [0] = false := by decide +kernel

theorem wrong_read :
    checkLookup .strictNeverZero (fixture byte) [] 24 ctors [0] = true ∧
    checkLookup .strictNeverZero (fixture byte) [] 24 ctors [1] = false := by decide +kernel

theorem boundary_values :
    result [] 0 = 0 ∧ result [0,255] 0 = 0 ∧ result [0,255] 1 = 255 ∧
    result [0,255] 2 = 0 ∧ result [0,255] (2^80) = 0 := by decide +kernel

def access (project : Bool) (n : _root_.Lean.Name) : Option Features :=
  if nameEqB n `ByteArray then some ⟨false,true,false,project,project⟩ else none

theorem data_permission :
    checkData (fixture byte) ctors (access true) 0 = true ∧
    checkData (fixture byte) ctors (access false) 0 = false ∧
    checkData (fixture byte) ctors (access true) 1 = false ∧
    checkData (fixture byte) ctors (fun _ => none) 0 = false := by decide +kernel

theorem projected (xs : List UInt8) (pg : ProjGuardPolicy) (Γ : List LocalDecl) :
    TypedDefEq true pg (fixture byte) (fun _ => False) 0 .safe Γ
      (.proj `ByteArray 0 (expand ctors xs)) (data xs) (array ctors) :=
  (data_sound data_permission.1 xs).2

end Mettapedia.Languages.Lean.Spec.Revision.Bytes.Controls
