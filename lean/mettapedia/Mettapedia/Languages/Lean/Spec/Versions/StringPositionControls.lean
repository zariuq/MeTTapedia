module

public import Mettapedia.Languages.Lean.Spec.Versions.StringEncoder
public import Mettapedia.Languages.Lean.Spec.Versions.StringMajorControls

/-!
# Separating observations of bytes and text

The two strings share a zero byte and six initial bytes in total.
An encoder may return one of them for every input. An observation
at position six still distinguishes them, even with no record eta.
Failure of a requested observation is a fact about the indicated
method. It is not a general theorem of nonconversion.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Library

open Bytes ConstructorLookup
open NatLitArith (litE natE zeroE succE)

local notation "J" => Derives (target false) 0 _root_.Lean.DefinitionSafety.safe []

/-- In this library UInt8 is an alias of Nat and the conversion is
the identity. Neither property was used by the projection theorems. -/
theorem alias_byte : J byte natE kind :=
  .delta (ci := .defnInfo `UInt8 0 kind natE .safe) (val := natE)
    rfl (by decide) rfl (by decide) (by decide) (fun _ m => nomatch m) rfl

theorem decoded (x : UInt8) : J (byteOf x) (litE x.toNat) natE := by
  let T := Expr.forallE natE byte
  let body := Expr.lam natE (.bvar 0)
  have f : J (.const `UInt8.ofNat []) body T :=
    .delta (ci := .defnInfo `UInt8.ofNat 0 T body .safe) (val := body)
      rfl (by decide) rfl (by decide +revert) (by decide +revert) (fun _ m => nomatch m) rfl
  have n := (entry_ready.basis (Γ := []) (extended false).valid.hidden).numeral x.toNat
  have applied := Derives.appDF (A := natE) (B := byte) f n
  exact .trans (.defeqDF alias_byte applied)
    (.beta (e := .bvar 0) (B := natE) (.bvar .zeroC) n)

def octet (s : String) (i : Nat) (d : UInt8) := (utf8 s)[i]?.getD d

theorem numeric (s : String) (i : Nat) (d : UInt8) :
    J (item s i d) (litE (octet s i d).toNat) natE :=
  .trans (.defeqDF alias_byte (at_position s i d)) (decoded _)

namespace Encoder

def request (t : Theory) (s : String) (i : Nat) (d : UInt8) : Option Nat := do
  let bytes ← Text.readField t constructors stringName 0 (.lit (.strVal s))
  return (bytes[i]?.getD d).toNat

theorem request_iff {hide : Bool} {w s : String} {i n : Nat} {d : UInt8} :
    request (withEncoder hide w) s i d = some n ↔ n = (octet s i d).toNat := by
  simp [request,projects,octet,eq_comm]

theorem request_sound {hide : Bool} {w s : String} {i n : Nat} {d : UInt8}
    (seen : request (withEncoder hide w) s i d = some n) :
    Derives (withEncoder hide w) 0 .safe [] (item s i d) (litE n) natE := by
  rw [request_iff.mp seen]
  exact (numeric s i d).weakenTheory (grows hide w)

def smiling := "\x00é😀"
def beaming := "\x00é😁"

theorem contents :
    utf8 smiling = [0,195,169,240,159,152,128] ∧
    utf8 beaming = [0,195,169,240,159,152,129] := by
  decide +kernel

theorem changed (hide : Bool) :
    request (withEncoder hide smiling) beaming 6 17 ≠ some 128 ∧
    request (withEncoder hide smiling) beaming 6 17 = some 129 ∧
    request (withEncoder hide smiling) smiling 6 17 = some 128 := by
  rw [ne_eq,request_iff,request_iff,request_iff]
  decide +kernel

theorem observed_change (hide : Bool) :
    Derives (withEncoder hide smiling) 0 .safe [] (item beaming 6 17) (litE 129) natE ∧
    Derives (withEncoder hide smiling) 0 .safe [] (litE 128) (item smiling 6 17) natE :=
  ⟨request_sound (changed hide).2.1, .symm (request_sound (changed hide).2.2)⟩

theorem beyond_end (hide : Bool) :
    request (withEncoder hide smiling) smiling 8 17 ≠ some 0 ∧
    request (withEncoder hide smiling) smiling 8 17 = some 17 ∧
    request (withEncoder hide smiling) smiling 7 17 = some 17 ∧
    request (withEncoder hide smiling) smiling 0 17 = some 0 := by
  rw [ne_eq,request_iff,request_iff,request_iff,request_iff]
  decide +kernel

end Encoder

theorem raw_non_utf8 :
    Bytes.readField source constructors `ByteArray 0 [0,255] = some (data [0,255]) ∧
    Bytes.readField source constructors `ByteArray 0 [0,254] ≠ some (data [0,255]) ∧
    Bytes.readField source constructors `ByteArray 1 [0,255] = none := by
  refine ⟨Bytes.readField_iff.mpr ⟨rfl,rfl,payload_sound (by decide +kernel),rfl⟩,?_,rfl⟩
  intro wrong
  have eq := data_inj.mp (Bytes.readField_iff.mp wrong).2.2.2
  exact (by decide +kernel : [0,255] ≠ ([0,254] : List UInt8)) eq

/-- A well-typed alternative program changes the trailing operand
from the caller's default to the head. Its open successor equation
exhibits the changed operand. -/
theorem changed_operand :
    let F := selector operator
    Derives (target true) 0 .safe (.cdecl byte :: scope F [])
      (.app (atSucc F).lift (.bvar 0)) (.app (recur F).lift (.bvar 3)) byte := by
  apply Core.typed (fuel := 60) (laws true).laws
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.Text.Library
