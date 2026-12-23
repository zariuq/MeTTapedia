module

public import Mettapedia.Languages.Lean.Spec.Versions.Bytes
public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-!
# Canonical byte array fields

The payload of a byte array is a JSON string. Decode JSON escapes first,
then inspect the UTF-8 bytes of the resulting string. The JSON reader
accepts uppercase digits in a Unicode escape, but a byte array field
admits only pairs of lowercase hexadecimal digits. This module starts
at an already selected JSON value. Declaration order, format selection
and the rest of the record remain the caller's responsibility.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes.Payload

open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (JVal hexVal DecodeOutcome)

def digit (i : Nat) : UInt8 := (if i < 10 then 48 + i else 87 + i).toUInt8
def high (x : UInt8) := digit (x.toNat / 16)
def low (x : UInt8) := digit (x.toNat % 16)

def pair (a b : UInt8) : Option UInt8 := do
  let x := UInt8.ofNat (16 * (← hexVal a) + (← hexVal b))
  if a == high x && b == low x then some x else none

private theorem read_digit (i : Nat) (bound : i < 16) : hexVal (digit i) = some i :=
  (show ∀ j : Fin 16, hexVal (digit j) = some j.val by decide +kernel) ⟨i,bound⟩

theorem read_pair (x : UInt8) : pair (high x) (low x) = some x := by
  have bound : x.toNat < 256 := UInt8.toNat_lt x
  have part : 16 * (x.toNat / 16) + (x.toNat % 16) = x.toNat := Nat.div_add_mod _ _
  simp only [pair,Option.bind_eq_bind,Option.bind_some,high,low,read_digit _ (by omega : x.toNat / 16 < 16),
    read_digit _ (by omega : x.toNat % 16 < 16),part]
  simp

theorem pair_iff {a b x : UInt8} : pair a b = some x ↔ a = high x ∧ b = low x := by
  constructor
  · intro ok
    simp only [pair,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨i,_,j,_,r⟩ := ok
    split at r
    · rename_i encoded
      cases r
      simpa using encoded
    · contradiction
  · rintro ⟨rfl,rfl⟩
    exact read_pair x

def encode : List UInt8 → List UInt8
  | [] => []
  | x :: xs => high x :: low x :: encode xs

def scan : List UInt8 → List UInt8 → Option (List UInt8)
  | [], rev => some rev.reverse
  | [_], _ => none
  | a :: b :: more, rev => do
    let x ← pair a b
    scan more (x :: rev)

def decode (text : List UInt8) := scan text []

theorem encoded_size (xs : List UInt8) : (encode xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [encode,ih,Nat.mul_add]

theorem scan_iff {text rev ys : List UInt8} : scan text rev = some ys ↔
    ∃ xs, text = encode xs ∧ ys = rev.reverse ++ xs := by
  induction text,rev using scan.induct with
  | case1 rev =>
    constructor
    · intro ok
      cases ok
      exact ⟨[],rfl,(List.append_nil _).symm⟩
    · rintro ⟨_|⟨x,xs⟩,h,rfl⟩
      · simp [scan]
      · contradiction
  | case2 =>
    constructor
    · intro h
      contradiction
    · rintro ⟨_|⟨x,xs⟩,h,_⟩ <;> simp [encode] at h
  | case3 a b more rev ih =>
    simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,pair_iff]
    constructor
    · rintro ⟨x,⟨rfl,rfl⟩,h⟩
      obtain ⟨xs,rfl,rfl⟩ := (ih x).mp h
      exact ⟨x::xs,rfl,by simp⟩
    · rintro ⟨_|⟨x,xs⟩,h,rfl⟩
      · contradiction
      · simp only [encode,List.cons.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨x,⟨rfl,rfl⟩,(ih x).mpr ⟨xs,rfl,by simp⟩⟩

theorem decode_iff {text xs : List UInt8} : decode text = some xs ↔ text = encode xs := by
  simp [decode,scan_iff]

theorem read_encoded (xs : List UInt8) : decode (encode xs) = some xs := decode_iff.mpr rfl

def field : JVal → Option (List UInt8)
  | .str text => decode text.toUTF8.data.toList
  | _ => none

theorem field_iff {raw : JVal} {xs : List UInt8} : field raw = some xs ↔
    ∃ text, raw = .str text ∧ text.toUTF8.data.toList = encode xs := by
  cases raw <;> simp [field,decode_iff]

def term (v : Revision) (E : Env) (raw : JVal) : Option Expr :=
  (field raw).bind (elaborate v E)

theorem term_iff {v : Revision} {E : Env} {raw : JVal} {e : Expr} :
    term v E raw = some e ↔
      v = .v438 ∧ ∃ text xs k, raw = .str text ∧ text.toUTF8.data.toList = encode xs ∧
        Ready E k ∧ e = expand k xs := by
  simp only [term,Option.bind_eq_some_iff,field_iff,elaborate_iff]
  constructor
  · rintro ⟨xs,⟨text,rfl,spelling⟩,rfl,k,ready,rfl⟩
    exact ⟨rfl,text,xs,k,rfl,spelling,ready,rfl⟩
  · rintro ⟨rfl,text,xs,k,rfl,spelling,ready,rfl⟩
    exact ⟨xs,⟨text,rfl,spelling⟩,rfl,k,ready,rfl⟩

theorem term_typed {v : Revision} {E : Env} {raw : JVal} {e : Expr}
    {pg : ProjGuardPolicy} {eqs : Equation → Prop} {Γ : List LocalDecl}
    (ok : term v E raw = some e) :
    TypedHasType true pg E eqs 0 .safe Γ e bytes := by
  obtain ⟨_,_,xs,k,_,_,ready,rfl⟩ := term_iff.mp ok
  exact ready.typed xs

/-- A malformed payload is rejected only in a profile that specifies
its syntax. An unrecognized signature gives no typed translation. -/
def read (v : Revision) (E : Env) (raw : JVal) : DecodeOutcome Expr :=
  match v with
  | .v436 => .declined "byteArrayVal unavailable in this export version"
  | .v438 =>
    match field raw with
    | none => .rejected "byteArrayVal requires a string of lowercase hexadecimal pairs"
    | some xs => match elaborate .v438 E xs with
      | none => .declined "unrecognized byte array signature"
      | some e => .ok e

theorem read_ok_iff {v : Revision} {E : Env} {raw : JVal} {e : Expr} :
    read v E raw = .ok e ↔ term v E raw = some e := by
  cases v with
  | v436 => simp [read,term_iff]
  | v438 =>
    cases h : field raw with
    | none => simp [read,term,h]
    | some xs => cases k : elaborate .v438 E xs <;> simp [read,term,h,k]

theorem read_rejected_iff {v : Revision} {E : Env} {raw : JVal} :
    (∃ msg, read v E raw = .rejected msg) ↔ v = .v438 ∧ field raw = none := by
  cases v with
  | v436 => simp [read]
  | v438 =>
    cases h : field raw with
    | none => simp [read,h]
    | some xs => cases k : elaborate .v438 E xs <;> simp [read,h,k]

theorem well_formed :
    field (.str "") = some [] ∧ field (.str "007f80ff") = some [0,127,128,255] ∧
    field (.str "61c3a9") = some [97,195,169] := by decide +kernel

theorem malformed :
    field (.str "AB") = none ∧ field (.str "abc") = none ∧ field (.str "zz") = none ∧
    field (.str "0xab") = none ∧ field (.arr #[.nat 171]) = none := by decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.Bytes.Payload
