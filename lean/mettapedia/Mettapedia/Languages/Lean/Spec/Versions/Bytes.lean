module

public import Mettapedia.Languages.Lean.Spec.Versions.Quotient

/-!
# Byte-array literals as typed constructor terms

A new literal can be interpreted without changing the host's literal
datatype. Resolve the names of the byte-array constructor and the parent
of the array constructor from the environment, then check the types at
which the declarations are used. Build the term with ordinary applications.

Checking these signatures suffices to type the expansion. It grants no
equation to a definition of size or indexing: such equations need a
separate justification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes

open _root_.Lean (Name)
open Lean4Lean Check
open NatLitArith (litE natE zeroE succC)

structure Constructors where
  arrayName : Name
  pack : Name
  deriving DecidableEq

def kind : Expr := .sort (.succ .zero)
def byte : Expr := .const `UInt8 []
def bytes : Expr := .const `ByteArray []
def list : Expr := .app (.const listName [.zero]) byte
def array (k : Constructors) : Expr := .app (.const k.arrayName [.zero]) byte
def byteOf (x : UInt8) : Expr := .app (.const `UInt8.ofNat []) (litE x.toNat)

def withByte (n : Name) : Expr := .app (.const n [.zero]) byte

def elements : List UInt8 → Expr
  | [] => withByte listNilName
  | x :: xs => .app (.app (withByte listConsName) (byteOf x)) (elements xs)

def data (xs : List UInt8) : Expr := .app (withByte `Array.mk) (elements xs)

def expand (k : Constructors) (xs : List UInt8) : Expr :=
  .app (.const k.pack []) (data xs)

/-- Require one actual byte-array constructor and an actual array
constructor. Their further typing obligations are checked below. -/
def resolve (E : Env) : Option Constructors :=
  match E.lookup `ByteArray, E.lookup `Array.mk with
  | some (.inductInfo _ _ _ _ _ _ _ [pack] ..), some (.ctorInfo _ _ _ family ..) =>
    some ⟨family,pack⟩
  | _,_ => none

/-- Type of a closed constant, or of a polymorphic constant applied
to the byte type at level zero. -/
def mono (E : Env) (n : Name) := constJ E 0 .safe n [] []

def atByte (E : Env) (n : Name) : Option Expr :=
  match constJ E 0 .safe n [.zero] [.zero] with
  | some (.forallE domain body) =>
    if domain.eqB kind then some (body.inst byte) else none
  | _ => none

structure Ready (E : Env) (k : Constructors) : Prop where
  constructors : resolve E = some k
  nat : E.lookup natName = some natInductInfo
  zero : mono E natZeroName = some natE
  succ : mono E natSuccName = some (.forallE natE natE)
  byteType : mono E `UInt8 = some kind
  fromNat : mono E `UInt8.ofNat = some (.forallE natE byte)
  nil : atByte E listNilName = some list
  cons : atByte E listConsName = some (.forallE byte (.forallE list list))
  arrayMk : atByte E `Array.mk = some (.forallE list (array k))
  result : mono E `ByteArray = some kind
  pack : mono E k.pack = some (.forallE (array k) bytes)

def resolved (E : Env) (k : Constructors) : Bool :=
  (resolve E).any fun found => nameEqB found.arrayName k.arrayName && nameEqB found.pack k.pack

theorem resolved_iff (E : Env) (k : Constructors) : resolved E k = true ↔ resolve E = some k := by
  cases h : resolve E with
  | none => simp [resolved,h]
  | some observed => cases k; cases observed; simp [resolved,h,nameEqB_iff]

def check (E : Env) (k : Constructors) : Bool :=
  resolved E k && foundB (E.lookup natName) natInductInfo &&
  decide (mono E natZeroName = some natE) &&
  decide (mono E natSuccName = some (.forallE natE natE)) &&
  decide (mono E `UInt8 = some kind) &&
  decide (mono E `UInt8.ofNat = some (.forallE natE byte)) &&
  decide (atByte E listNilName = some list) &&
  decide (atByte E listConsName = some (.forallE byte (.forallE list list))) &&
  decide (atByte E `Array.mk = some (.forallE list (array k))) &&
  decide (mono E `ByteArray = some kind) &&
  decide (mono E k.pack = some (.forallE (array k) bytes))

variable {E : Env} {k : Constructors} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {Γ : List LocalDecl} {n : Name} {T : Expr} {xs : List UInt8}

theorem check_iff : check E k = true ↔ Ready E k := by
  simp only [check, Bool.and_eq_true,resolved_iff,foundB_iff,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,l⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,l⟩

def elaborate (v : Revision) (E : Env) (xs : List UInt8) : Option Expr :=
  match v with
  | .v436 => none
  | .v438 => do
    let k ← resolve E
    if check E k then some (expand k xs) else none

theorem elaborate_iff {v : Revision} {term : Expr} :
    elaborate v E xs = some term ↔ v = .v438 ∧ ∃ k, Ready E k ∧ term = expand k xs := by
  cases v with
  | v436 => simp [elaborate]
  | v438 =>
    constructor
    · intro result
      cases h : resolve E with
      | none => simp [elaborate,h] at result
      | some k =>
        simp only [elaborate,h,Option.bind_eq_bind,Option.bind_some] at result
        split at result
        · exact ⟨rfl,k,check_iff.mp (by assumption),(Option.some.inj result).symm⟩
        · contradiction
    · rintro ⟨_,k,h,rfl⟩
      simp [elaborate,h.constructors,check_iff.mpr h]

local notation "Has" => TypedHasType true pg E eqs 0 _root_.Lean.DefinitionSafety.safe Γ

theorem Ready.applied (ok : Ready E k) (h : atByte E n = some T) :
    Has (withByte n) T := by
  unfold atByte at h
  split at h
  · rename_i domain body found
    split at h
    · rename_i same
      cases Expr.eqB_iff.mp same
      cases h
      exact .appDF (constJ_sound found) (constJ_sound ok.byteType)
    · contradiction
  · contradiction

theorem Ready.element (ok : Ready E k) (x : UInt8) : Has (byteOf x) byte := by
  have num : Has (litE x.toNat) natE :=
    NatLitArith.lit_refl rfl ok.nat (constJ_sound ok.zero) (constJ_sound ok.succ) _
  exact .appDF (constJ_sound ok.fromNat) num

theorem Ready.list (ok : Ready E k) (xs : List UInt8) : Has (elements xs) Bytes.list := by
  induction xs with
  | nil => exact ok.applied ok.nil
  | cons x xs ih => exact .appDF (.appDF (ok.applied ok.cons) (ok.element x)) ih

theorem Ready.data (ok : Ready E k) (xs : List UInt8) : Has (Bytes.data xs) (array k) :=
  .appDF (ok.applied ok.arrayMk) (ok.list xs)

theorem Ready.typed (ok : Ready E k) (xs : List UInt8) : Has (expand k xs) bytes :=
  .appDF (constJ_sound ok.pack) (ok.data xs)

theorem elaborate_typed {v : Revision} {term : Expr} (h : elaborate v E xs = some term) :
    Has term bytes := by
  obtain ⟨_,k,ok,rfl⟩ := elaborate_iff.mp h
  exact ok.typed xs

end Mettapedia.Languages.Lean.Spec.Revision.Bytes
