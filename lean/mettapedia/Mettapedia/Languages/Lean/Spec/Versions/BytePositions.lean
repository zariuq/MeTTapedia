module

public import Mettapedia.Languages.Lean.Spec.Versions.ByteDataField
public import Mettapedia.Languages.Lean.Spec.Versions.ConstructorLookup

/-!
# Positions in the original UTF-8 data

The two open equations from constructor lookup cover nonempty lists.
An independent empty-list equation licenses returning the caller's
default. All three are equations in the selected theory. The selector
can be a term in the caller's context and need not have a fixed name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open NatLitArith (litE natE)
open ConstructorLookup

namespace Bytes

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors}
    {f x δ : Expr} {i : Nat} {xs : List UInt8}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe

def selector (f : Expr) : ConstructorLookup.Family :=
  ⟨byte,list,withByte listConsName,f⟩

def query (f x i δ : Expr) := call (selector f) [δ] x i

def queryType := arrow list (arrow natE (arrow byte byte))

structure Selector (t : Theory) (Γ : List LocalDecl) (f : Expr) : Prop where
  typed : Derives t 0 .safe Γ f f queryType
  cons : WithLast t 0 .safe Γ (selector f) byte
  nil : Derives t 0 .safe (.cdecl byte :: .cdecl natE :: Γ)
    (query f.lift.lift (elements []) (.bvar 1) (.bvar 0)) (.bvar 0) byte

def answer (xs : List UInt8) (i : Nat) (δ : Expr) :=
  (xs[i]?.map byteOf).getD δ

theorem Ready.basis (ok : Ready t.visible k) (closed : EnvClosed t.visible t.equations) :
    LiteralFunctions.Basis t 0 .safe Γ :=
  ⟨closed,ok.nat,Core.lift (Check.constJ_sound ok.zero),Core.lift (Check.constJ_sound ok.succ)⟩

theorem Selector.empty (ok : Selector t Γ f) (closed : EnvClosed t.visible t.equations)
    (given : J Γ δ δ byte) (index : J Γ x x natE) :
    J Γ (query f (elements []) x δ) δ byte := by
  have one := ok.nil.inst_cdecl closed (given.weak closed (.cdecl natE))
  have two := one.inst_cdecl closed index
  simp only [query,call,selector,Expr.appN,app_subst,var_zero,Expr.inst_bvar_succ,
    cancel] at two
  exact two

theorem Selector.position (ok : Selector t Γ f) (ready : Ready t.visible k)
    (closed : EnvClosed t.visible t.equations) (given : J Γ δ δ byte)
    (members : J Γ x (elements xs) list) (i : Nat) :
    J Γ (query f x (litE i) δ) (answer xs i δ) byte := by
  have laws := ok.cons.apply closed given
  have suffixes : ApplicationSpine (J Γ) (arrow byte byte) [δ] [δ] byte :=
    .arg given .nil
  have numbers := ready.basis (Γ := Γ) closed
  induction xs generalizing x i with
  | nil =>
    have index := numbers.numeral i
    have same := call_congr (F := selector f) ok.typed suffixes members index
    exact .trans same (ok.empty closed given index)
  | cons h tail ih =>
    have head : J Γ (byteOf h) (byteOf h) byte := ready.byte_revised h
    have rest : J Γ (elements tail) (elements tail) list := ready.elements_revised tail
    cases i with
    | zero =>
      have same := call_congr (F := selector f) ok.typed suffixes members (numbers.constructor 0)
      exact .trans same (first closed laws head rest numbers.zero)
    | succ i =>
      have same := call_congr (F := selector f) ok.typed suffixes members (numbers.constructor (i+1))
      exact .trans same (.trans (next closed laws head rest (numbers.numeral i)) (ih rest i))

end Bytes

namespace Text

open Bytes

def dataField (k : Constructors) (e : Expr) :=
  Expr.proj k.arrayName 0 (.proj `ByteArray 0 (field e))

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors} {s : String} {f δ e : Expr}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

theorem position (given : render t k s = some e)
    (allowed : t.allow Features.projections stringName) (access : sequence t k)
    (closed : EnvClosed t.visible t.equations) (law : Selector t Γ f) (fallback : J δ δ byte)
    (i : Nat) :
    J (query f (dataField k e) (litE i) δ) (answer (utf8 s) i δ) byte :=
  law.position (sequence_iff.mp access).bytes.ready closed fallback (read_list given allowed access) i

end Text
end Mettapedia.Languages.Lean.Spec.Revision
