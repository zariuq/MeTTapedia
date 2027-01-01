module

public import Mettapedia.Languages.Lean.Spec.Versions.ByteProjection
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck

/-!
# Byte-array observations in the revised judgment

A byte sequence specifies the result of reading field zero. A term with
that observation need not itself be a constructor application. The
conversion to a constructor uses the separate eta permission. This
distinction is important even when the declaration is nonrecursive.

The model uses object expressions for representatives of the literal.
It is parametric in the representative and does not add a byte literal
to the earlier expression syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes

open _root_.Lean (Name)
open Lean4Lean Check
open NatLitArith (litE natE)

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors} {xs : List UInt8}
  {e x y : Expr} {n : Name} {T : Expr}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

private theorem typedConst (found : mono t.visible n = some T) :
    J (.const n []) (.const n []) T :=
  Core.lift (constJ_sound found)

theorem Ready.applied_revised (ok : Ready t.visible k) (h : atByte t.visible n = some T) :
    J (withByte n) (withByte n) T := by
  unfold atByte at h
  split at h
  · rename_i domain body found
    split at h
    · rename_i same
      cases Expr.eqB_iff.mp same
      cases h
      exact .appDF (Core.lift (constJ_sound found)) (typedConst ok.byteType)
    · contradiction
  · contradiction

private theorem numeral (ok : Ready t.visible k) (i : Nat) :
    J (litE i) (litE i) natE := by
  have build : J (natLitToConstructor i) (natLitToConstructor i) natE := by
    induction i with
    | zero => exact typedConst ok.zero
    | succ i ih =>
      have step := Derives.natLitDF (n := i) ok.nat ih
      exact .appDF (A := natE) (B := natE) (typedConst ok.succ) (.trans step (.symm step))
  have red := Derives.natLitDF (n := i) ok.nat build
  exact .trans red (.symm red)

theorem Ready.byte_revised (ok : Ready t.visible k) (x : UInt8) :
    J (byteOf x) (byteOf x) byte :=
  .appDF (A := natE) (B := byte) (typedConst ok.fromNat) (numeral ok _)

theorem Ready.elements_revised (ok : Ready t.visible k) (xs : List UInt8) :
    J (elements xs) (elements xs) Bytes.list := by
  induction xs with
  | nil => exact ok.applied_revised ok.nil
  | cons x xs ih =>
    exact .appDF (A := Bytes.list) (B := Bytes.list)
      (.appDF (A := byte) (B := .forallE Bytes.list Bytes.list) (ok.applied_revised ok.cons) (ok.byte_revised x)) ih

theorem Ready.data_revised (ok : Ready t.visible k) (xs : List UInt8) :
    J (Bytes.data xs) (Bytes.data xs) (array k) :=
  .appDF (A := Bytes.list) (B := array k) (ok.applied_revised ok.arrayMk) (ok.elements_revised xs)

theorem Ready.typed_revised (ok : Ready t.visible k) (xs : List UInt8) :
    J (expand k xs) (expand k xs) bytes :=
  .appDF (A := array k) (B := bytes) (typedConst ok.pack) (ok.data_revised xs)

def payload (t : Theory) (k : Constructors) : Bool :=
  t.revision == .v438 && checkData t.visible k t.index 0

def compareConstructor (t : Theory) (k : Constructors) : Bool :=
  payload t k && t.allow Features.eta `ByteArray

structure Access (t : Theory) (k : Constructors) : Prop where
  revision : t.revision = .v438
  project : t.allow Features.projections `ByteArray
  ready : Ready t.visible k
  inductiveType : t.visible.lookup `ByteArray = some (family k)
  constructorInfo : t.visible.lookup k.pack = some (packInfo k)
  arrayType : atByte t.visible k.arrayName = some kind

theorem payload_sound (yes : payload t k) : Access t k := by
  simp only [payload,checkData,Bool.and_eq_true,beq_iff_eq,
    check_iff,foundB_iff,decide_eq_true_eq] at yes
  obtain ⟨rev,⟨⟨⟨⟨⟨_,project⟩,ready⟩,ind⟩,ctor⟩,arr⟩⟩ := yes
  refine ⟨rev,?_,ready,ind,ctor,arr⟩
  rw [Theory.allow,Bool.or_eq_true]
  exact .inr project

theorem Access.project_equal (a : Access t k) (equal : J x y bytes) :
    J (.proj `ByteArray 0 x) (.proj `ByteArray 0 y) (array k) := by
  refine .projLiteral (ΓT := []) (ΔC := [array k]) (lT := .succ .zero)
    (ls := []) (params := []) (indices := []) (BC := bytes)
    (fieldLvl := .succ .zero) (rTys := [.forallE (array k) bytes])
    (stepDoms := []) (stepBodies := []) (finalBody := bytes) a.project
    a.inductiveType a.constructorInfo rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ m => nomatch m) ?_ (Core.lift (constJ_sound a.ready.result)) equal rfl rfl rfl rfl
    (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) rfl
    (a.ready.applied_revised a.arrayType) ?_
  · simp [Expr.forallTel,array,byte,bytes,Expr.LevelWF,VLevel.WF]
  · rw [Theory.fieldGuard,a.revision]
    exact fun _ h => h

structure Observed (t : Theory) (k : Constructors) (Γ : List LocalDecl)
    (xs : List UInt8) (e : Expr) : Prop where
  typed : Derives t 0 .safe Γ e e bytes
  field : Derives t 0 .safe Γ (.proj `ByteArray 0 e) (data xs) (array k)

/-- There is always a representative under the checked signature.
The projection itself uses no eta conversion. -/
theorem Access.realize (ok : Access t k) (xs : List UInt8) :
    Observed t k Γ xs (expand k xs) := by
  have made : J (expand k xs) (expand k xs) bytes := ok.ready.typed_revised xs
  have items : J (data xs) (data xs) (array k) := ok.ready.data_revised xs
  have project := ok.project_equal made
  have only (j : Fin 1) : j = 0 := Fin.ext (by omega)
  refine ⟨made,.projBeta (ΔC := [array k])
    (ls := []) (BC := bytes) (args := [data xs])
    (aTys := [.forallE (array k) bytes,bytes]) (aDoms := [array k]) (aBodies := [bytes])
    ok.project ok.inductiveType ok.constructorInfo rfl rfl (by decide) rfl rfl rfl rfl
    rfl rfl ?_ ?_ ?_ project items⟩
  · intro j
    rw [only j]
    rfl
  · intro j
    rw [only j]
    rfl
  · intro j
    rw [only j]
    exact items

theorem Observed.to_constructor (seen : Observed t k Γ xs e)
    (yes : compareConstructor t k) : J e (expand k xs) bytes := by
  obtain ⟨dataOK,etaOK⟩ := Bool.and_eq_true_iff.mp yes
  have access := payload_sound dataOK
  have rewrap : J (.app (.const k.pack []) (.proj `ByteArray 0 e)) (expand k xs) bytes :=
    .appDF (A := array k) (B := bytes) (typedConst access.ready.pack) seen.field
  refine .trans ?_ rewrap
  exact .structEta (ΔC := [array k]) (BC := bytes)
    (ls := []) (params := []) etaOK access.inductiveType access.constructorInfo
    rfl rfl rfl seen.typed (.trans rewrap (.symm rewrap))

/-- The projections determine the whole object precisely by the
available eta rule. The representatives can be different terms. -/
theorem extensional (yes : compareConstructor t k)
    (left : Observed t k Γ xs e) (right : Observed t k Γ xs x) : J e x bytes :=
  .trans (left.to_constructor yes) (.symm (right.to_constructor yes))

end Mettapedia.Languages.Lean.Spec.Revision.Bytes
