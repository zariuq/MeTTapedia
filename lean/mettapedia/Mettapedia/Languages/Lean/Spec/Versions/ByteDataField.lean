module

public import Mettapedia.Languages.Lean.Spec.Versions.StringDirect

/-!
# Projection through a string, a byte array and an array

Each projection consults the permission of its own structure. The
resulting list contains the original bytes in order, even when the
String, ByteArray and Array eta permissions are all disabled.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Lean4Lean Check

namespace Bytes

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors} {xs : List UInt8}
    {x y : Expr}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

def itemType := Expr.sort (.succ (.param 0))
def vectorAt (name : _root_.Lean.Name) (level : VLevel) (i : Nat) :=
  Expr.app (.const name [level]) (.bvar i)
def inputAt (k : Constructors) (l : VLevel) :=
  Expr.forallE (vectorAt listName l 0) (vectorAt k.arrayName l 1)

def arrayHeader (k : Constructors) :=
  ConstInfo.inductInfo k.arrayName 1 (.forallE itemType itemType) 1 0 0
    [k.arrayName] [`Array.mk] false false false

def arrayCtor (k : Constructors) :=
  ConstInfo.ctorInfo `Array.mk 1 (.forallE itemType (inputAt k (.param 0))) k.arrayName 0 1 1 false

def sequence (t : Theory) (k : Constructors) :=
  payload t k && t.allow Features.projections k.arrayName &&
  foundB (t.visible.lookup k.arrayName) (arrayHeader k) &&
  foundB (t.visible.lookup `Array.mk) (arrayCtor k) &&
  decide (atByte t.visible listName = some kind)

structure ArrayAccess (t : Theory) (k : Constructors) : Prop where
  bytes : Access t k
  project : t.allow Features.projections k.arrayName
  header : t.visible.lookup k.arrayName = some (arrayHeader k)
  ctor : t.visible.lookup `Array.mk = some (arrayCtor k)
  element : atByte t.visible listName = some kind

theorem sequence_iff : sequence t k ↔ ArrayAccess t k := by
  simp only [sequence,Bool.and_eq_true,payload_iff,foundB_iff,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩

private theorem next (k : Constructors) :
    (inputAt k .zero).inst byte = .forallE list (array k) := by
  simp [inputAt,vectorAt,Expr.inst,Expr.instVar,byte,list,array,Expr.liftN]

theorem ArrayAccess.project_equal (a : ArrayAccess t k) (equal : J x y (array k)) :
    J (.proj k.arrayName 0 x) (.proj k.arrayName 0 y) list := by
  refine .projLiteral (ΓT := [itemType]) (ΔC := [itemType,vectorAt listName (.param 0) 0])
    (lT := .succ (.param 0)) (ls := [.zero]) (params := [byte]) (indices := [])
    (BC := vectorAt k.arrayName (.param 0) 1) (fieldLvl := .succ .zero)
    (rTys := [.forallE kind (inputAt k .zero),.forallE list (array k)])
    (stepDoms := [kind]) (stepBodies := [inputAt k .zero]) (finalBody := array k)
    a.project a.header a.ctor rfl rfl (by decide) rfl rfl rfl rfl
    (by decide) ?_ (a.bytes.ready.applied_revised a.bytes.arrayType) equal rfl rfl rfl rfl
    ?_ ?_ ?_ rfl (a.bytes.ready.applied_revised a.element) ?_
  · simp [Expr.forallTel,itemType,vectorAt,Expr.LevelWF,VLevel.WF]
  · intro j
    rw [show j = 0 by apply Fin.ext; omega]
    rfl
  · intro j
    rw [show j = 0 by apply Fin.ext; omega]
    exact congrArg some (next k).symm
  · intro j narrow
    omega
  · rw [Theory.fieldGuard,a.bytes.revision]
    exact fun _ h => h

theorem ArrayAccess.flatten (a : ArrayAccess t k) (xs : List UInt8) :
    J (.proj k.arrayName 0 (data xs)) (elements xs) list := by
  have values : J (elements xs) (elements xs) list := a.bytes.ready.elements_revised xs
  have made : J (data xs) (data xs) (array k) := a.bytes.ready.data_revised xs
  have either : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  refine .projBeta (ΔC := [itemType,vectorAt listName (.param 0) 0]) (ls := [.zero])
    (BC := vectorAt k.arrayName (.param 0) 1) (args := [byte,elements xs])
    (aTys := [.forallE kind (inputAt k .zero),.forallE list (array k),array k])
    (aDoms := [kind,list]) (aBodies := [inputAt k .zero,array k])
    a.project a.header a.ctor rfl rfl (by decide) rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ (a.project_equal made) values
  · intro j
    rcases either j with rfl | rfl <;> rfl
  · intro j
    rcases either j with rfl | rfl
    · exact congrArg some (next k).symm
    · rfl
  · intro j
    rcases either j with rfl | rfl
    · exact Core.lift (constJ_sound a.bytes.ready.byteType)
    · exact values

theorem Observed.contents (obs : Observed t k Γ xs x) (ok : sequence t k) :
    J (.proj k.arrayName 0 (.proj `ByteArray 0 x)) (elements xs) list := by
  have a := sequence_iff.mp ok
  exact .trans (a.project_equal obs.field) (a.flatten xs)

end Bytes

namespace Text

open Bytes

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors}
    {s : String} {e b : Expr}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

theorem Observed.byte_field (obs : Observed t k Γ s e b) (ok : payload t k) :
    J (.proj `ByteArray 0 (field e)) (data (utf8 s)) (array k) :=
  .trans ((payload_sound ok).project_equal obs.octets) obs.content.field

theorem Observed.list_field (obs : Observed t k Γ s e b) (ok : sequence t k) :
    J (.proj k.arrayName 0 (.proj `ByteArray 0 (field e))) (elements (utf8 s)) Bytes.list := by
  have a := sequence_iff.mp ok
  exact .trans (a.project_equal (obs.byte_field (payload_iff.mpr a.bytes))) (a.flatten _)

theorem read_list (given : render t k s = some e)
    (allowed : t.allow Features.projections stringName) (ok : sequence t k) :
    J (.proj k.arrayName 0 (.proj `ByteArray 0 (field e))) (elements (utf8 s)) Bytes.list :=
  (observed given allowed (payload_iff.mpr (sequence_iff.mp ok).bytes)).list_field ok

end Text
end Mettapedia.Languages.Lean.Spec.Revision
