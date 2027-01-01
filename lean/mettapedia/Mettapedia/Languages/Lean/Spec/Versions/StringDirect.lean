module

public import Mettapedia.Languages.Lean.Spec.Versions.StringObservations

/-!
# Direct string observations of the submitted UTF-8 bytes

The earlier expression syntax has no byte-literal node. The result
of the source projection below is the actual byte sequence. Its typed
interpretation uses the byte-array representative, with no equation
identifying a string with the output of a character-list encoder.

Failure of this direct method leaves other sources of evidence open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open _root_.Lean (Name)

namespace Bytes

/-- Constructor syntax records the sequence without truncation.
These are injectivity statements in the syntax. No injectivity of
a user definition of UInt8.ofNat is required. -/
theorem byteOf_inj {x y : UInt8} : byteOf x = byteOf y ↔ x = y := by
  simp [byteOf,NatLitArith.litE,UInt8.toNat_inj]

theorem elements_inj {xs ys : List UInt8} : elements xs = elements ys ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [elements,withByte]
  | cons x xs ih =>
    cases ys with
    | nil => simp [elements,withByte]
    | cons y ys => simp [elements,byteOf_inj,ih]

theorem data_inj {xs ys : List UInt8} : data xs = data ys ↔ xs = ys := by
  simp [data,elements_inj]

theorem expand_inj {k : Constructors} {xs ys : List UInt8} :
    expand k xs = expand k ys ↔ xs = ys := by
  simp [expand,data_inj]

theorem payload_iff {t : Theory} {k : Constructors} : payload t k ↔ Access t k := by
  refine ⟨payload_sound,fun ok => ?_⟩
  have projection := ok.project
  simp only [Theory.allow,ok.revision] at projection
  simp only [payload,checkData,Bool.and_eq_true,beq_iff_eq,
    check_iff,Check.foundB_iff,decide_eq_true_eq]
  exact ⟨ok.revision,⟨⟨⟨⟨⟨trivial,projection⟩,ok.ready⟩,ok.inductiveType⟩,ok.constructorInfo⟩,ok.arrayType⟩⟩

end Bytes

namespace Text

open Bytes

variable {t u : Theory} {Γ : List LocalDecl} {d : Shape} {k l : Constructors}
    {s : String} {x e : Expr} {n : Name} {i : Nat} {xs ys : List UInt8}

/-- A constructor expression for a string. This is meaningful even in
an earlier theory with a byte-backed String and no character encoder.
It gives no permission to unfold the literal. -/
def realize (E : Env) (k : Constructors) (s : String) : Option Expr := do
  let d ← Shape.parse E
  if d.describes E && Bytes.check E k then
    let proof ← d.proposal E
    return d.wrap (expand k (utf8 s)) proof
  else none

theorem realize_iff {E : Env} :
    realize E k s = some e ↔
      ∃ d : Shape, Shape.parse E = some d ∧ d.describes E ∧ Bytes.Ready E k ∧
        ∃ p, d.proposal E = some p ∧ e = d.wrap (expand k (utf8 s)) p := by
  constructor
  · intro yes
    obtain ⟨shape,read,yes⟩ := Option.bind_eq_some_iff.mp yes
    split at yes
    · rename_i conditions
      obtain ⟨checked,ready⟩ := Bool.and_eq_true_iff.mp conditions
      obtain ⟨proof,chosen,yes⟩ := Option.bind_eq_some_iff.mp yes
      exact ⟨shape,read,checked,check_iff.mp ready,proof,chosen,(Option.some.inj yes).symm⟩
    · contradiction
  · rintro ⟨shape,read,checked,ready,proof,chosen,rfl⟩
    simp [realize,read,checked,check_iff.mpr ready,chosen]

/-- Only the later revision uses this expression for the literal's
byte view. The earlier revision computes through the character encoder. -/
def render (t : Theory) (k : Constructors) (s : String) : Option Expr :=
  if t.revision == .v438 then realize t.visible k s else none

theorem render_iff :
    render t k s = some e ↔
      ∃ d : Shape, d.Installed t ∧ Bytes.Ready t.visible k ∧
        ∃ p, d.proposal t.visible = some p ∧ e = d.wrap (expand k (utf8 s)) p := by
  constructor
  · intro yes
    unfold render at yes
    split at yes
    · rename_i newer
      obtain ⟨shape,_,checked,other⟩ := realize_iff.mp yes
      exact ⟨shape,Shape.present_iff.mp (Bool.and_eq_true_iff.mpr ⟨newer,checked⟩),other⟩
    · contradiction
  · rintro ⟨shape,installed,more⟩
    obtain ⟨newer,checked⟩ := Bool.and_eq_true_iff.mp (Shape.present_iff.mpr installed)
    simp only [render,newer,↓reduceIte]
    exact realize_iff.mpr ⟨shape,installed.read,checked,more⟩

/-- Side conditions of direct realization. Every part is independent
of both the text and the operation used to observe it. -/
def Available (t : Theory) (k : Constructors) : Prop :=
  Bytes.Ready t.visible k ∧ ∃ d : Shape, d.Installed t ∧
    ∀ g ∈ d.condition, ∃ p c, g.Reduces t.visible p ∧ NullaryProof t.visible p c

theorem available_iff : (render t k s).isSome ↔ Available t k := by
  constructor
  · intro yes
    obtain ⟨e,good⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨shape,ok,ready,_,proof,_⟩ := render_iff.mp good
    exact ⟨ready,shape,ok,Shape.proposal_iff.mp (Option.isSome_iff_exists.mpr ⟨_,proof⟩)⟩
  · rintro ⟨ready,shape,ok,proof⟩
    obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp (Shape.proposal_iff.mpr proof)
    exact Option.isSome_iff_exists.mpr ⟨_,render_iff.mpr ⟨shape,ok,ready,p,found,rfl⟩⟩

theorem unavailable_iff : render t k s = none ↔ ¬ Available t k := by
  rw [← available_iff (s := s)]
  cases render t k s <;> simp

/-- This result is a byte literal. There is no reduction of the
proof field, no lookup of a character encoder and no eta test. -/
def readField (t : Theory) (k : Constructors) (n : Name) (i : Nat) :
    Expr → Option (List UInt8)
  | .lit (.strVal s) =>
    if nameEqB n stringName && i == 0 && t.allow Features.projections stringName &&
        (render t k s).isSome then some (utf8 s) else none
  | _ => none

theorem readField_iff :
    readField t k n i x = some xs ↔
      ∃ s, x = .lit (.strVal s) ∧ n = stringName ∧ i = 0 ∧
        t.allow Features.projections stringName ∧ Available t k ∧ xs = utf8 s := by
  cases x <;> simp [readField]
  case lit a =>
    cases a with
    | natVal => simp
    | strVal s =>
      simp [nameEqB_iff,available_iff,and_assoc,eq_comm (a := xs)]

theorem readField_none :
    readField t k n i (.lit (.strVal s)) = none ↔
      n ≠ stringName ∨ i ≠ 0 ∨ t.allow Features.projections stringName = false ∨ ¬ Available t k := by
  simp only [readField,ite_eq_right_iff,Bool.and_eq_true,nameEqB_iff,beq_iff_eq,
    available_iff,reduceCtorEq,imp_false]
  grind

/-- In particular, substituting a different definition of a named
encoder cannot change a successful result. -/
theorem invariant (left : readField t k n i x = some xs)
    (right : readField u l n i x = some ys) : xs = ys := by
  obtain ⟨a,rfl,_,_,_,_,rfl⟩ := readField_iff.mp left
  obtain ⟨b,same,_,_,_,_,rfl⟩ := readField_iff.mp right
  cases same
  rfl

theorem utf8_inj {a b : String} : utf8 a = utf8 b ↔ a = b :=
  ⟨fun h => String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h)),congrArg utf8⟩

/-- Two successful projections give the same sequence precisely
when their input strings agree. -/
theorem distinguish {a b : String}
    (left : readField t k n i (.lit (.strVal a)) = some xs)
    (right : readField u l n i (.lit (.strVal b)) = some ys) : xs = ys ↔ a = b := by
  obtain ⟨_,same,_,_,_,_,rfl⟩ := readField_iff.mp left
  cases same
  obtain ⟨_,same,_,_,_,_,rfl⟩ := readField_iff.mp right
  cases same
  exact utf8_inj

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

theorem realize_typed (given : realize t.visible k s = some e) : J e e typeOf := by
  obtain ⟨shape,_,checked,ready,_,proof,rfl⟩ := realize_iff.mp given
  simp only [Shape.describes, Bool.and_eq_true, Check.foundB_iff] at checked
  have data := ready.typed_revised (t := t) (Γ := Γ) (utf8 s)
  exact Shape.construct_of_record checked.1.1.2 data (Shape.proposal_sound proof data)

theorem typed (given : render t k s = some e) : J e e typeOf := by
  unfold render at given
  split at given
  · exact realize_typed given
  · contradiction

theorem direct (given : render t k s = some e) (allowed : t.allow Features.projections stringName) :
    J (field e) (expand k (utf8 s)) bytes := by
  obtain ⟨shape,installed,ready,_,proof,rfl⟩ := render_iff.mp given
  have data := ready.typed_revised (t := t) (Γ := Γ) (utf8 s)
  exact installed.payload allowed data (Shape.proposal_sound proof data)

theorem readField_sound (ok : readField t k n i x = some xs) :
    ∃ s e, x = .lit (.strVal s) ∧ render t k s = some e ∧
      J e e typeOf ∧ J (.proj n i e) (expand k xs) bytes := by
  obtain ⟨s,rfl,rfl,rfl,allow,ready,rfl⟩ := readField_iff.mp ok
  obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp ((available_iff (s := s)).mpr ready)
  exact ⟨s,e,rfl,found,typed found,direct found allow⟩

/-- Observing the contents of the resulting byte array is a second
step with its own projection permission. -/
theorem observed (given : render t k s = some e)
    (allowed : t.allow Features.projections stringName) (inside : payload t k) :
    Observed t k Γ s e (expand k (utf8 s)) :=
  ⟨typed given,direct given allowed,(payload_sound inside).realize _⟩

theorem canonical_payload (ok : reads t) (given : render t k s = some e) :
    J (field e) (expand k (utf8 s)) bytes :=
  direct given (reads_iff.mp ok).project

end Text
end Mettapedia.Languages.Lean.Spec.Revision
