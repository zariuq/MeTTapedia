module

public import Mettapedia.Languages.Lean.Spec.Versions.StringProjection

/-!
# Strings as byte arrays with a dependent proof field

Projection zero observes a byte array. The proof field remains a
projection. The only place an equality of two proofs is needed is
constructor comparison, where both proofs are first typed at the
same proposition. Comparing all the way to an array of bytes uses
eta for both String and ByteArray. Just reading field zero uses neither.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text

open Bytes Lean4Lean Check

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors}
  {e b x y p : Expr} {s : String}

def predicate := Expr.const `ByteArray.IsValidUTF8 []
def valid := Expr.app predicate
def body := Expr.forallE (valid (.bvar 0)) typeOf
def ctor := Expr.const `String.ofByteArray []
def mk (a h : Expr) := Expr.app (.app ctor a) h
def utf8 (s : String) := s.toByteArray.data.toList

def family := ConstInfo.inductInfo stringName 0 kind 0 0 0 [stringName] [`String.ofByteArray]
  false false false
def pack := ConstInfo.ctorInfo `String.ofByteArray 0 (.forallE bytes body) stringName 0 0 2 false

def reads (t : Theory) :=
  t.revision == .v438 && t.allow Features.projections stringName &&
    foundB (t.visible.lookup stringName) family &&
    foundB (t.visible.lookup `String.ofByteArray) pack &&
    decide (mono t.visible `ByteArray = some kind) &&
    decide (mono t.visible `ByteArray.IsValidUTF8 = some (.forallE bytes (.sort .zero)))

def compareString (t : Theory) := reads t && t.allow Features.eta stringName

def compareExpanded (t : Theory) (k : Constructors) :=
  compareString t && compareConstructor t k

structure Access (t : Theory) : Prop where
  revision : t.revision = .v438
  project : t.allow Features.projections stringName
  header : t.visible.lookup stringName = some family
  builder : t.visible.lookup `String.ofByteArray = some pack
  fieldType : mono t.visible `ByteArray = some kind
  proofType : mono t.visible `ByteArray.IsValidUTF8 = some (.forallE bytes (.sort .zero))

theorem reads_iff : reads t = true ↔ Access t := by
  simp only [reads,Bool.and_eq_true,beq_iff_eq,foundB_iff,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

namespace Shape

theorem canonical_iff :
    Installed t canonical ∧ t.allow Features.projections stringName ↔ Access t := by
  constructor
  · rintro ⟨installed,proj⟩
    exact ⟨installed.revision,proj,installed.family,installed.constructor,installed.byteType,
      of_decide_eq_true (installed.declared (.applied _) rfl)⟩
  · intro a
    refine ⟨⟨a.revision,a.header,a.builder,a.fieldType,?_⟩,a.project⟩
    intro g mem
    cases Option.some.inj (Option.mem_def.mp mem)
    exact decide_eq_true a.proofType

end Shape

private theorem shape (a : Access t) : Shape.Installed t Shape.canonical :=
  (Shape.canonical_iff.mpr a).1

theorem Access.first (a : Access t) (h : J e e typeOf) :
    J (field e) (field e) bytes :=
  (shape a).first a.project h

theorem Access.second (a : Access t) (h : J e e typeOf) :
    J (evidence e) (evidence e) (valid (field e)) :=
  (shape a).evidence (g := .applied `ByteArray.IsValidUTF8) a.project rfl h

/-- The two projections suffice to transport the original evidence
to the new domain. There is no need to expand the entire string. -/
theorem Access.reuse (a : Access t) (typed : J e e typeOf)
    (data : J (field e) b bytes) : J (evidence e) (evidence e) (valid b) :=
  (shape a).retain (g := .applied `ByteArray.IsValidUTF8) a.project rfl typed data

/-- Keep the proof in its original domain for dependent application.
This case uses no comparison of distinct proofs. -/
theorem as_pair (yes : compareString t) (typed : J e e typeOf)
    (data : J (field e) b bytes) : J e (mk b (evidence e)) typeOf := by
  obtain ⟨read,eta⟩ := Bool.and_eq_true_iff.mp yes
  have a := reads_iff.mp read
  exact (shape a).open_major a.project eta typed data

/-- The caller supplies a proof of validity of the candidate byte
sequence. Equality of the byte fields transports it into the domain
of the projection before proof irrelevance is used. -/
theorem to_constructor (yes : compareString t) (typed : J e e typeOf)
    (bytesEqual : J (field e) b bytes) (proof : J p p (valid b)) :
    J e (mk b p) typeOf := by
  obtain ⟨read,eta⟩ := Bool.and_eq_true_iff.mp yes
  have a := reads_iff.mp read
  exact (shape a).compare (p := some p) a.project eta typed bytesEqual
    (.typed (g := .applied `ByteArray.IsValidUTF8) proof)

structure Observed (t : Theory) (k : Constructors) (Γ : List LocalDecl)
    (s : String) (e b : Expr) : Prop where
  typed : Derives t 0 .safe Γ e e typeOf
  octets : Derives t 0 .safe Γ (field e) b bytes
  content : Bytes.Observed t k Γ (utf8 s) b

theorem Access.realize (a : Access t) (read : payload t k)
    (proof : J p p (valid (expand k (utf8 s)))) :
    Observed t k Γ s (Text.mk (expand k (utf8 s)) p) (expand k (utf8 s)) := by
  let xs := expand k (utf8 s)
  have seen : Bytes.Observed t k Γ (utf8 s) xs := (payload_sound read).realize _
  have witness : Shape.ProofAt t Γ xs Shape.canonical.condition (some p) (some p) :=
    .typed (g := .applied `ByteArray.IsValidUTF8) proof
  exact ⟨(shape a).construct seen.typed witness,
    (shape a).payload a.project seen.typed witness,seen⟩

theorem Observed.to_expansion (seen : Observed t k Γ s e b)
    (yes : compareExpanded t k) (proof : J p p (valid (expand k (utf8 s)))) :
    J e (Text.mk (expand k (utf8 s)) p) typeOf := by
  obtain ⟨text,array⟩ := Bool.and_eq_true_iff.mp yes
  exact to_constructor text seen.typed
    (.trans seen.octets (seen.content.to_constructor array)) proof

end Mettapedia.Languages.Lean.Spec.Revision.Text
