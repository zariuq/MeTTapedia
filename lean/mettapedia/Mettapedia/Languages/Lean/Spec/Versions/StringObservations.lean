module

public import Mettapedia.Languages.Lean.Spec.Versions.ByteObservations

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

def typeOf := Expr.const stringName []
def predicate := Expr.const `ByteArray.IsValidUTF8 []
def valid := Expr.app predicate
def body := Expr.forallE (valid (.bvar 0)) typeOf
def ctor := Expr.const `String.ofByteArray []
def mk (a h : Expr) := Expr.app (.app ctor a) h
def field := Expr.proj stringName 0
def evidence := Expr.proj stringName 1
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

private theorem type_checked (a : Access t) : J typeOf typeOf kind :=
  .constDF a.header (by decide) (by decide) (fun _ m => nomatch m)
    (fun _ m => nomatch m) rfl .nil

private theorem build_checked (a : Access t) : J ctor ctor (.forallE bytes body) :=
  .constDF a.builder (by decide) (by decide) (fun _ m => nomatch m)
    (fun _ m => nomatch m) rfl .nil

private theorem pred (a : Access t) (h : J x y bytes) : J (valid x) (valid y) (.sort .zero) :=
  .appDF (A := bytes) (B := .sort .zero) (Core.lift (constJ_sound a.proofType)) h

private theorem instantiated (x : Expr) :
    body.inst x = .forallE (valid x) typeOf := by
  simp [body,valid,predicate,typeOf,Expr.inst,Expr.instVar,Expr.liftN_zero]

private theorem construct (a : Access t) (h : J x y bytes) {p q : Expr}
    (proof : J p q (valid x)) : J (mk x p) (mk y q) typeOf := by
  have b := Derives.appDF (A := bytes) (B := body) (build_checked a) h
  rw [instantiated] at b
  exact .appDF (A := valid x) (B := typeOf) b proof

private theorem data_guard (a : Access t) (f : VLevel) :
    t.fieldGuard ((VLevel.succ .zero).inst []) f := by
  rw [Theory.fieldGuard,a.revision]
  intro ρ h
  cases h

theorem Access.first (a : Access t) (h : J e e typeOf) :
    J (field e) (field e) bytes := by
  exact .projLiteral (ΓT := []) (ΔC := [bytes,valid (.bvar 0)]) (lT := .succ .zero)
    (ls := []) (params := []) (indices := []) (BC := typeOf)
    (fieldLvl := .succ .zero) (rTys := [.forallE bytes body])
    (stepDoms := []) (stepBodies := []) (finalBody := body)
    a.project a.header a.builder rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ m => nomatch m) (by decide) (type_checked a) h rfl rfl rfl rfl
    (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) rfl
    (Core.lift (constJ_sound a.fieldType)) (data_guard a _)

theorem Access.second (a : Access t) (h : J e e typeOf) :
    J (evidence e) (evidence e) (valid (field e)) := by
  refine .projLiteral (ΓT := []) (ΔC := [bytes,valid (.bvar 0)]) (lT := .succ .zero)
    (ls := []) (params := []) (indices := []) (BC := typeOf)
    (fieldLvl := .zero) (rTys := [.forallE bytes body,.forallE (valid (field e)) typeOf])
    (stepDoms := [bytes]) (stepBodies := [body]) (finalBody := typeOf)
    a.project a.header a.builder rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ m => nomatch m) (by decide) (type_checked a) h rfl rfl rfl rfl
    ?_ ?_ ?_ rfl (pred a (a.first h)) (data_guard a _)
  · intro j
    rw [show j = 0 by apply Fin.ext; omega]
    rfl
  · intro j
    rw [show j = 0 by apply Fin.ext; omega]
    exact congrArg some (instantiated (field e)).symm
  · intro _ _ bad
    exact False.elim (bad (by
      rw [Theory.guard,a.revision]
      exact fun z => nomatch VLevel.equiv_def.mp z []))

private theorem assemble (a : Access t) (eta : t.allow Features.eta stringName)
    (typed : J e e typeOf) (bytesEqual : J (field e) b bytes)
    (same : J (evidence e) p (valid (field e))) : J e (mk b p) typeOf := by
  have rewrap := construct a bytesEqual same
  refine .trans ?_ rewrap
  exact .structEta (ΔC := [bytes,valid (.bvar 0)]) (BC := typeOf)
    (ls := []) (params := []) eta a.header a.builder rfl rfl rfl
    typed (.trans rewrap (.symm rewrap))

/-- The two projections suffice to transport the original evidence
to the new domain. There is no need to expand the entire string. -/
theorem Access.reuse (a : Access t) (typed : J e e typeOf)
    (data : J (field e) b bytes) : J (evidence e) (evidence e) (valid b) :=
  .defeqDF (pred a data) (a.second typed)

/-- Keep the proof in its original domain for dependent application.
This case uses no comparison of distinct proofs. -/
theorem as_pair (yes : compareString t) (typed : J e e typeOf)
    (data : J (field e) b bytes) : J e (mk b (evidence e)) typeOf := by
  obtain ⟨read,eta⟩ := Bool.and_eq_true_iff.mp yes
  have a := reads_iff.mp read
  exact assemble a eta typed data (a.second typed)

/-- The caller supplies a proof of validity of the candidate byte
sequence. Equality of the byte fields transports it into the domain
of the projection before proof irrelevance is used. -/
theorem to_constructor (yes : compareString t) (typed : J e e typeOf)
    (bytesEqual : J (field e) b bytes) (proof : J p p (valid b)) :
    J e (mk b p) typeOf := by
  obtain ⟨read,eta⟩ := Bool.and_eq_true_iff.mp yes
  have a := reads_iff.mp read
  have transported := Derives.defeqDF (pred a (.symm bytesEqual)) proof
  have same := Derives.proofIrrel (pred a (a.first typed)) (a.second typed) transported
  exact assemble a eta typed bytesEqual same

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
  have made := construct a seen.typed proof
  have either : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  refine ⟨made,?_,seen⟩
  refine .projBeta (ΔC := [bytes,valid (.bvar 0)])
    (ls := []) (BC := typeOf) (args := [xs,p])
    (aTys := [.forallE bytes body,.forallE (valid xs) typeOf,typeOf])
    (aDoms := [bytes,valid xs]) (aBodies := [body,typeOf])
    a.project a.header a.builder rfl rfl (by decide) rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ (a.first made) seen.typed
  · intro j
    rcases either j with rfl | rfl <;> rfl
  · intro j
    rcases either j with rfl | rfl
    · exact congrArg some (instantiated xs).symm
    · rfl
  · intro j
    rcases either j with rfl | rfl
    · exact seen.typed
    · exact proof

theorem Observed.to_expansion (seen : Observed t k Γ s e b)
    (yes : compareExpanded t k) (proof : J p p (valid (expand k (utf8 s)))) :
    J e (Text.mk (expand k (utf8 s)) p) typeOf := by
  obtain ⟨text,array⟩ := Bool.and_eq_true_iff.mp yes
  exact to_constructor text seen.typed
    (.trans seen.octets (seen.content.to_constructor array)) proof

end Mettapedia.Languages.Lean.Spec.Revision.Text
