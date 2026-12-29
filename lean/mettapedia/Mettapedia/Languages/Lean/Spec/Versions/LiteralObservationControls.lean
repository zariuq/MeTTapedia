module

public import Mettapedia.Languages.Lean.Spec.Versions.StringObservations
public import Mettapedia.Languages.Lean.Spec.Versions.ByteControls
public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceTransport

/-!
# Separating payloads from constructor comparisons

These fixtures vary each eta bit independently, keep projection
permission fixed, and include a wrong type under the expected
validity predicate name. Two distinct local proofs of validity
exercise the dependent field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.ObservationControls

open Bytes Bytes.Controls Text

def flags (arrayEta stringEta : Bool) : Layout.Permissions := fun n =>
  if nameEqB n `ByteArray then some ⟨false,true,false,true,arrayEta⟩
  else if nameEqB n stringName then some ⟨false,true,false,true,stringEta⟩
  else none

def sample (arrayEta stringEta : Bool) (out : Expr := .sort .zero) : Theory :=
  let env := [ConstInfo.axiomInfo `ByteArray.IsValidUTF8 0 (.forallE bytes out) false,
    Text.family,Text.pack].foldl Check.extendN (fixture byte)
  {Theory.empty with env, index := flags arrayEta stringEta}

theorem projection_only :
    payload (sample false false) ctors = true ∧
    reads (sample false false) = true ∧
    compareConstructor (sample false false) ctors = false ∧
    compareString (sample false false) = false := by decide +kernel

theorem independent :
    compareString (sample false true) = true ∧
    compareExpanded (sample false true) ctors = false ∧
    compareConstructor (sample true false) ctors = true ∧
    compareExpanded (sample true false) ctors = false ∧
    compareExpanded (sample true true) ctors = true := by decide +kernel

theorem invalid_predicate :
    reads (sample true true kind) = false ∧
    compareExpanded (sample true true kind) ctors = false := by decide +kernel

theorem legacy_disabled :
    reads {sample true true with revision := .v436} = false ∧
    compareConstructor {sample true true with revision := .v436} ctors = false := by decide +kernel

theorem bytes_seen (xs : List UInt8) :
    Derives (sample false false) 0 .safe [] (.proj `ByteArray 0 (expand ctors xs))
      (Bytes.data xs) (array ctors) :=
  ((payload_sound projection_only.1).realize xs).field

def accented := "ž"
def input := expand ctors (utf8 accented)
def localProofs := [LocalDecl.cdecl (valid input),LocalDecl.cdecl (valid input)]

theorem bytes_utf8 : utf8 accented = [197,190] := by decide +kernel

theorem text_seen :
    Text.Observed (sample false false) ctors localProofs accented (Text.mk input (.bvar 0)) input :=
  (reads_iff.mp projection_only.2.1).realize projection_only.1 (.bvar .zeroC)

theorem data_only :
    Derives (sample false false) 0 .safe localProofs
      (Text.field (Text.mk input (.bvar 0))) input bytes :=
  text_seen.octets

/-- The proof projection can be used without string eta. -/
theorem retained :
    Derives (sample false false) 0 .safe localProofs
      (Text.evidence (Text.mk input (.bvar 0))) (Text.evidence (Text.mk input (.bvar 0)))
      (valid input) :=
  (reads_iff.mp projection_only.2.1).reuse text_seen.typed text_seen.octets

/-- String eta alone suffices when the actual byte field is retained. -/
theorem retained_pair :
    Derives (sample false true) 0 .safe localProofs (Text.mk input (.bvar 0))
      (Text.mk input (Text.evidence (Text.mk input (.bvar 0)))) typeOf := by
  have yes := independent.1
  have checked := reads_iff.mp (Bool.and_eq_true_iff.mp yes).1
  have dataOK : payload (sample false true) ctors = true := by decide +kernel
  have seen : Text.Observed (sample false true) ctors localProofs accented (Text.mk input (.bvar 0)) input :=
    checked.realize dataOK (.bvar .zeroC)
  exact as_pair yes seen.typed seen.octets

theorem compare_proofs :
    Derives (sample true true) 0 .safe localProofs (Text.mk input (.bvar 0))
      (Text.mk input (.bvar 1)) typeOf := by
  have yes := independent.2.2.2.2
  obtain ⟨str,ba⟩ := Bool.and_eq_true_iff.mp yes
  have checked := reads_iff.mp (Bool.and_eq_true_iff.mp str).1
  have seen : Text.Observed (sample true true) ctors localProofs accented (Text.mk input (.bvar 0)) input :=
    checked.realize (Bool.and_eq_true_iff.mp ba).1 (.bvar .zeroC)
  exact seen.to_expansion yes (.bvar (.succ .zeroC))

theorem edit_invalidates :
    let facts := [Evidence.Need.eta stringName,.eta `ByteArray]
    Evidence.validate (sample true true) [] .safe facts = true ∧
    Evidence.validate (sample true false) [] .safe facts = false ∧
    Evidence.validate (sample false true) [] .safe facts = false := by decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.ObservationControls
