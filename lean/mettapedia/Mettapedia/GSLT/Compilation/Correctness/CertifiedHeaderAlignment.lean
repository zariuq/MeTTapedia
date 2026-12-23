module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedRows
public import Mettapedia.GSLT.Compilation.Correctness.OrderedHeaderDeterminacy

/-!
# Fixed headers and the sort vector induced by a row

A declared table can be checked field by field at its own fixed
header. A strict port image additionally needs that header to be
the telescope specialized at the actual arguments of each row.
This comparison is syntactic in scoped terms. A separate conversion
would be needed to relate unequal indexed sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows

open DependentJudgments (Signature Context Call Check Valid Term Entry Templates forward)
open DependentJudgments.Headers (sorts)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {n : Nat} {ds ts : Signature}

def fields (Γ : Context n) (types values : List (Term n)) : List Check :=
  .scope Γ :: List.zipWith (Check.field Γ) values types

def AtHeader (e : Entry) (Γ : Context n) (k : Key n) (q : Call ds n) : Prop :=
  (DependentJudgments.Headers.key q).1 = k.1 ∧
  (forward q.values).length = k.2.length ∧
  Valid e (fields Γ k.2 (forward q.values))

theorem specialized (q : Call ds n) (Γ : Context n) :
    fields Γ (sorts q) (forward q.values) = q.requirements Γ := by
  rw [fields,DependentJudgments.Headers.requirements]
  apply congrArg (List.cons _)
  apply List.ext_getElem
  · simp [forward,sorts]
  · intro i l r
    simp [forward,sorts]

theorem header_iff (e : Entry) (Γ : Context n) (q : Call ds n) :
    AtHeader e Γ (DependentJudgments.Headers.key q) q ↔ Valid e (q.requirements Γ) := by
  simp only [AtHeader,DependentJudgments.Headers.key,DependentJudgments.Headers.width,
    specialized,true_and]

def mismatch (k : Key n) (qs : List (Call ds n)) :=
  qs.findIdx? fun q => decide (DependentJudgments.Headers.key q ≠ k)

theorem aligned_iff (k : Key n) (qs : List (Call ds n)) :
    mismatch k qs = none ↔ ∀ q ∈ qs, DependentJudgments.Headers.key q = k := by
  simp [mismatch]

theorem mismatch_iff (k : Key n) (qs : List (Call ds n)) (i : Nat) :
    mismatch k qs = some i ↔ ∃ h : i < qs.length,
      DependentJudgments.Headers.key qs[i] ≠ k ∧ ∀ j (before : j < i),
        DependentJudgments.Headers.key (qs[j]'(Nat.lt_trans before h)) = k := by
  simp [mismatch,List.findIdx?_eq_some_iff_getElem]

theorem all_fields {e : Entry} {Γ : Context n} {k : Key n} {qs : List (Call ds n)}
    (raw : ∀ q ∈ qs, AtHeader e Γ k q) (aligned : mismatch k qs = none) :
    ∀ q ∈ qs, Valid e (q.requirements Γ) := by
  intro q h
  have named := (aligned_iff ..).mp aligned q h
  exact (header_iff e Γ q).mp (named.symm ▸ raw q h)

theorem checked_image {L K : DependentJudgments.Language}
    {f : Templates L.judgments K.judgments} {k : Key n} {qs : List (Call L.judgments n)}
    {Γ : Context n} (typed : DependentJudgments.Typed (L := L) (K := K) f)
    (raw : ∀ q ∈ qs, AtHeader L.entry Γ k q) (aligned : mismatch k qs = none) :
    ∀ y ∈ qs.map f.call, AtHeader K.entry (Γ.mapConst f.names) (DependentJudgments.Headers.key y) y := by
  intro y h
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
  exact (header_iff ..).mpr (typed.requirements (all_fields raw aligned q mem))

theorem image_agrees (f : Templates ds ts) (k : Key n) {qs : List (Call ds n)}
    (aligned : mismatch k qs = none) {q : Call ds n} (mem : q ∈ qs) {expected : Key n}
    (projected : DependentJudgments.Headers.empty f q.index k.2 = some expected) :
    DependentJudgments.Headers.key (f.call q) = expected := by
  rw [← (aligned_iff ..).mp aligned q mem] at projected
  exact ((DependentJudgments.Headers.empty_iff f q expected).mp projected).2.symm

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows
