module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceCofinal

/-!
# Persistent generation of complete records

Increasing the numerical budget extends each list of primitive offers
by a suffix. Every choice keeps its exact offer position and proof.
The statement about dependent derivations therefore admits one fixed
record for every sufficiently large bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (Decoder)
open Mettapedia.Computability (Coded)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)

namespace Catalog

variable (a : Catalog)

def annotate (p : Receipt) : List (Record a.mode) := (a.traces p).map (Record.mk p)

theorem annotate_iff (p : Receipt) (r : Record a.mode) :
    r ∈ a.annotate p ↔ r.receipt = p ∧ a.audit p r.trace := by
  obtain ⟨q,xs⟩ := r
  simp [annotate,traces_iff]
  tauto

def atBound (s : Steps) (n : Nat) : Catalog := ⟨s,s.mode.generate n⟩

private theorem retained {α : Type} [Coded α] (d : Decoder α) {k n i : Nat} (le : k ≤ n)
    {x : α} (h : (d.upTo k)[i]? = some x) : (d.upTo n)[i]? = some x := by
  have within : i < k := by simpa [Decoder.upTo] using (List.getElem?_eq_some_iff.mp h).choose
  have more := lt_of_lt_of_le within le
  simpa [Decoder.upTo,List.getElem?_range,within,more] using h

variable (s : Steps) {k n : Nat}

theorem check_mono (le : k ≤ n) (t : Numeric.Test) (c : Choice s.mode)
    (h : (atBound s k).check t c) : (atBound s n).check t c := by
  obtain ⟨claim,d,x,y⟩ := t
  cases claim with
  | holds r =>
    cases r with
    | step =>
      cases c with
      | step i p =>
        obtain ⟨seen,ok⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true
          (retained s.mode.certificate le (of_decide_eq_true seen)),ok⟩
      | _ => contradiction
    | equation =>
      cases c with
      | equation i p =>
        obtain ⟨seen,ok⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true
          (retained Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion.Decode.lines
            le (of_decide_eq_true seen)),ok⟩
      | _ => contradiction
  | path =>
    cases c with
    | path i p =>
      obtain ⟨seen,ok⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true
        (retained (Paths.chain s.mode.certificate) le (of_decide_eq_true seen)),ok⟩
    | _ => contradiction
  | apart => cases c <;> exact h

theorem audit_mono (le : k ≤ n) {p : Receipt} {xs : List (Item s.mode)}
    (h : (atBound s k).audit p xs) : (atBound s n).audit p xs := by
  obtain ⟨same,ok⟩ := ((atBound s k).audit_iff ..).mp h
  exact ((atBound s n).audit_iff ..).mpr ⟨same,fun x mem => check_mono s le _ _ (ok x mem)⟩

theorem replay_mono (le : k ≤ n) {q : s.system.Judgment} {d : Derivation s.system q}
    {r : Record s.mode} (seen : (atBound s k).replay q r = some d) :
    (atBound s n).replay q r = some d := by
  unfold replay at seen ⊢
  split at seen
  · rename_i h
    rw [ite_eq_left (audit_mono s le h)]
    exact s.replay_mono le r.receipt seen
  · contradiction

end Catalog

open Catalog (atBound)

variable (s : Steps)

def records (n : Nat) (q : s.system.Judgment) : List (Record s.mode) :=
  (s.trials n q).flatMap (atBound s n).annotate

theorem records_iff {q : s.system.Judgment} (n : Nat) (r : Record s.mode) :
    r ∈ records s n q ↔ r.receipt ∈ s.trials n q ∧ (atBound s n).audit r.receipt r.trace := by
  constructor
  · intro h
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨rfl,ok⟩ := ((atBound s n).annotate_iff ..).mp mem
    exact ⟨hp,ok⟩
  · rintro ⟨mem,ok⟩
    exact List.mem_flatMap.mpr ⟨_,mem,((atBound s n).annotate_iff ..).mpr ⟨rfl,ok⟩⟩

theorem records_valid {q : s.system.Judgment} {n : Nat} {r : Record s.mode}
    (mem : r ∈ records s n q) : ((atBound s n).replay q r).isSome := by
  obtain ⟨hit,ok⟩ := (records_iff s n r).mp mem
  unfold Catalog.replay
  rw [ite_eq_left ok]
  exact (((s.atBound n).search_iff ..).mp hit).2

theorem recovery {q : s.system.Judgment} (d : Derivation s.system q) :
    s.Representable d ↔
      ∃ (r : Record s.mode) (start : Nat), ∀ n ≥ start, r ∈ records s n q ∧
        (atBound s n).replay q r = some d := by
  constructor
  · intro ok
    obtain ⟨p,k,read⟩ := (s.recovery d).mp ok
    obtain ⟨xs,seen⟩ := (atBound s k).complete (q := q) (p := p)
      (Option.isSome_of_eq_some (read k le_rfl).2)
    refine ⟨⟨p,xs⟩,k,fun n le => ?_⟩
    have same := Catalog.audit_mono s le seen
    refine ⟨(records_iff s n _).mpr ⟨(read n le).1,same⟩,?_⟩
    simp only [Catalog.replay,same,↓reduceIte]
    exact (read n le).2
  · rintro ⟨r,k,hit⟩
    refine (s.recovery d).mpr ⟨r.receipt,k,fun n le => ?_⟩
    obtain ⟨present,seen⟩ := hit n le
    obtain ⟨old,yes⟩ := (records_iff s n r).mp present
    unfold Catalog.replay at seen
    rw [ite_eq_left yes] at seen
    exact ⟨old,seen⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
