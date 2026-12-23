module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRetention
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecovery

/-!
# Coverage of previously submitted proofs

With a fixed prefix of supplied certificates every successful record
is listed literally once the assignment and depth budget is large
enough. Without that prefix the numerical schedule finds the same
proofs at their code positions. Equal duplicate offers can share a
code position, so the two claims have different strengths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (Decoder)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion.Decode (lines)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Paths (Mode)

variable {m : Mode}

/-- Each old index with a proof must keep the indicated proof at
its proposed new index. There is no condition on additional offers. -/
def Preserves (a b : m.Offers) (p : Addresses) : Prop :=
  (∀ i v, a.1[i]? = some v → b.1[p (.holds .step) i]? = some v) ∧
  (∀ i v, a.2.1[i]? = some v → b.2.1[p (.holds .equation) i]? = some v) ∧
  (∀ i v, a.2.2[i]? = some v → b.2.2[p .path i]? = some v)

def append (a b : m.Offers) : m.Offers :=
  (a.1 ++ b.1,a.2.1 ++ b.2.1,a.2.2 ++ b.2.2)

private theorem before {α : Type} (xs ys : List α) (i : Nat) (x : α)
    (h : xs[i]? = some x) : (xs ++ ys)[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem keeps (a b : m.Offers) : Preserves a (append a b) (fun _ => id) :=
  ⟨before _ _,before _ _,before _ _⟩

def limit {α : Type} [Coded α] : List α → Nat
  | [] => 0
  | x :: xs => max (code x + 1) (limit xs)

private theorem under {α : Type} [Coded α] {xs : List α} {x : α} (mem : x ∈ xs) :
    code x < limit xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [limit]
    rcases List.mem_cons.mp mem with rfl | later
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
    · exact lt_of_lt_of_le (ih later) (le_max_right ..)

def address {α : Type} [Coded α] (xs : List α) (i : Nat) :=
  (xs[i]?.map Coded.code).getD 0

def canonical (a : m.Offers) : Addresses
  | .holds .step => address a.1
  | .holds .equation => address a.2.1
  | .path => address a.2.2
  | .apart => id

def horizon (a : m.Offers) := max (limit a.1) (max (limit a.2.1) (limit a.2.2))

private theorem recovered {α : Type} [Coded α] (d : Decoder α) {xs : List α}
    {n : Nat} (le : limit xs ≤ n) (i : Nat) (x : α) (seen : xs[i]? = some x) :
    (d.upTo n)[address xs i]? = some x := by
  have within := (under (List.mem_of_getElem? seen)).trans_le le
  simp [address,seen,Decoder.upTo,within,d.read_code]

theorem generated (a : m.Offers) {n : Nat} (enough : horizon a ≤ n) :
    Preserves a (m.generate n) (canonical a) := by
  unfold horizon at enough
  exact ⟨recovered m.certificate (by omega),recovered lines (by omega),
    recovered (Paths.chain m.certificate) (by omega)⟩

variable (s : Steps) {a b : s.mode.Offers} {p : Addresses}

theorem Preserves.choice (ok : Preserves a b p) {t : Numeric.Test} {c : Choice s.mode}
    (seen : (offered s a).check t c) : remains b p c := by
  obtain ⟨k,d,x,y⟩ := t
  cases k with
  | holds z =>
    cases z with
    | step =>
      cases c with
      | step i v => exact decide_eq_true (ok.1 i v (of_decide_eq_true (Bool.and_eq_true_iff.mp seen).1))
      | _ => contradiction
    | equation =>
      cases c with
      | equation i v =>
        exact decide_eq_true (ok.2.1 i v (of_decide_eq_true (Bool.and_eq_true_iff.mp seen).1))
      | _ => contradiction
  | path =>
    cases c with
    | path i v => exact decide_eq_true (ok.2.2 i v (of_decide_eq_true (Bool.and_eq_true_iff.mp seen).1))
    | _ => contradiction
  | apart => cases c <;> first | rfl | contradiction

theorem Preserves.selected (ok : Preserves a b p) {r : Record s.mode}
    (seen : (offered s a).audit r.receipt r.trace) : retained b p r := by
  have each := ((offered s a).audit_iff ..).mp seen
  exact List.all_eq_true.mpr (fun x mem => ok.choice s (each.2 x mem))

variable {q : s.system.Judgment} {d : Derivation s.system q} {r : Record s.mode}

theorem Preserves.replay (ok : Preserves a b p) (old : (offered s a).replay q r = some d) :
    (offered s b).replay q ((relocate p).send r) = some d := by
  apply (replay_iff s a b p old).mpr
  unfold Catalog.replay at old
  split at old
  · exact ok.selected s (by assumption)
  · contradiction

def supplied (a : s.mode.Offers) (n : Nat) (q : s.system.Judgment) : List (Record s.mode) :=
  ((s.supplied a).level n q).flatMap (offered s a).annotate

theorem reached {n : Nat} (old : (offered s a).replay q r = some d) (enough : r.receipt.need ≤ n) :
    r ∈ supplied s a n q := by
  unfold Catalog.replay at old
  split at old
  · rename_i ok
    have read := (s.supplied a).receipt (p := r.receipt) (q := q) (d := d) old enough
    exact List.mem_flatMap.mpr ⟨_,read,((offered s a).annotate_iff ..).mpr ⟨rfl,ok⟩⟩
  · contradiction

theorem extending (old : (offered s a).replay q r = some d) (extra : s.mode.Offers)
    {n : Nat} (enough : r.receipt.need ≤ n) :
    r ∈ supplied s (append a extra) n q ∧ (offered s (append a extra)).replay q r = some d := by
  have read := (keeps a extra).replay s old
  have same : (relocate (fun _ => id)).send r = r := Image.send_id _
  rw [same] at read
  exact ⟨reached s read enough,read⟩

theorem coverage (old : (offered s a).replay q r = some d) {n : Nat}
    (enough : max r.receipt.need (horizon a) ≤ n) :
    let moved := (relocate (canonical a)).send r
    moved ∈ records s n q ∧ (Catalog.atBound s n).replay q moved = some d := by
  have read := (generated a (n := n) (by omega)).replay s old
  exact ⟨reached s read (by rw [raw]; omega),read⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
