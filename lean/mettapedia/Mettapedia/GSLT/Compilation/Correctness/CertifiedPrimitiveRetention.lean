module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveDependencies
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveImages

/-!
# Reuse after editing the primitive supply

The installed program, mode and external provider stay fixed.
Validation compares only the saved proof objects at their proposed
new indices. It calls no matcher, condition evaluator or path checker.
This comparison is necessary and sufficient for replay of the same
record with those positions, returning the same dependent derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Claim)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Paths (Mode Lines)

abbrev Addresses := Claim → Nat → Nat

variable {m : Mode}

/-- Change positions, leaving every rule occurrence, term and
primitive proof intact. -/
def relocate (whereTo : Addresses) : Image m m :=
  {Image.identity with position := whereTo}

local instance : DecidableEq Lines := linesEq

def remains (b : m.Offers) (whereTo : Addresses) : Choice m → Bool
  | .step i w => decide (b.1[whereTo (.holds .step) i]? = some w)
  | .equation i h => decide (b.2.1[whereTo (.holds .equation) i]? = some h)
  | .path i p => decide (b.2.2[whereTo .path i]? = some p)
  | .apart => true

def retained (b : m.Offers) (whereTo : Addresses) (r : Record m) : Bool :=
  r.trace.all (fun x => remains b whereTo x.2)

abbrev offered (s : Steps) (a : s.mode.Offers) : Catalog := ⟨s,a⟩

theorem raw (whereTo : Addresses) (r : Record m) :
    ((relocate whereTo).send r).receipt = r.receipt := Change.send_id _

theorem requests_unchanged (whereTo : Addresses) (r : Record m) :
    ((relocate whereTo).send r).trace.map Prod.fst = r.trace.map Prod.fst := by
  rw [Image.send,List.map_map]
  rfl

theorem move_twice (i j : Addresses) (r : Record m) :
    (relocate j).send ((relocate i).send r) =
      (relocate (fun c => j c ∘ i c)).send r := by
  rw [← Image.send_comp]
  rfl

variable (s : Steps) (a b : s.mode.Offers) (whereTo : Addresses)

theorem at_choice {t : Numeric.Test} {c : Choice s.mode}
    (checked : (offered s a).check t c) :
    (offered s b).check t ((relocate whereTo).choice c) ↔ remains b whereTo c := by
  obtain ⟨k,d,x,y⟩ := t
  cases k with
  | holds z =>
    cases z with
    | step =>
      cases c with
      | step i p =>
        exact Bool.and_eq_true_iff.trans (and_iff_left (Bool.and_eq_true_iff.mp checked).2)
      | _ => contradiction
    | equation =>
      cases c with
      | equation i p =>
        have same : (relocate whereTo).choice (Choice.equation (m := s.mode) i p) =
            .equation (whereTo (.holds .equation) i) p := by
          change Choice.equation (m := s.mode) _ (p.map id) = _
          rw [List.map_id]; rfl
        rw [same]
        exact Bool.and_eq_true_iff.trans (and_iff_left (Bool.and_eq_true_iff.mp checked).2)
      | _ => contradiction
  | path =>
    cases c with
    | path i p =>
      have same : (relocate whereTo).choice (Choice.path (m := s.mode) i p) =
          .path (whereTo .path i) p := by
        change Choice.path (m := s.mode) _ (p.map id) = _
        rw [List.map_id]; rfl
      rw [same]
      exact Bool.and_eq_true_iff.trans (and_iff_left (Bool.and_eq_true_iff.mp checked).2)
    | _ => contradiction
  | apart =>
    cases c with
    | apart => exact iff_of_true checked rfl
    | _ => contradiction

theorem audit_iff {r : Record s.mode} (seen : (offered s a).audit r.receipt r.trace) :
    (offered s b).audit ((relocate whereTo).send r).receipt ((relocate whereTo).send r).trace ↔
      retained b whereTo r := by
  obtain ⟨read,valid⟩ := ((offered s a).audit_iff ..).mp seen
  change requests (Numeric.table (offered s b).family) r.receipt = some _ at read
  rw [Catalog.audit_iff,raw,requests_unchanged,and_iff_right read,retained,List.all_eq_true]
  change (∀ x ∈ r.trace.map (relocate whereTo).item,
    (offered s b).check x.1.2.2.2 x.2) ↔ _
  rw [List.forall_mem_map]
  exact forall_congr' fun x => forall_congr' fun hx => at_choice s a b whereTo (valid x hx)

theorem replay_iff {r : Record s.mode} {q : s.system.Judgment} {d : Derivation s.system q}
    (old : (offered s a).replay q r = some d) :
    (offered s b).replay q ((relocate whereTo).send r) = some d ↔ retained b whereTo r := by
  unfold Catalog.replay at old ⊢
  split at old
  · rename_i valid
    rw [← audit_iff s a b whereTo (r := r) valid]
    split
    · rename_i ok
      have present := Catalog.dependencies ok
      rw [raw] at present ok ⊢
      exact iff_of_true (replay_again s a b [] r.receipt old present) ok
    · exact iff_of_false (by intro h; cases h) (by assumption)
  · contradiction

theorem issue_iff {r : Record s.mode} {out : Answer}
    (old : (offered s a).issue r = some out) :
    (offered s b).issue ((relocate whereTo).send r) = some out ↔ retained b whereTo r := by
  obtain ⟨valid,checked⟩ := ((offered s a).issue_iff ..).mp old
  rw [Catalog.issue_iff,← audit_iff s a b whereTo (r := r) valid]
  refine and_iff_left_of_imp fun ok => ?_
  have present := Catalog.dependencies ok
  rw [raw] at present ⊢
  exact check_again s a b checked present

/-- An exact replacement for recomputing a successful derivation.
The negative branch also rules out returning a rival proof. -/
theorem reuse {r : Record s.mode} {q : s.system.Judgment} {d : Derivation s.system q}
    (old : (offered s a).replay q r = some d) :
    (offered s b).replay q ((relocate whereTo).send r) =
      if retained b whereTo r then some d else none := by
  split
  · exact (replay_iff s a b whereTo old).mpr (by assumption)
  · rename_i gone
    unfold Catalog.replay at old ⊢
    split at old
    · rename_i ok
      rw [ite_eq_right (mt (audit_iff s a b whereTo (r := r) ok).mp gone)]
      rfl
    · contradiction

theorem reuse_answer {r : Record s.mode} {out : Answer}
    (old : (offered s a).issue r = some out) :
    (offered s b).issue ((relocate whereTo).send r) =
      if retained b whereTo r then some out else none := by
  split
  · exact (issue_iff s a b whereTo old).mpr (by assumption)
  · rename_i gone
    have ok := ((offered s a).issue_iff ..).mp old
    rw [Catalog.issue,ite_eq_right (mt (audit_iff s a b whereTo (r := r) ok.1).mp gone)]

theorem unchanged {r : Record s.mode} {q : s.system.Judgment} {d : Derivation s.system q}
    (old : (offered s a).replay q r = some d) :
    (offered s b).replay q r = some d ↔ retained b (fun _ => id) r := by
  have eq := replay_iff s a b (fun _ => id) old
  have same : (relocate (fun _ => id)).send r = r := Image.send_id _
  rw [same] at eq
  exact eq

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
