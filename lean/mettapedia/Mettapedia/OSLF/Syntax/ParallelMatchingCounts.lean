module

public import Mettapedia.OSLF.Syntax.ParallelMatchingDecision
public import Mettapedia.OSLF.Syntax.QuotientCounting

/-!
# Multiplicities of labels and residuals under parallel structural equations

The label count keeps all different captures and placements. The residual
count identifies results modulo the same ACU theory as the source.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ParallelFragment.Matching

open Inventory QuotientMatching

variable {Γ : Ctx psig}

variable {P : UnpositionedRewrite eqSig}

theorem distinct_rep {a b c d e f : ℕ} (h : EqClosure ac1 (rep a b c) (rep d e f)) :
    a = d ∧ b = e ∧ c = f := by
  have eq (i : Fin 3) := countOut_invariant i h
  exact ⟨by simpa [countOut_rep] using eq 0,
    by simpa [countOut_rep] using eq 1, by simpa [countOut_rep] using eq 2⟩

theorem distinct_parts (t : Proc) :
    (parts t).Pairwise fun x y => ¬ EqClosure ac1 x y := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact Candidates.distinct_product List.nodup_range List.nodup_range
      fun _ _ _ _ eq => (distinct_rep eq).2
  · apply List.nodup_range.imp
    intro a d h x hx y hy e
    obtain ⟨b, _, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, _, hn⟩ := List.mem_flatMap.mp hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hn
    exact h (distinct_rep e).1

theorem distinct_frames (t : Proc) :
    ((parts t).map frame).Pairwise fun k l => ¬ EqClosure ac1 k.toTerm l.toTerm := by
  apply List.pairwise_map.mpr
  apply (distinct_parts t).imp
  intro x y h e
  have eq := congrArg outside ((LinearClass.ofContext_eq_iff _ _ _).mpr e)
  rw [frame_rep, frame_rep, outside_around, outside_around] at eq
  exact h (Quotient.exact (read_injective eq))

theorem distinct_box (P : UnpositionedRewrite eqSig) (t : Proc) :
    (box P t).Distinct ac1 := by
  obtain ⟨Γ, s, lhs, rhs⟩ := P
  cases s
  exact ⟨fun | PSrt.proc => distinct_parts t, fun _ => .nil, distinct_frames t⟩

theorem count_exact (hp : Covered P) (x : Proc)
    {test : Label P → Prop} {check : Raw P → Bool}
    (valid : ∀ e, check e = true ↔ test (Firing.project ac1 e)) :
    ((labels P x).filter check).length =
      Nat.card {p : Label P // p.source = Quotient.mk _ x ∧ test p} :=
  (box P x).count_exact (distinct_box P x) same_iff x (covers P hp x) valid

theorem labels_count (hp : Covered P) (x : Proc) :
    (labels P x).length = Nat.card {p : Label P // p.source = Quotient.mk _ x} := by
  rw [← List.length_map (f := Firing.project ac1)]
  refine Candidates.length_eq_card _ _ ((box P x).nodup (distinct_box P x) _ _) ?_
  intro p
  rw [List.mem_map]
  exact labels_iff hp x p

def dedup : List Proc → List Proc
  | [] => []
  | t :: ts => if ts.any (same t) then dedup ts else t :: dedup ts

def cls (t : Proc) : Value := Quotient.mk _ t

theorem contains (t : Proc) (ts : List Proc) :
    ts.any (same t) = true ↔ cls t ∈ ts.map cls := by
  simp only [List.any_eq_true, same_iff, List.mem_map]
  exact exists_congr fun _ =>
    and_congr_right fun _ => ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

theorem dedup_iff (y : Value) (ts : List Proc) :
    y ∈ (dedup ts).map cls ↔ y ∈ ts.map cls := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [dedup]
    split
    · rename_i h
      rw [ih, List.map_cons, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun h' => h' ▸ (contains _ _).mp h) id⟩
    · simp only [List.map_cons, List.mem_cons, ih]

theorem dedup_nodup (ts : List Proc) : ((dedup ts).map cls).Nodup := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    rw [dedup]
    split
    · exact ih
    · rename_i h
      rw [List.map_cons, List.nodup_cons, dedup_iff]
      exact ⟨mt (contains t ts).mpr h, ih⟩

/-- Count distinct targets after the label predicate, even if it tests
captures and frame jointly. -/
def targets (x : Proc) (check : Raw P → Bool) : List Proc :=
  dedup (((labels P x).filter check).map ContextualLocatedEvents.Instance.target)

theorem targets_iff (hp : Covered P) (x : Proc) (y : Value)
    {test : Label P → Prop} {check : Raw P → Bool}
    (valid : ∀ e, check e = true ↔ test (Firing.project ac1 e)) :
    y ∈ (targets x check).map cls ↔ Firing.Reads test (cls x) y := by
  change y ∈ _ ↔ Firing.Reads test (Quotient.mk _ x) y
  rw [targets, dedup_iff, (box P x).reads_iff same_iff x (covers P hp x)]
  rw [List.map_map]
  simp only [List.mem_map, List.mem_filter, labels, Function.comp_apply, valid,
    and_assoc, cls]

theorem targets_count (hp : Covered P) (x : Proc)
    {test : Label P → Prop} {check : Raw P → Bool}
    (valid : ∀ e, check e = true ↔ test (Firing.project ac1 e)) :
    (targets x check).length = Nat.card {y // Firing.Reads test (cls x) y} := by
  rw [← List.length_map (f := cls)]
  exact Candidates.length_eq_card _ _ (dedup_nodup _) fun y => targets_iff hp x y valid

end Mettapedia.OSLF.Binding.ParallelFragment.Matching

