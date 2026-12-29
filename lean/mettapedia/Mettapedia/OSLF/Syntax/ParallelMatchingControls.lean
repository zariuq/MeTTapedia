module

public import Mettapedia.OSLF.Syntax.ParallelMatchingCounts
public import Mettapedia.OSLF.Syntax.QuotientMatching
public import Mathlib.Data.Set.Finite.Basic

/-!
# Controls for matching under AC and unit

In the drop-right rule two distinct outputs each have three placements
(left, right, outside). Only presence in the right component affects
survival. A repeated variable imposes a different constraint. A result-only
variable can make even the unit have infinitely many different residuals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ParallelFragment.Matching

open Inventory QuotientMatching

variable {Γ : Ctx psig}

namespace Controls

abbrev drop := dropRight.unpositioned

theorem drop_covered : Covered drop := by
  intro r v
  match v with
  | .zero => exact Nat.zero_lt_succ _
  | .succ .zero => exact Nat.zero_lt_succ _
  | .succ (.succ w) => nomatch w

def pair (x y : Proc) : Assignment.Raw drop [] :=
  ⟨fun i => Fin.elim0 i, sub2 x y⟩

noncomputable def answer (x y : Proc) := Assignment.project ac1 (pair x y)

theorem swap_same (x y : Proc) :
    (answer x y).source = (answer y x).source := by
  rw [answer, answer, Assignment.source_project, Assignment.source_project]
  exact Quotient.sound (parComm x y)

theorem outputs_distinct : ¬ EqClosure ac1 (u 1) (u 0) :=
  fun h => countOut_separates (countOut_invariant 1 h)

theorem swap_changes : (answer (u 1) (u 0)).target ≠ (answer (u 0) (u 1)).target := by
  rw [answer, answer, Assignment.target_project, Assignment.target_project]
  exact fun eq => outputs_distinct (Quotient.exact eq)

theorem source_insufficient :
    ¬ ∀ a b : Assignment ac1 drop [], a.source = b.source → a.target = b.target :=
  fun f => swap_changes (f _ _ (swap_same _ _))

private def first : Proc → Proc
  | .op POp.par (.cons x (.cons _ .nil)) => x
  | .op _ _ => nulT
  | .var v => nomatch v

def subject := parT (u 0) (u 1)

theorem one_representative_misses :
    ¬ Assignment.Covers drop (cls subject) [subject] := by
  intro h
  obtain ⟨r, hr, hm⟩ := h (pair (u 1) (u 0)) (Quotient.sound (parComm _ _))
  have captured := ((Assignment.project_eq_iff _ _).mp hr).2 _ .zero
  have written : r.close _ .zero = u 0 :=
    congrArg first (List.mem_singleton.mp hm)
  rw [written] at captured
  exact outputs_distinct captured.symm

/-- All assignments are needed even though the residual count is smaller.
These computations include positions exposed only by ACU. -/
theorem nine_labels : Nat.card {p : Label drop // p.source = cls subject} = 9 := by
  rw [cls, ← labels_count drop_covered]
  decide +kernel

def keep (p : Label drop) : Prop := p.assignment.target = cls (u 0)

def keepTest (p : Raw drop) : Bool := same p.root.target (u 0)

theorem keep_valid (p : Raw drop) :
    keepTest p = true ↔ keep (Firing.project ac1 p) := by
  unfold keepTest keep Firing.project
  rw [same_iff]
  dsimp only
  rw [Assignment.target_project]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

theorem two_payloads :
    Nat.card {p : Label drop // p.source = cls subject ∧ keep p} = 2 := by
  rw [cls, ← count_exact drop_covered subject keep_valid]
  decide +kernel

/-- The dropped component can have either channel, both, or neither. -/
theorem four_targets :
    Nat.card {y // StepQ ac1 dropRight (cls subject) y} = 4 := by
  let check (_ : Raw drop) := true
  have exact_targets : ∀ y, y ∈ (targets subject check).map cls ↔
      StepQ ac1 dropRight (cls subject) y := by
    intro y
    rw [targets, dedup_iff, Firing.stepQ_iff, List.map_map]
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨_, (labels_iff drop_covered _ _).mp ⟨p, (List.mem_filter.mp hp).1, rfl⟩,
        Firing.target_project p⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, he, rfl⟩ := (labels_iff drop_covered _ p).mpr hp
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, rfl⟩,
        (Firing.target_project e).symm⟩
  rw [← Candidates.length_eq_card _ _ (dedup_nodup _) exact_targets, List.length_map]
  decide +kernel

/-- Both sides of the parallel pattern must receive the same class. -/
def repeatRule : UnpositionedRewrite eqSig where
  ctx := [PSrt.proc]
  sort := PSrt.proc
  lhs := .op (.inl POp.par) (.cons (.var .zero) (.cons (.var .zero) .nil))
  rhs := .op (.inl POp.nul) .nil

theorem repeat_covered : Covered repeatRule := by
  intro r v
  match v with
  | .zero => exact Nat.zero_lt_succ _
  | .succ w => nomatch w

def eraseBoth (t : Proc) := asks t nulT (P := repeatRule) fun _ => true

theorem repetition_matters :
    eraseBoth subject = false ∧ eraseBoth (parT (u 0) (u 0)) = true := by
  decide +kernel

/-- A variable occurring only in the result admits arbitrarily large
assignments. Neither the finite box nor any finite list can be exhaustive. -/
def guess : UnpositionedRewrite eqSig where
  ctx := [PSrt.proc]
  sort := PSrt.proc
  lhs := .op (.inl POp.nul) .nil
  rhs := .var .zero

theorem guess_uncovered : ¬ Covered guess :=
  fun h => Nat.lt_irrefl 0 (h _ .zero)

def guessRaw (p : Proc) : Raw guess :=
  ⟨⟨fun i => Fin.elim0 i, Candidates.consVar p (fun _ x => nomatch x)⟩, .hole⟩

theorem no_catalogue (es : List (Raw guess)) :
    ¬ ∀ p : Label guess, p.source = cls nulT →
      ∃ e ∈ es, (Firing.project ac1 e).target = p.target := by
  intro h
  have inj : Function.Injective (fun n => cls (pow 0 n)) := by
    intro m n e
    simpa [countOut_pow] using countOut_invariant 0
      (show EqClosure ac1 (pow 0 m) (pow 0 n) from Quotient.exact e)
  apply Set.infinite_range_of_injective inj
  refine (List.finite_toSet (es.map fun e => (Firing.project ac1 e).target)).subset ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨e, he, eq⟩ := h (Firing.project ac1 (guessRaw (pow 0 n)))
    (Firing.source_project _)
  exact List.mem_map.mpr ⟨e, he, eq.trans (Firing.target_project _)⟩

theorem duplicate_outputs :
    (labels drop (parT (u 0) (u 0))).length = 6 ∧
      (targets (parT (u 0) (u 0)) (P := drop) (fun _ => true)).length = 3 := by
  decide +kernel

theorem payload_constraint :
    step dropRight subject (u 1) = true ∧ step dropRight subject (u 2) = false ∧
      asks subject (u 0) keepTest = true ∧ asks subject (u 1) keepTest = false := by
  decide +kernel

end Controls

end Mettapedia.OSLF.Binding.ParallelFragment.Matching

