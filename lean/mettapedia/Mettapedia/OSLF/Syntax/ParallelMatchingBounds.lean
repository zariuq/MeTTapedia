module

public import Mettapedia.OSLF.Syntax.QuotientCandidates
public import Mettapedia.OSLF.Syntax.ParallelContextInventory
public import Mettapedia.OSLF.Syntax.VariableIdentity

/-!
# Finite bounds for matching in the three-channel parallel calculus

The equation class of a subject admits arbitrary unit insertions. Nevertheless
each variable used on the left receives at most the subject's multiplicity
on each channel. The same bound controls the surrounding frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ParallelFragment.Matching

open Inventory QuotientMatching

variable {Γ : Ctx psig}

/-- One literal representative per possible subinventory, including zero. -/
def parts (t : Proc) : List Proc :=
  (List.range (countOut 0 t + 1)).flatMap fun a =>
    (List.range (countOut 1 t + 1)).flatMap fun b =>
      (List.range (countOut 2 t + 1)).map fun c => rep a b c

theorem parts_cover (t q : Proc) (h : ∀ i, countOut i q ≤ countOut i t) :
    ∃ r ∈ parts t, EqClosure ac1 r q :=
  ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),
    List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (h 1)),
      List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (h 2)), rfl⟩⟩⟩,
    (to_rep q).symm⟩

theorem parts_bound (t r : Proc) (h : r ∈ parts t) (i : Fin 3) :
    countOut i r ≤ countOut i t := by
  obtain ⟨a, ha, e⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, e⟩ := List.mem_flatMap.mp e
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp e
  simp only [List.mem_range] at ha hb hc
  rw [countOut_rep]
  fin_cases i <;> simp <;> omega

theorem parts_exact (t q : Proc) :
    (∃ r ∈ parts t, EqClosure ac1 r q) ↔ ∀ i, countOut i q ≤ countOut i t := by
  refine ⟨?_, parts_cover _ _⟩
  rintro ⟨r, hr, hq⟩ i
  rw [← countOut_invariant i hq]
  exact parts_bound _ _ hr _

/-- Even a repeated variable consumes its full assignment at every use. -/
theorem variable_bound (σ : Sub psig Γ []) (v : Var Γ PSrt.proc) (i : Fin 3) :
    ∀ t : Term psig Γ PSrt.proc, 0 < countVar v t →
      countOut i (σ _ v) ≤ countOut i (bind σ t)
  | .var w, h => by
      simp only [countVar] at h
      split at h
      · rename_i he
        have := (sameVar_eq_true_iff v w).mp he
        subst w
        exact le_rfl
      · contradiction
  | .op POp.nul .nil, h => by contradiction
  | .op (POp.out n) .nil, h => by contradiction
  | .op POp.par (.cons x (.cons y .nil)), h => by
      change 0 < countVar v x + (countVar v y + 0) at h
      change _ ≤ countOut i (parT (bind σ x) (bind σ y))
      rw [countOut_par]
      by_cases hx : 0 < countVar v x
      · exact le_add_right (variable_bound σ v i x hx)
      · exact le_add_left (variable_bound σ v i y (by omega))
termination_by t => termSize t
decreasing_by all_goals simp only [termSize, argsSize]; omega

/-- The concrete linear frame with the chosen process as its sibling. -/
def frame (p : Proc) : LinCtx psig PSrt.proc [] PSrt.proc :=
  .op POp.par (.here .hole (.cons p .nil))

theorem frame_rep (p : Proc) : LinearClass.ofContext ac1 (frame p) = around p := by
  apply Subtype.ext
  rfl

theorem bounds_of_frame (x y t : Proc) (k : Frame)
    (hk : k = around y)
    (h : LinearClass.plug ac1 k (Quotient.mk _ x) = Quotient.mk _ t) :
    (∀ i, countOut i x ≤ countOut i t) ∧ (∀ i, countOut i y ≤ countOut i t) := by
  have he := congrArg read h
  rw [hk, read_around] at he
  have both (i : Fin 3) : countOut i x + countOut i y = countOut i t := by
    have e := congrArg (Multiset.count i) he
    change (outputs x + outputs y).count i = (outputs t).count i at e
    simpa only [Multiset.count_add, count_outputs] using e
  exact ⟨fun i => (Nat.le_add_right _ _).trans_eq (both i),
    fun i => (Nat.le_add_left _ _).trans_eq (both i)⟩

theorem frame_bound (x t : Proc) (k : LinCtx psig PSrt.proc [] PSrt.proc)
    (h : EqClosure ac1 (inst k.toTerm x) t) :
    (∀ i, countOut i x ≤ countOut i t) ∧
      ∃ r ∈ parts t, EqClosure ac1 (frame r).toTerm k.toTerm := by
  obtain ⟨y, hy⟩ := around_surjective (LinearClass.ofContext ac1 k)
  obtain ⟨hx, hq⟩ := bounds_of_frame x y t _ hy.symm (Quotient.sound h)
  obtain ⟨r, hr, er⟩ := parts_cover _ _ hq
  refine ⟨hx, r, hr, (LinearClass.ofContext_eq_iff _ _ _).mp ?_⟩
  rw [frame_rep, ← hy]
  apply outside_injective
  rw [outside_around, outside_around, Quotient.sound er]

/-- Every variable must be constrained by the pattern. It can occur arbitrarily
often in the pattern and in the result. -/
def Covered (P : UnpositionedRewrite eqSig) : Prop :=
  ∀ (r : PSrt) (v : Var P.ctx r),
    0 < countVar (S := psig) v (instantiate emptyBody P.lhs)

def box (P : UnpositionedRewrite eqSig) (t : Proc) :
    Candidates.Box P [] PSrt.proc where
  vars := fun | PSrt.proc => parts t
  metas := fun _ => []
  frames := match P.sort with | PSrt.proc => (parts t).map frame

theorem covers (P : UnpositionedRewrite eqSig) (hp : Covered P) (t : Proc) :
    (box P t).Covers (Quotient.mk (eqSetoid ac1 [] PSrt.proc) t) := by
  obtain ⟨Γ, s, lhs, rhs⟩ := P
  cases s
  intro p h
  obtain ⟨hx, r, hr, hk⟩ := frame_bound p.root.source t p.context (Quotient.exact h)
  refine ⟨?_, fun i => Fin.elim0 i, _, List.mem_map.mpr ⟨_, hr, rfl⟩, hk⟩
  intro s
  cases s
  intro v
  apply parts_cover
  intro i
  refine (variable_bound p.root.close v i (instantiate emptyBody lhs) (hp _ v)).trans ?_
  have hi := hx i
  unfold ContextualRootEvents.Instance.source at hi
  rw [ContextualAssignment.instantiate_noMetas] at hi
  exact hi

end Mettapedia.OSLF.Binding.ParallelFragment.Matching

