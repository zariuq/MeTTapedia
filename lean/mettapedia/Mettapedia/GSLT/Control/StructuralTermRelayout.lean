module

public import Mettapedia.GSLT.Control.StructuralEvaluationTransport

/-! # Deciding term alignment for an executable field permutation -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues.Layout
variable {V : TermView} [DecidableEq V.Con] [DecidableEq V.Term]

def aligned (p : Slots V) (t u : V.Term) : Bool :=
  match _left : V.view t, V.view u with
  | none,none => decide (t = u)
  | some (c,xs),some (d,ys) =>
    decide (c = d) &&
      (List.finRange xs.length).all (fun i => (ys[p c i.val]?).any (aligned p (xs.get i))) &&
      (List.finRange ys.length).all (fun j => decide ((p c).symm j.val < xs.length))
  | _,_ => false
termination_by V.size t
decreasing_by exact V.size_arg _left (List.get_mem ..)

omit [DecidableEq V.Con] [DecidableEq V.Term] in
private theorem leaves {p : Slots V} {t u} (leaf : V.view t = none) (h : Related p t u) : t = u := by
  cases h with
  | leaf => rfl
  | node => rw [V.view_build] at leaf; contradiction

theorem aligned_iff (p : Slots V) (t u : V.Term) : aligned p t u = true ↔ Related p t u := by
  rw [aligned]
  cases lt : V.view t with
  | none =>
    cases rt : V.view u with
    | none => exact ⟨fun h => (of_decide_eq_true h) ▸ Related.leaf lt,fun h => decide_eq_true (leaves lt h)⟩
    | some cu =>
      simp only [Bool.false_eq_true,false_iff]
      intro h
      rw [← leaves lt h,lt] at rt
      contradiction
  | some cx =>
    obtain ⟨c,xs⟩ := cx
    cases rt : V.view u with
    | none =>
      simp only [Bool.false_eq_true,false_iff]
      intro h
      rw [← leaves rt h.inverse,rt] at lt
      contradiction
    | some dy =>
      obtain ⟨d,ys⟩ := dy
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies]
      constructor
      · rintro ⟨⟨rfl,children⟩,inside⟩
        rw [← V.build_view lt,← V.build_view rt]
        apply Related.node
        intro i
        by_cases small : i < xs.length
        · obtain ⟨y,atSlot,correct⟩ := (Option.any_eq_true ..).mp (children ⟨i,small⟩)
          rw [List.getElem?_eq_getElem small,atSlot,Option.rel_some_some]
          exact (aligned_iff p _ _).mp correct
        · have outside : ¬ p c i < ys.length := fun h => small (by simpa using inside ⟨p c i,h⟩)
          simp [List.getElem?_eq_none (Nat.le_of_not_gt small),List.getElem?_eq_none (Nat.le_of_not_gt outside)]
      · intro h
        rw [← V.build_view lt] at h
        obtain ⟨zs,eq,pairs⟩ := atNode h
        have same := congrArg V.view eq
        rw [rt,V.view_build] at same
        obtain ⟨sameHead,sameArgs⟩ := Prod.mk.inj (Option.some.inj same)
        subst d
        subst zs
        refine ⟨⟨rfl,fun i => ?_⟩,fun j => ?_⟩
        · obtain ⟨v,atSlot,pair⟩ := pairs.child (List.getElem?_eq_getElem i.isLt)
          exact (Option.any_eq_true ..).mpr ⟨v,atSlot,(aligned_iff p _ _).mpr pair⟩
        · have pair := pairs ((p c).symm j.val)
          rw [Equiv.apply_symm_apply,List.getElem?_eq_getElem j.isLt] at pair
          by_contra! outside
          rw [List.getElem?_eq_none outside] at pair
          cases pair
termination_by V.size t
decreasing_by all_goals exact V.size_arg lt (List.get_mem ..)

end Mettapedia.GSLT.Control.StructuralValues.Layout
