module

public import Mettapedia.Machines.RegisterCode.PartialExecution

/-!
# Comparing implementations at both exits

An implementation can keep a different representation of the caller.
It has to supply corresponding continuations for all ordinary values
and, independently, for absence. A handler and no handler are different
even when each ordinary result resumes at the same address.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.Partial

variable {V K L : Type}

def Relates (R : K → L → Prop) : Action V K → Action V L → Prop
  | .finish a, .finish b => a = b
  | .tail x, .tail y => R x y
  | .ask x f, .ask y g =>
      R x y ∧ (∀ v, R (f.value v) (g.value v)) ∧ Option.Rel R f.absent g.absent
  | _, _ => False

private theorem backwards {R : K → L → Prop} {a : Option K} {b : Option L}
    (h : Option.Rel R a b) : Option.Rel (fun y x => R x y) b a := by
  cases h with
  | none => exact .none
  | some e => exact .some e

theorem Relates.reverse {R : K → L → Prop} {a : Action V K} {b : Action V L}
    (h : Relates R a b) : Relates (fun y x => R x y) b a := by
  cases a <;> cases b <;> simp only [Relates] at h ⊢
  · exact h.symm
  · exact h
  · exact ⟨h.1,h.2.1,backwards h.2.2⟩

variable {R : K → L → Prop} {left : Flow V K} {right : Flow V L}

def Coupled (R : K → L → Prop) (left : Flow V K) (right : Flow V L) :=
  ∀ x y, R x y → Relates R (left x) (right y)

theorem Coupled.reverse (h : Coupled R left right) :
    Coupled (fun y x => R x y) right left := fun _ _ related =>
  (h _ _ related).reverse

theorem next_related {f : Frame V K} {g : Frame V L}
    (pass : ∀ v, R (f.value v) (g.value v)) (absent : Option.Rel R f.absent g.absent)
    (r : Reply V) : Option.Rel R (f.next r) (g.next r) := by
  cases r with
  | decline => exact .none
  | empty => exact absent
  | one v => exact .some (pass v)

theorem Coupled.transfers (h : Coupled R left right) {x y r n}
    (run : Returns left x r n) (related : R x y) : Returns right y r n := by
  induction run generalizing y with
  | @finish x r eq =>
    have step := h _ _ related
    rw [eq] at step
    cases other : right y with
    | finish v =>
      rw [other] at step
      have agrees : r = v := step
      exact .finish (agrees.symm ▸ other)
    | _ => rw [other] at step; contradiction
  | tail eq _ ih =>
    have step := h _ _ related
    rw [eq] at step
    cases other : right y with
    | tail _ => rw [other] at step; exact .tail other (ih step)
    | _ => rw [other] at step; contradiction
  | @escape _ _ _ a _ eq _ exit ih =>
    have step := h _ _ related
    rw [eq] at step
    cases other : right y with
    | ask _ g =>
      rw [other,Relates] at step
      have resume := next_related step.2.1 step.2.2 a
      rw [exit] at resume
      refine .escape other (ih step.1) ?_
      generalize g.next a = z at *
      cases resume
      rfl
    | _ => rw [other] at step; contradiction
  | @resume _ _ _ a _ _ _ _ eq _ exit _ ih body =>
    have step := h _ _ related
    rw [eq] at step
    cases other : right y with
    | ask _ g =>
      rw [other,Relates] at step
      have resume := next_related step.2.1 step.2.2 a
      rw [exit] at resume
      generalize dest : g.next a = z at resume
      cases resume with
      | some atBody => exact .resume other (ih step.1) dest (body atBody)
    | _ => rw [other] at step; contradiction

theorem Coupled.same (h : Coupled R left right) {x y} (related : R x y) (r : Reply V) (n : ℕ) :
    Returns left x r n ↔ Returns right y r n :=
  ⟨fun run => h.transfers run related,fun run => h.reverse.transfers run related⟩

end Mettapedia.Machines.RegisterCode.Partial
