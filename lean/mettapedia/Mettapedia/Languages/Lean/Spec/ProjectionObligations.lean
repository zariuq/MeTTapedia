module

public import Mettapedia.Languages.Lean.Spec.ProjectionWalk

/-!
# The exact obligations for a projection

The list is in constructor order and retains the ordinal at every use.
A successful selection supplies the path. On that path a change of the
domain test is valid precisely when every required domain passes the
new test. A list computed from an ill-shaped telescope has no such
authority.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionObligations

open _root_.Lean (Name)
open ProjectionWalk (Select)

/-- The requested field itself, and the earlier domains whose variable
occurs in the tail. The second number is the distance still to travel. -/
def required (owner : Name) (x : Expr) : Nat → Nat → Expr → List (Nat × Expr)
  | j, 0, .forallE a _ => [(j,a)]
  | j, d+1, .forallE a b =>
    let tail := required owner x (j+1) d (b.inst (.proj owner j x))
    if b.hasLooseBVar 0 then (j,a) :: tail else tail
  | _, _, _ => []

variable {owner : Name} {j n d : Nat} {s x a : Expr} {P Q : Expr → Prop}

theorem ordered (owner : Name) (x : Expr) (j d : Nat) (s : Expr) :
    let xs := required owner x j d s
    xs.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ xs, j ≤ p.1 ∧ p.1 ≤ j+d := by
  induction d generalizing j s with
  | zero =>
    cases s <;> simp [required]
  | succ d ih =>
    cases s with
    | forallE a b =>
      obtain ⟨order, bounds⟩ := ih (j+1) (b.inst (.proj owner j x))
      simp only [required]
      split
      · rw [List.pairwise_cons, List.forall_mem_cons]
        exact ⟨⟨fun p hit => (bounds p hit).1, order⟩,
          ⟨Nat.le_refl _, Nat.le_add_right _ _⟩, fun p hit => by have := bounds p hit; omega⟩
      · exact ⟨order, fun p hit => by have := bounds p hit; omega⟩
    | _ => simp [required]

theorem target (p : Select P owner x j n s a) :
    (n,a) ∈ required owner x j (n-j) s := by
  induction p with
  | here => simp [required]
  | @later j n t b a _ more ih =>
    have := more.le
    rw [show n-j = n-(j+1)+1 by omega, required]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

theorem checked (p : Select P owner x j n s a) :
    ∀ q ∈ required owner x j (n-j) s, P q.2 := by
  induction p with
  | here h => simpa [required] using h
  | @later j n t b a uses more ih =>
    have := more.le
    rw [show n-j = n-(j+1)+1 by omega, required]
    split
    · exact List.forall_mem_cons.mpr ⟨uses ‹_›, ih⟩
    · exact ih

/-- Only permissions on the actual finite prefix matter. Neither
unreachable branches nor a global domain classifier are required. -/
theorem change_iff (p : Select P owner x j n s a) :
    Select Q owner x j n s a ↔ ∀ q ∈ required owner x j (n-j) s, Q q.2 := by
  refine ⟨checked, ?_⟩
  induction p with
  | here => simp only [Nat.sub_self, required]; exact fun test => .here (test _ List.mem_cons_self)
  | @later j n t b a _ more ih =>
    have := more.le
    rw [show n-j = n-(j+1)+1 by omega, required]
    split
    · rw [List.forall_mem_cons]
      exact fun tests => .later (fun _ => tests.1) (ih tests.2)
    · rename_i unused
      exact fun tests => .later (fun used => (unused used).elim) (ih tests)

theorem repetition (owner : Name) (x : Expr) :
    required owner x 0 1 (.forallE (.sort .zero)
      (.forallE (.sort .zero) (.app (.bvar 1) (.bvar 0)))) =
      [(0, .sort .zero), (1, .sort .zero)] := rfl

theorem unused (owner : Name) (x : Expr) :
    required owner x 0 1 (.forallE (.sort .zero) (.forallE (.sort .zero) (.bvar 0))) =
      [(1, .sort .zero)] := rfl

end Mettapedia.Languages.Lean.Spec.ProjectionObligations
