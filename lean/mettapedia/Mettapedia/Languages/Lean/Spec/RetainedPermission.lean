module

public import Mettapedia.Languages.Lean.Spec.AdmissionPermission
public import Mettapedia.Machines.ReadOnlyQuery.Requirements

/-!
# Access decisions that can be retained as a library grows

An inaccessible constant already present can justify a continuing
refusal. A missing name alone cannot. A later extension may supply
the missing entry. This distinction only needs the original slot
contents and the checking mode.

Maximality is over extensions of the name table. A particular theory
may put further restrictions on which new entries it permits. The
direction used to retain a refusal is valid also under such restrictions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Permission

open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Machines.ReadOnlyQuery.Requirements

def allowed (s : DefinitionSafety) (_ : Name) (ci : ConstInfo) : Bool :=
  decide (requirement ci ≤ rank s)

def resolve (E : Env) (s : DefinitionSafety) (xs : List Name) :=
  ask (allowed s) E.lookup xs

variable {E F : Env} {s : DefinitionSafety} {xs : List Name}

theorem grants :
    Holds (allowed s) E.lookup xs ↔ bound E xs ≤ rank s := by
  simp only [Holds, allowed, decide_eq_true_eq, required, bound_iff, lookup_iff]

theorem granted :
    resolve E s xs = .ready ↔ bound E xs ≤ rank s :=
  ready.trans grants

theorem excluded :
    resolve E s xs = .blocked ↔
      ∃ n ∈ xs, ∃ ci, E.lookup n = some ci ∧ rank s < requirement ci := by
  simp only [resolve, blocked, Conflict, allowed, decide_eq_false_iff_not, Nat.not_le]

theorem keep_answer (more : E.LE F) (settled : resolve E s xs ≠ .pending) :
    resolve F s xs = resolve E s xs :=
  keep (a := E.lookup) (b := F.lookup) (fun _ _ h => more.lookup h) settled

theorem stable :
    (∀ F, E.LE F → (bound F xs ≤ rank s ↔ bound E xs ≤ rank s)) ↔
      resolve E s xs ≠ .pending := by
  have possible : ∀ n ∈ xs, ∃ ci, allowed s n ci = true := by
    intro n _
    refine ⟨.axiomInfo n 0 (.sort .zero) false, ?_⟩
    exact decide_eq_true (Nat.zero_le _)
  constructor
  · intro reuse
    apply (permanent possible).mp
    intro rows more
    let F : Env := {E with lookup := rows}
    have grows : E.LE F := ⟨fun h => more h, id⟩
    exact (grants (E := F)).trans ((reuse F grows).trans grants.symm)
  · intro settled F more
    rw [← granted, ← granted, keep_answer more settled]

/-- A direct forbidden reference survives any extension retaining its
original binding, even if other missing names have since appeared. -/
theorem persistent_refusal {us : List Name} {k : Nat} {e : _root_.Lean.Expr}
    {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (readable : read us k e = some x) (bad : resolve E s (names x) = .blocked)
    (more : E.LE F) (src : NameSources (NameAvailable F s) F eqs s)
    (ctx : ContextNamesIn (NameAvailable F s) Γ) :
    ¬ TypedDefEq ext pg F eqs U s Γ x y T := by
  obtain ⟨n,occurs,ci,old,denial⟩ := excluded.mp bad
  exact forbidden src ctx readable occurs (by rw [lookup, more.lookup old]; exact denial)

end Mettapedia.Languages.Lean.Spec.Source.Permission
