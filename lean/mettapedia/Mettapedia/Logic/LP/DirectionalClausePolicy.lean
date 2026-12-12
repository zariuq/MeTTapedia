module

public import Mettapedia.Logic.LP.DirectionalMatching

/-!
# When a directional head may use an ordinary unification decision

The rule occurrence contributes its binding policy, not just its head
shape. On ground callers the two policies select exactly the same ordered
occurrences. On open callers only the implication from protected matching
to unification holds without further evidence. A concrete unification
answer can serve a protected opening when it fixes every caller identity;
then its head-bound body instance is also exact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.DirectionalClausePolicy

universe u v
variable {σ : LPSignature.{u, u, v, u}} [DecidableEq σ.vars]

theorem unifies_iff_matches_of_fixes (equations : List (Term σ × Term σ))
    (answer : Subst σ)
    (held : RigidUnification.Fixes (fun x => x ∈ DirectionalMatching.subjectVars equations) answer) :
    Unifies answer equations ↔ DirectionalMatching.Matches answer equations := by
  constructor
  · intro solves pair member
    exact (solves pair member).trans (DirectionalMatching.fixes_subject held member)
  · intro applies pair member
    exact (applies pair member).trans (DirectionalMatching.fixes_subject held member).symm

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem directed_implies_unifies (equations : List (Term σ × Term σ))
    (has : (DirectionalMatching.matchMany equations).isSome = true) :
    (unifyTotal equations).isSome = true := by
  obtain ⟨answer, accepted⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨held, applies⟩ := DirectionalMatching.matchMany_sound equations answer accepted
  exact Option.isSome_iff_exists.mpr
    (unifyTotal_complete ⟨answer, (unifies_iff_matches_of_fixes _ _ held).mpr applies⟩)

theorem directed_iff_unifies_on_ground_subjects (equations : List (Term σ × Term σ))
    (ground : ∀ pair ∈ equations, pair.2.isGround) :
    (DirectionalMatching.matchMany equations).isSome = true ↔ (unifyTotal equations).isSome = true := by
  refine ⟨directed_implies_unifies equations, ?_⟩
  intro has
  obtain ⟨answer, accepted⟩ := Option.isSome_iff_exists.mp has
  have held : RigidUnification.Fixes (fun x => x ∈ DirectionalMatching.subjectVars equations) answer := by
    intro x h
    obtain ⟨pair, member, seen⟩ := (DirectionalMatching.mem_subjectVars equations x).mp h
    rw [(Term.isGround_iff_freeVars_empty _).mp (ground pair member)] at seen
    exact (Finset.notMem_empty x seen).elim
  have applies := (unifies_iff_matches_of_fixes equations answer held).mp
    (unifyTotal_sound equations answer accepted)
  exact Option.isSome_iff_exists.mpr (DirectionalMatching.matchMany_complete equations answer held applies)

/-- This preserves clause copies and order; it is not just equality of
the set of head values. -/
theorem ground_policy_selects_same_occurrences {Occurrence : Type*}
    (word : List (Occurrence × Term σ)) (caller : Term σ) (ground : caller.isGround) :
    word.filter (fun e => (DirectionalMatching.matchMany [(e.2, caller)]).isSome) =
      word.filter (fun e => (unifyTotal [(e.2, caller)]).isSome) := by
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  apply directed_iff_unifies_on_ground_subjects
  intro pair member
  obtain rfl := List.mem_singleton.mp member
  exact ground

/-- An exact caller-fixing unification answer and a directional answer
agree on the returned body whenever all body variables occur in the head.
Fresh names outside that support require their own opening evidence. -/
theorem caller_fixed_body_exact {pat caller body : Term σ} {ordinary directed : Subst σ}
    (accepted : unifyTotal [(pat, caller)] = some ordinary)
    (fixed : RigidUnification.Fixes
      (fun x => x ∈ DirectionalMatching.subjectVars [(pat, caller)]) ordinary)
    (matched : DirectionalMatching.matchMany [(pat, caller)] = some directed)
    (bound : body.freeVars ⊆ pat.freeVars) :
    ordinary.applyTerm body = directed.applyTerm body := by
  have h := (unifies_iff_matches_of_fixes _ ordinary fixed).mp
    (unifyTotal_sound [(pat, caller)] ordinary accepted)
  have d := (DirectionalMatching.matchMany_sound _ directed matched).2
  apply Subst.applyTerm_congr
  intro x occurs
  have member : (pat, caller) ∈ [(pat, caller)] := List.mem_cons_self
  exact DirectionalMatching.matching_images_unique h d member x (bound occurs)

/-- Dropping the binding policy from an occurrence would turn this
protected refusal into a success. -/
theorem rigid_literal_separates (symbol : σ.constants) (caller : σ.vars) :
    DirectionalMatching.matchMany [(Term.const symbol, Term.var caller)] = none ∧
      (unifyTotal [(Term.const symbol, Term.var caller)]).isSome = true := by
  constructor
  · apply (DirectionalMatching.matchMany_none_iff _).mpr
    rintro ⟨answer, _, matched⟩
    have bad : Term.const symbol = Term.var caller :=
      matched (Term.const symbol, Term.var caller) (by simp)
    cases bad
  · apply Option.isSome_iff_exists.mpr
    let setCaller : Subst σ := fun _ => .const symbol
    apply unifyTotal_complete
    refine ⟨setCaller, ?_⟩
    intro e member
    obtain rfl := List.mem_singleton.mp member
    rfl

end Mettapedia.Logic.LP.DirectionalClausePolicy
