module

public import Mettapedia.Machines.RegisterCodeRefinement

/-!
# Promoting a call in the middle of ordinary evaluation

A host may offer a different fragment at each subcall. The attempted
register computation has its own depth allowance, independent of the
remaining source depth. No speculative state escapes on refusal.

For a fixed offer policy and any finite burst depth, the two evaluators
give the same eventual answers. A depth-limited observation is stronger:
a promotion can expose an answer earlier. Depth here bounds nested calls,
not instructions, wall time or the space consumed by a branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.Promotion

open Refinement

variable {V L O P H : Type} {S : Sem V L O P H}

abbrev Calls (H V : Type) := H → List V → Option V

/-- One layer of ordinary execution, leaving recursive calls open. -/
def layer (S : Sem V L O P H) (next : Calls H V) : Calls H V := fun h vs =>
  (S.enter h vs).bind fun e => (eval S next e.regs e.body).map Prod.fst

private theorem layer_mono {f g : Calls H V}
    (calls : ∀ h vs, Extends (f h vs) (g h vs)) (h : H) (vs : List V) :
    Extends (layer S f h vs) (layer S g h vs) := by
  let whole : Fragment S := ⟨S.op, S.enter, fun _ _ => .refl _, fun _ _ => .refl _⟩
  apply (Extends.refl (S.enter h vs)).bind
  intro e
  exact (node whole f g calls e.body e.regs).map _

theorem more_depth {i j : ℕ} (le : i ≤ j) (h : H) (vs : List V) :
    Extends (nodeAnswer S i h vs) (nodeAnswer S j h vs) := by
  induction i generalizing j h vs with
  | zero => intro v bad; cases bad
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact layer_mono (S := S) (ih (Nat.le_of_succ_le_succ le)) h vs

/-- An offer is made at the point of entry; none keeps this layer in
the host. A declined attempt can likewise leave nested offers enabled. -/
abbrev Policy (S : Sem V L O P H) := ℕ → H → List V → Option (Fragment S)

variable (offer : Policy S) (fuse : O → ℕ → Bool)
  (junk : ℕ → H → List V → Regs V) (burst : ℕ)

def attempt (n : ℕ) (h : H) (vs : List V) : Option V :=
  (offer n h vs).bind fun region => codeAnswer (engine region) fuse junk burst h vs

def mixed : ℕ → Calls H V
  | 0, _, _ => none
  | n + 1, h, vs =>
    match attempt offer fuse junk burst n h vs with
    | some v => some v
    | none => layer S (mixed n) h vs

variable (good : EntersScoped S)
include good

theorem attempt_sound (n : ℕ) (h : H) (vs : List V) :
    Extends (attempt offer fuse junk burst n h vs) (nodeAnswer S burst h vs) := by
  intro v hv
  obtain ⟨region, _, run⟩ := Option.bind_eq_some_iff.mp hv
  exact code_refines region fuse junk good burst h vs v run

/-- The extra depth is paid only once along any call chain. Sibling
calls and arbitrarily many unsuccessful attempts do not multiply it. -/
theorem sandwich (n : ℕ) (h : H) (vs : List V) :
    Extends (nodeAnswer S n h vs) (mixed offer fuse junk burst n h vs) ∧
    Extends (mixed offer fuse junk burst n h vs) (nodeAnswer S (n + burst) h vs) := by
  induction n generalizing h vs with
  | zero => exact ⟨.refl _, fun _ bad => by cases bad⟩
  | succ n ih =>
    rw [mixed]
    cases run : attempt offer fuse junk burst n h vs with
    | none =>
      rw [Nat.succ_add]
      exact ⟨layer_mono (S := S) (fun k a => (ih k a).1) h vs,
        layer_mono (S := S) (fun k a => (ih k a).2) h vs⟩
    | some v =>
      have hit := attempt_sound offer fuse junk burst good n h vs v run
      have top := more_depth (S := S) (show burst ≤ n + 1 + burst by omega) h vs v hit
      constructor
      · intro w answer
        exact top.symm.trans (more_depth (Nat.le_add_right _ burst) h vs w answer)
      · intro w eq
        exact top.trans eq

theorem eventual (h : H) (vs : List V) (v : V) :
    (∃ n, mixed offer fuse junk burst n h vs = some v) ↔
      ∃ n, nodeAnswer S n h vs = some v := by
  constructor
  · rintro ⟨n, answer⟩
    exact ⟨n + burst, (sandwich offer fuse junk burst good n h vs).2 v answer⟩
  · rintro ⟨n, answer⟩
    exact ⟨n, (sandwich offer fuse junk burst good n h vs).1 v answer⟩

end Mettapedia.Machines.RegisterCode.Promotion
