module

public import Mettapedia.GSLT.Control.Dispatch
public import Mettapedia.GSLT.Control.EffectIsolation

/-! # Authored dispatch, effect isolation and a successful publication

An arm first matches a typed input and runs its premises. Publication can
change the store only after a successful match. Under this discipline the
arm order, pending label, result and final store agree for speculative and
immediate resolution. The decided results are exactly the results derived
by the positive dispatch lowering.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.DispatchIsolation
open GuardedResolution (Isolation Outcome resolve)
variable {V : TermView} [DecidableEq V.Con] {sig : SortedSignature V}
variable {L Q A W : Type}

def outcome : Resolution L A → Outcome L A
  | .dispatched l a => .commit l a
  | .exhausted => .exhausted
  | .pending l => .pending l

theorem outcome_injective : Function.Injective (@outcome L A) := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

/-- Only the result and bindings of the same matched arm can publish. -/
def readings (input : W → V.Term) (answer : W → Q → Option V.Term) (arm : Arm sig L Q A) (w : W) :
    Run V := match arm.shape.binds (input w) with
      | none => .fails
      | some σ => run (answer w) arm.premises σ

def prepare (input : W → V.Term) (answer : W → Q → Option V.Term) (publish : W → L → A → W)
    (arm : Arm sig L Q A) : GuardedResolution.Arm L W A where
  name := arm.label
  guard w := match readings input answer arm w with
    | .fails => .no | .waits => .pending | .fires _ => .yes
  attempt _ w := match readings input answer arm w with
    | .fires bindings => let a := arm.result bindings; (some a,publish w arm.label a)
    | _ => (none,w)

def published (publish : W → L → A → W) (w : W) (decision : Resolution L A) : W :=
  match decision with
  | .dispatched l a => publish w l a
  | _ => w

theorem resolve_authored (input : W → V.Term) (answer : W → Q → Option V.Term)
    (publish : W → L → A → W) (arms : List (Arm sig L Q A)) (i : Isolation) (w : W) :
    let decision := firstMatch (answer w) arms (input w)
    resolve i (arms.map (prepare input answer publish)) w = (outcome decision,published publish w decision) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    cases matched : arm.shape.binds (input w) with
    | none => simpa [firstMatch,matched,resolve,prepare,readings] using ih
    | some σ =>
      cases premises : run (answer w) arm.premises σ with
      | fails => simpa [firstMatch,matched,premises,resolve,prepare,readings] using ih
      | waits => simp [firstMatch,matched,premises,resolve,prepare,readings,outcome,published]
      | fires bindings => simp [firstMatch,matched,premises,resolve,prepare,readings,outcome,published]

/-- Joint adequacy for structural dispatch and success-only publication
at either isolation mode. A pending observation stays pending. -/
theorem lowered_iff_resolve (d : Declaration V) (input : W → V.Term) (answer : W → Q → Option V.Term)
    (publish : W → L → A → W) (arms : List (Arm sig L Q A)) (i : Isolation) (w : W)
    {c : V.Con} {ts : List V.Term} (viewed : V.view (input w) = some (c,ts))
    (conforms : ConformsArgs (sig.values d) ((sig.values d).arguments c) ts)
    (sound : ∀ a ∈ arms, a.Sound d (answer w) c) (decision : Resolution L A) :
    Lowered d (graph (answer w)) arms (input w) decision ↔
      resolve i (arms.map (prepare input answer publish)) w = (outcome decision,published publish w decision) ∧
        decision.decided = true := by
  rw [lowered_iff d (answer w) viewed conforms sound]
  have actual := resolve_authored input answer publish arms i w
  dsimp only at actual
  rw [actual]
  apply and_congr_left
  intro _
  exact ⟨fun h => h ▸ rfl,fun equal => outcome_injective (congrArg Prod.fst equal)⟩

end Mettapedia.GSLT.Control.DispatchIsolation
