module

public import Mettapedia.GSLT.Control.DispatchMachine
public import Mettapedia.GSLT.Core.NonFactorization

/-! # Sufficient store views during effectful dispatch

A projected machine keeps its instruction cursor, guard/trial phase and
published outcome. A local arm certificate checks the guard, trial answer
and the store that will actually be passed on. A rollback can therefore
discard a private write even if its projection differs. Local certificates
imply exact future observations at every budget, including from transitions
already taken inside the program.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.GuardedResolution.DispatchMachine.StoreView
variable {N W V A : Type*}

/-- At the boundary following an attempt, only one of the two stores survives. -/
def reply (mode : Mode) (saved : W) (r : Option A × W) : Option A × W :=
  (r.1,match r.1 with
    | none => mode.isolation.afterFailure saved r.2
    | some _ => mode.afterSuccess saved r.2)

/-- Exact information at the boundary once a failed trial has answered. -/
theorem failure_view_iff (mode : Mode) (view : W → V) (s t u v : W) :
    Prod.map id view (reply mode s (none,u) : Option A × W) =
        Prod.map id view (reply mode t (none,v)) ↔
      if mode = .immediate then view u = view v else view s = view t := by
  cases mode <;> simp [reply,Mode.isolation,Isolation.afterFailure]

/-- At success the answer is always visible. Preview restores the saved
store; both committing modes expose the successful write. -/
theorem success_view_iff (mode : Mode) (view : W → V) (s t u v : W) (x y : A) :
    Prod.map id view (reply mode s (some x,u)) = Prod.map id view (reply mode t (some y,v)) ↔
      x = y ∧ (if mode = .preview then view s = view t else view u = view v) := by
  cases mode <;> simp [reply,Mode.afterSuccess]

variable (mode : Mode) (view : W → V) (translate : Arm N W A → Arm N V A)

/-- A certificate for one service. It compares separate guard and trial
operations, so the control states before publication remain observable. -/
structure Agrees (arm : Arm N W A) : Prop where
  name : (translate arm).name = arm.name
  guard : ∀ w, (translate arm).guard (view w) = arm.guard w
  trial : ∀ saved, reply mode (view saved) ((translate arm).attempt mode.isolation (view saved)) =
    Prod.map id view (reply mode saved (arm.attempt mode.isolation saved))

/-- The existing stricter service contract commutes with both stores
individually and hence with the store selected after an attempt. -/
theorem of_agrees {a : Arm N W A} (h : GuardedResolution.Agrees view mode.isolation a (translate a)) :
    Agrees mode view translate a := by
  refine ⟨h.name.symm,fun w => (h.guard w).symm,?_⟩
  intro w
  rw [← h.attempt]
  generalize a.attempt mode.isolation w = r
  rcases r with ⟨_|v,w'⟩ <;> cases mode <;> rfl

/-- The projected arm functions implement the same declaration over the
smaller store. A trial cursor continues with that arm's pending attempt. -/
def project : State N W A → State N V A
  | .scan xs w => .scan (xs.map translate) (view w)
  | .trial a xs w => .trial (translate a) (xs.map translate) (view w)
  | .done_ o w => .done_ o (view w)

def Checked : State N W A → Prop
  | .scan xs _ => ∀ a ∈ xs, Agrees mode view translate a
  | .trial a xs _ => Agrees mode view translate a ∧ ∀ x ∈ xs, Agrees mode view translate x
  | .done_ .. => True

private def resume (name : N) (later : List (Arm N W A)) (r : Option A × W) : State N W A :=
  match r.1 with
  | none => .scan later r.2
  | some a => .done_ (.commit name a) r.2

private theorem trial_step (arm : Arm N W A) (rest : List (Arm N W A)) (saved : W) :
    step mode (.trial arm rest saved) = some (resume arm.name rest (reply mode saved (arm.attempt mode.isolation saved))) := by
  cases h : arm.attempt mode.isolation saved with
  | mk ans after => cases ans <;> simp [step,h,resume,reply]

private theorem project_resume (name : N) (rest : List (Arm N W A)) (r : Option A × W) :
    project view translate (resume name rest r) = resume name (rest.map translate) (Prod.map id view r) := by
  rcases r with ⟨_|a,w⟩ <;> rfl

theorem step_project {s : State N W A} (h : Checked mode view translate s) :
    (step mode s).map (project view translate) = step mode (project view translate s) := by
  cases s with
  | done_ => rfl
  | trial a xs w =>
    change Agrees mode view translate a ∧ _ at h
    change (step mode (.trial a xs w)).map _ = step mode (.trial (translate a) (xs.map translate) (view w))
    rw [trial_step,trial_step,h.1.trial,h.1.name,Option.map_some,project_resume]
  | scan xs w =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      have localArm := h a List.mem_cons_self
      cases g : a.guard w <;> simp [step,project,localArm.guard,localArm.name,g]

theorem checked_step {s t : State N W A} (h : Checked mode view translate s)
    (action : step mode s = some t) : Checked mode view translate t := by
  cases s with
  | done_ => contradiction
  | trial a xs w =>
    rw [trial_step] at action
    obtain rfl := Option.some.inj action
    cases tag : (reply mode w (a.attempt mode.isolation w)).1 <;> simp_all [resume,Checked]
  | scan xs w =>
    cases xs with
    | nil =>
      obtain rfl := Option.some.inj action
      trivial
    | cons a xs =>
      have rest : ∀ x ∈ xs, Agrees mode view translate x := fun x mem => h x (List.mem_cons_of_mem _ mem)
      cases g : a.guard w <;> simp only [step,g,Option.some.injEq] at action <;> subst t <;>
        first | exact ⟨h a List.mem_cons_self,rest⟩ | exact rest | trivial

theorem run_project {s : State N W A} (h : Checked mode view translate s) (n : Nat) :
    project view translate (run mode n s) = run mode n (project view translate s) ∧
      Checked mode view translate (run mode n s) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    have same := (step_project mode view translate h).symm
    cases fired : step mode s with
    | none => simp [run,same,fired,h]
    | some t =>
      simpa only [run,same,fired,Option.map_some] using ih (checked_step mode view translate h fired)

/-- Every future publication, including its store and the time it becomes
available, factors through the phase, projected remaining arms and store. -/
theorem future_factors (n : Nat) :
    Core.NonFactorization.Factors
      (fun s : {q : State N W A // Checked mode view translate q} => project view translate s.val)
      (fun s => (result (run mode n s.val)).map (Prod.map id view)) := by
  refine ⟨fun s => result (run mode n s),?_⟩
  intro s
  dsimp only
  rw [← (run_project mode view translate s.property n).1]
  cases run mode n s.val <;> rfl

/-- The residual state after any number of transitions retains its
certificate. More budgets can then be spent without replaying the past. -/
theorem ongoing {s : State N W A} (h : Checked mode view translate s) (spent future : Nat) :
    result (run mode future (project view translate (run mode spent s))) =
      (result (run mode (spent+future) s)).map (Prod.map id view) := by
  have valid := (run_project mode view translate h spent).2
  rw [run_add,← (run_project mode view translate valid future).1]
  cases run mode future (run mode spent s) <;> rfl

end Mettapedia.GSLT.GuardedResolution.DispatchMachine.StoreView
