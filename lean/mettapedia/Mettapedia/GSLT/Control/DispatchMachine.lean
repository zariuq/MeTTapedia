module

public import Mettapedia.GSLT.Control.EffectIsolation

/-! # Deriving a machine for ordered effectful dispatch

A guard and its trial execute in separate transitions. An instruction cursor
records the remaining arms. A failed trial either exposes its resulting world
or resumes from the saved one; a successful preview reports its answer in the
saved world. The source reading is the ordered resolver and its pure preview.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.GuardedResolution.DispatchMachine
open PrefixVerdicts (Verdict)
variable {N W A : Type*}

inductive Mode where
  | immediate | preview | speculative
  deriving DecidableEq, Repr

def Mode.isolation : Mode → Isolation
  | .immediate => .immediate
  | .preview | .speculative => .speculative

def Mode.afterSuccess (mode : Mode) (saved written : W) : W :=
  match mode with
  | .preview => saved
  | .immediate | .speculative => written

/-- The independent meaning of an ordered arm declaration and its effect mode. -/
def meaning (mode : Mode) (arms : List (Arm N W A)) (world : W) : Outcome N A × W :=
  match mode with
  | .preview => (EffectIsolation.preview arms world,world)
  | .immediate => resolve .immediate arms world
  | .speculative => resolve .speculative arms world

inductive State (N W A : Type*) where
  | scan (remaining : List (Arm N W A)) (world : W)
  | trial (arm : Arm N W A) (remaining : List (Arm N W A)) (saved : W)
  | done_ (result : Outcome N A) (world : W)

def step (mode : Mode) : State N W A → Option (State N W A)
  | .done_ .. => none
  | .scan [] w => some (.done_ .exhausted w)
  | .scan (arm :: rest) w =>
    match arm.guard w with
    | .pending => some (.done_ (.pending arm.name) w)
    | .no => some (.scan rest w)
    | .yes => some (.trial arm rest w)
  | .trial arm rest saved =>
    match arm.attempt mode.isolation saved with
    | (none,written) => some (.scan rest (mode.isolation.afterFailure saved written))
    | (some a,written) => some (.done_ (.commit arm.name a) (mode.afterSuccess saved written))

/-- The exact world and outcome if the terminal state has already been reached. -/
def result : State N W A → Option (Outcome N A × W)
  | .done_ outcome w => some (outcome,w)
  | _ => none

def run (mode : Mode) : Nat → State N W A → State N W A
  | 0,q => q
  | fuel + 1,q => match step mode q with
    | some next => run mode fuel next
    | none => q

@[simp] theorem run_done (mode : Mode) (fuel : Nat) (o : Outcome N A) (w : W) :
    run mode fuel (.done_ o w) = .done_ o w := by cases fuel <;> rfl

theorem run_add (mode : Mode) (n m : Nat) (q : State N W A) :
    run mode (n + m) q = run mode m (run mode n q) := by
  induction n generalizing q with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    cases h : step mode q with
    | some next => simpa [run,h] using ih next
    | none => cases m <;> simp [run,h]

private theorem meaning_cons (mode : Mode) (a : Arm N W A) (rest : List (Arm N W A)) (w : W) :
    meaning mode (a :: rest) w =
      match a.guard w with
      | .pending => (.pending a.name,w)
      | .no => meaning mode rest w
      | .yes =>
        match a.attempt mode.isolation w with
        | (none,written) => meaning mode rest (mode.isolation.afterFailure w written)
        | (some answer,written) => (.commit a.name answer,mode.afterSuccess w written) := by
  cases mode <;> cases guardEq : a.guard w <;> simp only [meaning,EffectIsolation.preview,resolve,guardEq,Mode.isolation]
  case immediate.yes =>
    obtain ⟨answer,v,h⟩ : ∃ a' v, a.attempt .immediate w = (a',v) := ⟨_,_,rfl⟩
    cases answer <;> simp [h,Isolation.afterFailure,Mode.afterSuccess]
  case preview.yes =>
    obtain ⟨answer,v,h⟩ : ∃ a' v, a.attempt .speculative w = (a',v) := ⟨_,_,rfl⟩
    cases answer <;> simp [h,Isolation.afterFailure,Mode.afterSuccess]
  case speculative.yes =>
    obtain ⟨answer,v,h⟩ : ∃ a' v, a.attempt .speculative w = (a',v) := ⟨_,_,rfl⟩
    cases answer <;> simp [h,Isolation.afterFailure,Mode.afterSuccess]

/-- Every arm uses at most two transitions. Exhaustion takes one more.
The bound counts machine transitions independently of the size of the store. -/
theorem finishes (mode : Mode) (arms : List (Arm N W A)) (w : W) :
    run mode (2 * arms.length + 1) (.scan arms w) =
      .done_ (meaning mode arms w).1 (meaning mode arms w).2 := by
  induction arms generalizing w with
  | nil => cases mode <;> rfl
  | cons a rest ih =>
    rw [List.length_cons,Nat.mul_succ]
    change run mode ((2 * rest.length + 1) + 2) (.scan (a :: rest) w) = _
    rw [meaning_cons]
    cases g : a.guard w with
    | pending => simp [run,step,g]
    | no =>
      rw [run]
      simp only [step,g]
      rw [run_add mode (2 * rest.length + 1) 1,ih]
      rfl
    | yes =>
      cases tr : a.attempt mode.isolation w with
      | mk answer written =>
        rw [run]
        simp only [step,g]
        rw [run]
        cases answer with
        | none => simpa only [step,tr] using ih (mode.isolation.afterFailure w written)
        | some answer => simp only [step,tr,run_done]

/-- Early answers agree with the source at every fuel; uncertainty ends by
the linear bound. -/
theorem sound (mode : Mode) (arms : List (Arm N W A)) (w : W) (fuel : Nat)
    {o : Outcome N A} {v : W} (found : result (run mode fuel (.scan arms w)) = some (o,v)) :
    meaning mode arms w = (o,v) := by
  have terminal : run mode fuel (.scan arms w) = .done_ o v := by
    cases h : run mode fuel (.scan arms w) <;> simp_all [result]
  let required := 2 * arms.length + 1
  have extend := run_add mode fuel required (.scan arms w)
  have full := run_add mode required fuel (.scan arms w)
  rw [terminal,run_done] at extend
  rw [show required = _ from rfl,finishes,run_done] at full
  rw [Nat.add_comm] at extend
  rw [full] at extend
  cases m : meaning mode arms w with
  | mk actual after => simpa [m] using extend

/-- Observing both the answer and the store at completion gives an exact
criterion for changing the commit policy for a whole library. -/
theorem modes_agree_iff (library : Set (Arm N W A)) :
    (∀ (xs : List (Arm N W A)), (∀ a ∈ xs, a ∈ library) → ∀ mode w,
      result (run mode (2 * xs.length + 1) (.scan xs w)) =
        result (run .preview (2 * xs.length + 1) (.scan xs w))) ↔
      ∀ arm ∈ library, EffectIsolation.Transparent arm := by
  simp only [finishes,result,Prod.mk.eta,Option.some.injEq]
  rw [← EffectIsolation.all_programs_iff]
  constructor
  · intro h xs sub i w
    cases i with
    | immediate => exact h xs sub .immediate w
    | speculative => exact h xs sub .speculative w
  · intro h xs sub mode w
    cases mode with
    | immediate => exact h xs sub .immediate w
    | speculative => exact h xs sub .speculative w
    | preview => rfl

end Mettapedia.GSLT.GuardedResolution.DispatchMachine
