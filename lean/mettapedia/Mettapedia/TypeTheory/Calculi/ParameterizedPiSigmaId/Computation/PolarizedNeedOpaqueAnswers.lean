module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachine
public import Mettapedia.Machines.BranchLocalNeed.LocalRepresentation
public import Mettapedia.Machines.BranchLocalNeed.LocalStepFrontier

/-!
# Opaque native replies cannot change polarized control

This is a projection for reasoning about control, not a typed program
transformation. It retains all source code, thunks, value constructors,
need-cell identities and effect labels. Only the native data *in flight*
are masked. The primitive returns one native term on every request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedOpaqueAnswers

open Mettapedia.Machines.BranchLocalNeed NeedReference PolarizedNeed PolarizedNeedMachine

variable {H O E F N : Type} {m : ℕ} (mask : Tm H m)

def rv : RuntimeValue H O E m → RuntimeValue H O E m
  | .native _ => .native mask
  | .thunk code _ vs refs => .thunk code (fun _ => mask) (fun i => rv (vs i)) refs
  | .packNative _ v => .packNative mask (rv v)

def saved {n v k : ℕ} (c : Captured H O E m n v k) : Captured H O E m n v k :=
  { c with native := fun _ => mask, values := fun i => rv mask (c.values i) }

def reply : Answer H O E m → Answer H O E m
  | .returned v => .returned (rv mask v)
  | .nativeFunction f => .nativeFunction (saved mask f)
  | .valueFunction f => .valueFunction (saved mask f)

def result : Outcome H O E F N m → Outcome H O E F N m
  | .value a => .value (reply mask a)
  | .retryableFault e => .retryableFault e
  | .stableFault e => .stableFault e

def stack : Kont H O E m → Kont H O E m
  | .done => .done
  | .pair _ k => .pair mask (stack k)
  | .nativeApply _ k => .nativeApply mask (stack k)
  | .valueApply v k => .valueApply (rv mask v) (stack k)

def waiting : Resume H O E m → Resume H O E m
  | .finish k => .finish (stack mask k)
  | .bindNative c k => .bindNative (saved mask c) (stack mask k)
  | .bindSigma c k => .bindSigma (saved mask c) (stack mask k)
  | .bindValue c k => .bindValue (saved mask c) (stack mask k)
  | .bindNeed c k => .bindNeed (saved mask c) (stack mask k)

def cursor : Local H O E F N m → Local H O E F N m
  | .complete r => .complete (result mask r)
  | .demand c k => .demand c (waiting mask k)
  | .evaluate c k => .evaluate (saved mask c) (stack mask k)

def forget : NeedRepresentation.Mapping
    (Closure H O E m) (Local H O E F N m) (Resume H O E m) Rule (Answer H O E m) F (Fault N) E
    (Closure H O E m) (Local H O E F N m) (Resume H O E m) Rule (Answer H O E m) F (Fault N) E where
  origin := saved mask
  state := cursor mask
  resume := waiting mask
  rule := id
  value := reply mask
  stableFault := id
  retryableFault := id
  effect := id

@[simp] theorem outcome_eq (r : Outcome H O E F N m) :
    (forget mask).mapOutcome r = result mask r := by
  cases r with
  | retryableFault e => cases e <;> rfl
  | stableFault => rfl
  | value => rfl

@[simp] theorem rv_idem (a : RuntimeValue H O E m) : rv mask (rv mask a) = rv mask a := by
  induction a with
  | native => rfl
  | packNative _ _ ih => simp only [rv,ih]
  | thunk code env vs refs ih => simp only [rv,ih]

@[simp] theorem saved_idem {n v k : ℕ} (a : Captured H O E m n v k) :
    saved mask (saved mask a) = saved mask a := by
  simp only [saved,rv_idem]

@[simp] theorem stack_idem (k : Kont H O E m) : stack mask (stack mask k) = stack mask k := by
  induction k <;> simp only [stack,rv_idem, *]

@[simp] theorem result_idem (r : Outcome H O E F N m) :
    result mask (result mask r) = result mask r := by
  cases r with
  | value a => cases a <;> simp only [result,reply,rv_idem,saved_idem]
  | stableFault => rfl
  | retryableFault => rfl

@[simp] theorem waiting_idem (k : Resume H O E m) :
    waiting mask (waiting mask k) = waiting mask k := by
  cases k <;> simp only [waiting,saved_idem,stack_idem]

theorem capture {n v k : ℕ} (a : Value H O E n v k) (ns : Sub H n m)
    (vs : Fin v → RuntimeValue H O E m) (cs : Fin k → CellId) :
    rv mask (captureValue (fun _ => mask) (fun i => rv mask (vs i)) cs a) =
      rv mask (captureValue ns vs cs a) := by
  match a with
  | .native _ => rfl
  | .variable _ => exact rv_idem ..
  | .thunk _ => simp only [captureValue,rv,rv_idem]
  | .packNative _ inner => simp only [captureValue,rv,capture inner ns vs cs]
termination_by structural a

theorem op_native (c : NativeBody H O E m) (a b : Tm H m) :
    saved mask (NativeBody.open (saved mask c) a) = saved mask (c.open b) := by
  simp only [saved,NativeBody.open,rv_idem]

@[simp] theorem op_value (c : ValueBody H O E m) (a : RuntimeValue H O E m) :
    saved mask (ValueBody.open (saved mask c) (rv mask a)) = saved mask (c.open a) := by
  unfold saved ValueBody.open
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> exact rv_idem ..

theorem finish_native (k : Kont H O E m) (x y : Tm H m) :
    result (F := F) (N := N) mask (finish (.value (.returned (.native x))) (stack mask k)) =
      result mask (finish (.value (.returned (.native y))) k) := by
  induction k generalizing x y with
  | pair z _ ih => exact ih (.pair mask x) (.pair z y)
  | done | nativeApply | valueApply => rfl

theorem finish_project (k : Kont H O E m) (r : Outcome H O E F N m) :
    result mask (finish (result mask r) (stack mask k)) = result mask (finish r k) := by
  cases k with
  | done => exact result_idem ..
  | pair z rest =>
    cases r with
    | value a =>
      cases a with
      | returned v =>
        cases v with
        | native x => exact finish_native mask rest (.pair mask mask) (.pair z x)
        | thunk | packNative => rfl
      | nativeFunction | valueFunction => rfl
    | _ => rfl
  | nativeApply | valueApply => cases r <;> rfl

theorem deliver_native (k : Kont H O E m) (x y : Tm H m) :
    cursor (F := F) (N := N) mask (deliver (.value (.returned (.native x))) (stack mask k)) =
      cursor mask (deliver (.value (.returned (.native y))) k) := by
  induction k generalizing x y with
  | pair z _ ih => exact ih (.pair mask x) (.pair z y)
  | done | nativeApply | valueApply => rfl

theorem deliver_project (k : Kont H O E m) (r : Outcome H O E F N m) :
    cursor mask (deliver (result mask r) (stack mask k)) = cursor mask (deliver r k) := by
  cases k with
  | done => exact congrArg Local.complete (result_idem mask r)
  | pair z rest =>
    cases r with
    | value a =>
      cases a with
      | returned v =>
        cases v with
        | native x => exact deliver_native mask rest (.pair mask mask) (.pair z x)
        | thunk | packNative => rfl
      | nativeFunction | valueFunction => rfl
    | _ => rfl
  | nativeApply x rest =>
    cases r with
    | value a =>
      cases a with
      | nativeFunction f =>
        exact congrArg₂ Local.evaluate (op_native mask f mask x) (stack_idem mask rest)
      | _ => rfl
    | _ => rfl
  | valueApply x rest =>
    cases r with
    | value a =>
      cases a with
      | valueFunction f =>
        exact congrArg₂ Local.evaluate (op_value mask f x) (stack_idem mask rest)
      | _ => rfl
    | _ => rfl

theorem after_project (k : Resume H O E m) (r : Outcome H O E F N m) :
    cursor mask (afterDemand (waiting mask k) (result mask r)) = cursor mask (afterDemand k r) := by
  cases k with
  | finish c => exact deliver_project mask c r
  | bindNative f c =>
    cases r with
    | value a =>
      cases a with
      | returned v =>
        cases v with
        | native x => exact congrArg₂ Local.evaluate (op_native mask f mask x) (stack_idem mask c)
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | bindSigma f c =>
    cases r with
    | value a =>
      cases a with
      | returned v =>
        cases v with
        | native x =>
          exact congrArg₂ Local.evaluate (op_native mask f mask x)
            (congrArg (Kont.pair mask) (stack_idem mask c))
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | bindValue f c =>
    cases r with
    | value a =>
      cases a with
      | returned v => exact congrArg₂ Local.evaluate (op_value mask f v) (stack_idem mask c)
      | _ => rfl
    | _ => rfl
  | bindNeed => rfl

abbrev Feed (H O : Type) (m : ℕ) := O → Tm H m → Tm H m

def feed (f : Feed H O m) (op : O) (arg : Tm H m) : Produced (Tm H m) F N :=
  .value (f op arg)

def shadow : NeedExtension H O E F N m where
  reference := {
    alternatives := alternatives
    action := fun s => (forget mask).mapAction (action (fun _ _ => .value mask) s)
    afterDemand := fun k r => cursor mask (afterDemand k r)
    afterAllocation := afterAllocation }
  localStep s := (localStep s).map (cursor mask)

theorem finish_related {r t : Outcome H O E F N m} (k : Kont H O E m)
    (same : result mask r = result mask t) :
    result mask (finish r (stack mask k)) = result mask (finish t k) := by
  rw [← finish_project mask (stack mask k) r,stack_idem,same,finish_project]

theorem mask_action (f : Feed H O m) (l : Local H O E F N m) :
    (shadow mask).reference.action (cursor mask l) =
      (forget mask).mapAction (action (feed f) l) := by
  change (forget mask).mapAction (action (fun _ _ => .value mask) (cursor mask l)) = _
  cases l with
  | complete r =>
    simp only [cursor,action,NeedRepresentation.Mapping.mapAction,outcome_eq,result_idem]
  | demand c k =>
    change Action.demand c (waiting mask (waiting mask k)) = Action.demand c (waiting mask k)
    rw [waiting_idem]
  | evaluate cl cont =>
    obtain ⟨n,v,k,p,ns,vs,cs⟩ := cl
    cases p with
    | call op arg =>
      simp only [cursor,saved,action,NeedRepresentation.Mapping.mapAction,outcome_eq]
      exact congrArg Action.done (finish_related mask cont rfl)
    | returnValue a =>
      simp only [cursor,saved,action,NeedRepresentation.Mapping.mapAction,outcome_eq]
      apply congrArg Action.done
      apply finish_related
      exact congrArg (fun x => Produced.value (Answer.returned x)) (capture mask a ns vs cs)
    | nativeLambda b =>
      simp only [cursor,saved,action,NeedRepresentation.Mapping.mapAction,outcome_eq]
      apply congrArg Action.done
      apply finish_related
      simp only [result,reply,saved,rv_idem]
    | valueLambda b =>
      simp only [cursor,saved,action,NeedRepresentation.Mapping.mapAction,outcome_eq]
      apply congrArg Action.done
      apply finish_related
      simp only [result,reply,saved,rv_idem]
    | _ =>
      simp only [cursor,saved,action,NeedRepresentation.Mapping.mapAction,forget,
        waiting,rv_idem,stack_idem]

theorem compatible (f : Feed H O m) :
    NeedRepresentation.Compatible (forget (E := E) (F := F) (N := N) mask)
      (reference (feed f)) (shadow mask).reference where
  alternatives := by
    rintro ⟨n,v,k,p,ns,vs,cs⟩
    cases p <;> rfl
  action := mask_action mask f
  afterDemand k r := by
    rw [outcome_eq]
    exact after_project mask k r
  afterAllocation k _ := by cases k <;> rfl

private def enter (k : Kont H O E m) : RuntimeValue H O E m → Local H O E F N m
  | .thunk p ns vs cs => .evaluate ⟨_,_,_,p,ns,vs,cs⟩ k
  | _ => .complete (.retryableFault (.domain .expectedThunk))

private theorem enter_project (k : Kont H O E m) (v : RuntimeValue H O E m) :
    cursor (F := F) (N := N) mask (enter k v) = enter (stack mask k) (rv mask v) := by
  cases v <;> rfl

private def unpack (k : Kont H O E m) (body : PairBody H O E m) :
    RuntimeValue H O E m → Local H O E F N m
  | .packNative i v => .evaluate (body.open i v) k
  | _ => .complete (.retryableFault (.domain .expectedNativePair))

private theorem unpack_project (k : Kont H O E m) (body : PairBody H O E m)
    (v : RuntimeValue H O E m) :
    cursor (F := F) (N := N) mask (unpack k body v) =
      unpack (stack mask k) (saved mask body) (rv mask v) := by
  cases v with
  | packNative i a =>
    simp only [unpack,cursor,saved,rv,PairBody.open]
    congr 2 <;> funext j <;> refine Fin.cases ?_ (fun u => ?_) j <;> rfl
  | _ => rfl

private theorem force_step {n v k : ℕ} (a : Value H O E n v k) (ns : Sub H n m)
    (vs : Fin v → RuntimeValue H O E m) (cs : Fin k → CellId) (kont : Kont H O E m) :
    localStep (StableFault := F) (NativeFault := N)
      (.evaluate ⟨n,v,k,.forceThunk a,ns,vs,cs⟩ kont) =
        some (enter kont (captureValue ns vs cs a)) := by
  simp only [localStep]
  cases captureValue ns vs cs a <;> rfl

private theorem unpack_step {n v k : ℕ} (a : Value H O E n v k)
    (body : Computation H O E (n+1) (v+1) k) (ns : Sub H n m)
    (vs : Fin v → RuntimeValue H O E m) (cs : Fin k → CellId) (kont : Kont H O E m) :
    localStep (StableFault := F) (NativeFault := N)
      (.evaluate ⟨n,v,k,.unpackNative a body,ns,vs,cs⟩ kont) =
        some (unpack kont ⟨n,v,k,body,ns,vs,cs⟩ (captureValue ns vs cs a)) := by
  simp only [localStep]
  cases captureValue ns vs cs a <;> rfl

theorem local_step (l : Local H O E F N m) :
    (shadow mask).localStep (cursor mask l) = (localStep l).map (cursor mask) := by
  change (localStep (cursor mask l)).map (cursor mask) = _
  cases l with
  | complete | demand => rfl
  | evaluate cl cont =>
    obtain ⟨n,v,k,p,ns,vs,cs⟩ := cl
    cases p with
    | nativeLambda b =>
      cases cont with
      | nativeApply i r =>
        exact congrArg some (congrArg₂ Local.evaluate
          (op_native mask ⟨n,v,k,b,ns,vs,cs⟩ mask i) (stack_idem mask r))
      | _ => rfl
    | valueLambda b =>
      cases cont with
      | valueApply i r =>
        exact congrArg some (congrArg₂ Local.evaluate
          (op_value mask ⟨n,v,k,b,ns,vs,cs⟩ i) (stack_idem mask r))
      | _ => rfl
    | nativeApply =>
      simp only [cursor,saved,localStep,Option.map_some,stack,rv_idem,stack_idem]
    | valueApply f a =>
      simp only [cursor,saved,localStep,Option.map_some,stack,rv_idem,stack_idem]
      rw [← capture mask a ns vs cs]
      rfl
    | forceThunk a =>
      rw [cursor,saved,force_step,force_step,Option.map_some,Option.map_some,
        enter_project,enter_project,stack_idem,← capture mask a ns vs cs]
      rfl
    | unpackNative a b =>
      rw [cursor,saved,unpack_step,unpack_step,Option.map_some,Option.map_some,
        unpack_project,unpack_project,stack_idem,← capture mask a ns vs cs]
      simp only [saved,rv_idem]
      rfl
    | _ => rfl

theorem step (f : Feed H O m) (s : NeedMachine H O E F N m) :
    (NeedLocalSteps.step (extension (feed f)) s).map (forget mask).mapMachine =
      NeedLocalSteps.step (shadow mask) ((forget mask).mapMachine s) :=
  NeedRepresentation.local_step_map _ _ _ (compatible mask f) (local_step mask) s

open Mettapedia.GSLT.Distinction

theorem halts (s : NeedMachine H O E F N m) :
    isHalted ((forget mask).mapMachine s) = isHalted s :=
  NeedRepresentation.Compatible.isHalted_map _

theorem frontier (f : Feed H O m) (n : ℕ) (xs : List (NeedMachine H O E F N m)) :
    (NeedLocalSteps.runFrontier (extension (feed f)) n xs).map (forget mask).mapMachine =
      NeedLocalSteps.runFrontier (shadow mask) n (xs.map (forget mask).mapMachine) := by
  rw [← NeedLocalSteps.ordered_run,← NeedLocalSteps.ordered_run]
  exact (OrderedSimulation.runFrontier_map (source := NeedLocalSteps.ordered (extension (feed f)))
    (target := NeedLocalSteps.ordered (shadow mask)) (forget mask).mapMachine
      (fun s => (step mask f s).symm) (halts mask) n xs).symm

theorem depth_first (f : Feed H O m) (n : ℕ) (xs : List (NeedMachine H O E F N m)) :
    (((NeedLocalSteps.ordered (extension (feed f))).expandFirst)^[n] xs).map
      (forget mask).mapMachine =
      ((NeedLocalSteps.ordered (shadow mask)).expandFirst)^[n] (xs.map (forget mask).mapMachine) :=
  (OrderedSimulation.expandFirst_iterate_map (source := NeedLocalSteps.ordered (extension (feed f)))
    (target := NeedLocalSteps.ordered (shadow mask)) (forget mask).mapMachine
      (fun s => (step mask f s).symm) (halts mask) n xs).symm

def observe (s : NeedMachine H O E F N m) :=
  (s.world.path,s.world.receipts.effects,s.work,isHalted s)

theorem observe_project (s : NeedMachine H O E F N m) :
    observe ((forget mask).mapMachine s) = observe s := by
  rw [observe,observe,halts,NeedRepresentation.Mapping.mapMachine_world,
    NeedRepresentation.Mapping.effects_map]
  simp [forget,NeedRepresentation.Mapping.mapMachine,NeedRepresentation.Mapping.mapWorld]

/-- The caller can change the total service after every round. -/
def epochs (fs : List (Feed H O m)) (xs : List (NeedMachine H O E F N m)) :=
  fs.foldl (fun row f => NeedLocalSteps.runFrontier (extension (feed f)) 1 row) xs

theorem epochs_project (fs : List (Feed H O m)) (xs : List (NeedMachine H O E F N m)) :
    (epochs fs xs).map (forget mask).mapMachine =
      NeedLocalSteps.runFrontier (shadow mask) fs.length (xs.map (forget mask).mapMachine) := by
  induction fs generalizing xs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.length_cons,Nat.add_comm, NeedLocalSteps.runFrontier_add,← frontier mask f]
    exact ih _

theorem insensitive (f g : List (Feed H O m)) (same : f.length = g.length)
    (xs : List (NeedMachine H O E F N m)) :
    (epochs f xs).map observe = (epochs g xs).map observe := by
  have eq : (epochs f xs).map (forget (.const .anonymous)).mapMachine =
      (epochs g xs).map (forget (.const .anonymous)).mapMachine :=
      (epochs_project (mask := Tm.const .anonymous) f xs).trans (by rw [same,epochs_project])
  simpa only [List.map_map,Function.comp_def,observe_project] using congrArg (List.map observe) eq

theorem width (f g : Feed H O m) (n : ℕ) (xs : List (NeedMachine H O E F N m)) :
    (NeedLocalSteps.runFrontier (extension (feed f)) n xs).length =
      (NeedLocalSteps.runFrontier (extension (feed g)) n xs).length := by
  let token : Tm H m := .const .anonymous
  have eq := (frontier token f n xs).trans (frontier token g n xs).symm
  simpa only [List.length_map] using congrArg List.length eq

/-- No common fuel bound is required. Each interpretation may even
read a different answer per final state, but neither drops nor expands
a machine occurrence. -/
theorem equal_cardinality {A B : Type*} (f g : Feed H O m)
    (xs : List (NeedMachine H O E F N m))
    (view : NeedMachine H O E F N m → A) (other : NeedMachine H O E F N m → B)
    {a : Multiset A} {b : Multiset B}
    (left : ∃ k, ∀ n ≥ k, ((NeedLocalSteps.runFrontier (extension (feed f)) n xs).map view :
        Multiset A) = a)
    (right : ∃ k, ∀ n ≥ k, ((NeedLocalSteps.runFrontier (extension (feed g)) n xs).map other :
        Multiset B) = b) :
    a.card = b.card := by
  obtain ⟨i,l⟩ := left
  obtain ⟨j,r⟩ := right
  rw [← l (max i j) (le_max_left ..),← r (max i j) (le_max_right ..)]
  simp only [Multiset.coe_card,List.length_map,width f g]

section Controls

abbrev TestState := NeedMachine Bool Bool Bool Bool Bool 0

def test (p : PolarizedNeed.Computation Bool Bool Bool 0 0 0) : TestState :=
  ⟨⟨0, [], .empty, .empty, 0, 0⟩,
    .run (.evaluate ⟨0,0,0,p,Fin.elim0,Fin.elim0,Fin.elim0⟩ .done) [],{}⟩

def takeInput := test (.call false (.head true))

def echo (x : Bool) : Feed Bool Bool 0 := fun _ _ => .head x

def answers (x : Bool) :=
  (NeedLocalSteps.runFrontier (extension (feed (echo x))) 2 [takeInput]).map haltedOutcome

theorem changed_answers :
    answers true ≠ answers false ∧
      (epochs [echo true,echo true] [takeInput]).map observe =
        (epochs [echo false,echo false] [takeInput]).map observe := by
  refine ⟨?_,insensitive _ _ rfl _⟩
  intro eq
  change [some (.value (.returned (.native (.head true))))] =
    ([some (.value (.returned (.native (.head false))))] : List (Option (Outcome Bool Bool Bool Bool Bool 0))) at eq
  cases eq

def branch := test (.bindNative (.call false (.head true))
  (.choose (.returnValue (.native (.var 0))) (.returnValue (.native (.head false)))))

def failing : Bool → Tm Bool 0 → Produced (Tm Bool 0) Bool Bool := fun _ _ => .stableFault true

theorem fault_changes_shape :
    (NeedLocalSteps.runFrontier (extension (feed (echo false))) 24 [branch]).length = 2 ∧
    (NeedLocalSteps.runFrontier (extension failing) 24 [branch]).length = 1 ∧
    (NeedLocalSteps.runFrontier (extension failing) 24 [branch]).all isHalted = true ∧
    (NeedLocalSteps.runFrontier (extension (feed (echo false))) 24 [branch]).all isHalted = true :=
  by decide +kernel

end Controls

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedOpaqueAnswers
