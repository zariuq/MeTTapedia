module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedSettlement

/-!
# Finite data production with arbitrary return continuations

A producer specifies an ordered list of native results, a number of
emissions and a private allocation discipline. A client may continue
differently on every result. The claims concern the full small-step
frontier, not just paths admitted by an evaluation relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open PolarizedNeedNaturalSemantics (enterWorld)

variable {H O E F U A : Type} {m n v k : ℕ}

def Produces (api : API H O F U m) (t : Closure H O E m) (values : List (Tm H m))
    (cost : ℕ) : Prop :=
  ∀ {A : Type} (see : NeedMachine H O E F U m → A)
    (w : NeedWorld H O E F U m), SlotBound w →
    ∀ (kont : Kont H O E m) (stack : Stk H O E m)
      (next : Tm H m → List A) (price : Tm H m → ℕ),
      (∀ x ∈ values, ∀ after, Private w after →
        Finishes api see after (.returned (finish (result x) kont) stack) (next x) (price x)) →
      Finishes api see w (.run (.evaluate t kont) stack)
        (values.flatMap next) (cost + (values.map price).sum)

variable {api : API H O F U m} {vs us : List (Tm H m)} {i j : ℕ}

namespace Produces

theorem literal (x : Tm H n) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId) :
    Produces api ⟨n,v,k,.returnValue (.native x),σ,env,cells⟩ [subst σ x] 0 := by
  intro A see w ok kont stack next price rest
  simp only [List.flatMap_singleton, List.map_singleton, List.sum_singleton, zero_add]
  apply quiet _ _ (rest (subst σ x) (by simp) _ (Private.refl ok))
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

theorem emit (e : E) {t : PolarizedNeed.Computation H O E n v k}
    {σ : Sub H n m} {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (tail : Produces api ⟨n,v,k,t,σ,env,cells⟩ vs i) :
    Produces api ⟨n,v,k,.emit e t,σ,env,cells⟩ vs (1+i) := by
  intro A see w ok kont stack next price rest
  have move := (Private.refl ok).log (.effect e)
  rw [Nat.add_assoc]
  apply one (n := 1) _ _ (tail see _ move.bounded kont stack next price
    (fun x mem after h => rest x mem after (move.trans h)))
  · intro work; exact ⟨work.bump 0 0 1 0,rfl⟩
  · intro work; rfl

/-- Returning through the actual commit frame also leaves a cached
value for a later demand by the continuation. -/
theorem commit_arm {t : Closure H O E m} (producer : Produces api t vs i)
    (see : NeedMachine H O E F U m → A)
    {w v : NeedWorld H O E F U m} (pri : Private w v)
    {cell : CellId} {origin : Closure H O E m}
    (fresh : w.nextCell ≤ cell.slot)
    (hit : v.heap.lookup cell = some ⟨origin,.suspended⟩)
    (index : ℕ) (rule : Rule) (stack : Stk H O E m)
    (next : Tm H m → List A) (price : Tm H m → ℕ)
    (rest : ∀ x ∈ vs, ∀ after, Private w after →
      after.heap.lookup cell = some ⟨origin,.value (.returned (.native x))⟩ →
      Finishes api see after (.returned (result x) stack) (next x) (price x)) :
    Finishes api see (enterWorld v cell origin index rule)
      (.run (.evaluate t .done) (.commit cell v.nextEvaluator :: stack))
      (vs.flatMap next) (i + (vs.map price).sum) := by
  have enter := pri.enter fresh hit index rule
  apply producer see _ enter.bounded .done _ next price
  intro x mem after h
  have owns := h.preserves enter.bounded (enter_hit v cell origin index rule)
  exact commit_private (enter.trans h) fresh owns (fun a h cached _ => rest x mem a h cached)

theorem choose {l r : PolarizedNeed.Computation H O E n v k}
    {σ : Sub H n m} {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (left : Produces api ⟨n,v,k,l,σ,env,cells⟩ vs i)
    (right : Produces api ⟨n,v,k,r,σ,env,cells⟩ us j) :
    Produces api ⟨n,v,k,.choose l r,σ,env,cells⟩ (vs ++ us) (i+j) := by
  intro A see w ok kont stack next price rest
  let origin : Closure H O E m := ⟨n,v,k,.choose l r,σ,env,cells⟩
  apply allocate (origin := origin) (token := .finish kont) ok rfl rfl
  intro v c h fresh hit
  apply demand
  rw [List.flatMap_append, List.map_append, List.sum_append,
    show i+j + ((vs.map price).sum + (us.map price).sum) =
      (i+(vs.map price).sum) + (j+(us.map price).sum) by omega]
  exact fork hit rfl
    (left.commit_arm see h fresh hit 0 .left _ next price
      (fun x mem w' pri _ => delivered (rest x (List.mem_append_left _ mem) w' pri)))
    (right.commit_arm see h fresh hit 1 .right _ next price
      (fun x mem w' pri _ => delivered (rest x (List.mem_append_right _ mem) w' pri)))

theorem call (op : O) (x : Tm H n) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId)
    {answer : Tm H m} (ok : api op (subst σ x) = .value answer) :
    Produces api ⟨n,v,k,.call op x,σ,env,cells⟩ [answer] 0 := by
  intro A see w bound kont stack next price rest
  simp only [List.flatMap_singleton, List.map_singleton, List.sum_singleton, zero_add]
  apply quiet _ _ (rest answer (by simp) _ (Private.refl bound))
  · intro work
    exact ⟨work.bump 0 0 0 0, by
      simp only [NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step,
        extension, reference, localStep, action, ok, finished, liftOutcome, result]⟩
  · intro work; rfl

theorem intercept {p q : Closure H O E m}
    (law : ∀ kont, localStep (StableFault := F) (NativeFault := U) (.evaluate p kont) =
      some (.evaluate q kont))
    (producer : Produces api q vs i) : Produces api p vs i := by
  intro A see w ok kont stack next price rest
  exact local_step (law kont) (producer see w ok kont stack next price rest)

theorem force {p : PolarizedNeed.Computation H O E n v k}
    {σ : Sub H n m} {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (producer : Produces api ⟨n,v,k,p,σ,env,cells⟩ vs i) :
    Produces api ⟨n,v,k,.forceThunk (.thunk p),σ,env,cells⟩ vs i :=
  intercept (fun _ => rfl) producer

/-- The order on continuations is also the order of the operands in
the dependent result. Costs of later demands are charged per occurrence. -/
theorem sigma {p : PolarizedNeed.Computation H O E n v k}
    {q : PolarizedNeed.Computation H O E (n+1) v k}
    {σ : Sub H n m} {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (first : Produces api ⟨n,v,k,p,σ,env,cells⟩ vs i)
    (single : alternatives (StableFault := F) (NativeFault := U) ⟨n,v,k,p,σ,env,cells⟩ =
      [(.entry,.evaluate ⟨n,v,k,p,σ,env,cells⟩ .done)])
    (outputs : Tm H m → List (Tm H m)) (fees : Tm H m → ℕ)
    (body : ∀ x ∈ vs,
      Produces api ⟨n+1,v,k,q,Fin.cases x σ,env,cells⟩ (outputs x) (fees x)) :
    Produces api ⟨n,v,k,.sequenceSigma p q,σ,env,cells⟩
      (vs.flatMap fun x => (outputs x).map (.pair x)) (i + (vs.map fees).sum) := by
  intro A see w ok kont stack next price rest
  let token : Resume H O E m := .bindSigma ⟨n,v,k,q,σ,env,cells⟩ kont
  let follow (x : Tm H m) := (outputs x).flatMap (fun y => next (.pair x y))
  let total (x : Tm H m) := fees x + ((outputs x).map (fun y => price (.pair x y))).sum
  have prices : i + (vs.map fees).sum +
      ((vs.flatMap fun x => (outputs x).map (.pair x)).map price).sum =
        i + (vs.map total).sum := by
    rw [Nat.add_assoc]
    congr 1
    clear first body rest
    induction vs with
    | nil => simp
    | cons h t ih =>
      simp only [List.map_cons, List.flatMap_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_map, Function.comp_def, total] at ih ⊢
      omega
  rw [prices]
  have outputs_eq :
      (vs.flatMap fun x => (outputs x).map (.pair x)).flatMap next = vs.flatMap follow := by
    simp only [List.flatMap_assoc, List.flatMap_map, follow]
  rw [outputs_eq]
  apply allocate (origin := ⟨n,v,k,p,σ,env,cells⟩) (token := token) ok rfl rfl
  intro u c pri fresh hit
  apply demand
  apply entry hit single
  apply first.commit_arm see pri fresh hit 0 .entry _ follow total
  intro x hx after frame _
  apply resume
  apply body x hx see _ frame.bounded (.pair x kont) stack
    (fun y => next (.pair x y)) (fun y => price (.pair x y))
  intro y hy last later
  apply rest (.pair x y) _ _ (frame.trans later)
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩

theorem settles_at {p : Closure H O E m} (producer : Produces api p vs i)
    (w : NeedWorld H O E F U m) (ok : SlotBound w) (work : Work) (kont : Kont H O E m) :
    (observe api E).Settles haltedOutcome [⟨w,.run (.evaluate p kont) [],work⟩]
      (vs.map fun t => some (finish (result t) kont)) i := by
  let next (x : Tm H m) := [some (finish (result (O := O) (E := E) (F := F) (U := U) x) kont)]
  have run := producer haltedOutcome w ok kont [] next (fun _ => 0)
  have last : ∀ x ∈ vs, ∀ after, Private w after →
      Finishes api haltedOutcome after (.returned (finish (result x) kont) []) (next x) 0 := by
    intro x _ u _
    apply quiet (w' := u) (k' := .halted (finish (result x) kont))
    · intro before; exact ⟨before.bump 0 0 0 0,rfl⟩
    · intro; rfl
    · intro after
      exact Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.Stage.Settles.done
        (p := observe api E) (see := haltedOutcome) (s := ⟨u,.halted (finish (result x) kont),after⟩) rfl
  have map : vs.flatMap next = vs.map (fun x => some (finish (result x) kont)) := by
    clear run last producer
    induction vs with
    | nil => rfl
    | cons h t ih => rw [List.flatMap_cons, ih]; rfl
  simpa [map] using run last work

theorem settles {p : Closure H O E m} (producer : Produces api p vs i)
    (w : NeedWorld H O E F U m) (ok : SlotBound w) (work : Work) :
    (observe api E).Settles haltedOutcome [⟨w,.run (.evaluate p .done) [],work⟩]
      (vs.map fun t => some (result t)) i := by
  simpa only [finish] using producer.settles_at w ok work .done

theorem not_empty {p : Closure H O E m} (producer : Produces api p vs i) :
    vs ≠ [] := by
  let w : NeedWorld H O E F U m := ⟨0, [], .empty, .empty, 0, 0⟩
  have stable := producer.settles w (SlotBound.of_empty w rfl) {}
  intro empty
  exact stable.nonempty (List.cons_ne_nil _ _) (by rw [empty]; rfl)

end Produces

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement
