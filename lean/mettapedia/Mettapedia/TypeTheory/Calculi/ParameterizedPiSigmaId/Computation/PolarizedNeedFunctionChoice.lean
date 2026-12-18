module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedDemandPair

/-!
# Choosing a captured function before applying it

An ordered choice of methods is evaluated by the polarized need
machine itself. The chosen value passes through the commit and
resumption frames before its body sees the caller's arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open PolarizedNeed PolarizedNeed.Strategies
open PolarizedNeedNaturalSemantics (enterWorld)

variable {H O E F U A : Type} {m n v k : ℕ}

inductive Use (H O E : Type) (m : ℕ) where
  | save
  | applyTo (x : RuntimeValue H O E m) (rest : Kont H O E m)

def Use.kont : Use H O E m → Kont H O E m
  | .save => .done
  | .applyTo x k => .valueApply x k

def Use.follow (f : ValueBody H O E m) (stack : Stk H O E m) :
    Use H O E m → Ctrl H O E F U m
  | .save => .returned (.value (.valueFunction f)) stack
  | .applyTo x k => .run (.evaluate (f.open x) k) stack

def Offers (api : API H O F U m) (t : Closure H O E m) (fs : List (ValueBody H O E m))
    (cost : ℕ) : Prop :=
  ∀ {A : Type} (see : NeedMachine H O E F U m → A)
    (w : NeedWorld H O E F U m), SlotBound w →
    ∀ (mode : Use H O E m) (stack : Stk H O E m)
      (next : ValueBody H O E m → List A) (price : ValueBody H O E m → ℕ),
      (∀ f ∈ fs, ∀ after, Private w after →
        Finishes api see after (mode.follow f stack) (next f) (price f)) →
      Finishes api see w (.run (.evaluate t mode.kont) stack)
        (fs.flatMap next) (cost + (fs.map price).sum)

variable {api : API H O F U m} {t : Closure H O E m} {fs gs : List (ValueBody H O E m)}
    {i j : ℕ}

theorem Offers.lambda (f : Computation H O E n (v+1) k) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId) :
    Offers api ⟨n,v,k,.valueLambda f,σ,env,cells⟩ [⟨n,v,k,f,σ,env,cells⟩] 0 := by
  intro A see w ok mode stack next price rest
  simp only [List.flatMap_singleton,List.map_singleton,List.sum_singleton,zero_add]
  cases mode with
  | save =>
    apply quiet _ _ (rest _ (List.mem_singleton_self _) w (Private.refl ok))
    · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
    · intro work; rfl
  | applyTo x r => exact local_step rfl (rest _ (List.mem_singleton_self _) w (Private.refl ok))

theorem use_function {w : NeedWorld H O E F U m} {f : ValueBody H O E m}
    {mode : Use H O E m} {stack : Stk H O E m}
    {see : NeedMachine H O E F U m → A} {xs : List A}
    (rest : Finishes api see w (mode.follow f stack) xs i) :
    Finishes api see w (.returned (.value (.valueFunction f)) (.resume (.finish mode.kont) :: stack))
      xs i := by
  apply resume
  cases mode with
  | applyTo => exact rest
  | save =>
    apply quiet _ _ rest
    · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
    · intro work; rfl

theorem Offers.arm (offers : Offers api t fs i)
    (see : NeedMachine H O E F U m → A)
    {w v : NeedWorld H O E F U m} (pri : Private w v)
    {cell : CellId} {origin : Closure H O E m} (fresh : w.nextCell ≤ cell.slot)
    (hit : v.heap.lookup cell = some ⟨origin,.suspended⟩)
    (index : ℕ) (rule : Rule) (mode : Use H O E m) (stack : Stk H O E m)
    (next : ValueBody H O E m → List A) (price : ValueBody H O E m → ℕ)
    (rest : ∀ f ∈ fs, ∀ after, Private w after →
        Finishes api see after (mode.follow f stack) (next f) (price f)) :
    Finishes api see (enterWorld v cell origin index rule)
      (.run (.evaluate t .done) (.commit cell v.nextEvaluator :: .resume (.finish mode.kont) :: stack))
      (fs.flatMap next) (i + (fs.map price).sum) := by
  have locked := pri.enter fresh hit index rule
  apply offers see _ locked.bounded .save _ next price
  intro f mem u frame
  have owns := frame.preserves locked.bounded (enter_hit v cell origin index rule)
  exact commit_private (locked.trans frame) fresh owns
    (fun z ready _ _ => use_function (rest f mem z ready))

theorem Offers.choose {l r : Computation H O E n v k}
    {σ : Sub H n m} {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (left : Offers api ⟨n,v,k,l,σ,env,cells⟩ fs i)
    (right : Offers api ⟨n,v,k,r,σ,env,cells⟩ gs j) :
    Offers api ⟨n,v,k,.choose l r,σ,env,cells⟩ (fs ++ gs) (i+j) := by
  intro A see w ok mode stack next price rest
  let origin : Closure H O E m := ⟨n,v,k,.choose l r,σ,env,cells⟩
  apply allocate (origin := origin) (token := .finish mode.kont) ok rfl rfl
  intro v c h fresh hit
  apply demand
  rw [List.flatMap_append,List.map_append,List.sum_append,
    show i+j + ((fs.map price).sum + (gs.map price).sum) =
      (i+(fs.map price).sum) + (j+(gs.map price).sum) by omega]
  exact fork hit rfl
    (left.arm see h fresh hit 0 .left mode stack next price
      (fun f mem => rest f (List.mem_append_left _ mem)))
    (right.arm see h fresh hit 1 .right mode stack next price
      (fun f mem => rest f (List.mem_append_right _ mem)))

theorem Offers.plays (s : Computation H O E t.n t.v t.k)
    (offers : Offers api ⟨t.n,t.v,t.k,s,t.native,t.values,t.needs⟩ fs i)
    (answers : ValueBody H O E m → List (Tm H m)) (fees : ValueBody H O E m → ℕ)
    (applies : ∀ f ∈ fs, Invokes api t f (answers f) (fees f)) :
    Produces api (play t s) (fs.flatMap answers) (i+(fs.map fees).sum) := by
  intro A see w ok kont stack next price rest
  iterate 2 apply local_step rfl
  let mode : Use H O E m :=
    .applyTo (suspend t) (.valueApply (.thunk demandPair t.native t.values t.needs) kont)
  have prices : (fs.map fun f => fees f + ((answers f).map price).sum).sum =
      (fs.map fees).sum + ((fs.flatMap answers).map price).sum := by
    clear applies offers rest
    induction fs with
    | nil => simp
    | cons h t ih =>
      rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.flatMap_cons,
        List.map_append,List.sum_append]
      omega
  rw [Nat.add_assoc,← prices,List.flatMap_assoc]
  apply offers see w ok mode stack (fun f => (answers f).flatMap next)
    (fun f => fees f + ((answers f).map price).sum)
  intro f inside u prior
  apply applies f inside see u prior.bounded kont stack next price
  intro x mem z current
  exact rest x (List.mem_flatMap.mpr ⟨f,inside,mem⟩) z (prior.trans current)

namespace FunctionChoice

/-- False requests a shared cell, true a fresh evaluation per demand.
The computation chooses before receiving the two thunks. -/
def policyCode (fresh : Bool) : Computation H O E n v k :=
  if fresh then byName else byNeed

def select : Bool → List Bool → Computation H O E n v k
  | b, [] => policyCode b
  | b, c :: cs => .choose (policyCode b) (select c cs)

def resultAt (xs : List (Tm H m)) (fresh : Bool) :=
  if fresh then square xs else diagonal xs

def priceAt (size i : ℕ) (fresh : Bool) := if fresh then i + size*i else i

def selected (t : Closure H O E m) (fresh : Bool) :=
  if fresh then nameMethod t else needMethod t

/-- Read the outer constructor in the second lambda body.
Only used by the comparison, not for execution. -/
def renews (f : ValueBody H O E m) :=
  match f.code with
  | .valueLambda (.valueApply ..) => true
  | _ => false

theorem recognizes (t : Closure H O E m) (b : Bool) : renews (selected t b) = b := by
  cases b <;> rfl

theorem entry (t : Closure H O E m) (api : API H O F U m) (b : Bool) :
    Offers api ⟨t.n,t.v,t.k,policyCode b,t.native,t.values,t.needs⟩ [selected t b] 0 := by
  cases b <;> exact Offers.lambda _ t.native t.values t.needs

theorem offered (t : Closure H O E m) (api : API H O F U m) (b : Bool) (bs : List Bool) :
    Offers api ⟨t.n,t.v,t.k,select b bs,t.native,t.values,t.needs⟩
      ((b::bs).map (selected t)) 0 := by
  induction bs generalizing b with
  | nil => exact entry t api b
  | cons c cs ih => exact Offers.choose (entry t api b) (ih c)

variable {vs : List (Tm H m)}

theorem run (producer : Produces api t vs i) (b : Bool) (bs : List Bool) :
    Produces api (play t (select b bs))
      ((b::bs).flatMap (resultAt vs)) ((b::bs).map (priceAt vs.length i)).sum := by
  let answers (f : ValueBody H O E m) := resultAt vs (renews f)
  let fees (f : ValueBody H O E m) := priceAt vs.length i (renews f)
  have invoke (f : ValueBody H O E m) (mem : f ∈ (b::bs).map (selected t)) :
      Invokes api t f (answers f) (fees f) := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    cases x
    · exact producer.invoke_need
    · exact producer.invoke_name
  intro A
  simpa only [List.flatMap_map,List.map_map,Function.comp_def,answers,fees,recognizes,zero_add]
    using Offers.plays (select b bs) (offered t api b bs) answers fees invoke (A := A)

theorem typed {R : Rules H} {sig : ScopedComputation.OperationSignature H O}
    {Γ : Ctx H n} {B C : CTy H n} {Δ : Fin v → VTy H n} {Ξ : Fin k → CTy H n}
    (h : ComputationFormation R Γ B) (j : ComputationFormation R Γ C) (b : Bool) (bs : List Bool) :
    ComputationTyping (Effect := E) R sig Γ Δ Ξ (select b bs) (policy B C) := by
  have one (x : Bool) : ComputationTyping (Effect := E) R sig Γ Δ Ξ (policyCode x)
      (policy B C) := by
    cases x
    · exact byNeed_typed h j
    · exact byName_typed h j
  induction bs generalizing b with
  | nil => exact one b
  | cons c cs ih => exact .choose (one b) (ih c)

theorem repetition (producer : Produces api t vs i) :
    ¬ Produces api (play t (select false [false])) (diagonal vs) i := by
  intro h
  have same := (Produces.unique (run producer false [false]) h).1
  have count := congrArg List.length same
  simp [resultAt,diagonal_length] at count
  exact producer.not_empty count

end FunctionChoice

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement
