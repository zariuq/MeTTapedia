module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedProduction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedStrategies

/-!
# Two demands on a first-class strategy

The client invokes a supplied thunk twice. Compare whole ordered
frontiers and performed emissions, not just possible answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open PolarizedNeed PolarizedNeed.Strategies

variable {H O E F U A : Type} {m n v k : ℕ}
    {api : API H O F U m} {vs : List (Tm H m)} {i : ℕ}

def clientCode : Computation H O E n (v+1) k :=
  .sequenceSigma (.forceThunk (.variable 0)) (.forceThunk (.variable 0))

def demandPair : Computation H O E n v k := .valueLambda clientCode

def both (env : Closure H O E m) (arg : RuntimeValue H O E m) : Closure H O E m :=
  ⟨env.n,env.v+1,env.k,clientCode,env.native,Fin.cases arg env.values,env.needs⟩

def suspend (t : Closure H O E m) : RuntimeValue H O E m :=
  .thunk t.code t.native t.values t.needs

def square (values : List (Tm H m)) :=
  values.flatMap fun x => values.map (Tm.pair x)

def diagonal (values : List (Tm H m)) :=
  values.map fun x => Tm.pair x x

theorem Produces.again {t : Closure H O E m} (producer : Produces api t vs i)
    (env : Closure H O E m) : Produces api (both env (suspend t)) (square vs) (i+vs.length*i) := by
  have prices : (vs.map fun _ => i).sum = vs.length * i := by
    simp
  rw [← prices]
  apply Produces.sigma _ rfl (fun _ => vs) (fun _ => i)
  · intro x _
    exact Produces.intercept (fun _ => rfl) producer
  · exact Produces.intercept (fun _ => rfl) producer

def play (t : Closure H O E m) (policy : Computation H O E t.n t.v t.k) : Closure H O E m :=
  ⟨t.n,t.v,t.k,usePolicy policy t.code demandPair,t.native,t.values,t.needs⟩

/-- Continue with an already computed function. The caller supplies
both thunks, while the method itself has a captured environment. -/
def Invokes (api : API H O F U m) (t : Closure H O E m) (f : ValueBody H O E m)
    (xs : List (Tm H m)) (cost : ℕ) : Prop :=
  ∀ {A : Type} (see : NeedMachine H O E F U m → A)
    (w : NeedWorld H O E F U m), SlotBound w →
    ∀ (kont : Kont H O E m) (stack : Stk H O E m)
      (next : Tm H m → List A) (price : Tm H m → ℕ),
      (∀ x ∈ xs, ∀ after, Private w after →
        Finishes api see after (.returned (finish (result x) kont) stack) (next x) (price x)) →
      Finishes api see w
        (.run (.evaluate (f.open (suspend t))
          (.valueApply (.thunk demandPair t.native t.values t.needs) kont)) stack)
        (xs.flatMap next) (cost + (xs.map price).sum)

def method (t : Closure H O E m) (body : Computation H O E t.n (t.v+1) t.k) :
    ValueBody H O E m := ⟨t.n,t.v,t.k,body,t.native,t.values,t.needs⟩

theorem Invokes.direct {t : Closure H O E m}
    {body : Computation H O E t.n (t.v+1) t.k}
    (h : Invokes api t (method t body) vs i) : Produces api (play t (.valueLambda body)) vs i := by
  intro A see w ok kont stack next price rest
  iterate 3 apply local_step rfl
  exact h see w ok kont stack next price rest

def nameMethod (t : Closure H O E m) : ValueBody H O E m :=
  method t (.valueLambda (.valueApply (.forceThunk (.variable 0)) (.variable 1)))

def valueMethod (t : Closure H O E m) : ValueBody H O E m :=
  method t (.valueLambda (.bindValue (.forceThunk (.variable 1))
    (.valueApply (.forceThunk (.variable 1)) (.thunk (.returnValue (.variable 0))))))

def needMethod (t : Closure H O E m) : ValueBody H O E m :=
  method t (.valueLambda (.letNeed (.forceThunk (.variable 1))
    (.valueApply (.forceThunk (.variable 0)) (.thunk (.forceNeed 0)))))

theorem Produces.invoke_name {t : Closure H O E m} (producer : Produces api t vs i) :
    Invokes api t (nameMethod t) (square vs) (i+vs.length*i) := by
  intro A see w ok kont stack next price rest
  iterate 4 apply local_step rfl
  exact producer.again t see w ok kont stack next price rest

theorem Produces.by_name {t : Closure H O E m} (producer : Produces api t vs i) :
    Produces api (play t byName) (square vs) (i+vs.length*i) :=
  Invokes.direct producer.invoke_name

def arguments (t : Closure H O E m) : Fin (t.v+2) → RuntimeValue H O E m :=
  Fin.cases (.thunk demandPair t.native t.values t.needs) (Fin.cases (suspend t) t.values)

def operand (t : Closure H O E m) : Closure H O E m :=
  ⟨t.n,t.v+2,t.k,.forceThunk (.variable 1),t.native,arguments t,t.needs⟩

theorem Produces.operand {t : Closure H O E m} (producer : Produces api t vs i) :
    Produces api (Settlement.operand t) vs i :=
  intercept (fun _ => rfl) producer

def ready (t : Closure H O E m) (x : Tm H m) : Closure H O E m :=
  ⟨t.n,t.v+3,t.k,.returnValue (.variable 0),t.native,Fin.cases (.native x) (arguments t),t.needs⟩

theorem produces_ready (t : Closure H O E m) (x : Tm H m) :
    Produces api (ready t x) [x] 0 := by
  intro A see w ok kont stack next price rest
  simp only [List.flatMap_singleton, List.map_singleton, List.sum_singleton, zero_add]
  apply quiet _ _ (rest x (by simp) _ (Private.refl ok))
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

theorem diagonal_flatMap (xs : List (Tm H m)) (next : Tm H m → List A) :
    (diagonal xs).flatMap next = xs.flatMap (fun x => next (.pair x x)) := by
  rw [diagonal, List.flatMap_map]

def eagerBody (t : Closure H O E m) : ValueBody H O E m :=
  ⟨t.n,t.v+2,t.k,
    .valueApply (.forceThunk (.variable 1)) (.thunk (.returnValue (.variable 0))),
    t.native,arguments t,t.needs⟩

theorem Produces.invoke_value {t : Closure H O E m} (producer : Produces api t vs i) :
    Invokes api t (valueMethod t) (diagonal vs) i := by
  intro A see w ok kont stack next price rest
  apply local_step rfl
  apply allocate (origin := Settlement.operand t) (token := .bindValue (eagerBody t) kont) ok rfl rfl
  intro v c h fresh hit
  apply demand
  apply entry hit rfl
  rw [diagonal_flatMap, diagonal, List.map_map]
  apply Produces.commit_arm producer.operand see h fresh hit 0 .entry _
    (fun x => next (.pair x x)) (fun x => price (.pair x x))
  intro x mem u frame _
  apply resume
  iterate 3 apply local_step rfl
  have run := Produces.again (produces_ready (api := api) t x) t see u frame.bounded kont stack next price
  simp only [square, List.flatMap_singleton, List.map_singleton, List.sum_singleton, Nat.mul_zero,
    Nat.zero_add] at run
  exact run (fun y hy a priv => by
    obtain rfl := List.mem_singleton.mp hy
    exact rest _ (List.mem_map_of_mem mem) a (frame.trans priv))

theorem Produces.by_value {t : Closure H O E m} (producer : Produces api t vs i) :
    Produces api (play t byValue) (diagonal vs) i :=
  Invokes.direct producer.invoke_value

def lazyBody (t : Closure H O E m) : NeedBody H O E m :=
  ⟨t.n,t.v+2,t.k,
    .valueApply (.forceThunk (.variable 0)) (.thunk (.forceNeed 0)),
    t.native,arguments t,t.needs⟩

def saved (t : Closure H O E m) (c : CellId) : RuntimeValue H O E m :=
  .thunk (.forceNeed 0) t.native (arguments t) (Fin.cases c t.needs)

def firstDemand (t : Closure H O E m) (c : CellId) : Closure H O E m :=
  ⟨t.n,t.v+1,t.k,.forceThunk (.variable 0),t.native,Fin.cases (saved t c) t.values,t.needs⟩

def secondDemand (t : Closure H O E m) (c : CellId) : NativeBody H O E m :=
  ⟨t.n,t.v+1,t.k,.forceThunk (.variable 0),t.native,Fin.cases (saved t c) t.values,t.needs⟩

open PolarizedNeedNaturalSemantics (enterWorld)

theorem force_ref {σ : Sub H n m} {values : Fin v → RuntimeValue H O E m}
    {cells : Fin k → CellId} {r : Fin k} {kont : Kont H O E m} {stack : Stk H O E m}
    {w : NeedWorld H O E F U m} {see : NeedMachine H O E F U m → A} {xs : List A}
    (rest : Finishes api see w (.force (cells r) (.resume (.finish kont) :: stack)) xs i) :
    Finishes api see w (.run (.evaluate ⟨n,v,k,.forceNeed r,σ,values,cells⟩ kont) stack) xs i := by
  apply quiet _ _ rest
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

theorem untouched {w : NeedWorld H O E F U m} {c d : CellId} (sep : d ≠ c)
    (t : Closure H O E m) :
    (enterWorld w c t 0 .entry).heap.lookup d = w.heap.lookup d :=
  Heap.setKnownCache_preserves_other _ _ _ sep

theorem Produces.invoke_need {t : Closure H O E m} (producer : Produces api t vs i) :
    Invokes api t (needMethod t) (diagonal vs) i := by
  intro A see w ok kont stack next price rest
  apply local_step rfl
  apply allocate (origin := Settlement.operand t) (token := .bindNeed (lazyBody t) kont) ok rfl rfl
  intro w₁ c h₁ freshC hc
  iterate 3 apply local_step rfl
  apply allocate (origin := firstDemand t c) (token := .bindSigma (secondDemand t c) kont)
    h₁.bounded rfl rfl
  intro w₂ d h₂ freshD hd
  have sep : c ≠ d := by
    intro eq
    exact Nat.not_lt_of_ge freshD (eq ▸ h₁.bounded _ _ hc)
  let a := enterWorld w₂ d (firstDemand t c) 0 .entry
  have priA : Private w a := h₁.trans (h₂.enter freshD hd 0 .entry)
  have hc' : a.heap.lookup c = _ :=
    (untouched (w := w₂) sep (firstDemand t c)).trans (h₂.preserves h₁.bounded hc)
  apply demand
  apply entry hd rfl
  apply local_step rfl
  apply force_ref
  apply entry hc' rfl
  let b := enterWorld a c (Settlement.operand t) 0 .entry
  have priB : Private w b := priA.enter freshC hc' 0 .entry
  have hd' : b.heap.lookup d = _ :=
    (untouched (w := a) sep.symm (Settlement.operand t)).trans (enter_hit w₂ d _ 0 .entry)
  rw [diagonal_flatMap, diagonal, List.map_map]
  apply producer.operand see _ priB.bounded .done _
    (fun x => next (.pair x x)) (fun x => price (.pair x x))
  intro x mem u frame
  have locked := frame.preserves priB.bounded (enter_hit a c (Settlement.operand t) 0 .entry)
  have parked := frame.preserves priB.bounded hd'
  apply commit_private (priB.trans frame) freshC locked
  intro u₁ h₃ cachedC keptD
  apply delivered
  apply commit_private h₃ (le_trans h₁.next freshD) ((keptD d sep.symm).trans parked)
  intro u₂ h₄ _ keptC
  apply resume
  apply local_step rfl
  apply force_ref
  apply cached ((keptC c sep).trans cachedC)
  apply delivered
  exact rest (.pair x x) (List.mem_map_of_mem mem) _
    (h₄.log (.observe c (result x)))

theorem Produces.by_need {t : Closure H O E m} (producer : Produces api t vs i) :
    Produces api (play t byNeed) (diagonal vs) i :=
  Invokes.direct producer.invoke_need

theorem diagonal_length (xs : List (Tm H m)) : (diagonal xs).length = xs.length :=
  List.length_map _

theorem square_length (xs : List (Tm H m)) : (square xs).length = xs.length * xs.length := by
  simp [square, List.length_flatMap]

theorem Produces.unique {t : Closure H O E m} {ys : List (Tm H m)} {j : ℕ}
    (first : Produces api t vs i) (other : Produces api t ys j) :
    vs = ys ∧ i = j := by
  let w : NeedWorld H O E F U m := ⟨0, [], .empty, .empty, 0, 0⟩
  have ok := SlotBound.of_empty w rfl
  obtain ⟨equal, cost⟩ := (first.settles w ok {}).unique (other.settles w ok {})
  refine ⟨?_,cost⟩
  exact List.map_injective_iff.mpr (fun x y h => by
    injection h with h
    cases h
    rfl) equal

/-- Keeping repetitions and the number of emissions, a single
answer with no emissions is the exact coincidence boundary. -/
theorem Produces.coincide_iff {t : Closure H O E m} (producer : Produces api t vs i) :
    Produces api (play t byName) (diagonal vs) i ↔ (∃ x, vs = [x]) ∧ i = 0 := by
  constructor
  · intro test
    obtain ⟨rows,price⟩ := Produces.unique producer.by_name test
    have same := congrArg List.length rows
    rw [square_length, diagonal_length] at same
    have nonempty := producer.not_empty
    cases vs with
    | nil => contradiction
    | cons h t =>
      simp only [List.length_cons, Nat.succ_mul, Nat.add_eq_right] at same
      have empty : t = [] := List.length_eq_zero_iff.mp
        ((Nat.mul_eq_zero.mp same).resolve_right (Nat.succ_ne_zero _))
      subst t
      exact ⟨⟨h,rfl⟩,by simp at price; exact price⟩
  · rintro ⟨⟨x, rfl⟩, rfl⟩
    exact producer.by_name

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement
