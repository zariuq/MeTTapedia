module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedFunctionChoice
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionHandoff

/-!
# Supplying an argument after the method frontier has stopped

Run a computation of functions to completion before an argument is
available. Resume the actual returned closures. Do not select again
or extract a strategy tag for execution. Each branch retains its
world and work counter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open Mettapedia.GSLT.Distinction FrontierOccurrences
open PolarizedNeed Strategies
open ScopedActionTrace (run start)
variable {H O E F U : Type} {m : ℕ}

abbrev SavedState (H O E F U : Type) (m : ℕ) := NeedMachine H O E F U m

def savedMethod (s : SavedState H O E F U m) : Option (ValueBody H O E m) :=
  match haltedOutcome s with
  | some (.value (.valueFunction f)) => some f
  | _ => none

variable {api : API H O F U m} {t : Closure H O E m}
  {methods : List (ValueBody H O E m)} {i : ℕ}

theorem Offers.settles (s : Offers api t methods i) :
    (observe api E).Settles savedMethod [start t] (methods.map some) i := by
  let w : NeedWorld H O E F U m := ⟨0, [], .empty, .empty, 0, 0⟩
  let next (f : ValueBody H O E m) := [some f]
  have finishAll := s savedMethod w (SlotBound.of_empty w rfl) .save [] next (fun _ => 0)
  have last : ∀ f ∈ methods, ∀ after, Private w after →
      Finishes api savedMethod after (Use.follow f [] .save) (next f) 0 := by
    intro f _ u _
    apply quiet (w' := u) (k' := .halted (.value (.valueFunction f)))
    · intro before; exact ⟨before.bump 0 0 0 0,rfl⟩
    · intro; rfl
    · intro work
      exact Ledger.Stage.Settles.done (p := observe api E) (see := savedMethod)
        (s := ⟨u,.halted (.value (.valueFunction f)),work⟩) rfl
  have map : methods.flatMap next = methods.map some := by
    clear s last finishAll
    induction methods with
    | nil => rfl
    | cons h t ih => rw [List.flatMap_cons,ih]; rfl
  simpa [map,start,w,Use.kont] using finishAll last {}

theorem Offers.stopped (s : Offers api t methods i) :
    ∃ cut, ∀ fuel ≥ cut, let out := run api t fuel
      out.all isHalted = true ∧ out.map savedMethod = methods.map some ∧
        ScopedActionTrace.Handoff.charges out = i := by
  obtain ⟨cut,enough⟩ := s.settles.large_enough (EffectOccurrences.initial_valid _
    (s := start t) (by simp [start,ReceiptGraph.SerialBound,ReceiptGraph.empty]))
  refine ⟨cut,fun n le => ?_⟩
  have h := enough n le
  unfold run
  rw [← NeedLocalSteps.ordered_run]
  exact ⟨h.1,h.2.1,h.2.2.trans (Nat.zero_add _)⟩

def continueMethod (t : Closure H O E m) (s : SavedState H O E F U m) :
    Option (SavedState H O E F U m) :=
  (savedMethod s).map fun f => ⟨s.world,
    .run (.evaluate (f.open (suspend t))
      (.valueApply (.thunk demandPair t.native t.values t.needs) .done)) [],s.work⟩

theorem not_ready (arg : Closure H O E m) :
    continueMethod arg (start (F := F) (U := U) t) = none := rfl

theorem Invokes.settles {f : ValueBody H O E m} {xs : List (Tm H m)}
    (invokes : Invokes api t f xs i) {s : SavedState H O E F U m}
    (seen : savedMethod s = some f) (ok : SlotBound s.world) :
    ∃ z, continueMethod t s = some z ∧ s.world = z.world ∧ s.work = z.work ∧
      (observe api E).Settles haltedOutcome [z] (xs.map fun x => some (result x)) i := by
  let next (x : Tm H m) := [some (result (O := O) (E := E) (F := F) (U := U) x)]
  have run := invokes haltedOutcome s.world ok .done [] next (fun _ => 0)
  have last : ∀ x ∈ xs, ∀ after, Private s.world after →
      Finishes api haltedOutcome after (.returned (result x) []) (next x) 0 := by
    intro x _ u _
    apply quiet (w' := u) (k' := .halted (result x))
    · intro before; exact ⟨before.bump 0 0 0 0,rfl⟩
    · intro; rfl
    · intro work
      exact Ledger.Stage.Settles.done (p := observe api E) (see := haltedOutcome)
        (s := ⟨u,.halted (result x),work⟩) rfl
  have map : xs.flatMap next = xs.map (fun x => some (result x)) := by
    clear invokes run last
    induction xs with
    | nil => rfl
    | cons h t ih => rw [List.flatMap_cons,ih]; rfl
  rw [continueMethod,seen,Option.map_some]
  refine ⟨_,rfl,rfl,rfl,?_⟩
  simpa [map] using run last s.work

variable (outputs : ValueBody H O E m → List (Tm H m)) (fees : ValueBody H O E m → ℕ)

theorem continue_all {xs : List (SavedState H O E F U m)}
    (seen : xs.map savedMethod = methods.map some)
    (bounded : ∀ s ∈ xs, SlotBound s.world)
    (applies : ∀ f ∈ methods, Invokes api t f (outputs f) (fees f)) :
    ∃ ys, xs.mapM (continueMethod t) = some ys ∧
      xs.map Machine.world = ys.map Machine.world ∧ xs.map Machine.work = ys.map Machine.work ∧
      (observe api E).Settles haltedOutcome ys
        ((methods.flatMap outputs).map fun x => some (result x)) (methods.map fees).sum := by
  induction xs generalizing methods with
  | nil =>
    cases methods with
    | nil =>
      refine ⟨[],rfl,rfl,rfl,0,fun n _ => ?_⟩
      simp only [OrderedSystem.runFrontier_nil,List.all_nil,List.map_nil,true_and]
      refine ⟨rfl,?_⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Ledger.Stage.count_succ]
        exact (Nat.zero_add _).trans (ih (Nat.zero_le _))
    | cons => cases seen
  | cons s xs ih =>
    cases methods with
    | nil => cases seen
    | cons f fs =>
      obtain ⟨one,many⟩ := List.cons.inj seen
      obtain ⟨u,put,world,work,first⟩ :=
        Invokes.settles (applies f List.mem_cons_self) one (bounded s List.mem_cons_self)
      obtain ⟨us,ready,worlds,works,rest⟩ :=
        ih many (fun b hb => bounded b (List.mem_cons_of_mem _ hb))
          (fun g hg => applies g (List.mem_cons_of_mem _ hg))
      refine ⟨u::us,?_,?_,?_,?_⟩
      · rw [List.mapM_cons,put,ready]
        rfl
      · simp only [List.map_cons,worlds,world]
      · simp only [List.map_cons,works,work]
      · rw [List.flatMap_cons,List.map_append,List.map_cons,List.sum_cons]
        exact first.append rest

open ScopedActionTrace.Handoff (charges)

def proceed (api : API H O F U m) (ys : List (SavedState H O E F U m)) (fuel : ℕ) :=
  NeedLocalSteps.runFrontier (extension api) fuel ys

theorem after_selection {xs : List (SavedState H O E F U m)}
    (seen : xs.map savedMethod = methods.map some)
    (bounded : ∀ s ∈ xs, SlotBound s.world)
    (lawful : (EffectOccurrences.book (fun _ => true)).Valid xs)
    (applies : ∀ f ∈ methods, Invokes api t f (outputs f) (fees f)) :
    ∃ ys, xs.mapM (continueMethod t) = some ys ∧
      xs.map Machine.world = ys.map Machine.world ∧ xs.map Machine.work = ys.map Machine.work ∧
      ∃ cut, ∀ fuel ≥ cut, let out := proceed api ys fuel
        out.all isHalted = true ∧
        out.map haltedOutcome = ((methods.flatMap outputs).map fun x => some (result x)) ∧
        charges out = charges xs + (methods.map fees).sum := by
  obtain ⟨ys,ready,worlds,work,rest⟩ := continue_all outputs fees seen bounded applies
  obtain ⟨cut,enough⟩ := rest.large_enough (EffectOccurrences.valid_same _ worlds lawful)
  refine ⟨ys,ready,worlds,work,cut,fun n le => ?_⟩
  have h := enough n le
  have same : charges ys = charges xs := by
    unfold charges EffectOccurrences.visible
    rw [← EffectOccurrences.archive_same _ worlds]
  unfold proceed
  rw [← NeedLocalSteps.ordered_run]
  exact ⟨h.1,h.2.1,h.2.2.trans (congrArg (· + _) same)⟩

namespace FunctionChoice

variable {n v k : ℕ} (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId)

/-- Compile the menu only. There is no operand in this code or
in this interface. The empty menu starts with no alternatives. -/
def prepare (api : API H O F U m) (bs : List Bool) (fuel : ℕ) :
    List (SavedState H O E F U m) :=
  match bs with
  | [] => []
  | b::rest => ScopedActionTrace.run api ⟨n,v,k,select b rest,σ,env,cells⟩ fuel

def capture (b : Bool) : ValueBody H O E m :=
  selected ⟨n,v,k,policyCode b,σ,env,cells⟩ b

theorem irrelevant (p : Computation H O E n v k) (b : Bool) :
    capture σ env cells b = selected ⟨n,v,k,p,σ,env,cells⟩ b := by
  cases b <;> rfl

structure Prepared (bs : List Bool) (xs : List (SavedState H O E F U m)) : Prop where
  stopped : xs.all isHalted = true
  read : xs.map savedMethod = (bs.map (capture σ env cells)).map some
  bounded : ∀ s ∈ xs, SlotBound s.world
  lawful : (EffectOccurrences.book (fun _ => true)).Valid xs
  cost : charges xs = 0

theorem ready (api : API H O F U m) (bs : List Bool) :
    ∃ cut, ∀ n ≥ cut, Prepared σ env cells bs (prepare σ env cells api bs n) := by
  cases bs with
  | nil =>
    exact ⟨0,fun _ _ => ⟨rfl,rfl,by simp [prepare],⟨by simp [prepare],by simp [prepare]⟩,rfl⟩⟩
  | cons b rest =>
    let p : Closure H O E m := ⟨n,v,k,select b rest,σ,env,cells⟩
    obtain ⟨cut,enough⟩ := Offers.stopped (offered p api b rest)
    refine ⟨cut,fun fuel le => ?_⟩
    obtain ⟨done,seen,cost⟩ := enough fuel le
    refine ⟨done,?_,ScopedActionTrace.Handoff.bounded p fuel,
      ScopedActionTrace.Handoff.lawful p fuel,cost⟩
    have same : capture σ env cells = selected p := funext (irrelevant σ env cells p.code)
    rw [same]
    exact seen

variable {σ env cells}

theorem Prepared.supply {bs : List Bool} {states : List (SavedState H O E F U m)}
    (ready : Prepared σ env cells bs states)
    {p : Computation H O E n v k} {values : List (Tm H m)}
    (producer : Produces api ⟨n,v,k,p,σ,env,cells⟩ values i) :
    let arg : Closure H O E m := ⟨n,v,k,p,σ,env,cells⟩
    ∃ ys, states.mapM (continueMethod arg) = some ys ∧
      states.map Machine.world = ys.map Machine.world ∧
      states.map Machine.work = ys.map Machine.work ∧
      ∃ cut, ∀ fuel ≥ cut, let out := proceed api ys fuel
        out.all isHalted = true ∧
        out.map haltedOutcome =
          ((bs.flatMap (resultAt values)).map fun x => some (result x)) ∧
        charges out = (bs.map (priceAt values.length i)).sum := by
  let arg : Closure H O E m := ⟨n,v,k,p,σ,env,cells⟩
  let out (f : ValueBody H O E m) := resultAt values (renews f)
  let price (f : ValueBody H O E m) := priceAt values.length i (renews f)
  have same : capture σ env cells = selected arg := funext (irrelevant σ env cells p)
  have invokes : ∀ f ∈ bs.map (capture σ env cells), Invokes api arg f (out f) (price f) := by
    rw [same]
    intro f mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    cases b
    · exact Produces.invoke_need producer
    exact Produces.invoke_name producer
  have law := after_selection out price ready.read ready.bounded ready.lawful invokes
  have a : (fun b => out (selected arg b)) = resultAt values := by
    funext b
    simp only [out,recognizes]
  have b : price ∘ selected arg = priceAt values.length i := by
    funext b
    simp only [Function.comp_apply,price,recognizes]
  simpa only [ready.cost,Nat.zero_add,same,List.flatMap_map,List.map_map,a,b] using law

end FunctionChoice

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement
