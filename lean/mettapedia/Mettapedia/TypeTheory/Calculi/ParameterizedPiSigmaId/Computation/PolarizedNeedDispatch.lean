module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedProduction
public import Mettapedia.Machines.BranchLocalNeed.LocalStepFrontier

/-!
# Dispatch at an exposed native call

A resolver may install a computation, not a pre-computed list of
answers. It has access to the operation and its actual argument,
not to the heap or remaining stack. One local step changes focus.
The ordinary polarized machine then evaluates the selected closure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedDispatch

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open PolarizedNeed PolarizedNeedMachine PolarizedNeedMachine.Settlement

variable {H O E F U : Type} {m n v k : ℕ}

abbrev Resolver (H O E : Type) (m : ℕ) :=
  O → Tm H m → Option (Closure H O E m)

def dispatch (resolve : Resolver H O E m) : Local H O E F U m → Option (Local H O E F U m)
  | .evaluate ⟨_,_,_,.call op arg,ns,_,_⟩ rest =>
      (resolve op (subst ns arg)).map (fun c => .evaluate c rest)
  | other => localStep other

def install (api : API H O F U m) (resolve : Resolver H O E m) : NeedExtension H O E F U m :=
  ⟨reference api,dispatch resolve⟩

theorem fallback (api : API H O F U m) :
    install (E := E) api (fun _ _ => none) = extension api := by
  have same : dispatch (H := H) (O := O) (E := E) (F := F) (U := U) (m := m)
      (fun _ _ => none) = localStep := by
    funext l
    cases l with
    | evaluate c => obtain ⟨_,_,_,p,_,_,_⟩ := c; cases p <;> rfl
    | _ => rfl
  rw [install, same]; rfl

variable {api : API H O F U m} {resolve : Resolver H O E m}
    {op : O} {arg : Tm H n} {σ : Sub H n m} {c : Closure H O E m}

def waitingAt (op : O) (arg : Tm H n) (σ : Sub H n m)
    (vs : Fin v → RuntimeValue H O E m) (cs : Fin k → CellId)
    (w : NeedWorld H O E F U m) (kont : Kont H O E m) (stack : Stk H O E m)
    (work : Work) : NeedMachine H O E F U m :=
  ⟨w,.run (.evaluate ⟨n,v,k,.call op arg,σ,vs,cs⟩ kont) stack,work⟩

theorem select (api : API H O F U m) (ok : resolve op (subst σ arg) = some c)
    (vs : Fin v → RuntimeValue H O E m) (cs : Fin k → CellId)
    (w : NeedWorld H O E F U m) (kont : Kont H O E m) (stack : Stk H O E m) (work : Work) :
    NeedLocalSteps.runFrontier (install api resolve) 1
      [waitingAt op arg σ vs cs w kont stack work] =
      [⟨w,.run (.evaluate c kont) stack,work.bump 0 0 0 0⟩] := by
  have move : NeedLocalSteps.step (install api resolve)
      (waitingAt op arg σ vs cs w kont stack work) =
      [⟨w,.run (.evaluate c kont) stack,work.bump 0 0 0 0⟩] := by
    exact NeedLocalSteps.step_local _ _ rfl (by simp [install,dispatch,ok])
  change NeedLocalSteps.advance _ _ ++ [] = _
  rw [NeedLocalSteps.advance,move]
  rfl

def proceed (api : API H O F U m) (resolve : Resolver H O E m) (fuel : ℕ)
    (ss : List (NeedMachine H O E F U m)) :=
  NeedLocalSteps.runFrontier (extension api) fuel
    (NeedLocalSteps.runFrontier (install api resolve) 1 ss)

open Mettapedia.GSLT.Distinction.FrontierOccurrences

theorem returns (ok : resolve op (subst σ arg) = some c)
    {xs : List (Tm H m)} {cost : ℕ} (input : Produces api c xs cost)
    (vs : Fin v → RuntimeValue H O E m) (cs : Fin k → CellId)
    (w : NeedWorld H O E F U m) (bound : SlotBound w) (kont : Kont H O E m) (work : Work)
    (valid : (EffectOccurrences.book (fun _ : E => true)).Valid
      [waitingAt op arg σ vs cs w kont [] work]) :
    ∃ cut, ∀ n ≥ cut,
      let paused := [waitingAt op arg σ vs cs w kont [] work]
      let out := proceed api resolve n paused
      out.all isHalted = true ∧
        out.map haltedOutcome = xs.map (fun x => some (finish (result x) kont)) ∧
        (EffectOccurrences.visible (fun _ => true) out).card =
          (EffectOccurrences.visible (fun _ => true) paused).card + cost := by
  let turn := EffectOccurrences.stage (fun _ => true) (install api resolve)
  have before := Ledger.resume_valid [turn] valid
  rw [show [turn] = List.replicate 1 turn from rfl,EffectOccurrences.resume_eq,
    select api ok] at before
  obtain ⟨cut,h⟩ := (input.settles_at w bound (work.bump 0 0 0 0) kont).large_enough before
  refine ⟨cut,fun n le => ?_⟩
  dsimp only [proceed]
  rw [select api ok, ← NeedLocalSteps.ordered_run]
  exact h n le

def atFlag (p : Closure Bool Bool Bool 0) : Resolver Bool Bool Bool 0 :=
  fun op _ => if op then some p else none

def branches : Closure Bool Bool Bool 0 :=
  ⟨0,0,0,.choose (.returnValue (.native (.head true))) (.returnValue (.native (.head false))),
    Fin.elim0,Fin.elim0,Fin.elim0⟩

def launch (op : Bool) : NeedMachine Bool Bool Bool Empty Empty 0 :=
  waitingAt op (.head true) (n := 0) (v := 0) (k := 0) Fin.elim0 Fin.elim0 Fin.elim0
    ⟨0,[],.empty,.empty,0,0⟩ .done [] {}

def test (op : Bool) :=
  proceed (fun _ x => .value x) (atFlag branches) 16 [launch op]

theorem test_results : (test true).map haltedOutcome =
      [some (result (.head true)),some (result (.head false))] ∧
    (test false).map haltedOutcome = [some (result (.head true))] := by
  constructor <;> rfl

theorem test_complete : (test true).all isHalted = true ∧ (test false).all isHalted = true := by
  decide +kernel

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedDispatch
