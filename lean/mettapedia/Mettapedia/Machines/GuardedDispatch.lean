module

public import Mettapedia.Machines.SharedPrefix

/-!
# Interruptible regions of a running machine

A permit can change as a result of a transition of the very machine
being observed. The transition is atomic. Its output remains part of
the history even when the next transition must not be attempted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardedDispatch

open MachineCore SharedPrefix

variable {T E : Type} (M : MachineCore T) (allow : M.State → Bool)

abbrev guarded : MachineCore T where
  State := M.State
  load := M.load
  step s := if allow s then M.step s else none

theorem step (s : M.State) :
    (guarded M allow).step s = if allow s then M.step s else none := rfl

/-- Apply the observer only *after* taking the maximal permitted
prefix. Two transitions can look the same and have different guards. -/
theorem exact_history (note : M.State → M.State → E) (n : ℕ) (s : M.State) :
    history (guarded M allow) note n s =
      ((history M Prod.mk n s).takeWhile fun pair => allow pair.1).map
        (fun pair => note pair.1 pair.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : M.step s with
    | none => simp [history,h]
    | some t => cases live : allow s <;> simp [history,h,live,ih]

/-- At the actual charged count the original machine has exactly
the retained state and no extra debit. -/
theorem debit (n : ℕ) (s : M.State) :
    M.runSlice ((guarded M allow).runSlice n s).2 s =
      (guarded M allow).runSlice n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases live : allow s with
    | false => simp [runSlice,live]
    | true =>
      cases h : M.step s with
      | none => simp [runSlice,live,h]
      | some t => simp only [runSlice,live,h,ite_true,ih]

/-- Further visits after losing permission perform no work, even
if the unguarded machine is productive. -/
theorem refuse {s : M.State} (denied : allow s = false) (n : ℕ) :
    (guarded M allow).runSlice n s = (s,0) :=
  runSlice_of_final _ _ (by simp [denied]) _

/-- Yielding between transitions neither drops nor repeats events.
They include silent steps if those are charged to the observer. -/
theorem split_visits (note : M.State → M.State → E) (i j : ℕ) (s : M.State) :
    let G := guarded M allow
    history G note (i+j) s = history G note i s ++ history G note j (G.runSlice i s).1 ∧
    G.runSlice (i+j) s =
      ((G.runSlice j (G.runSlice i s).1).1,(G.runSlice i s).2 + (G.runSlice j (G.runSlice i s).1).2) :=
  ⟨SharedPrefix.append ..,runSlice_add ..⟩

/-- Checking once is safe for the residual-and-count observer exactly
when every allowed transition ending at a state that can take another
step preserves permission. A terminal successor need not preserve it.
Two consecutive transitions already suffice to detect a violation. -/
theorem once_iff :
    (∀ s : M.State, allow s = true → ∀ n, (guarded M allow).runSlice n s = M.runSlice n s) ↔
      ∀ s t u : M.State, allow s = true → M.step s = some t → M.step t = some u →
        allow t = true := by
  constructor
  · intro once s t u live first second
    have two := congrArg Prod.snd (once s live 2)
    cases h : allow t with
    | true => rfl
    | false => simp [runSlice,live,h,first,second] at two
  intro stable s live n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases first : M.step s with
    | none => simp [runSlice,live,first]
    | some t =>
      simp only [runSlice,live,ite_true,first]
      cases second : M.step t with
      | none =>
        have halt : (guarded M allow).step t = none := by simp [second]
        rw [runSlice_of_final _ _ second,runSlice_of_final _ _ halt]
      | some u => rw [ih t (stable s t u live first second)]

/-- Dispatch counts and semantic debits need not agree. Even a
noncommutative account records the same ordered charges as the
original machine restricted to the steps actually taken. -/
theorem charges {Cost : Type*} [AddMonoid Cost] (price : M.State → Cost)
    (n : ℕ) (s : M.State) :
    (guarded M allow).sliceCost price n s =
      M.sliceCost price ((guarded M allow).runSlice n s).2 s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases pass : allow s with
    | false => simp [sliceCost_succ,runSlice,pass]
    | true =>
      cases step : M.step s with
      | none => simp [sliceCost_succ,runSlice,pass,step]
      | some t => simp [sliceCost_succ,runSlice,pass,step,ih]

/-- Can visits which require individual admission of every instruction
supply every dispatch prefix? This is a question about atomic admission,
not about the total purse of a whole run. -/
theorem all_visits_iff :
    (∀ n (s : M.State), (guarded M allow).runSlice n s = M.runSlice n s) ↔
      ∀ s t, M.step s = some t → allow s = true := by
  constructor
  · intro every s t action
    have one := congrArg Prod.snd (every 1 s)
    cases h : allow s with
    | true => rfl
    | false => simp [runSlice,h,action] at one
  intro allowed n s
  cases h : M.step s with
  | none => simp [runSlice_of_final M _ h, runSlice_of_final (guarded M allow) s (by simp [h])]
  | some t =>
    exact (once_iff M allow).mpr (fun x y z _ _ later => allowed y z later)
      s (allowed s t h) n

theorem ceiling_iff (price : M.State → ℕ) (ceiling : ℕ) :
    (∀ n (s : M.State), (guarded M (fun x => decide (price x ≤ ceiling))).runSlice n s =
        M.runSlice n s) ↔
      ∀ s t, M.step s = some t → price s ≤ ceiling := by
  rw [all_visits_iff]
  simp

end Mettapedia.Machines.GuardedDispatch
