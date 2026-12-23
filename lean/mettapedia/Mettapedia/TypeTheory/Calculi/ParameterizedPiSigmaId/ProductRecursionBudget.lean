module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursion

/-!
# Bounded evaluation of computed indices

Charge one visit per executed term node. This counts branch bodies
when used, not when read, and is distinct from the size of the
expression after replacing a reference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion

abbrev Meter := StateT Nat Option

namespace Meter

variable {A B : Type}

def Exact (c : Meter A) (a : A) (n : Nat) :=
  ∀ t, c.run t = if n ≤ t then some (a,t-n) else none

def tick : Meter Unit
  | 0 => none
  | n+1 => some ((),n)

theorem exact_pure (a : A) : Exact (pure a) a 0 := by
  intro t
  rw [ite_eq_left (Nat.zero_le t),Nat.sub_zero]
  rfl

theorem exact_tick : Exact tick () 1 := by
  intro t
  cases t <;> rfl

theorem Exact.bind {c : Meter A} {a : A} {n m : Nat} {f : A → Meter B} {b : B}
    (h : Exact c a n) (k : Exact (f a) b m) :
    Exact (c >>= f) b (n+m) := by
  intro t
  change (Option.bind (c.run t) (fun x => (f x.1).run x.2)) = _
  rw [h]
  split
  · rw [Option.bind_some,k]
    split <;> split <;> first | rfl | omega | simp only [Nat.sub_sub]
  · rw [ite_eq_right (by omega : ¬ n+m ≤ t)]
    rfl

def Settles (c : Meter A) (a : A) := ∃ n, Exact c a n

theorem Settles.pure (a : A) : Settles (pure a) a := ⟨0,exact_pure _⟩

theorem Settles.bind {c : Meter A} {a : A} {f : A → Meter B} {b : B}
    (h : Settles c a) (k : Settles (f a) b) : Settles (c >>= f) b := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,v⟩ := k
  exact ⟨_,u.bind v⟩

theorem Settles.visit {c : Meter A} {a : A} (h : Settles c a) :
    Settles (tick >>= fun _ => c) a := by
  obtain ⟨_,hc⟩ := h
  exact ⟨_,exact_tick.bind hc⟩

theorem Settles.result {c : Meter A} {a b : A} {fuel rem : Nat}
    (h : Settles c a) (ran : c.run fuel = some (b,rem)) : b = a ∧ rem ≤ fuel := by
  obtain ⟨cost,spec⟩ := h
  rw [spec] at ran
  split at ran
  · cases ran; exact ⟨rfl,Nat.sub_le ..⟩
  · contradiction

/-- Consume the first step before descending on the remaining
count. Even an enormous proposed count cannot force iteration
past the available visits. -/
def loop (f : Nat → A → Meter A) : Nat → Nat → A → Meter A
  | 0,_,x => pure x
  | k+1,i,x => do
    let y ← f i x
    loop f k (i+1) y

theorem loop_exact {g : Nat → A → A} {f : Nat → A → Meter A}
    (ok : ∀ i x, Settles (f i x) (g i x)) (a : A) (n i : Nat) :
    Settles (loop f n i (Nat.rec (motive := fun _ => A) a g i))
      (Nat.rec (motive := fun _ => A) a g (i+n)) := by
  induction n generalizing i with
  | zero => exact Settles.pure _
  | succ n ih =>
    rw [loop,show i+(n+1)=i+1+n by omega]
    exact (ok i _).bind (ih (i+1))

theorem start {g : Nat → A → A} {f : Nat → A → Meter A}
    (ok : ∀ i x, Settles (f i x) (g i x)) (a : A) (n : Nat) :
    Settles (loop f n 0 a) (Nat.rec (motive := fun _ => A) a g n) := by
  have done := loop_exact ok a n 0
  rw [Nat.zero_add] at done
  exact done

end Meter

variable {n : Nat} {Γ : Scope n} {a : SortKey}

def run : {n : Nat} → {Γ : Scope n} → {a : SortKey} → Expr Γ a → Env Γ → Meter a.Value
  | _,Γ,.(Γ i),.var i,e => do Meter.tick; pure (e i)
  | _,_,_,.zero,_ => do Meter.tick; pure (0 : Nat)
  | _,_,_,.succ x,e => do Meter.tick; pure (Nat.succ (← run x e))
  | _,_,_,.pair x y,e => do Meter.tick; pure (← run x e,← run y e)
  | _,_,_,.left x,e => do Meter.tick; pure (← run x e).1
  | _,_,_,.right x,e => do Meter.tick; pure (← run x e).2
  | _,_,_,.bind x body,e => do Meter.tick; run body (extend e (← run x e))
  | _,_,_,.fold z step size,e => do
    Meter.tick
    let start ← run z e
    let count ← run size e
    Meter.loop (fun i r => run step (extend (extend (a := .number) e i) r)) count 0 start

open Meter (Settles)

theorem run_exact (x : Expr Γ a) (e : Env Γ) : Settles (run x e) (x.eval e) := by
  induction x with
  | var | zero => exact (Settles.pure _).visit
  | succ x h | left x h | right x h =>
    simp only [run,Expr.eval]
    apply Settles.visit
    apply (h e).bind
    exact Settles.pure _
  | pair x y h k =>
    rw [run,Expr.eval]
    apply Settles.visit
    apply (h e).bind
    apply (k e).bind
    exact Settles.pure _
  | bind x body h k =>
    rw [run,Expr.eval]
    exact ((h e).bind (k _)).visit
  | @fold k Γ a z step size start next arg =>
    rw [run,Expr.eval]
    apply Settles.visit
    apply (start e).bind
    apply (arg e).bind
    exact Meter.start
      (g := fun j r => step.eval (extend (extend (a := .number) e j) r))
      (f := fun j r => run step (extend (extend (a := .number) e j) r))
      (fun _ _ => next _) (z.eval e) (size.eval e)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion
