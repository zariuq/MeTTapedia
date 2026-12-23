module

public import Mettapedia.Logic.TierZero.QMetagraph.Block

/-!
# Guarded feedback

A stream observation at time n can inspect recursive inputs strictly before
n. The diagonal of finite iterations is then a solution, independent of its
initial approximation. This sufficient condition is for productive streams.
Other meanings of cycles require their own admission conditions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph

abbrev Stream (A : Type) := Nat → A

/-- An operation cannot consult its own result at the current time. -/
def Guarded {A : Type} (f : Stream A → Stream A) : Prop :=
  ∀ n x y, (∀ k < n, x k = y k) → f x n = f y n

def diagonal {A : Type} (f : Stream A → Stream A) (seed : Stream A) : Stream A :=
  fun n => f^[n+1] seed n

namespace Guarded
variable {A : Type} {f : Stream A → Stream A}

theorem stable (h : Guarded f) (n : Nat) (x y : Stream A) (k : Nat) (lt : k < n) :
    f^[n] x k = f^[n] y k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h k _ _ (fun j hj => ih j (by omega))

theorem independent (h : Guarded f) (x y : Stream A) :
    diagonal f x = diagonal f y := by
  funext n
  exact h.stable (n+1) x y n (Nat.lt_succ_self _)

theorem settles (h : Guarded f) (x : Stream A) {k n : Nat} (lt : k < n) :
    f^[n] x k = diagonal f x k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n from lt)
  rw [Function.iterate_add_apply]
  exact h.stable (k+1) _ _ k (Nat.lt_succ_self _)

theorem fixed (h : Guarded f) (x : Stream A) : f (diagonal f x) = diagonal f x := by
  funext n
  change _ = f^[n+1] x n
  rw [Function.iterate_succ_apply']
  exact h n _ _ (fun i hi => (h.settles x hi).symm)

theorem unique (h : Guarded f) {x y : Stream A} (fx : f x = x) (fy : f y = y) :
    x = y := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact (congrFun fx n).symm.trans ((h n x y ih).trans (congrFun fy n))

theorem unique_solution (h : Guarded f) (seed : Stream A) : ∃! x, f x = x :=
  ⟨diagonal f seed, h.fixed seed, fun _ hx => h.unique hx (h.fixed seed)⟩

end Guarded

namespace Block
open Mettapedia.OSLF.Binding (Signature Ctx Var Term)
variable {S : Signature} {Γ L : Ctx S} {s : S.Srt} {V : S.Srt → Type}

/-- Simultaneous observations, one for each of the block's local ports. -/
abbrev Ports (V : S.Srt → Type) (L : Ctx S) := (t : S.Srt) → Var L t → V t

/-- The outer context is interpreted by the guest. The recursive ports
are supplied as one stream, including when their sorts differ. -/
abbrev Reader (V : S.Srt → Type) (Γ L : Ctx S) :=
  (t : S.Srt) → Term S (L ++ Γ) t → Stream (Ports V L) → Stream (V t)

def feedback (b : Block S Γ L s) (read : Reader V Γ L) (x : Stream (Ports V L)) :
    Stream (Ports V L) := fun n t i => read t (b.equations t i) x n

def observe (b : Block S Γ L s) (read : Reader V Γ L) (seed : Stream (Ports V L)) :
    Stream (V s) :=
  read s b.result (diagonal (b.feedback read) seed)

theorem guarded_of_bodies (b : Block S Γ L s) (read : Reader V Γ L)
    (delay : ∀ t i n x y, (∀ k < n, x k = y k) →
      read t (b.equations t i) x n = read t (b.equations t i) y n) :
    Guarded (b.feedback read) := by
  intro n x y h
  funext t i
  exact delay t i n x y h

/-- All solutions have the same externally visible result. Existence
follows from Guarded.fixed given any seed of the observation type. -/
theorem observe_solution (b : Block S Γ L s) (read : Reader V Γ L)
    (h : Guarded (b.feedback read)) (seed x : Stream (Ports V L))
    (solves : b.feedback read x = x) :
    b.observe read seed = read s b.result x := by
  unfold observe
  rw [h.unique (h.fixed seed) solves]

end Block

/-- Closing references alone is insufficient. A feedback equation can
have no solution at all. -/
theorem negation_has_no_solution :
    ¬ ∃ x : Stream Bool, (fun n => !(x n)) = x := by
  rintro ⟨x,h⟩
  have eq : (!(x 0)) = x 0 := congrFun h 0
  cases e : x 0 <;> simp [e] at eq

end Mettapedia.Logic.TierZero.QMetagraph
