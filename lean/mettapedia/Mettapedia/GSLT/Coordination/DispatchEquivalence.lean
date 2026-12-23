module

public import Mettapedia.GSLT.Coordination.DispatchProgress

/-!
# What order can observe

Arrival and readiness orders depend only on timing and success. Local
reservation also uses the overlap test. This statement concerns the
selection of attempts. Their effects and admission remain separate.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Dispatch

universe u v
variable {A : Type u} {B : Type v} {a : ℕ → Job A} {b : ℕ → Job B}
  {p : Policy} {x : A → A → Prop} {y : B → B → Prop}

structure Equivalent (p : Policy) (a : ℕ → Job A) (b : ℕ → Job B)
    (x : A → A → Prop) (y : B → B → Prop) : Prop where
  starts : ∀ i, (a i).start = (b i).start
  replies : ∀ i, (a i).response = (b i).response
  overlap : p = .reserve → ∀ i j, x (a i).claim (a j).claim ↔ y (b i).claim (b j).claim

namespace Equivalent
variable (h : Equivalent p a b x y)
include h

theorem order : key p a = key p b := by
  funext i
  simp only [key, Job.bound, h.starts, h.replies]

theorem active (i t : ℕ) : (a i).Active t ↔ (b i).Active t := by
  simp only [Job.Active,Job.status,Job.bound,h.starts,h.replies]
  rfl

theorem ready (i t : ℕ) : (a i).Ready t ↔ (b i).Ready t := by
  simp only [Job.Ready,Job.status,Job.bound,h.starts,h.replies]
  rfl

theorem held (i j : ℕ) :
    holds p x (a i).claim (a j).claim ↔ holds p y (b i).claim (b j).claim := by
  cases p with
  | arrival | ready => rfl
  | reserve => exact h.overlap rfl _ _

theorem can (t : ℕ) (pool : Finset ℕ) (i : ℕ) :
    Can p a x t pool i ↔ Can p b y t pool i := by
  simp only [Can,h.active,h.ready,h.held,h.order]

theorem pick (t : ℕ) (pool : Finset ℕ) (i : ℕ) :
    Pick p a x t pool i ↔ Pick p b y t pool i := by
  simp only [Pick,h.can,h.order]

variable [DecidableRel x] [DecidableRel y]

theorem selected (t : ℕ) (pool : Finset ℕ) : next p a x t pool = next p b y t pool := by
  cases left : next p a x t pool with
  | none => exact ((pending_iff ..).mpr fun i hi => (pending_iff ..).mp left i ((h.can ..).mpr hi)).symm
  | some i => exact ((next_iff ..).mpr ((h.pick ..).mp ((next_iff ..).mp left))).symm

theorem queues (s : Stream a) (t : Stream b) (same : s.arrivals = t.arrivals) (n : ℕ) :
    s.pool p x n = t.pool p y n := by
  induction n with
  | zero => simp [Stream.pool,same]
  | succ n ih =>
    rw [Stream.pool,Stream.pool]
    simp only [h.selected,ih,same]
    congr 1
    ext i
    simp only [Finset.mem_filter,h.active]

theorem dispatch (s : Stream a) (t : Stream b) (same : s.arrivals = t.arrivals) :
    s.serve p x = t.serve p y := by
  funext n
  rw [Stream.serve,Stream.serve,h.queues s t same,h.selected]

end Equivalent
end Mettapedia.GSLT.Coordination.Dispatch
