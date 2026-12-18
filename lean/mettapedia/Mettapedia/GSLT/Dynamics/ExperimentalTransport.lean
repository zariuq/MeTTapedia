module

public import Mettapedia.GSLT.Dynamics.ResumptionAlgebra
public import Mettapedia.ProbabilityTheory.FiniteLumpability

/-!
# State transport for adaptive experiments

A world supplies a joint distribution on successor and observation for
each action. The same program can stop at different depths according to
its observations. The converse needs access to the projected final state;
agreement on visible transcripts alone is weaker.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ExperimentalTransport
open Mettapedia.InformationTheory ResumptionAlgebra
open Mettapedia.ProbabilityTheory.FiniteLumpability

abbrev Client (A O X : Type) := Computation A (fun _ => O) X

variable {S C O A X Y : Type}
  [Fintype S] [Fintype C] [Fintype O] [Fintype X] [Fintype Y]
  [DecidableEq S] [DecidableEq C] [DecidableEq O] [DecidableEq X] [DecidableEq Y]

abbrev World (A S O : Type) [Fintype S] [Fintype O] := A → S → Prob (S × O)

def play (W : World A S O) : Client A O X → S → Prob (S × X) :=
  fold (fun x s => Prob.dirac (s,x))
    (fun a k s => Prob.bind (W a s) fun t => k t.2 t.1)

theorem one (W : World A S O) (a : A) (s : S) :
    play W (perform a (fun o => ResumptionAlgebra.pure o)) s = W a s :=
  Prob.bind_dirac_right _

omit [DecidableEq O] in
theorem sequencing (W : World A S O) (p : Client A O X) (k : X → Client A O Y) (s : S) :
    play W (ResumptionAlgebra.bind p k) s =
      Prob.bind (play W p s) (fun t => play W (k t.2) t.1) := by
  induction p generalizing s with
  | mk node rest ih =>
    cases node with
    | inl x =>
      have empty : rest = PEmpty.elim := by funext i; exact i.elim
      subst rest
      exact (Prob.bind_dirac (s,x) (fun t => play W (k t.2) t.1)).symm
    | inr a =>
      change Prob.bind (W a s) (fun t => play W (ResumptionAlgebra.bind (rest t.2) k) t.1) =
        Prob.bind (Prob.bind (W a s) (fun t => play W (rest t.2) t.1)) _
      rw [Prob.bind_assoc]
      simp_rw [ih]

def project (q : S → C) (z : S × X) := (q z.1, z.2)

variable (q : S → C) (W : World A S O) (V : World A C O)

def Compatible : Prop := ∀ a s, Prob.coarsen (W a s) (project q) = V a (q s)

theorem transport (rows : Compatible q W V) (p : Client A O X) (s : S) :
    Prob.coarsen (play W p s) (project q) = play V p (q s) := by
  induction p generalizing s with
  | mk node k ih =>
    cases node with
    | inl x => exact Prob.coarsen_dirac (s,x) _
    | inr a =>
      change Prob.coarsen (Prob.bind (W a s) (fun t => play W (k t.2) t.1)) _ =
        Prob.bind (V a (q s)) (fun t => play V (k t.2) t.1)
      rw [← rows a s]
      exact coarsen_bind_of_rows (project q) (project q) _ _
        (fun t => ih t.2 t.1) _

theorem adaptive_iff : Compatible q W V ↔
    ∀ (p : Client A O O) s,
      Prob.coarsen (play W p s) (project q) = play V p (q s) := by
  refine ⟨transport q W V, fun all a s => ?_⟩
  have check := all (perform a (fun o => ResumptionAlgebra.pure o)) s
  rwa [one,one] at check

omit [DecidableEq O] in
theorem cut {R : Type} [Fintype R] [DecidableEq R]
    (step : R → View A (fun _ => O) X R) (n m : ℕ) (s : S) (r : R) :
    play W (ResumptionAlgebra.unfold step (n+m) r) s =
      Prob.bind (play W (ResumptionAlgebra.unfold step n r) s)
        (fun t => play W (resume step m t.2) t.1) := by
  rw [unfold_add, sequencing]

/-- A compressed initial belief must keep the correlation between the
response (including a pending control) and its own successor state. -/
theorem through_prior (rows : Compatible q W V) (p : Client A O X) (prior : Prob S) :
    Prob.coarsen (Prob.bind prior (play W p)) (project q) =
      Prob.bind (Prob.coarsen prior q) (play V p) :=
  coarsen_bind_of_rows _ _ _ _ (transport q W V rows p) prior

section Controls

def tagged (respond : Bool → Bool → Bool) : World Bool Bool Bool :=
  fun a s => Prob.dirac (s, respond a s)

theorem public_bit :
    Compatible (fun _ : Bool => false) (tagged fun a _ => a) (tagged fun a _ => a) := by
  intro a s
  exact Prob.coarsen_dirac (s,a) _

theorem private_bit :
    ¬ Compatible (fun _ : Bool => false) (tagged fun _ s => s) (tagged fun _ s => s) := by
  intro h
  have wrong := h true true
  rw [tagged, tagged, Prob.coarsen_dirac] at wrong
  have e := congrArg (fun p : Prob (Bool × Bool) => p.val (false,true)) wrong
  simp [project] at e

end Controls

section Fork

/-- Two independently randomized tests run on copies of the *same*
latent state. The outer distribution is averaged only after copying. -/
def together (μ : Prob S) (f g : S → ℝ) : ℝ := ∑ s, μ.val s * (f s * g s)

def alone (μ : Prob S) (f : S → ℝ) : ℝ := ∑ s, μ.val s * f s

omit [DecidableEq S] in
theorem fork_gap (μ : Prob S) (f : S → ℝ) :
    together μ f f - alone μ f ^ 2 = ∑ s, μ.val s * (f s - alone μ f)^2 := by
  let m := alone μ f
  calc
    _ = together μ f f - 2*m*alone μ f + m^2 * (∑ s, μ.val s) := by
      rw [μ.property.2]; unfold m; ring
    _ = _ := by
      unfold together alone
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold m alone
      ring

omit [DecidableEq S] in
theorem fork_iff (μ : Prob S) (f : S → ℝ) :
    together μ f f = alone μ f ^ 2 ↔ ∀ s, 0 < μ.val s → f s = alone μ f := by
  rw [← sub_eq_zero, fork_gap]
  constructor
  · intro zero s hs
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (μ.property.1 i) (sq_nonneg (f i - alone μ f)))).mp
      zero s (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hs.ne'))
  · intro eq
    apply Finset.sum_eq_zero
    intro i _
    rcases (μ.property.1 i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [eq i h, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]

end Fork

end Mettapedia.GSLT.Dynamics.ExperimentalTransport
