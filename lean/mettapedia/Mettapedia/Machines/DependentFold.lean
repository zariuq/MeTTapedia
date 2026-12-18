module

public import Mettapedia.TypeTheory.IndexedPolynomialInduction
public import Mettapedia.GSLT.Dynamics.ResumptionAlgebra
public import Mathlib.Data.Finset.Basic

/-!
# Demand in dependent induction

An induction method is a well-founded interaction with the hypotheses of
the constructor's recursive fields. The index of the reply is the actual
child, not a common erased type. Even infinitely branching shapes can be
handled from a finite set of observations. We retain request occurrences,
including repetitions, and separately derive the least sufficient access set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependentFold

open Mettapedia.TypeTheory
open IndexedPolynomial
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe a b c d e f g

section Protocol

variable {A : Type a} {B : A → Type b} {R : Type c} {K : Type d}

def record (reply : ∀ i, B i × List K) (q : Computation A B R) : R × List K :=
  fold (fun x => (x, [])) (fun op next =>
    let child := reply op
    let later := next child.1
    (later.1, child.2 ++ later.2)) q

def attempt (reply : ∀ i, Option (B i)) (q : Computation A B R) : Option R :=
  fold some (fun op next => (reply op).bind next) q

def total (reply : ∀ i, B i) (q : Computation A B R) : R :=
  fold id (fun op next => next (reply op)) q

theorem erase (reply : ∀ i, B i × List K) (q : Computation A B R) :
    (record reply q).1 = total (fun i => (reply i).1) q := by
  unfold record total
  exact fold_fusion _ _ _ Prod.fst (fun _ _ => rfl) q

theorem partial_iff (full : ∀ i, B i × List K) (part : ∀ i, Option (B i))
    (available : K → Prop)
    (hyp : ∀ i x, part i = some x ↔ x = (full i).1 ∧ ∀ k ∈ (full i).2, available k)
    (q : Computation A B R) (y : R) :
    attempt part q = some y ↔ y = (record full q).1 ∧ ∀ k ∈ (record full q).2, available k := by
  induction q with
  | mk shape next ih =>
    cases shape with
    | inl x =>
      have empty : next = PEmpty.elim := by funext t; exact t.elim
      subst next
      change some x = some y ↔ y = x ∧ ∀ k ∈ ([] : List K), available k
      simp [eq_comm]
    | inr i =>
      change (part i).bind (fun v => attempt part (next v)) = some y ↔
        y = (record full (next (full i).1)).1 ∧
        ∀ k ∈ (full i).2 ++ (record full (next (full i).1)).2, available k
      rw [Option.bind_eq_some_iff]
      simp only [hyp, ih, List.mem_append]
      constructor
      · rintro ⟨x, ⟨rfl, here⟩, eq, later⟩
        exact ⟨eq, fun k h => h.elim (here k) (later k)⟩
      · rintro ⟨eq, all⟩
        exact ⟨_, ⟨rfl, fun k h => all k (.inl h)⟩, eq, fun k h => all k (.inr h)⟩

end Protocol

variable {Base : Type a} {Index : Base → Type b}
  {P : IndexedPolynomial.{a,b,c,d} Base Index}
  {M : ∀ t i, Fix P t i → Type e} {K : Type f}

/-- A program for each constructor; it can choose its next request using
the value of any earlier induction hypothesis. -/
structure Methods (P : IndexedPolynomial.{a,b,c,d} Base Index)
    (M : ∀ t i, Fix P t i → Type e) (K : Type f) where
  label : ∀ t i (s : P.Shape t i), P.Position s → K
  body : ∀ t i (s : P.Shape t i) (children : ∀ p, Fix P t (P.next s p)),
    Computation (P.Position s) (fun p => M t (P.next s p) (children p))
      (M t i (.roll s children))

namespace Methods

variable (m : Methods P M K)

noncomputable def algebra : Algebra.Displayed (Algebra.initial P) M where
  act t i s children ih := total ih (m.body t i s children)

noncomputable def traced : ∀ t i (x : Fix P t i), M t i x × List K :=
  Fix.eliminate P (fun t i x => M t i x × List K)
    fun t i s children ih =>
      record (fun p => ((ih p).1, m.label t i s p :: (ih p).2)) (m.body t i s children)

noncomputable def run (allowed : K → Bool) : ∀ t i (x : Fix P t i), Option (M t i x) :=
  Fix.eliminate P (fun t i x => Option (M t i x))
    fun t i s children ih =>
      attempt (fun p => if allowed (m.label t i s p) then ih p else none)
        (m.body t i s children)

/-- Recording the actual child calls produces a section of the original
dependent algebra, so the resulting evidence is determined independently
by the constructor equations. -/
noncomputable def recording : m.algebra.Section where
  toFun t i x := (m.traced t i x).1
  commutes := by
    intro t i s children
    exact erase (fun p => ((m.traced t _ (children p)).1,
      m.label t i s p :: (m.traced t _ (children p)).2)) (m.body t i s children)

theorem erasure (t : Base) (i : Index t) (x : Fix P t i) :
    (m.traced t i x).1 = m.algebra.initialSection.toFun t i x :=
  m.algebra.initialSection_unique m.recording t i x

/-- Missing permissions can block an attempted evaluation but cannot
produce an incorrect member of the result fibre. Conversely, success
requires every permission in this run's trace, not all potential calls. -/
theorem precise (allowed : K → Bool) (t : Base) (i : Index t) (x : Fix P t i)
    (y : M t i x) :
    m.run allowed t i x = some y ↔
      y = (m.traced t i x).1 ∧ ∀ k ∈ (m.traced t i x).2, allowed k = true := by
  induction x with
  | @roll i s children ih =>
    let full := fun p => ((m.traced t _ (children p)).1,
        m.label t i s p :: (m.traced t _ (children p)).2)
    let part := fun p => if allowed (m.label t i s p)
        then m.run allowed t _ (children p) else none
    refine partial_iff full part (fun k => allowed k = true) ?_ (m.body t i s children) y
    intro p answer
    cases h : allowed (m.label t i s p) <;>
      simp [full, part, ih, h]

theorem correctness (allowed : K → Bool) (t : Base) (i : Index t) (x : Fix P t i)
    (y : M t i x) :
    m.run allowed t i x = some y ↔
      y = m.algebra.initialSection.toFun t i x ∧
        ∀ k ∈ (m.traced t i x).2, allowed k = true := by
  rw [m.precise, m.erasure]

/-- Every initial value can be computed with finite access, even if a
constructor has infinitely many recursive positions. This is a minimum,
not just a sufficient overapproximation. -/
theorem least [DecidableEq K] (t : Base) (i : Index t) (x : Fix P t i) :
    ∃ support : Finset K, ∀ permitted : Finset K,
      (m.run (fun k => decide (k ∈ permitted)) t i x).isSome = true ↔ support ⊆ permitted := by
  refine ⟨(m.traced t i x).2.toFinset, fun permitted => ?_⟩
  rw [Option.isSome_iff_exists]
  simp only [m.precise, decide_eq_true_eq, Finset.subset_iff, List.mem_toFinset]
  exact ⟨fun ⟨_,_,all⟩ => all, fun all => ⟨_,rfl,all⟩⟩

/-- Equal answers do not license discarding a repeated request. -/
def once : Computation Unit (fun _ => Bool) Bool :=
  perform () fun x => pure x

def twice : Computation Unit (fun _ => Bool) Bool :=
  perform () fun x => perform () fun _ => pure x

theorem same_result_more_occurrences (v : Bool) :
    let oracle : Unit → Bool × List Unit := fun _ => (v,[()])
    record oracle once = (v, [()]) ∧ record oracle twice = (v, [(),()]) := by
  exact ⟨rfl,rfl⟩

end Methods

end Mettapedia.Machines.DependentFold
