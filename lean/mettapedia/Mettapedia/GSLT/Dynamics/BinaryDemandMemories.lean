module

public import Mettapedia.GSLT.Dynamics.IncrementalDemandIdentification
public import Mathlib.Tactic.Ring

/-!
# Minimal insertion memories for a two-value producer

The consumer sees the exact pair bag under an unknown policy. A
separate memory has to disambiguate the input and must update under
each insertion. No additive or cancellative form is assumed for that
memory. Minimality compares kernels, not storage costs.

The separating question is whether a pure population and one containing
the other value ever have the same memory. A single such equation
forces a linear invariant after a common extension. Zero weight on one
axis requires a different, noncancellative treatment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.DemandIdentification.Binary

open Multiset Mettapedia.GSLT.Scope Mettapedia.GSLT.Core.NonFactorization

universe w

abbrev Bag := Multiset Bool

variable {M : Type*} {view : Bag → M} {p q : Bag}

def pair (x : Bool) (a b : ℕ) : Bag :=
  replicate a x + replicate b (!x)

@[simp] theorem first (x : Bool) (a b : ℕ) : count x (pair x a b) = a := by
  cases x <;> simp [pair,count_replicate]

@[simp] theorem second (x : Bool) (a b : ℕ) : count (!x) (pair x a b) = b := by
  cases x <;> simp [pair,count_replicate]

theorem decomposition (x : Bool) (s : Bag) :
    pair x (count x s) (count (!x) s) = s := by
  apply Multiset.ext.mpr
  intro i
  have which : i = x ∨ i = !x := by cases x <;> cases i <;> decide
  rcases which with rfl|rfl <;> simp

theorem pure_of_zero {x : Bool} (h : count (!x) p = 0) : p = replicate (p.count x) x := by
  have e := decomposition x p
  rw [h,pair,replicate_zero,add_zero] at e
  exact e.symm

def Link (view : Bag → M) (x : Bool) (a b k : ℕ) : Prop :=
  view (replicate a x) = view (pair x b k)

variable {x : Bool} {a b k : ℕ}

/-- k copies of the input give one group of k opposite tokens per
opposite member. The added x tokens let us replace those groups by
the pure end of the equation. No cancellation in the memory is used. -/
theorem Link.clear (link : Link view x a b k) (updates : Updates view)
    (s : Bag) (spare : ℕ) :
    view (k • s + replicate (b * (s.count (!x) + spare)) x) =
    view (replicate (k * s.count x + b * spare + a * s.count (!x)) x) := by
  let r := s.count x
  let y := s.count (!x)
  have rewriteIn :
      k • s + replicate (b * (y+spare)) x =
      y • pair x b k + replicate (k*r + b*spare) x := by
    refine Multiset.ext.mpr fun i => ?_
    have which : i = x ∨ i = !x := by cases x <;> cases i <;> decide
    rcases which with left|right <;> subst i <;> cases x <;>
      simp [r,y,count_nsmul,count_replicate,pair] <;> ring
  have move := updates.add (updates.scale (Eq.symm link) y) (replicate (k*r + b*spare) x)
  rw [nsmul_replicate,← replicate_add,Nat.add_comm (y*a), Nat.mul_comm y] at move
  exact (congrArg view rewriteIn).trans move

theorem Link.constraint (link : Link view x a b k) (updates : Updates view)
    (enough : Identifies view) (eq : view p = view q) :
    k*p.count x + b*q.count (!x) + a*p.count (!x) =
      k*q.count x + b*p.count (!x) + a*q.count (!x) := by
  apply count_forced view enough x (updates x)
  have add := updates.add (updates.scale eq k) (replicate (b * (p.count (!x)+q.count (!x))) x)
  rw [link.clear updates p _,Nat.add_comm (p.count (!x)),link.clear updates q _] at add
  exact add

def balance (x : Bool) (a b k : ℕ) (s : Bag) : ℤ :=
  (k : ℤ) * s.count x + ((a : ℤ) - b) * s.count (!x)

theorem balance_iff :
    balance x a b k p = balance x a b k q ↔
      k*p.count x + b*q.count (!x) + a*p.count (!x) =
      k*q.count x + b*p.count (!x) + a*q.count (!x) := by
  rw [← Int.natCast_inj]
  simp only [Int.natCast_add,Int.natCast_mul,balance,sub_mul]
  omega

theorem balance_link (x : Bool) (a b k : ℕ) : Link (balance x a b k) x a b k := by
  apply balance_iff.mpr
  cases x <;> simp [count_replicate,pair] <;> ring

theorem balance_of_insert (x y : Bool) (a b k : ℕ) (s : Bag) :
    balance x a b k (insertOne y s) =
      balance x a b k s + if x = y then (k:ℤ) else (a:ℤ)-b := by
  cases x <;> cases y <;> simp [balance,insertOne] <;> ring

theorem balance_updates (x : Bool) (a b k : ℕ) : Updates (balance x a b k) :=
  fun y => ⟨fun z => z + if x = y then (k:ℤ) else (a:ℤ)-b,
    fun s => (balance_of_insert x y a b k s).symm⟩

theorem balance_valid (x : Bool) (positive : 0 < k) (changes : a ≠ b) :
    Identifies (balance x a b k) := by
  refine (identifies_iff _).mpr fun y n many same => ?_
  have nonzero : ((a:ℤ) - b) ≠ 0 := by omega
  have pos : k ≠ 0 := by omega
  have counted : n*n = n := by
    cases x <;> cases y <;> simp [balance,count_replicate,mul_eq_mul_left_iff,pos,nonzero] at same ⊢
      <;> exact_mod_cast same
  exact (identifies_iff _).mp card_identifies y n many
    (by rw [card_replicate, card_replicate,counted])

theorem balance_minimal (x : Bool) (positive : 0 < k) (changes : a ≠ b) :
    Minimal.{w,_} (balance x a b k) := by
  refine ⟨balance_valid x positive changes,balance_updates x a b k,?_⟩
  intro Z other ok upd coarse p q same
  have link : Link other x a b k := coarse _ _ (balance_link x a b k)
  exact balance_iff.mpr (link.constraint upd ok same)

/-- Store the priority count. Only in its absence does the second
coordinate record the other count. -/
def priority (x : Bool) (s : Bag) : ℕ × ℕ :=
  (count x s, if count x s = 0 then count (!x) s else 0)

def next (x y : Bool) (m : ℕ × ℕ) : ℕ × ℕ :=
  if x = y then (m.1+1,0) else (m.1,if m.1 = 0 then m.2+1 else 0)

theorem priority_updates (x : Bool) : Updates (priority x) := by
  intro y
  refine ⟨next x y,fun s => ?_⟩
  cases x <;> cases y <;> simp [priority,insertOne,next] <;> split <;> simp_all

theorem priority_valid (x : Bool) : Identifies (priority x) := by
  refine (identifies_iff _).mpr fun y n many same => ?_
  have counted : n*n = n := by
    cases x <;> cases y <;> simp [priority,count_replicate] at same <;> grind
  exact (identifies_iff _).mp card_identifies y n many
    (by rw [card_replicate, card_replicate,counted])

theorem Link.zero_weight (link : Link view x a a k) (updates : Updates view)
    (enough : Identifies view) (pos : 0 < k) : ConstantOnFibers view (priority x) := by
  intro l r eq
  have h := link.constraint updates enough eq
  have same : count x l = count x r := Nat.eq_of_mul_eq_mul_left pos (by omega)
  by_cases zero : count x r = 0
  · have all (s : Bag) (no : count x s = 0) : s = replicate (count (!x) s) (!x) :=
      pure_of_zero (by simpa using no)
    have leq := all l (same.trans zero)
    have req := all r zero
    have counts : count (!x) l = count (!x) r :=
      count_forced view enough (!x) (updates _) ((congrArg view leq).symm.trans
        (eq.trans (congrArg view req)))
    rw [counts,← req] at leq
    exact congrArg (priority x) leq
  · simp [priority,same,zero]

theorem priority_link (x : Bool) : Link (priority x) x 1 1 1 := by
  cases x <;> simp [Link,priority,pair]

theorem priority_minimal (x : Bool) : Minimal.{w,_} (priority x) := by
  refine ⟨priority_valid x,priority_updates x,?_⟩
  intro Z other ok upd coarse
  have link : Link other x 1 1 1 := coarse _ _ (priority_link x)
  exact link.zero_weight upd ok (by decide)

theorem no_link (ok : Identifies view) (upd : Updates view)
    (apart : ∀ x a b k, 0 < k → ¬ Link view x a b k) :
    ConstantOnFibers view uniformPart := by
  intro l r eq
  have preserve (x : Bool) (s t : Bag) (same : view s = view t)
      (zero : count (!x) s = 0) : s = t := by
    have left := pure_of_zero zero
    have right : count (!x) t = 0 := by
      by_contra! h
      exact apart x _ _ _ (Nat.pos_of_ne_zero h)
        ((congrArg view left).symm.trans (same.trans (congrArg view (decomposition x t).symm)))
    have ne := pure_of_zero right
    have counted : count x s = count x t :=
      count_forced view ok x (upd x) ((congrArg view left).symm.trans (same.trans (congrArg view ne)))
    rw [counted,← ne] at left
    exact left
  by_cases same : l = r
  · rw [same]
  funext x
  have absent (s : Bag) (h : count (!x) s ≠ 0) : uniformPart s x = none := by
    apply ite_eq_right
    intro e
    have other := eq_replicate_card.mp e (!x) (count_ne_zero.mp h)
    cases x <;> contradiction
  exact (absent l (fun z => same (preserve x _ _ eq z))).trans
    (absent r (fun z => same (preserve x _ _ eq.symm z).symm)).symm

/-- Three kinds of statistic isolated by the identification problem.
Different parameters can give the same kernel. -/
inductive Statistic : {A : Type} → (Bag → A) → Prop where
  | uniform : Statistic uniformPart
  | priority (x : Bool) : Statistic (Binary.priority x)
  | balance (x : Bool) (a b k : ℕ) (positive : 0 < k) (changes : a ≠ b) :
      Statistic (Binary.balance x a b k)

theorem Statistic.minimal {A : Type} {s : Bag → A} (valid : Statistic s) :
    Minimal.{w,_} s := by
  cases valid with
  | uniform => exact uniform_minimal
  | priority x => exact priority_minimal x
  | balance x _ _ _ pos diff => exact balance_minimal x pos diff

/-- Every sufficient updatable memory determines one of the three,
even when the memory was neither numeric nor cancellative. -/
theorem classified (ok : Identifies view) (upd : Updates view) :
    ∃ (A : Type) (s : Bag → A), Statistic s ∧ ConstantOnFibers view s := by
  by_cases collision : ∃ x a b k, 0 < k ∧ Link view x a b k
  · obtain ⟨x,a,b,k,pos,link⟩ := collision
    by_cases same : a = b
    · subst b
      exact ⟨_,_,.priority x,link.zero_weight upd ok pos⟩
    exact ⟨_,_,.balance x a b k pos same,fun _ _ h => balance_iff.mpr (link.constraint upd ok h)⟩
  · push Not at collision
    exact ⟨_,_,.uniform,no_link ok upd collision⟩

def Equivalent {A : Type*} (left : Bag → M) (right : Bag → A) :=
  ∀ s t, left s = left t ↔ right s = right t

theorem of_equivalent {A : Type} {s : Bag → A} (valid : Statistic s) (eq : Equivalent view s) :
    Minimal.{w,_} view := by
  have candidate : Minimal.{w,_} s := valid.minimal
  refine ⟨?_,?_,?_⟩
  · intro l r hl hr e
    exact candidate.1 l r hl hr ((eq l r).mp e)
  · intro x
    have : Nonempty M := ⟨view 0⟩
    apply (factors_iff_constantOnFibers_of_nonempty view _).mpr
    exact fun l r e => (eq _ _).mpr ((candidate.2.1 x).constant ((eq l r).mp e))
  · intro Z other ok upd coarse l r same
    have less : ConstantOnFibers s other := fun l r h => coarse l r ((eq l r).mpr h)
    exact (eq _ _).mpr (candidate.2.2 other ok upd less l r same)

theorem minimal_iff :
    Minimal.{0,_} view ↔ ∃ (A : Type) (s : Bag → A), Statistic s ∧ Equivalent view s := by
  constructor
  · intro best
    obtain ⟨A,s,valid,coarse⟩ := classified best.1 best.2.1
    have candidate : Minimal.{0,_} s := valid.minimal
    exact ⟨A,s,valid,fun l r => ⟨coarse l r,best.2.2 s candidate.1 candidate.2.1 coarse l r⟩⟩
  · rintro ⟨_,_,valid,eq⟩
    exact of_equivalent valid eq

end Mettapedia.GSLT.Dynamics.DemandIdentification.Binary
