module

public import Mettapedia.GSLT.Dynamics.BinaryDemandMemories

/-!
# Invariant reports and memories transported under renaming

Not seeing a name is stronger than knowing how to rename it.
For two values, transport restricts the minimal insertion memories
to three kernels. Requiring literal invariance forces cardinality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.DemandIdentification.Binary.Symmetry

open Multiset Mettapedia.GSLT.Scope Mettapedia.GSLT.Core.NonFactorization

variable {M : Type*} {view : Bag → M} {x : Bool} {a b k : ℕ}

def exchange (s : Bag) := s.map Bool.not

theorem swap_count (s : Bag) (x : Bool) : count x (exchange s) = count (!x) s := by
  have inj : Function.Injective Bool.not := fun u v h => by
    cases u <;> cases v <;> simp_all
  simpa only [exchange,Bool.not_not] using count_map_eq_count' Bool.not s inj (!x)

theorem size (s : Bag) (x : Bool) : card s = s.count x + s.count (!x) := by
  simpa [pair] using (congrArg card (decomposition x s)).symm

def margin (s : Bag) : ℤ := (s.count false : ℤ) - s.count true

theorem margin_exchange (s : Bag) : margin (exchange s) = -margin s := by
  simp [margin,swap_count]

theorem uniform_exchange (s : Bag) (x : Bool) :
    uniformPart (exchange s) x = uniformPart s (!x) := by
  have eq : ∀ t : Bag, ∀ i, uniformPart t i =
      if count i t = card t then some (card t) else none := by
    intro t i
    simp only [uniformPart,eq_replicate_card,count_eq_card]
    exact if_congr (forall_congr' (fun y => imp_congr_right (fun _ => eq_comm))) rfl rfl
  rw [eq,eq,swap_count,exchange,card_map]

section Anonymous

variable {X : Type} {v : Multiset X → M}

theorem homogenize (upd : ∀ i, Supports v (insertOne i)) (anon : ∀ i j, v {i} = v {j})
    (x : X) (s : Multiset X) : v s = v (replicate s.card x) := by
  have swap (i j : X) (rest : Multiset X) : v (i ::ₘ rest) = v (j ::ₘ rest) := by
    induction rest using Multiset.induction_on with
    | empty => exact anon i j
    | cons h t ih =>
      rw [cons_swap i,cons_swap j]
      exact (upd h).constant ih
  induction s using Multiset.induction_on with
  | empty => simp
  | cons h s ih =>
    rw [card_cons,replicate_succ]
    exact (swap h x s).trans ((upd x).constant ih)

theorem anonymous_iff (ok : Identifies v) (upd : ∀ i, Supports v (insertOne i)) (x : X) :
    (∀ i j, v {i} = v {j}) ↔ (∀ s t, v s = v t ↔ s.card = t.card) := by
  constructor
  · intro anon s t
    rw [homogenize upd anon x s,homogenize upd anon x t]
    exact (count_forced v ok x (upd x)).eq_iff
  · intro test i j
    exact (test _ _).mpr rfl

end Anonymous

theorem invariant_iff (ok : Identifies view) (upd : Updates view) :
    (∀ s, view (exchange s) = view s) ↔ Equivalent view card := by
  constructor
  · intro inv
    apply (anonymous_iff ok upd false).mp
    intro i j
    cases i <;> cases j <;> first | rfl | simpa [exchange] using inv {false} | simpa [exchange] using inv {true}
  · exact fun h s => (h _ _).mpr (card_map ..)

/-- Swap the one equation. The resulting constraint has only two
possible slopes, even without cancellation in the original memory. -/
theorem slope (link : Link view x a b k) (ok : Identifies view)
    (upd : Updates view) (swap : Supports view exchange) :
    (a:ℤ)-b = k ∨ (a:ℤ)-b = -(k:ℤ) := by
  have eq := balance_iff.mpr (link.constraint upd ok
    (swap.constant (show view (replicate a x) = view (pair x b k) from link)))
  have flipped : ((a:ℤ)-b)*a = (k:ℤ)*k + ((a:ℤ)-b)*b := by
    cases x <;> simpa [balance,swap_count,count_replicate,pair] using eq
  have zero : ((a:ℤ)-b-k)*((a:ℤ)-b+k) = 0 := by
    calc
      _ = ((a:ℤ)-b)*a - ((k:ℤ)*k + ((a:ℤ)-b)*b) := by ring
      _ = 0 := sub_eq_zero.mpr flipped
  rcases mul_eq_zero.mp zero with h|h <;> omega

theorem positive_balance (h : (a:ℤ)-b = k) (s : Bag) :
    balance x a b k s = (k:ℤ) * s.card := by
  rw [balance,h,size s x,Int.natCast_add,mul_add]

theorem negative_balance (h : (a:ℤ)-b = -(k:ℤ)) (s : Bag) :
    balance x a b k s = (k:ℤ) * (if x then -margin s else margin s) := by
  rw [balance,h]
  cases x <;> simp [margin] <;> ring

theorem margin_balance : Equivalent (balance false 0 1 1) margin := by
  intro l r
  simp [balance,margin,sub_eq_add_neg]

theorem three (ok : Identifies view) (upd : Updates view) (swap : Supports view exchange) :
    ConstantOnFibers view uniformPart ∨
    ConstantOnFibers view card ∨ ConstantOnFibers view margin := by
  by_cases collision : ∃ x a b k, 0 < k ∧ Link view x a b k
  · obtain ⟨x,a,b,k,pos,link⟩ := collision
    have nonzero : (k : ℤ) ≠ 0 := by omega
    have linear : ConstantOnFibers view (balance x a b k) :=
      fun _ _ h => balance_iff.mpr (link.constraint upd ok h)
    rcases slope link ok upd swap with positive|negative
    · right; left
      intro l r e
      have h := linear _ _ e
      rw [positive_balance positive,positive_balance positive] at h
      exact Int.ofNat_inj.mp (mul_left_cancel₀ nonzero h)
    · right; right
      intro l r e
      have h := linear _ _ e
      rw [negative_balance negative,negative_balance negative] at h
      have same := mul_left_cancel₀ nonzero h
      cases x <;> simpa using same
  push Not at collision
  exact .inl (no_link ok upd collision)

theorem margin_minimal : Minimal.{0,_} margin :=
  of_equivalent (.balance false 0 1 1 (by decide) (by decide))
    (fun p q => (margin_balance p q).symm)

theorem size_swap : Supports (card (α := Bool)) exchange :=
  ⟨id,fun s => (card_map Bool.not s).symm⟩

theorem margin_swap : Supports margin exchange :=
  ⟨Neg.neg,fun s => (margin_exchange s).symm⟩

theorem uniform_swap : Supports uniformPart exchange :=
  ⟨fun old x => old (!x),fun s => funext (fun x => (uniform_exchange s x).symm)⟩

/-- Compare only against memories that also support exchange. -/
def SymmetricMinimal (v : Bag → M) : Prop :=
  Identifies v ∧ Updates v ∧ Supports v exchange ∧
  ∀ {A : Type} (other : Bag → A), Identifies other → Updates other → Supports other exchange →
    ConstantOnFibers v other → ConstantOnFibers other v

theorem transfer {T : Type} {s : Bag → T} (small : Minimal.{0,_} s)
    (action : Supports s exchange) (eq : Equivalent view s) : SymmetricMinimal view := by
  have inherited : Minimal.{0,_} view := by
    obtain ⟨A,u,valid,pair⟩ := minimal_iff.mp small
    exact minimal_iff.mpr ⟨A,u,valid,fun l r => (eq l r).trans (pair l r)⟩
  refine ⟨inherited.1,inherited.2.1,?_,fun other ok upd _ => inherited.2.2 other ok upd⟩
  have : Nonempty M := ⟨view 0⟩
  apply (factors_iff_constantOnFibers_of_nonempty view _).mpr
  exact fun l r h => (eq _ _).mpr (action.constant ((eq l r).mp h))

theorem minimal_symmetric_iff :
    SymmetricMinimal view ↔
      Equivalent view uniformPart ∨ Equivalent view card ∨ Equivalent view margin := by
  constructor
  · rintro ⟨ok,upd,swap,small⟩
    have test {A : Type} (s : Bag → A) (valid : Minimal.{0,_} s)
        (act : Supports s exchange) (h : ConstantOnFibers view s) : Equivalent view s :=
      fun l r => ⟨h l r,small s valid.1 valid.2.1 act h l r⟩
    rcases three ok upd swap with h|h|h
    · exact .inl (test _ uniform_minimal uniform_swap h)
    · exact .inr (.inl (test _ (size_minimal false) size_swap h))
    · exact .inr (.inr (test _ margin_minimal margin_swap h))
  · rintro (eq|eq|eq)
    · exact transfer uniform_minimal uniform_swap eq
    · exact transfer (size_minimal false) size_swap eq
    · exact transfer margin_minimal margin_swap eq

theorem priority_fails (x : Bool) : ¬ Supports (priority x) exchange := by
  intro allowed
  have wrong := allowed.constant (show priority x (replicate 1 x) = priority x (pair x 1 1)
    from priority_link x)
  cases x <;> simp [priority,swap_count,pair] at wrong

theorem distinct :
    ¬ Equivalent (uniformPart (X := Bool)) card ∧
    ¬ Equivalent (uniformPart (X := Bool)) margin ∧
    ¬ Equivalent (card (α := Bool)) margin := by
  refine ⟨fun h => loses_size (fun s t => (h s t).mp),?_,?_⟩
  · intro test
    have wrong := (test {true,false} {true,true,false}).mp (by
      funext x; cases x <;> decide +kernel)
    exact (by decide : (0 : ℤ) ≠ -1) wrong
  · intro test
    have wrong := (test {false} {true}).mp rfl
    exact (by decide : (1 : ℤ) ≠ -1) wrong

theorem ratio_necessary {a' b' k' : ℕ}
    (h : ConstantOnFibers (balance x a b k) (balance x a' b' k')) :
    (k' : ℤ) * ((a:ℤ)-b) = k * ((a':ℤ)-b') := by
  have same := h _ _ (balance_link x a b k)
  have linear : (k':ℤ)*a = (k':ℤ)*b + ((a':ℤ)-b')*k := by
    cases x <;> simpa [balance,pair,count_replicate] using same
  rw [mul_sub,linear]
  ring

theorem infinitely_many (i j : ℕ)
    (same : Equivalent (balance false (i+1) 0 1) (balance false (j+1) 0 1)) :
    i = j := by
  have eq := ratio_necessary (fun s t => (same s t).mp)
  omega

theorem ratio_iff {a' b' k' : ℕ} (pos : 0 < k) (pos' : 0 < k') :
    Equivalent (balance x a b k) (balance x a' b' k') ↔
      (k':ℤ) * ((a:ℤ)-b) = k * ((a':ℤ)-b') := by
  refine ⟨fun h => ratio_necessary (fun s t => (h s t).mp),?_⟩
  intro ratio l r
  have linear (s : Bag) : (k':ℤ) * balance x a b k s = k * balance x a' b' k' s := by
    rw [balance,balance,mul_add,mul_add,← mul_assoc,← mul_assoc,ratio]
    ring
  constructor
  · intro h
    exact mul_left_cancel₀ (by omega : (k:ℤ) ≠ 0)
      ((linear l).symm.trans ((congrArg ((k':ℤ) * ·) h).trans (linear r)))
  · intro h
    exact mul_left_cancel₀ (by omega : (k':ℤ) ≠ 0)
      ((linear l).trans ((congrArg ((k:ℤ) * ·) h).trans (linear r).symm))

end Mettapedia.GSLT.Dynamics.DemandIdentification.Binary.Symmetry
