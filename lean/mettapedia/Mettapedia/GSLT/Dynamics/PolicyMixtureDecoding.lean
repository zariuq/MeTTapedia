module

public import Mettapedia.GSLT.Dynamics.PolicyMixture
public import Mathlib.Data.Nat.Sqrt

/-!
# Recovering a policy mixture without searching the input space

Two distinct first-column labels, their co-occurrence count, the
total mass and the size of the policy menu fix all parameters.
These formulae are for exact occurrence counts, not noisy estimates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.PolicyMixture.Decoding

open Multiset

variable {α : Type} [DecidableEq α]

/-- A raw arithmetic candidate; off-model zero denominators are not
evidence of a zero count. The checked interface below verifies the input. -/
def renewalMass (total left right cross : ℕ) :=
  (cross * total^2) / (left * right)

def inputSize (menu shared fresh : ℕ) :=
  (shared + Nat.sqrt (shared^2 + 4*menu*fresh)) / (2*menu)

structure Candidate where
  size : ℕ
  shares : ℕ
  renewals : ℕ
  deriving DecidableEq, Repr

def calculate (menu total left right cross : ℕ) : Candidate :=
  let fresh := renewalMass total left right cross
  let shared := total - fresh
  let size := inputSize menu shared fresh
  ⟨size,shared / size,fresh / size^2⟩

def infer (menu : ℕ) (rows : Multiset (α × α)) (x y : α) : Candidate :=
  let col := rows.map Prod.fst
  calculate menu rows.card (col.count x) (col.count y) (rows.count (x,y))

def multiplicity (rows : Multiset (α × α)) (size : ℕ) (a : α) :=
  ((rows.map Prod.fst).count a * size) / rows.card

theorem size_exact {s r n : ℕ} (live : 0 < s+r) :
    inputSize (s+r) (s*n) (r*n^2) = n := by
  have square : (s*n)^2 + 4*(s+r)*(r*n^2) = ((s+2*r)*n)*((s+2*r)*n) := by ring
  rw [inputSize,square,Nat.sqrt_eq]
  exact Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by decide) live) (by ring)

theorem mass_exact {s r n a b : ℕ} (live : 0 < s+r) (mn : 0 < n)
    (ma : 0 < a) (mb : 0 < b) :
    renewalMass (s*n+r*n^2) ((s+r*n)*a) ((s+r*n)*b) (r*(a*b)) = r*n^2 := by
  have positive : 0 < s + r*n := by
    by_cases zero : s = 0
    · rw [zero,zero_add] at live ⊢
      exact Nat.mul_pos live mn
    omega
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (Nat.mul_pos positive ma) (Nat.mul_pos positive mb))
  ring

theorem calculate_exact {s r n a b : ℕ} (live : 0 < s+r) (mn : 0 < n)
    (ma : 0 < a) (mb : 0 < b) :
    calculate (s+r) (s*n+r*n^2) ((s+r*n)*a) ((s+r*n)*b) (r*(a*b)) = ⟨n,s,r⟩ := by
  simp only [calculate,mass_exact live mn ma mb,Nat.add_sub_cancel,size_exact live,
    Nat.mul_div_cancel _ mn,Nat.mul_div_cancel _ (Nat.pow_pos mn)]

variable {b : Multiset α} {x y : α} {s r : ℕ}

theorem menu_exact (live : 0 < s+r) (hx : x ∈ b) (hy : y ∈ b) (ne : x ≠ y) :
    infer (s+r) (pairs s r b) x y = ⟨b.card,s,r⟩ := by
  rw [infer,total,marginal,count_nsmul,count_nsmul,outside _ _ _ ne]
  exact calculate_exact live (Diverse.size ⟨_,hx,_,hy,ne⟩) (count_pos.mpr hx) (count_pos.mpr hy)

theorem count_exact (live : 0 < s+r) (nonempty : 0 < b.card) (a : α) :
    multiplicity (pairs s r b) b.card a = b.count a := by
  have size := congrArg Multiset.card (marginal s r b)
  rw [card_map,card_nsmul] at size
  rw [multiplicity,marginal,count_nsmul,size]
  exact Nat.div_eq_of_eq_mul_left (Nat.mul_pos (rate_pos live nonempty) nonempty) (by ring)

def operand (rows : Multiset (α × α)) (size : ℕ) :=
  (rows.map Prod.fst).dedup.bind fun a => replicate (multiplicity rows size a) a

theorem counted (m : Multiset α) (f : α → ℕ) (x : α) :
    (m.bind fun t => replicate (f t) t).count x = m.count x * f x := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y ys ih =>
    rw [cons_bind,count_add,count_replicate,ih,count_cons]
    by_cases same : y = x
    · subst y; simp [add_mul,add_comm]
    simp [same,Ne.symm same]

theorem operand_exact (live : 0 < s+r) (nonempty : 0 < b.card) :
    operand (pairs s r b) b.card = b := by
  apply Multiset.ext.mpr
  intro a
  rw [operand,counted,count_exact live nonempty,count_dedup,marginal]
  by_cases mem : a ∈ b
  · rw [ite_eq_left (mem_nsmul.mpr ⟨(rate_pos live nonempty).ne',mem⟩),one_mul]
  rw [count_eq_zero.mpr mem,mul_zero]

def validate (menu : ℕ) (rows : Multiset (α × α)) (x y : α) (c : Candidate) (data : Multiset α) :=
  x ≠ y ∧ x ∈ data ∧ y ∈ data ∧ 0 < menu ∧ c.size = data.card ∧
    c.shares + c.renewals = menu ∧ pairs c.shares c.renewals data = rows

instance decidableValidation (menu : ℕ) (rows : Multiset (α × α)) (x y : α)
    (c : Candidate) (data : Multiset α) : Decidable (validate menu rows x y c data) := by
  unfold validate
  infer_instance

def certify (menu : ℕ) (rows : Multiset (α × α)) (x y : α) : Option (Candidate × Multiset α) :=
  let c := infer menu rows x y
  let data := operand rows c.size
  if validate menu rows x y c data then some (c,data) else none

theorem certify_iff (menu : ℕ) (rows : Multiset (α × α)) (x y : α)
    (c : Candidate) (data : Multiset α) :
    certify menu rows x y = some (c,data) ↔ validate menu rows x y c data := by
  constructor
  · intro h
    unfold certify at h
    dsimp only at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      assumption
    contradiction
  rintro ⟨ne,hx,hy,live,card,menuEq,rfl⟩
  subst menu
  have two : Diverse data := ⟨_,hx,_,hy,ne⟩
  have guess : infer (c.shares+c.renewals) (pairs c.shares c.renewals data) x y = c := by
    rw [menu_exact live hx hy ne,← card]
  simp [certify,guess,operand_exact live two.size,validate,ne,hx,hy,live,card]

theorem recovers (live : 0 < s+r) (hx : x ∈ b) (hy : y ∈ b) (ne : x ≠ y) :
    certify (s+r) (pairs s r b) x y = some (⟨b.card,s,r⟩,b) :=
  (certify_iff ..).mpr ⟨ne,hx,hy,live,rfl,rfl,rfl⟩

theorem repeated_label (menu : ℕ) (rows : Multiset (α × α)) (x : α) :
    certify menu rows x x = none := by simp [certify,validate]

theorem not_a_mixture (menu : ℕ) (ne : x ≠ y) :
    certify menu {(x,y)} x y = none := by
  cases h : certify menu {(x,y)} x y with
  | none => rfl
  | some pair =>
    obtain ⟨p,data⟩ := pair
    obtain ⟨_,hx,hy,live,_,rfl,eq⟩ := (certify_iff ..).mp h
    have haveY : y ∈ (pairs p.shares p.renewals data).map Prod.fst := by
      rw [marginal]
      exact mem_nsmul.mpr ⟨(rate_pos live (Diverse.size ⟨_,hx,_,hy,ne⟩)).ne',hy⟩
    rw [eq,map_singleton,mem_singleton] at haveY
    exact (ne haveY.symm).elim

end Mettapedia.GSLT.Dynamics.PolicyMixture.Decoding
