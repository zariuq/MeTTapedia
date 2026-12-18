module

public import Mathlib.Tactic.Ring
public import Mettapedia.GSLT.Dynamics.DemandIdentification

/-!
# Identifying a mixture of sharing and renewal from answer pairs

The menu and the operand are both bags. An occurrence of sharing
contributes one pair per operand occurrence. A renewal occurrence
contributes one pair per ordered pair of operand occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.PolicyMixture

open DemandAgreement DemandIdentification Multiset

variable {α : Type}

def pairs (s r : ℕ) (b : Multiset α) : Multiset (α × α) :=
  s • sharedPair b + r • resampledPair b

def rate (s r : ℕ) (b : Multiset α) := s + r * b.card

def Diverse (b : Multiset α) := ∃ x ∈ b, ∃ y ∈ b, x ≠ y

theorem marginal (s r : ℕ) (b : Multiset α) :
    (pairs s r b).map Prod.fst = rate s r b • b := by
  have copies (A B : Multiset α) :
      map Prod.fst (A.bind fun x => B.bind fun y => {(x,y)}) = B.card • A := by
    have row (x : α) : map Prod.fst (B.bind fun y => {(x,y)}) = B.card • {x} := by
      induction B using Multiset.induction_on with
      | empty => simp
      | cons y ys ih => rw [cons_bind,Multiset.map_add,map_singleton,ih,card_cons,succ_nsmul,add_comm]
    induction A using Multiset.induction_on with
    | empty => simp
    | cons x xs ih =>
      rw [cons_bind,Multiset.map_add,row,ih,← nsmul_add,singleton_add]
  rw [pairs,Multiset.map_add,map_nsmul,map_nsmul,sharedPair,resampledPair,copies,bind_singleton,map_map]
  rw [rate,Nat.mul_comm r,add_nsmul,mul_nsmul]
  simp

theorem total (s r : ℕ) (b : Multiset α) :
    (pairs s r b).card = s * b.card + r * b.card^2 := by
  rw [pairs,card_add,card_nsmul,card_nsmul,card_sharedPair,card_resampledPair]
  simp [pow_two]

theorem outside [DecidableEq α] (s r : ℕ) (b : Multiset α) {x y : α} (ne : x ≠ y) :
    (pairs s r b).count (x,y) = r * (b.count x * b.count y) := by
  have absent : (x,y) ∉ sharedPair b := by
    intro mem
    obtain ⟨z,_,e⟩ := mem_bind.mp mem
    obtain ⟨l,u⟩ := Prod.mk.inj (mem_singleton.mp e)
    exact ne (l.trans u.symm)
  rw [pairs,count_add,count_nsmul,count_nsmul,count_eq_zero.mpr absent,
    resampledPair,count_pair,mul_zero,zero_add]

variable {s r t q : ℕ} {b c : Multiset α}

theorem mix_marginal (same : pairs s r b = pairs t q c) :
    rate s r b • b = rate t q c • c := by
  rw [← marginal,← marginal,same]

theorem proportions [DecidableEq α] (same : pairs s r b = pairs t q c)
    (live : 0 < rate s r b) (x : α) : c.card * b.count x = b.card * c.count x := by
  have sizes := congrArg Multiset.card (mix_marginal same)
  rw [card_nsmul,card_nsmul] at sizes
  have number := congrArg (count x) (mix_marginal same)
  rw [count_nsmul,count_nsmul] at number
  apply Nat.eq_of_mul_eq_mul_left live
  calc
    _ = c.card * (rate s r b * b.count x) := by ring
    _ = c.card * (rate t q c * c.count x) := by rw [number]
    _ = rate t q c * c.card * c.count x := by ring
    _ = rate s r b * b.card * c.count x := by rw [sizes]
    _ = _ := by ring

/-- An off-diagonal entry determines the renewal mass. The remaining
mass consists precisely of the shared occurrences. -/
theorem masses (same : pairs s r b = pairs t q c)
    (live : 0 < rate s r b) (two : Diverse b) :
    s * b.card = t * c.card ∧ r * b.card^2 = q * c.card^2 := by
  classical
  obtain ⟨x,hx,y,hy,diff⟩ := two
  have outsideEq := congrArg (count (x,y)) same
  rw [outside _ _ _ diff,outside _ _ _ diff] at outsideEq
  have mass : r * b.card^2 = q * c.card^2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (count_pos.mpr hx) (count_pos.mpr hy))
    calc
      _ = b.card^2 * (r * (b.count x * b.count y)) := by ring
      _ = b.card^2 * (q * (c.count x * c.count y)) := by rw [outsideEq]
      _ = q * ((b.card * c.count x) * (b.card * c.count y)) := by ring
      _ = q * ((c.card * b.count x) * (c.card * b.count y)) := by
        rw [← proportions same live x,← proportions same live y]
      _ = _ := by ring
  have size := congrArg Multiset.card same
  rw [total,total,mass] at size
  exact ⟨Nat.add_right_cancel size,mass⟩

theorem rebuild [DecidableEq α] (nonempty : 0 < c.card)
    (scale : ∀ x, c.card * b.count x = b.card * c.count x)
    (shared : s * b.card = t * c.card) (fresh : r * b.card^2 = q * c.card^2) :
    pairs s r b = pairs t q c := by
  have one : s • b = t • c := by
    refine Multiset.ext.mpr fun x => ?_
    rw [count_nsmul,count_nsmul]
    apply Nat.eq_of_mul_eq_mul_left nonempty
    calc
      _ = s * (c.card * b.count x) := by ring
      _ = s * (b.card * c.count x) := by rw [scale]
      _ = t * c.card * c.count x := by rw [← Nat.mul_assoc,shared]
      _ = _ := by ring
  have diag := congrArg (Multiset.map (fun x => (x,x))) one
  rw [map_nsmul,map_nsmul] at diag
  unfold pairs sharedPair resampledPair
  rw [bind_singleton b (fun x => (x,x)),bind_singleton c (fun x => (x,x)),diag]
  apply congrArg
  apply Multiset.ext.mpr
  rintro ⟨x,y⟩
  rw [count_nsmul,count_nsmul,count_pair,count_pair]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) nonempty)
  calc
    _ = r * ((c.card * b.count x) * (c.card * b.count y)) := by ring
    _ = r * ((b.card * c.count x) * (b.card * c.count y)) := by rw [scale,scale]
    _ = r * b.card^2 * (c.count x * c.count y) := by ring
    _ = _ := by rw [fresh]; ring

theorem Diverse.size (h : Diverse b) : 0 < b.card := by
  obtain ⟨x,hx,_⟩ := h
  exact card_pos.mpr (fun zero => by rw [zero] at hx; exact notMem_zero x hx)

theorem rate_pos (active : 0 < s+r) (nonempty : 0 < b.card) : 0 < rate s r b := by
  unfold rate
  by_cases h : s = 0
  · rw [h,zero_add] at active ⊢
    exact Nat.mul_pos active nonempty
  omega

theorem reconstruction [DecidableEq α] (two : Diverse b) (active : 0 < s+r) :
    pairs s r b = pairs t q c ↔
      0 < c.card ∧ (∀ x, c.card * b.count x = b.card * c.count x) ∧
      s * b.card = t * c.card ∧ r * b.card^2 = q * c.card^2 := by
  refine ⟨fun h => ?_,fun ⟨nonempty,scale,h,k⟩ => rebuild nonempty scale h k⟩
  have live := rate_pos active two.size
  have eq := congrArg Multiset.card (mix_marginal h)
  rw [card_nsmul,card_nsmul] at eq
  have positive := Nat.mul_pos live two.size
  rw [eq] at positive
  exact ⟨(Nat.pos_of_mul_pos_left positive),proportions h live,masses h live two⟩

private theorem monotone_size {m n : ℕ} (size : 0 < m) (small : m < n)
    (s1 : s*m = t*n) (s2 : r*m^2 = q*n^2) (pos : 0 < s+r) : t+q < s+r := by
  have le : t ≤ s :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left t small.le).trans_eq s1.symm) size
  have smaller : m^2 < n^2 := by
    rw [pow_two,pow_two]
    exact Nat.mul_lt_mul_of_pos_right small size |>.trans_le (Nat.mul_le_mul_left n small.le)
  have le' : q ≤ r := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left q smaller.le).trans_eq s2.symm) (Nat.pow_pos size)
  by_contra notLess
  have one : s = t := by omega
  have two : r = q := by omega
  subst t q
  by_cases zero : s = 0
  · exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left smaller (by omega : 0 < r))) s2
  exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left small (by omega : 0 < s))) s1

/-- Even when neither the operand nor the menu is known, the size
of the menu removes the entire scaling ambiguity on diverse data. -/
theorem equal_menu (two : Diverse b) (active : 0 < s+r) (size : s+r = t+q) :
    pairs s r b = pairs t q c ↔ b = c ∧ s = t ∧ r = q := by
  classical
  rw [reconstruction two active]
  constructor
  · rintro ⟨pos,scale,mass,fresh⟩
    have same : b.card = c.card := by
      rcases lt_trichotomy b.card c.card with lt|eq|gt
      · exact absurd size.symm (Nat.ne_of_lt (monotone_size two.size lt mass fresh active))
      · exact eq
      · exact absurd size (Nat.ne_of_lt
          (monotone_size pos gt mass.symm fresh.symm (active.trans_eq size)))
    rw [same] at scale mass fresh
    exact ⟨Multiset.ext.mpr fun x => Nat.eq_of_mul_eq_mul_left pos (scale x),
      Nat.eq_of_mul_eq_mul_right pos mass,Nat.eq_of_mul_eq_mul_right (Nat.pow_pos pos) fresh⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨two.size,fun _ => rfl,rfl,rfl⟩

theorem fixed_operand (two : Diverse b) :
    pairs s r b = pairs t q b ↔ s = t ∧ r = q := by
  constructor
  · intro same
    have live : 0 < s+r ∨ s+r = 0 := by omega
    rcases live with active|empty
    · obtain ⟨a,d⟩ := masses same (rate_pos active two.size) two
      exact ⟨Nat.eq_of_mul_eq_mul_right two.size a,Nat.eq_of_mul_eq_mul_right (Nat.pow_pos two.size) d⟩
    have z := congrArg Multiset.card (mix_marginal same)
    rw [card_nsmul,card_nsmul] at z
    have eq := Nat.eq_of_mul_eq_mul_right two.size z
    by_cases zero : t+q = 0
    · omega
    have h := rate_pos (show 0 < t+q by omega) two.size
    rw [← eq,rate,show s = 0 by omega,show r = 0 by omega] at h
    simp at h
  rintro ⟨rfl,rfl⟩
  rfl

/-- Multiplying every operand multiplicity by k can be hidden
by multiplying the two menu multiplicities by k and k². -/
theorem rescale (s r k : ℕ) (b : Multiset α) :
    pairs (s*k) (r*k^2) b = pairs s r (k • b) := by
  classical
  have sq : resampledPair (k • b) = k^2 • resampledPair b := by
    refine Multiset.ext.mpr ?_
    rintro ⟨x,y⟩
    rw [resampledPair,resampledPair,count_pair,count_nsmul,count_nsmul,count_nsmul,count_pair]
    ring
  rw [pairs,pairs,sq,sharedPair,sharedPair,bind_singleton,bind_singleton,map_nsmul]
  rw [Nat.mul_comm s,Nat.mul_comm r,mul_nsmul,mul_nsmul]

theorem uniform (s r n : ℕ) (x : α) :
    pairs s r (replicate n x) = replicate (s*n+r*n^2) (x,x) := by
  rw [pairs,← monochrome,sharedPair,sharedPair,bind_singleton,bind_singleton,
    map_replicate,map_replicate,nsmul_replicate,nsmul_replicate,← replicate_add,pow_two]

theorem uniform_iff (x : α) (m n : ℕ) :
    pairs s r (replicate m x) = pairs t q (replicate n x) ↔
      s*m+r*m^2 = t*n+q*n^2 := by
  rw [uniform,uniform]
  exact ⟨fun h => by simpa using congrArg Multiset.card h,fun h => by rw [h]⟩

theorem alias_at_fixed_size (x : α) :
    pairs 1 0 (replicate 4 x) = pairs 0 1 (replicate 2 x) ∧
      (replicate 4 x : Multiset α) ≠ replicate 2 x :=
  ⟨(uniform_iff ..).mpr rfl,fun eq => by simpa using congrArg Multiset.card eq⟩

theorem alias_with_diversity :
    let b : Multiset Bool := {false,true}
    Diverse b ∧ pairs 2 4 b = pairs 1 1 (2 • b) ∧ b ≠ 2 • b := by
  intro b
  refine ⟨⟨false,by simp [b],true,by simp [b],by decide⟩,rescale 1 1 2 b,?_⟩
  intro eq
  have h := congrArg Multiset.card eq
  simp [b,card_nsmul] at h

end Mettapedia.GSLT.Dynamics.PolicyMixture
