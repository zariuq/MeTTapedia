module

public import Mettapedia.Logic.HOL.Embedding.ZFSetWellFoundedRecursion

/-!
# A structurally bounded reading of the binary logarithm

The fold on a clock and the well-founded solution on the material
natural numbers have different principles of construction. Compute
the exact information in each approximation before comparing them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.HOL.Embedding.ZFSetBinaryDepth

open ZFSetWellFoundedRecursion ZFSetTraceProducts
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation
  (numeral numeral_injective numeral_mem_omega numeral_succ natOf_numeral)

universe u

def halves : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n + 1 => let p := halves n; (p.2,p.1+1)

theorem halves_eq (n : ℕ) : halves n = (n / 2,(n+1) / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [halves, ih]
    exact Prod.ext rfl (show n / 2 + 1 = (n+1+1)/2 by omega)

/-- Natural induction on the first input, returning a function.
The second case split does not use a recursive hypothesis. -/
def capped : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,n => match (halves n).1 with
    | 0 => 0
    | k+1 => capped t (k+1) + 1

theorem capped_eq (t n : ℕ) : capped t n = min t n.log2 := by
  induction t generalizing n with
  | zero => simp [capped]
  | succ t ih =>
    rw [capped,halves_eq]
    change (match n/2 with | 0 => 0 | k+1 => capped t (k+1) + 1) = _
    rw [Nat.log2_def n]
    cases h : n/2 with
    | zero => rw [ite_eq_right (by omega : ¬2 ≤ n)]; simp
    | succ k =>
      rw [ite_eq_left (by omega : 2 ≤ n)]
      change capped t (k+1) + 1 = _
      rw [ih]
      omega

theorem sufficient (t n : ℕ) : capped t n = n.log2 ↔ n.log2 ≤ t := by
  rw [capped_eq]; omega

theorem bound (n : ℕ) : n.log2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split
    · have := ih (n/2) (by omega)
      omega
    · omega

theorem diagonal (n : ℕ) : capped n n = n.log2 := (sufficient ..).mpr (bound n)

theorem material (n : ℕ) : log2 (numeral.{u} n) = numeral.{u} n.log2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split
    · rename_i big
      rw [log2_large (numeral_mem_omega n) (by rw [natOf_numeral]; omega),
          half_numeral,ih (n/2) (by omega),numeral_succ]
    · rename_i small
      exact log2_small (numeral_mem_omega n) (by rw [natOf_numeral]; omega)

theorem trace (n : ℕ) :
    traceApp logSet (numeral.{u} n) = numeral.{u} (capped n n) := by
  rw [logSet,traceApp_graph_beta _ (numeral_mem_omega n),material,diagonal]

theorem clock_iff (t n : ℕ) :
    traceApp logSet (numeral.{u} n) = numeral.{u} (capped t n) ↔ n.log2 ≤ t := by
  rw [trace,numeral_injective.eq_iff,diagonal,eq_comm,sufficient]

/-- Supply a number of earlier calls, not the result of the call at
the new input. A zero clock is allowed; the unvisited argument remains. -/
def residual : ℕ → ℕ → ℕ
  | 0,n => n
  | t+1,n => match (halves n).1 with
    | 0 => n
    | k+1 => residual t (k+1)

theorem resume (t s n : ℕ) :
    capped (t+s) n = capped t n + capped s (residual t n) := by
  induction t generalizing n with
  | zero => simp [residual,capped]
  | succ t ih =>
    rw [Nat.succ_add,capped,capped,residual]
    cases e : (halves n).1 with
    | zero =>
      have small : n ≤ 1 := by rw [halves_eq] at e; dsimp at e; omega
      have z : Nat.log2 n = 0 := by rw [Nat.log2_def,ite_eq_right (by omega : ¬2 ≤ n)]
      simp [capped_eq,z]
    | succ k =>
      change capped (t+s) (k+1) + 1 = capped t (k+1) + 1 + capped s (residual t (k+1))
      rw [ih]
      omega

theorem residual_depth (t n : ℕ) :
    n.log2 = capped t n + (residual t n).log2 := by
  have e := resume t (n + residual t n) n
  rw [(sufficient ..).mpr (by have := bound n; omega),
      (sufficient (n + residual t n) _).mpr (by have := bound (residual t n); omega)] at e
  exact e

/-- The non-structural equations as a graph, before any choice of
clock. The two small cases have different source inputs. -/
inductive Derives : ℕ → ℕ → Prop where
  | zero : Derives 0 0
  | one : Derives 1 0
  | step {p d : ℕ} : Derives ((halves (p+2)).1) d → Derives (p+2) (d+1)

theorem derives_iff (n d : ℕ) : Derives n d ↔ n.log2 = d := by
  constructor
  · intro h
    induction h with
    | zero => rfl
    | one => rfl
    | @step p k _ ih =>
      rw [halves_eq] at ih
      rw [Nat.log2_def,ite_eq_left (by omega : 2 ≤ p+2)]
      exact congrArg Nat.succ ih
  · rintro rfl
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact .zero
      | 1 => exact .one
      | p+2 =>
        rw [Nat.log2_def,ite_eq_left (by omega : 2 ≤ p+2)]
        exact .step (by rw [halves_eq]; exact ih _ (by dsimp; omega))

theorem derives_material (n d : ℕ) :
    Derives n d ↔ traceApp logSet (numeral.{u} n) = numeral.{u} d := by
  rw [trace,numeral_injective.eq_iff,diagonal,derives_iff]

/-- Endpoints do not suffice: the accumulated work is part of an
unfinished computation. Stop at a leaf instead of counting idle steps. -/
inductive Prefix : ℕ → ℕ → ℕ → Prop where
  | start (n) : Prefix n n 0
  | next {n p t} : Prefix n (p+2) t → Prefix n (halves (p+2)).1 (t+1)

theorem Prefix.finish {n m t : ℕ} (p : Prefix n m t) {d} (trace : Derives m d) :
    Derives n (t+d) := by
  induction p generalizing d with
  | start => simpa
  | next _ ih => rw [Nat.succ_add,← Nat.add_succ]; exact ih (.step trace)

theorem Prefix.balance {n m t : ℕ} (p : Prefix n m t) : n.log2 = t + m.log2 :=
  (derives_iff ..).mp (p.finish ((derives_iff ..).mpr rfl))

theorem Prefix.remainder {n m t : ℕ} (p : Prefix n m t) : m = n / 2^t := by
  induction p with
  | start => simp
  | next _ ih =>
    rw [halves_eq]
    dsimp
    rw [ih,Nat.div_div_eq_div_mul,pow_succ]

theorem prefix_iff (n m t : ℕ) :
    Prefix n m t ↔ t ≤ n.log2 ∧ m = n / 2^t := by
  refine ⟨fun h => ⟨by have := h.balance; omega,h.remainder⟩,?_⟩
  rintro ⟨ok,rfl⟩
  induction t with
  | zero => simpa using Prefix.start n
  | succ t ih =>
    have prev := ih (by omega)
    have large : 2 ≤ n / 2^t := by
      have := prev.balance
      by_contra! h
      rw [Nat.log2_def (n / 2^t),ite_eq_right (by omega : ¬2 ≤ n/2^t)] at this
      omega
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le large
    rw [Nat.add_comm] at e
    rw [e] at prev
    have next := prev.next
    rw [halves_eq,← e] at next
    dsimp at next
    rw [Nat.div_div_eq_div_mul,← pow_succ] at next
    exact next

/-- A false remainder can survive every further depth observation.
In particular, checking the numerical balance alone is insufficient. -/
theorem wrong_remainder :
    Prefix 65 16 2 ∧ ¬ Prefix 65 17 2 ∧
      (∀ s, capped s 16 = capped s 17) ∧ (65 : ℕ).log2 = 2 + (17 : ℕ).log2 := by
  rw [prefix_iff,prefix_iff]
  refine ⟨by decide,by decide,fun s => ?_,by decide⟩
  rw [capped_eq,capped_eq,show (16 : ℕ).log2 = (17 : ℕ).log2 by decide]

/-- The state left by a bounded run carries an actual prefix, even
if the caller offered more time than the run needed. -/
theorem suspended (t n : ℕ) : Prefix n (residual t n) (capped t n) := by
  induction t generalizing n with
  | zero => exact Prefix.start n
  | succ t ih =>
    rw [residual,capped]
    cases e : (halves n).1 with
    | zero => exact Prefix.start n
    | succ k =>
      change Prefix n (residual t (k+1)) (capped t (k+1)+1)
      obtain ⟨le,hr⟩ := (prefix_iff ..).mp (ih (k+1))
      rw [halves_eq] at e
      change n / 2 = k + 1 at e
      rw [prefix_iff]
      constructor
      · rw [Nat.log2_def n,ite_eq_left (by omega : 2 ≤ n),e]; omega
      · rw [hr,← e,Nat.div_div_eq_div_mul,pow_succ,mul_comm]

/-- Every context which only asks for the cumulative count at some
future budget is characterized by two finite tests: now and after
a sufficient budget. -/
theorem counts_iff (i j m n : ℕ) :
    (∀ s, i + capped s m = j + capped s n) ↔ i = j ∧ m.log2 = n.log2 := by
  constructor
  · intro test
    have now := test 0
    simp only [capped, Nat.add_zero] at now
    have later := test (m+n)
    rw [(sufficient (m+n) m).mpr (by have := bound m; omega),
        (sufficient (m+n) n).mpr (by have := bound n; omega)] at later
    exact ⟨now,by omega⟩
  · rintro ⟨rfl,same⟩ s
    rw [capped_eq,capped_eq,same]

end Mettapedia.Logic.HOL.Embedding.ZFSetBinaryDepth
