module

public import Mettapedia.GSLT.Dynamics.AlternativeCoverage
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Refinement when one member recurs in wider questions

A pair table suffices for pairs. If every triple in a question
menu has the same participant, only one additional pair table is
needed. The allowed triples are not assumed disjoint. The rows are
retained so a new table can be built if the menu grows.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.AlternativeCoverage

variable {P : Type*} [DecidableEq P]

def slice (ds : Rows P) (p a b : P) := joint (through ds p) {a,b}

theorem triple_count (ds : Rows P) (p a b : P) :
    hits ds {p,a,b} + joint ds {a,b} + joint ds {p,a} + joint ds {p,b} =
    joint ds {a} + joint ds {b} + joint ds {p} + slice ds p a b := by
  have main := peel ds p {a,b}
  have ab := pair_count ds a b
  have inside := pair_count (through ds p) a b
  rw [hits_single] at main
  rw [joint_single ds p,joint_insert ds p {a},joint_insert ds p {b}]
  unfold slice
  omega

theorem slice_update (before after : Rows P) (old new : Finset P) (p a b : P) :
    slice (before ++ new :: after) p a b + slice [old] p a b =
    slice (before ++ old :: after) p a b + slice [new] p a b := by
  simp only [slice,← joint_insert]
  exact replace_one before after old new _

/-- Once all answers through width two are known, the slice is
precisely the new information required. -/
theorem extra_iff (ds es : Rows P) (p : P)
    (pairs : ∀ a b, hits ds {a,b} = hits es {a,b}) (a b : P) :
    hits ds {p,a,b} = hits es {p,a,b} ↔ slice ds p a b = slice es p a b := by
  have one (x : P) : joint ds {x} = joint es {x} := by
    simpa [joint_single] using pairs x x
  have two (x y : P) : joint ds {x,y} = joint es {x,y} := by
    have h := pair_count ds x y
    rw [one x,one y,pairs,← pair_count] at h
    exact Nat.add_left_cancel h
  have h := triple_count ds p a b
  rw [two a b,two p a,two p b,one a,one b,one p] at h
  have g := triple_count es p a b
  omega

namespace Layout

/-- Sorted, distinct IDs. The row with larger ID b has b cells. -/
def key (a b : ℕ) := Nat.choose b 2 + a

theorem packed_key (a b : ℕ) : key a b = b * (b-1) / 2 + a := by
  rw [key,Nat.choose_two_right]

theorem below {a b n : ℕ} (h : a < b) (k : b < n) :
    key a b < Nat.choose n 2 := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose 2 k)
  rw [Nat.choose_succ_succ, Nat.choose_one_right, key, Nat.add_comm b]
  exact Nat.add_lt_add_left h _

theorem distinct {a b c d : ℕ} (h : a < b) (j : c < d) :
    key a b = key c d ↔ a = c ∧ b = d := by
  constructor
  · intro eq
    rcases lt_trichotomy b d with less | same | more
    · have lt := below h less
      rw [eq,key] at lt
      omega
    · subst d
      exact ⟨Nat.add_left_cancel eq,rfl⟩
    · have lt := below j more
      rw [← eq,key] at lt
      omega
  · rintro ⟨rfl,rfl⟩; rfl

/-- The same ranking gives a dense baseline for all triples. -/
def cube (a b c : ℕ) := Nat.choose c 3 + key a b

theorem cube_below {a b c n : ℕ} (h : a < b) (j : b < c) (k : c < n) :
    cube a b c < Nat.choose n 3 := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose 3 k)
  rw [Nat.choose_succ_succ,cube,Nat.add_comm (c.choose 2)]
  exact Nat.add_lt_add_left (below h j) _

theorem cube_distinct {a b c d e f : ℕ} (h : a < b) (i : b < c) (j : d < e) (k : e < f) :
    cube a b c = cube d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro eq
    rcases lt_trichotomy c f with less | same | more
    · have lt := cube_below h i less
      rw [eq,cube] at lt
      omega
    · subst f
      obtain ⟨rfl,rfl⟩ := (distinct h j).mp (Nat.add_left_cancel eq)
      exact ⟨rfl,rfl,rfl⟩
    · have lt := cube_below j k more
      rw [← eq,cube] at lt
      omega
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem packed_cube (a b c : ℕ) :
    cube a b c = c * (c-1) * (c-2) / 6 + key a b := by
  rw [cube, Nat.choose_eq_descFactorial_div_factorial]
  have e : c.descFactorial 3 = c * (c-1) * (c-2) := by
    change (c-2) * ((c-1) * (c * 1)) = _
    rw [Nat.mul_one, Nat.mul_comm (c-1), Nat.mul_comm]
  rw [e]
  rfl

end Layout

namespace ThreeLabels

/-- Encode three binary channels by choosing one label from each
pair. The last report also gives reader 6 a nonempty slice. -/
def even : Rows (Fin 7) := [{0,2,4}, {0,3,5}, {1,2,5}, {1,3,4}, {0,2,6}]
def odd : Rows (Fin 7) := [{0,2,5}, {0,3,4}, {1,2,4}, {1,3,5}, {0,2,6}]

theorem fixed_width :
    (∀ row ∈ even ++ odd, row.card = 3) ∧
    (∀ a b, hits even {a,b} = hits odd {a,b}) ∧
    (∀ a b, slice even 6 a b = slice odd 6 a b) ∧
    hits even {0,2,4} = 5 ∧ hits odd {0,2,4} = 4 := by
  constructor
  · simp only [even,odd,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false, forall_eq_or_imp,forall_eq]
    decide
  decide +kernel

end ThreeLabels
end Mettapedia.GSLT.Dynamics.AlternativeCoverage
