module

public import Mettapedia.GSLT.Readers.MM0.Math
public import Mettapedia.GSLT.Parsing.KeyedParserDispatch

/-!
# Checked arithmetic of grammar levels

Use the existing precedence carrier with arbitrary natural numbers
and a distinct top element. A grammar that admits a priority p below
an exclusive ceiling q is presented with a minimum level instead.
Operator levels and required levels have different offsets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

open Mettapedia.GSLT.Readers.MM0.Math (Prec)
open KeyedParserDispatch (Phase)

namespace Levels

/-- Missing result means bad arguments, including either top argument
and every attempted subtraction below zero. -/
def sub : Prec → Prec → Option Prec
  | .num a, .num b => if b ≤ a then some (.num (a-b)) else none
  | _, _ => none

variable {a b c : Prec} {m n p q k : Nat}

theorem sub_exact : sub a b = some c ↔
    ∃ x y, a = .num (x+y) ∧ b = .num x ∧ c = .num y := by
  cases a <;> cases b <;> cases c <;> simp [sub]
  omega

theorem bad_arguments :
    sub a b = none ↔ a = .max ∨ b = .max ∨ b.le a = false := by
  cases a <;> cases b <;> simp [sub,Prec.le]

theorem sub_finite : sub (.num m) (.num n) = some (.num p) ↔ m = n+p := by
  rw [sub_exact]
  simp

theorem success (fits : n ≤ m) : sub (.num m) (.num n) = some (.num (m-n)) := by
  rw [sub_finite]
  omega

theorem complement (ok : sub a b = some c) : sub a c = some b := by
  obtain ⟨x,y,rfl,rfl,rfl⟩ := sub_exact.mp ok
  rw [sub_finite,Nat.add_comm]

theorem reverse_order {v : Prec} (x : sub a b = some c) {w : Prec}
    (y : sub a v = some w) : c.le w = v.le b := by
  obtain ⟨i,j,rfl,rfl,rfl⟩ := sub_exact.mp x
  obtain ⟨m,n,eq,rfl,rfl⟩ := sub_exact.mp y
  have := Prec.num.inj eq
  rw [Bool.eq_iff_iff,Prec.le,Prec.le,decide_eq_true_eq,decide_eq_true_eq]
  omega

def operator (cap : Nat) (p : Prec) := sub (.num cap) p
def required (cap : Nat) (q : Prec) := sub (.num (cap+1)) q

def test (cap : Nat) (p q : Prec) : Option Bool := do
  let op ← operator cap p
  let minimum ← required cap q
  return minimum.le op

theorem decision (within : p ≤ k) (bounded : q ≤ k+1) :
    test k (.num p) (.num q) = some (decide (p < q)) := by
  simp only [test,operator,required,success within,success bounded,Option.bind_eq_bind,
    Option.bind_some,pure,Prec.le]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem admission : test k (.num p) (.num q) = some true ↔
    p < q ∧ q ≤ k+1 := by
  by_cases a : p ≤ k
  · by_cases b : q ≤ k+1
    · simp [decision a b,b]
    · simp [test,operator,required,sub,a,b]
  · have no : ¬ (p < q ∧ q ≤ k+1) := by omega
    simp [test,operator,sub,a,no]

theorem stop : test k (.num p) (.num q) = some false ↔ q ≤ p ∧ p ≤ k := by
  by_cases a : p ≤ k
  · by_cases b : q ≤ k+1
    · simp [decision a b,a]
    · have h : ¬ q ≤ p := by omega
      simp [test,operator,required,sub,a,b,h]
  · simp [test,operator,sub,a]

theorem invalid : test k a b = none ↔
    a = .max ∨ b = .max ∨ a.le (.num k) = false ∨ b.le (.num (k+1)) = false := by
  cases a <;> cases b <;> simp [test,operator,required,sub,Prec.le]
  omega

theorem tighter (hp : p ≤ k) (hq : q ≤ k) : k-p < k-q ↔ q < p := by omega

theorem admitted_range (h : 0 < p) (inside : p < n) (fits : n ≤ k+1) :
    k+1-n ≤ k-p ∧ k-p < k := by omega

end Levels

/-- The permission class of a user-declared operator. A grammar
may also install its own initial reservations. -/
inductive Class where
  | leading | right | nonright
  deriving DecidableEq, Repr

inductive Fixity where
  | pre | postfix | plain | left | right
  deriving DecidableEq, Repr

def Fixity.owner : Fixity → Class
  | .pre => .leading
  | .right => .right
  | .postfix | .plain | .left => .nonright

def Fixity.phase : Fixity → Phase
  | .pre => .leading
  | _ => .trailing

/-- A postfix operator has no operand on the right. -/
def Fixity.operand (p : Nat) : Fixity → Option Nat
  | .pre | .right => some (p+1)
  | .plain | .left => some p
  | .postfix => none

structure Limits where
  cap : Nat
  bound : Nat
  nonrightOnly : Nat → Bool
  fits : bound ≤ cap+1

def Limits.allows (g : Limits) (owner : Class) (p : Nat) : Bool :=
  0 < p && p < g.bound && (!g.nonrightOnly p || owner == .nonright)

theorem Limits.allows_iff {g : Limits} {owner : Class} {p : Nat} :
    g.allows owner p ↔ 0 < p ∧ p < g.bound ∧ (g.nonrightOnly p → owner = .nonright) := by
  cases h : g.nonrightOnly p <;> simp [allows,h,and_assoc]

def megalodon : Limits := ⟨1023,1000,fun p => p == 500,by decide⟩

theorem admitted {owner : Class} {p : Nat} :
    megalodon.allows owner p ↔ 0 < p ∧ p < 1000 ∧ (p = 500 → owner = .nonright) := by
  simp only [Limits.allows_iff,megalodon,beq_iff_eq]

theorem admitted_levels {owner : Class} {p : Nat} (valid : megalodon.allows owner p) :
    Levels.operator 1023 (.num p) = some (.num (1023-p)) ∧
    24 ≤ 1023-p ∧ 1023-p ≤ 1022 ∧
    (owner ≠ .nonright → 1023-p ≠ 523) := by
  obtain ⟨low,high,avoid⟩ := admitted.mp valid
  refine ⟨Levels.success (by omega),by omega,by omega,?_⟩
  intro restricted bad
  exact restricted (avoid (by omega))

theorem operand_levels {g : Limits} {kind : Fixity} {p : Nat}
    (valid : g.allows kind.owner p) :
    (kind.operand p).bind (fun q => Levels.required g.cap (.num q)) =
      match kind with
      | .pre | .right => some (.num (g.cap-p))
      | .plain | .left => some (.num (g.cap-p+1))
      | .postfix => none := by
  obtain ⟨low,high,_⟩ := Limits.allows_iff.mp valid
  have := g.fits
  cases kind <;> first | rfl | apply Levels.sub_finite.mpr; omega

theorem operand_decision {g : Limits} {kind : Fixity} {p q r : Nat}
    (outer : g.allows kind.owner p) (inner : q ≤ g.cap) (actual : kind.operand p = some r) :
    Levels.test g.cap (.num q) (.num r) =
      some (decide (q < p ∨ (q = p ∧ kind.owner ≠ .nonright))) := by
  obtain ⟨_,high,_⟩ := Limits.allows_iff.mp outer
  have := g.fits
  cases kind <;> simp [Fixity.operand] at actual
  all_goals subst r
  all_goals rw [Levels.decision inner (by omega)]
  all_goals
    rw [Option.some.injEq,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    simp [Fixity.owner]
  all_goals omega

end Mettapedia.GSLT.Parsing.ScopedGrammar
