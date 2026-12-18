module

public import Mettapedia.Languages.MM0.LeanLogic.Instantiation
public import Mettapedia.Languages.MM0.LeanLogic.UniverseSoundness

/-!
# Reading MM0 names back into a Lean telescope

The binder argument of a lambda or product is a bound MM0 variable. Its
index in the target context can differ from its de Bruijn position in
Lean. A name resolves to the closest enclosing binder of that name.
The world variable is never a term variable.

The conclusion about opening is up to alpha equivalence. In particular
the proof producer may keep a binder of the original body at its old
name after removing the outer binder.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.Binding

open Lean4Lean Kernel Instantiation

abbrev Scope := Nat → Option Nat

def push (x : Nat) (ρ : Scope) : Scope :=
  fun y => if y = x then some 0 else (ρ y).map Nat.succ

def ambient (k : Nat) : Scope :=
  fun x => if 0 < x ∧ x ≤ k then some (k-x) else none

/-- Reading a well-scoped expression with a specified interpretation of free names. -/
inductive Reads : Scope → Term → VExpr → Prop where
  | var {ρ : Scope} {x i : Nat} : ρ x = some i → Reads ρ (.var x) (.bvar i)
  | sort {ρ : Scope} (l : VLevel) : Reads ρ (op .univ [level l]) (.sort l)
  | const {ρ : Scope} (c : Lean.Name) (ls : List VLevel) :
      Reads ρ (op .constant [encodeName c,levels ls]) (.const c ls)
  | app {ρ : Scope} {f a : Term} {g b : VExpr} : Reads ρ f g → Reads ρ a b →
      Reads ρ (op .app [f,a]) (.app g b)
  | lam {ρ : Scope} {x : Nat} {A t : Term} {B u : VExpr} : 0 < x →
      Reads ρ A B → Reads (push x ρ) t u →
      Reads ρ (op .lam [.var x,A,t]) (.lam B u)
  | pi {ρ : Scope} {x : Nat} {A t : Term} {B u : VExpr} : 0 < x →
      Reads ρ A B → Reads (push x ρ) t u →
      Reads ρ (op .pi [.var x,A,t]) (.forallE B u)

variable {ρ τ : Scope} {t : Term} {a e : VExpr}

theorem Reads.weaken (h : Reads ρ t e) (k : Nat)
    (env : ∀ x i, ρ x = some i → τ x = some (liftVar 1 i k)) :
    Reads τ t (e.liftN 1 k) := by
  induction h generalizing τ k with
  | var h => exact .var (env _ _ h)
  | sort => exact .sort _
  | const => exact .const _ _
  | app _ _ f b => exact .app (f k env) (b k env)
  | @lam ρ x A t B u hx _ _ ha hb | @pi ρ x A t B u hx _ _ ha hb =>
    have inner : ∀ y i, push x ρ y = some i → push x τ y = some (liftVar 1 i (k+1)) := by
      intro y i hi
      by_cases eq : y = x
      · simp [push,eq] at hi
        subst i
        simp [push,eq,liftVar]
      · simp [push,eq] at hi
        obtain ⟨j,hj,rfl⟩ := hi
        simp [push,eq,env _ _ hj,liftVar]; split <;> omega
    first | exact .lam hx (ha k env) (hb _ inner) | exact .pi hx (ha k env) (hb _ inner)

def vacant (ρ : Scope) (d : Nat) := ∀ n ≥ d, ρ (n+1) = none

theorem vacant.more {d : Nat} (h : vacant ρ d) : vacant (push (d+1) ρ) (d+1) := by
  intro n hn
  simp [push,show n ≠ d by omega,h n (by omega)]

theorem ambient_vacant (d : Nat) : vacant (ambient d) d := by
  intro n hn
  simp [ambient,show ¬ n+1 ≤ d by omega]

/-- At each variable the assignment already denotes its substitution
instance. Under a binder the variable is fresh and the old values lift. -/
theorem substitute (a : VExpr) {m k d : Nat} {σ : Nat → Term}
    (well : e.ClosedN m) (room : vacant ρ d)
    (vars : ∀ i < m, Reads ρ (σ i) (VExpr.instVar i a k)) :
    Reads ρ (term σ d e) (e.inst a k) := by
  induction e generalizing ρ σ m k d with
  | bvar i => exact vars i well
  | sort => exact .sort _
  | const => exact .const _ _
  | app _ _ f b => exact .app (f well.1 room vars) (b well.2 room vars)
  | lam A b hA hb | forallE A b hA hb =>
    have inner : ∀ i < m+1, Reads (push (d+1) ρ) (bind (fresh d) σ i)
        (VExpr.instVar i a (k+1)) := by
      rintro (_|i) hi
      · rw [VExpr.instVar_lower]
        exact .var (by simp [push])
      · rw [VExpr.instVar_succ]
        refine (vars i (by omega)).weaken 0 ?_
        intro x j hx
        have ne : x ≠ d+1 := by
          rintro rfl
          rw [room d le_rfl] at hx
          contradiction
        simp [push,ne,hx,liftVar,Nat.add_comm]
    have body := hb well.2 room.more inner
    first | exact .lam (Nat.succ_pos d) (hA well.1 room vars) body
          | exact .pi (Nat.succ_pos d) (hA well.1 room vars) body

theorem ambient_var {d i : Nat} (hi : i < d) :
    Reads (ambient d) (names d i) (.bvar i) := by
  rw [names_at hi]
  apply Reads.var
  simp [ambient,show 0 < d-i by omega,show d-(d-i) = i by omega]

theorem canonical {d : Nat} (closed : e.ClosedN d) :
    Reads (ambient d) (expr d e) e := by
  induction e generalizing d with
  | bvar i => exact ambient_var closed
  | sort => exact .sort _
  | const => exact .const _ _
  | app _ _ f b => exact .app (f closed.1) (b closed.2)
  | lam A b hA hb | forallE A b hA hb =>
    have eq : push (d+1) (ambient d) = ambient (d+1) := by
      funext x
      by_cases last : x = d+1
      · subst x; simp [push,ambient]
      by_cases inside : 0 < x ∧ x ≤ d
      · simp [push,ambient,last,inside,show x ≤ d+1 by omega]
        omega
      · simp [push,ambient,last,inside,show ¬ (0 < x ∧ x ≤ d+1) by omega]
    have body := hb closed.2
    rw [← eq] at body
    first | exact .lam (Nat.succ_pos d) (hA closed.1) body
          | exact .pi (Nat.succ_pos d) (hA closed.1) body

/-- The output actually used by App and Beta denotes Lean substitution. -/
theorem opening_reads {d : Nat} (body : e.ClosedN (d+1)) (arg : a.ClosedN d) :
    Reads (ambient d) (opening (fresh d) (expr d a) (names (d+1)) (d+1) e).1 (e.inst a) := by
  rw [opening_result _ _ _ _ (by
    intro n hn h
    have := Preterm.var.inj h
    omega)]
  apply substitute a body (fun i hi => ambient_vacant d i (by omega))
  rintro (_|i) hi
  · rw [VExpr.instVar_zero]
    simpa [replaceAt,names,bind] using canonical arg
  · rw [VExpr.instVar_upper]
    have h : i < d := by omega
    simpa [replaceAt,names,bind,(fresh_ne h).symm] using ambient_var h

theorem capture_refused :
    ¬ Reads (ambient 0) (op .lam [.var 1,op .univ [op .base],.var 1])
      (.lam (.sort .zero) (.bvar 1)) := by
  intro h
  cases h with
  | lam _ _ body =>
    cases body with
    | var h => simp [push] at h

private def pack (xs : List UInt8) := xs.foldl (fun n b => 256*n + b.toNat) 1

private theorem pack_snoc (xs : List UInt8) (b : UInt8) :
    pack (xs ++ [b]) = 256 * pack xs + b.toNat := by simp [pack]

private theorem pack_pos (xs : List UInt8) : 0 < pack xs := by
  induction xs using List.reverseRecOn with
  | nil => exact Nat.zero_lt_one
  | append_singleton xs b ih => rw [pack_snoc]; omega

private theorem pack_injective : Function.Injective pack := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro ys
    induction ys using List.reverseRecOn with
    | nil => simp
    | append_singleton ys b _ =>
      rw [pack_snoc,show pack [] = 1 from rfl]
      have := pack_pos ys
      omega
  | append_singleton xs b ih =>
    intro ys
    induction ys using List.reverseRecOn with
    | nil =>
      rw [pack_snoc,show pack [] = 1 from rfl]
      have := pack_pos xs
      omega
    | append_singleton ys c _ =>
      rw [pack_snoc,pack_snoc]
      intro h
      have hb := b.toNat_lt
      have hc := c.toNat_lt
      rw [ih (show pack xs = pack ys by omega),
        UInt8.toNat_inj.mp (show b.toNat = c.toNat by omega)]

theorem textCode_injective : Function.Injective textCode := by
  intro s t h
  simp only [textCode,String.toUTF8_eq_toByteArray,← Array.foldl_toList] at h
  have data := Array.toList_inj.mp (pack_injective h)
  apply String.toByteArray_inj.mp
  generalize s.toByteArray = x at *
  generalize t.toByteArray = y at *
  cases x; cases y
  exact congrArg ByteArray.mk data

theorem word_injective : Function.Injective word := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m eq
    cases n <;> cases m
    · rfl
    · rw [word,word] at eq
      contradiction
    · rw [word,word] at eq
      contradiction
    · rw [word,word] at eq
      obtain ⟨heads,tail⟩ := Kernel.Preterm.app.inj eq
      rename_i a b
      have halves := ih ((a+1)/2) (by omega) tail
      split_ifs at heads <;> first | contradiction | omega

theorem name_injective : Function.Injective encodeName := by
  intro n
  induction n <;> intro m eq <;> cases m <;>
    simp [encodeName,op,Symbol.ctorIdx,word_injective.eq_iff,textCode_injective.eq_iff] at eq ⊢
  all_goals exact ⟨by apply_assumption; exact eq.1,eq.2⟩

theorem levels_injective : Function.Injective levels := by
  intro xs
  induction xs <;> intro ys eq <;> cases ys <;>
    simp [levels,op,Universe.level_injective.eq_iff] at eq ⊢
  exact ⟨eq.1,by apply_assumption; exact eq.2⟩

/-- No two source terms have the same reading in a fixed scope. -/
theorem Reads.unique {u : Term} (h : Reads ρ t e) (other : Reads ρ u a) (eq : t = u) :
    e = a := by
  induction h generalizing u a <;> cases other <;>
    simp [op,Symbol.ctorIdx,Universe.level_injective.eq_iff,name_injective.eq_iff,
      levels_injective.eq_iff] at eq ⊢ <;> grind

theorem expr_injective {d : Nat} (ha : a.ClosedN d) (he : e.ClosedN d)
    (same : expr d a = expr d e) : a = e :=
  (canonical ha).unique (canonical he) same

def Alpha (d : Nat) (t u : Term) := ∃ e, Reads (ambient d) t e ∧ Reads (ambient d) u e

theorem opening_alpha {d : Nat} (body : e.ClosedN (d+1)) (arg : a.ClosedN d) :
    Alpha d (opening (fresh d) (expr d a) (names (d+1)) (d+1) e).1 (expr d (e.inst a)) :=
  ⟨_,opening_reads body arg,canonical (body.inst arg)⟩

/-- Universe substitution on MM0 syntax. A parameter spine is the only
node that is replaced. Its argument must be a numeral. Empty or short
lists use Lean's default level zero. -/
def numeral : Term → Option Nat
  | .term i => if i = Symbol.zero.ctorIdx then some 0 else none
  | .app (.term i) n =>
    if i = Symbol.next.ctorIdx then (numeral n).map Nat.succ else none
  | _ => none

theorem numeral_num (n : Nat) : numeral (num n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [num,op,numeral,ih]

def specialize (ls : List Term) : Term → Term
  | .app f x =>
    if f = .term Symbol.param.ctorIdx then
      match numeral x with
      | some i => ls.getD i (op .base)
      | none => .app f x
    else .app (specialize ls f) (specialize ls x)
  | t => t

theorem specialize_level (ls : List VLevel) (l : VLevel) :
    specialize (ls.map level) (level l) = level (l.inst ls) := by
  induction l with
  | zero => rfl
  | param i =>
    simp [level,VLevel.inst,op,specialize,numeral_num,List.getD]
    cases ls[i]? <;> rfl
  | succ a h =>
    simp [level,VLevel.inst,op,specialize,Symbol.ctorIdx,h]
  | max a b h k | imax a b h k =>
    simp [level,VLevel.inst,op,specialize,Symbol.ctorIdx,h,k]

theorem specialize_levels (ls xs : List VLevel) :
    specialize (ls.map level) (levels xs) = levels (xs.map (·.inst ls)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [levels,op,specialize,Symbol.ctorIdx,ih,specialize_level]

theorem specialize_word (ls : List Term) (n : Nat) :
    specialize ls (word n) = word n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [word]; rfl
    | succ k =>
      rw [word]
      split <;> simp [op,specialize,Symbol.ctorIdx,ih _ (by omega : (k+1)/2 < k+1)]

theorem specialize_name (ls : List Term) (n : Lean.Name) :
    specialize ls (encodeName n) = encodeName n := by
  induction n <;> simp [encodeName,op,specialize,Symbol.ctorIdx,specialize_word, *]

theorem Reads.instL (ls : List VLevel) (h : Reads ρ t e) :
    Reads ρ (specialize (ls.map level) t) (e.instL ls) := by
  induction h with
  | var h => exact .var h
  | sort l =>
    simp [op,specialize,Symbol.ctorIdx,specialize_level,VExpr.instL]
    exact .sort _
  | const c xs =>
    simp [op,specialize,Symbol.ctorIdx,specialize_name,specialize_levels,VExpr.instL]
    exact .const _ _
  | app _ _ f b =>
    simp [op,specialize,Symbol.ctorIdx,VExpr.instL]
    exact .app f b
  | lam hx _ _ A b =>
    simp [op,specialize,Symbol.ctorIdx,VExpr.instL]
    exact .lam hx A b
  | pi hx _ _ A b =>
    simp [op,specialize,Symbol.ctorIdx,VExpr.instL]
    exact .pi hx A b

theorem instantiation_alpha (ls : List VLevel) {d : Nat} (closed : e.ClosedN d) :
    Alpha d (specialize (ls.map level) (expr d e)) (expr d (e.instL ls)) :=
  ⟨_,(canonical closed).instL ls,canonical closed.instL⟩

#print axioms instantiation_alpha
#print axioms expr_injective
#print axioms opening_alpha
#print axioms opening_reads
#print axioms capture_refused
end Mettapedia.Languages.MM0.LeanLogic.Binding
