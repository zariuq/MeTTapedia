module

public import Mettapedia.GSLT.Scope.DisparitySearch
public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Listing candidate terms in scope

A rank selects an available variable, an abstraction, a constructor
of fixed or variable arity, or binary application. The same diagonal supplies
the ranks of the children. The listing is deliberately independent of
typing. A proposed value must still pass the language's judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedValues

open Mettapedia.GSLT.Scope.DisparitySearch
  (diagonal exists_diagonal_eq diagonal_sum_le)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern LanguageDef.Source GrammarRule)

/-- A bare collection constructor takes any number of elements. Other
heads take their declared number of fields. -/
abbrev Heads := List (String × Option Nat)

def arity (op : GrammarRule) : Option Nat :=
  match op.bareParams with
  | [.simple _ (.collection _ _)] => none
  | _ => some op.params.length

def ofLanguage (lang : LanguageDef.Source) : Heads :=
  lang.terms.map fun op => (op.label,arity op)

def head (ops : Heads) (i : Nat) := ops[i]?.getD (Pattern.evalHead, some 2)

def children : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, k => (diagonal k).1 :: children n (diagonal k).2

theorem child_le {k n x : Nat} (h : x ∈ children n k) : x ≤ k := by
  induction n generalizing k with
  | zero => simp [children] at h
  | succ n ih =>
    have := diagonal_sum_le k
    rcases List.mem_cons.mp h with e|later
    · omega
    · exact le_trans (ih later) (by omega)

theorem children_length (n k : Nat) : (children n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ _ ih => simp [children,ih]

theorem children_cover (xs : List Nat) : ∃ k, children xs.length k = xs := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨j,h⟩ := ih
    obtain ⟨k,e⟩ := exists_diagonal_eq x j
    exact ⟨k,by simp [children,e,h]⟩

def fields : Option Nat → Nat → List Nat
  | some n, k => children n k
  | none, k => children (diagonal k).1 (diagonal k).2

theorem field_le {n : Option Nat} {k x : Nat} (h : x ∈ fields n k) : x ≤ k := by
  cases n with
  | some n => exact child_le (n := n) h
  | none =>
    have := diagonal_sum_le k
    exact le_trans (child_le (n := (diagonal k).1) (k := (diagonal k).2) h) (by omega)

theorem fields_cover (n : Option Nat) (xs : List Nat) (valid : n = none ∨ n = some xs.length) :
    ∃ k, fields n k = xs := by
  obtain ⟨j,h⟩ := children_cover xs
  rcases valid with rfl|rfl
  · obtain ⟨k,e⟩ := exists_diagonal_eq xs.length j
    exact ⟨k,by simp [fields,e,h]⟩
  · exact ⟨j,h⟩

variable (ops : Heads)

/-- The only recursive call that can retain its rank opens the
outermost lambda. A subsequent call then has positive depth. -/
def value (d k : Nat) : Pattern :=
  if k < d then .bvar k
  else
    match h : diagonal (k-d) with
    | (0,b) => .lambda none (value (d+1) b)
    | (i+1,b) =>
      let op := head ops i
      .apply op.1 ((fields op.2 b).attach.map fun x => value d x.val)
termination_by 2*k + (if d = 0 then 1 else 0)
decreasing_by
  all_goals
    have le := diagonal_sum_le (k-d)
    rw [h] at le
    simp only [↓reduceIte] at *
  · split <;> omega
  · have := field_le x.property
    omega

/-- State the unfolding without the proof of the bound on each child. -/
theorem value_eq (d k : Nat) :
    value ops d k =
      if k < d then .bvar k
      else
        match diagonal (k-d) with
        | (0,b) => .lambda none (value ops (d+1) b)
        | (i+1,b) =>
          let op := head ops i
          .apply op.1 ((fields op.2 b).map (value ops d)) := by
  rw [value]
  split
  · rfl
  · cases h : diagonal (k-d) with
    | mk a b =>
      cases a with
      | zero => rfl
      | succ i => simp

/-- Syntax of proposals at a given depth. Lambda labels are optional
display information in the language. The generator needs only one
spelling of a proposed abstraction. -/
inductive Generated : Nat → Pattern → Prop where
  | var {d i} (localName : i < d) : Generated d (.bvar i)
  | lam {d t} (body : Generated (d+1) t) : Generated d (.lambda none t)
  | app {d name xs} (allowed : (name,none) ∈ ops ∨ (name,some xs.length) ∈ ops ∨
                                (name,xs.length) = (Pattern.evalHead,2))
      (args : ∀ t ∈ xs, Generated d t) : Generated d (.apply name xs)

theorem legal_head (i : Nat) :
    head ops i ∈ ops ∨ head ops i = (Pattern.evalHead,some 2) := by
  unfold head
  cases h : ops[i]? with
  | none => exact Or.inr rfl
  | some a => exact Or.inl (List.mem_of_getElem? h)

theorem sound (d k : Nat) : Generated ops d (value ops d k) := by
  rw [value_eq]
  split
  · exact .var (by assumption)
  · have le := diagonal_sum_le (k-d)
    cases h : diagonal (k-d) with
    | mk a b =>
      rw [h] at le
      cases a with
      | zero => exact .lam (sound (d+1) b)
      | succ i =>
        apply Generated.app
        · rw [List.length_map]
          rcases legal_head ops i with mem|e
          · cases arity : (head ops i).2 with
            | none => exact Or.inl (by rw [← arity]; exact mem)
            | some n =>
              right; left
              rw [fields,children_length,← arity]
              exact mem
          · simp [e,fields,children_length]
        · intro t hmem
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmem
          have := field_le hj
          exact sound d j
termination_by 2*k + (if d = 0 then 1 else 0)
decreasing_by
  · simp only [↓reduceIte]; split <;> omega
  · omega

private theorem list_cover {α : Type} (f : Nat → α) (xs : List α)
    (each : ∀ x ∈ xs, ∃ k, f k = x) : ∃ ks : List Nat, ks.map f = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨k,rfl⟩ := each x List.mem_cons_self
    obtain ⟨ks,rfl⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    exact ⟨k :: ks,rfl⟩

theorem complete {d : Nat} {t : Pattern} (h : Generated ops d t) :
    ∃ k, value ops d k = t := by
  induction h with
  | @var d i lt => exact ⟨i,by rw [value_eq,ite_eq_left lt]⟩
  | @lam d t _ ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨j,hj⟩ := exists_diagonal_eq 0 b
    refine ⟨d+j,?_⟩
    rw [value_eq,ite_eq_right (by omega),Nat.add_sub_cancel_left,hj]
    simp [hb]
  | @app d name xs allowed _ ih =>
    have found : ∃ i a, head ops i = (name,a) ∧ (a = none ∨ a = some xs.length) := by
      rcases allowed with mem|mem|e
      · obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
        exact ⟨i,none,by simp [head,← hi],Or.inl rfl⟩
      · obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
        exact ⟨i,some xs.length,by simp [head,← hi],Or.inr rfl⟩
      · obtain ⟨rfl,len⟩ := Prod.mk.inj e
        exact ⟨ops.length,some 2,by simp [head],by simp [len]⟩
    obtain ⟨i,a,hi,valid⟩ := found
    obtain ⟨ks,hks⟩ := list_cover (value ops d) xs ih
    obtain ⟨b,hb⟩ := fields_cover a ks (by simpa [← hks] using valid)
    obtain ⟨j,hj⟩ := exists_diagonal_eq (i+1) b
    refine ⟨d+j,?_⟩
    rw [value_eq,ite_eq_right (by omega),Nat.add_sub_cancel_left,hj]
    simp [hi,← hks,hb]

#print axioms sound
#print axioms complete

private theorem all_ground (d : Nat) (xs : List Pattern)
    (h : ∀ t ∈ xs, Pattern.isGroundAt d t = true) : Pattern.isGroundListAt d xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Pattern.isGroundListAt, h x List.mem_cons_self, Bool.true_and]
    exact ih fun t mem => h t (List.mem_cons_of_mem _ mem)

/-- In the syntax used by OSLF, the generated value contains neither
an escaping variable nor an unassigned metavariable at any depth. -/
theorem ground {d : Nat} {t : Pattern} (generated : Generated ops d t) :
    t.isGroundAt d = true := by
  induction generated with
  | var lt => simpa [Pattern.isGroundAt] using lt
  | lam _ ih => exact ih
  | app _ _ ih => exact all_ground _ _ ih

/-- A finite supply includes the terms of ranks strictly below its size.
Extra hints may be tried independently. -/
def supply (limit : Nat) : List Pattern :=
  ((List.range limit).reverse.map (value ops 0))

theorem supplied {t : Pattern} :
    (∃ limit, t ∈ supply ops limit) ↔ Generated ops 0 t := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact sound ops 0 k
  · intro h
    obtain ⟨k,rfl⟩ := complete ops h
    exact ⟨k+1,List.mem_map.mpr ⟨k,by simp,rfl⟩⟩

/-- Every finite list of proposed elements can be packed in a declared
bare carrier. A fixed-arity constructor needs exactly its own fields.
The judgment still checks the elements and their types. -/
theorem constructor (lang : LanguageDef.Source) (op : GrammarRule) (declared : op ∈ lang.terms)
    {xs : List Pattern} (size : arity op = none ∨ arity op = some xs.length)
    (args : ∀ t ∈ xs, ∃ n, t ∈ supply (ofLanguage lang) n) :
    ∃ n, Pattern.apply op.label xs ∈ supply (ofLanguage lang) n := by
  apply (supplied _).mpr
  apply Generated.app
  · have m : (op.label,arity op) ∈ ofLanguage lang :=
      List.mem_map.mpr ⟨op,declared,rfl⟩
    rcases size with h | h
    · exact Or.inl (h ▸ m)
    · exact Or.inr (Or.inl (h ▸ m))
  · exact fun t h => (supplied _).mp (args t h)

theorem supply_ground {limit : Nat} {t : Pattern} (h : t ∈ supply ops limit) :
    t.isGround = true :=
  ground ops ((supplied ops).mp ⟨limit,h⟩)

theorem finite_supply (ts : List Pattern) (closed : ∀ t ∈ ts, Generated ops 0 t) :
    ∃ limit, ∀ b ≥ limit, ts ⊆ supply ops b := by
  induction ts with
  | nil => exact ⟨0,fun _ _ => List.nil_subset _⟩
  | cons t ts ih =>
    obtain ⟨k,rfl⟩ := complete ops (closed t List.mem_cons_self)
    obtain ⟨n,h⟩ := ih (fun x mem => closed x (List.mem_cons_of_mem _ mem))
    refine ⟨max (k+1) n,fun b hb => List.cons_subset.mpr ⟨?_,h b (by omega)⟩⟩
    exact List.mem_map.mpr ⟨k,by simp; omega,rfl⟩

structure Trial where
  visit : Nat
  limit : Nat
  work : Nat
  deriving DecidableEq, Repr

/-- The diagonal of pairs is independent of the allocation of work.
The outer round revisits each particular pair with more work. -/
def round (unit n : Nat) : List Trial :=
  (List.range (n+1)).map fun k =>
    ⟨(diagonal k).1,(diagonal k).2,unit * (1 + (n-k))⟩

theorem revisit {unit : Nat} (positive : 0 < unit) (visit limit work : Nat) :
    ∃ n, ∀ b ≥ n, ∃ t ∈ round unit b,
      t.visit = visit ∧ t.limit = limit ∧ work ≤ t.work := by
  obtain ⟨k,h⟩ := exists_diagonal_eq visit limit
  refine ⟨k+work,fun b hb => ⟨_,List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩,?_,?_,?_⟩⟩
  · simp [h]
  · simp [h]
  · exact le_trans (show work ≤ 1 + (b-k) by omega) (Nat.le_mul_of_pos_left _ positive)

/-- Each visit has its own signature. Any finite family of closed values
from one signature occurs together in a fixed supply on every sufficiently
late round. The work available for that very supply tends to infinity. -/
theorem fair (language : Nat → Heads) {unit : Nat} (positive : 0 < unit)
    (visit : Nat) (ts : List Pattern) (closed : ∀ t ∈ ts, Generated (language visit) 0 t) :
    ∃ limit, ts ⊆ supply (language visit) limit ∧
      ∀ work, ∃ n, ∀ b ≥ n, ∃ t ∈ round unit b,
        t.visit = visit ∧ t.limit = limit ∧ work ≤ t.work := by
  obtain ⟨k,h⟩ := finite_supply _ ts closed
  exact ⟨k,h k le_rfl,revisit positive visit k⟩

theorem identity_available : .lambda none (.bvar 0) ∈ supply ops 1 := by
  apply List.mem_map.mpr
  refine ⟨0,by simp,?_⟩
  rw [value_eq]
  change Pattern.lambda none (value ops 1 0) = _
  rw [value_eq,ite_eq_left (by decide)]

theorem no_loose_name (k limit : Nat) : .bvar k ∉ supply ops limit := by
  intro mem
  have h := (supplied ops).mp ⟨limit,mem⟩
  cases h with
  | var lt => omega

#print axioms supplied
#print axioms supply_ground
#print axioms constructor
#print axioms fair
#print axioms no_loose_name

end Mettapedia.GSLT.Compilation.Correctness.ScopedValues
