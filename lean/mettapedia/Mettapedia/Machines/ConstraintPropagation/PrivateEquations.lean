module

public import Mettapedia.Machines.ConstraintPropagation.OrderedAnswers

/-!
# Eliminating a private variable between adjacent equations

The equations T = A and T = B connect two templates in the same store.
If T is local, absent from both templates and unknown to the remaining
constraints, their projection is precisely A = B. Each successful
visible assignment has a unique completion. Reusing the variable in
another equation, or as a field of one of these templates, can change
this conclusion.

A template may use arbitrary constructors, including operations on
infinite trees. The result concerns pure equations. It does not reorder
effects, authorize a change of cycle policy, or inspect a delayed goal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.PrivateEquations

open VisibleProjection OrderedAnswers Classical

variable {Q V A : Type}

inductive Template (Q V : Type) where
  | slot (q : Q)
  | constant (x : V)
  | combine (f : V → V → V) (left right : Template Q V)

def eval (w : Q → V) : Template Q V → V
  | .slot q => w q
  | .constant x => x
  | .combine f a b => f (eval w a) (eval w b)

def occurrences [DecidableEq Q] (t : Q) : Template Q V → ℕ
  | .slot q => if q = t then 1 else 0
  | .constant _ => 0
  | .combine _ a b => occurrences t a + occurrences t b

variable [DecidableEq Q] {t : Q} {a b : Template Q V}

theorem independent {u w : Q → V} (same : ∀ q, q ≠ t → u q = w q)
    (fresh : occurrences t a = 0) : eval u a = eval w a := by
  induction a with
  | slot q =>
    by_cases h : q = t
    · simp [occurrences, h] at fresh
    · exact same q h
  | constant => rfl
  | combine f l r il ir =>
    simp [occurrences] at fresh
    rw [eval, eval, il fresh.1, ir fresh.2]

def via (t : Q) (a b : Template Q V) (rest : Set (Q → V)) : Set (Q → V) :=
  {u | u ∈ rest ∧ u t = eval u a ∧ u t = eval u b}

def direct (a b : Template Q V) (rest : Set (Q → V)) : Set (Q → V) :=
  {w | w ∈ rest ∧ eval w a = eval w b}

def Local (t : Q) (rest : Set (Q → V)) : Prop :=
  ∀ ⦃u w : Q → V⦄, u ∈ rest → (∀ q, q ≠ t → u q = w q) → w ∈ rest

variable {rest : Set (Q → V)} {u w : Q → V}

theorem witness (outside : Local t rest) (ha : occurrences t a = 0) (hb : occurrences t b = 0)
    (live : w ∈ direct a b rest) :
    Function.update w t (eval w a) ∈ via t a b rest := by
  have same : ∀ q, q ≠ t → Function.update w t (eval w a) q = w q := by
    intro q ne
    exact Function.update_of_ne ne _ _
  refine ⟨outside live.1 (fun q ne => (same q ne).symm), ?_, ?_⟩
  · rw [Function.update_self, independent same ha]
  · rw [Function.update_self, independent same hb, live.2]

theorem unique_witness (ha : occurrences t a = 0) (live : u ∈ via t a b rest)
    (same : ∀ q, q ≠ t → u q = w q) :
    u = Function.update w t (eval w a) := by
  funext q
  by_cases h : q = t
  · subst q
    rw [Function.update_self, live.2.1, independent same ha]
  · rw [Function.update_of_ne h, same q h]

theorem contract (outside : Local t rest) (ha : occurrences t a = 0) (hb : occurrences t b = 0) :
    visible (V := fun _ => V) {q | q ≠ t} (via t a b rest) = direct a b rest := by
  ext w
  rw [mem_visible]
  constructor
  · rintro ⟨u, live, same⟩
    refine ⟨outside live.1 same, ?_⟩
    rw [← independent same ha, ← independent same hb, ← live.2.1, ← live.2.2]
  · intro live
    refine ⟨_, witness outside ha hb live, ?_⟩
    intro q h
    exact Function.update_of_ne h _ _

/-- A list of occurrences can have arbitrary extra conditions and
duplicate visible values. Only the common pair of equations is changed. -/
theorem ordered (outside : Local t rest) (ha : occurrences t a = 0) (hb : occurrences t b = 0)
    (xs : Rows (Q → V) A) (w : Q → V) :
    resolve w (attach (visible (V := fun _ => V) {q | q ≠ t} (via t a b rest)) xs) =
      if w ∈ direct a b rest then resolve w xs else [] := by
  rw [contract outside ha hb, resolve_attach]

omit [DecidableEq Q] in
/-- Disjoint constructors can reject. A common injective constructor
reduces the equality to its fields in the very same assignment. -/
theorem field_agreement (f : V → V → V) (inj : Function.Injective2 f)
    (a b c d : Template Q V) (w : Q → V) :
    eval w (.combine f a b) = eval w (.combine f c d) ↔
      eval w a = eval w c ∧ eval w b = eval w d := by
  rw [eval, eval]
  exact ⟨fun h => inj h, fun h => by rw [h.1, h.2]⟩

theorem private_example :
    visible (V := fun _ => ℕ) {q : ℕ | q ≠ 0}
      (via 0 (.slot 1) (.constant 7) Set.univ) =
      {w : ℕ → ℕ | w 1 = 7} := by
  rw [contract (by intro u w _ _; trivial) (by decide) (by decide)]
  ext w
  simp [direct, eval]

theorem third_use :
    (fun _ : ℕ => 0) ∈ direct (.constant 1) (.constant 1) {u | u 0 = 0} ∧
    (fun _ : ℕ => 0) ∉ visible (V := fun _ => ℕ) {q : ℕ | q ≠ 0}
      (via 0 (.constant 1) (.constant 1) {u | u 0 = 0}) := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro h
    obtain ⟨u, hu, _⟩ := mem_visible.mp h
    have zero : u 0 = 0 := hu.1
    have one : u 0 = 1 := hu.2.1
    omega

theorem self_reference :
    (fun _ : ℕ => 0) ∈ direct (.combine Nat.add (.slot 0) (.constant 1)) (.constant 1) Set.univ ∧
    (fun _ : ℕ => 0) ∉ visible (V := fun _ => ℕ) {q : ℕ | q ≠ 0}
      (via 0 (.combine Nat.add (.slot 0) (.constant 1)) (.constant 1) Set.univ) := by
  constructor
  · exact ⟨Set.mem_univ _, rfl⟩
  · intro h
    obtain ⟨u, hu, _⟩ := mem_visible.mp h
    have impossible : u 0 = u 0 + 1 := hu.2.1
    omega

end Mettapedia.Machines.ConstraintPropagation.PrivateEquations
