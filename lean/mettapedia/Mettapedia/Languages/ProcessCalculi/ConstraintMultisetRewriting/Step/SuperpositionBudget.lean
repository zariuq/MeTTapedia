module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionCompleteness

/-!
# Resource bounds for forward chaining with ordered superposition

Count both parents of a binary inference, even if they reuse one stored
lemma. Each predicate literal and each disequation weighs one. Each
positive equation weighs two. A refutation tree has exactly one more
node than the total weight of its input occurrences.

An intermediate clause also needs a continuation. A negative predicate
requires a resolution. The last positive literal cannot disappear by
factoring, and the last positive equation needs a superposition. These
facts give lower bounds both on nodes and on the number of rewrites.

The argument projects clauses to multisets of polarities. It applies
unchanged when a calculus restricts the admissible firings by an ordering
or selection function. Contraction and proof costs with shared nodes
require separate accounting.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Budget

open Mettapedia.Logic.LP

inductive Kind where
  | pos | neg | equation | disequation
  deriving DecidableEq

open Kind

abbrev Shape := Multiset Kind

def weight (s : Shape) : ℕ := s.card + s.count equation

def remaining (s : Shape) : ℕ :=
  weight s + s.count neg + if 0 < s.count pos + s.count equation then 1 else 0

def rewrites (s : Shape) : ℕ := if 0 < s.count equation then 1 else 0

/-- Literal occurrences, including the second positive equation in equality factoring. -/
inductive Unary : Shape → Shape → Prop
  | factor (s) : Unary (pos ::ₘ pos ::ₘ s) (pos ::ₘ s)
  | delete (s) : Unary (disequation ::ₘ s) s
  | eqFactor (s) : Unary (equation ::ₘ equation ::ₘ s) (disequation ::ₘ equation ::ₘ s)

/-- The last index charges only superposition. A rewritten occurrence
keeps its polarity and its status as a predicate or equality. -/
inductive Binary : Shape → Shape → Shape → ℕ → Prop
  | resolve (s t) : Binary (pos ::ₘ s) (neg ::ₘ t) (s + t) 0
  | rewrite (s t) (l : Kind) :
      Binary (equation ::ₘ s) (l ::ₘ t) (l ::ₘ (s + t)) 1

theorem unary_budget {a b} (h : Unary a b) :
    weight a = weight b + 1 ∧ remaining a ≤ remaining b + 1 ∧ rewrites a ≤ rewrites b := by
  cases h <;> simp [remaining, rewrites, weight] <;> omega

theorem binary_budget {a b c k} (h : Binary a b c k) :
    weight a + weight b = weight c + 2 ∧
    remaining a ≤ remaining c + 2 ∧ remaining b ≤ remaining c + 2 ∧
    rewrites a ≤ rewrites c + k ∧ rewrites b ≤ rewrites c + k := by
  cases h with
  | resolve =>
    simp [remaining, rewrites, weight]
    split_ifs <;> omega
  | rewrite s t l =>
    cases l <;> simp [remaining, rewrites, weight]
    all_goals try split_ifs
    all_goals omega

theorem Binary.cost_le {a b c k} (h : Binary a b c k) : k ≤ 1 := by
  cases h <;> decide

/-- Legal steps on actual clauses, with their occurrence projections. -/
structure Rules (C : Type*) where
  view : C → Shape
  one : C → C → Prop
  two : C → C → C → ℕ → Prop
  unary : ∀ {a b}, one a b → Unary (view a) (view b)
  binary : ∀ {a b c k}, two a b c k → Binary (view a) (view b) (view c) k

variable {C : Type*} (R : Rules C) (source : C → Prop)

inductive Tree : C → Type _ where
  | leaf {a} (available : source a) : Tree a
  | step {a b} (h : R.one a b) (x : Tree a) : Tree b
  | join {a b c k} (h : R.two a b c k) (x : Tree a) (y : Tree b) : Tree c

namespace Tree

variable {R source} {a : C}

def nodes : {a : C} → Tree R source a → ℕ
  | _, .leaf _ => 1
  | _, .step _ x => x.nodes + 1
  | _, .join _ x y => x.nodes + y.nodes + 1

def uses : {a : C} → Tree R source a → ℕ
  | _, .leaf _ => 0
  | _, .step _ x => x.uses
  | _, .join (k := k) _ x y => x.uses + y.uses + k

def inputs : {a : C} → Tree R source a → ℕ
  | a, .leaf _ => weight (R.view a)
  | _, .step _ x => x.inputs
  | _, .join _ x y => x.inputs + y.inputs

theorem nodes_pos (x : Tree R source a) : 0 < x.nodes := by
  cases x <;> simp [nodes]

/-- Each charged rewrite is binary, and an unfolded binary
branch has two nonempty subtrees. -/
theorem twice_uses (x : Tree R source a) : 2 * x.uses + 1 ≤ x.nodes := by
  induction x with
  | leaf => simp [nodes, uses]
  | step h x ih =>
    simp only [nodes, uses]
    omega
  | join h x y ih jh =>
    have charge := R.binary h
    have := charge.cost_le
    simp only [nodes, uses]
    omega

theorem balance (x : Tree R source a) : x.nodes + weight (R.view a) = x.inputs + 1 := by
  induction x with
  | leaf => simp [nodes, inputs, Nat.add_comm]
  | step h x ih =>
    have w := (unary_budget (R.unary h)).1
    simp only [nodes, inputs]
    omega
  | join h x y ih jh =>
    have w := (binary_budget (R.binary h)).1
    simp only [nodes, inputs]
    omega

def fits (d q : ℕ) (x : Tree R source a) : Prop :=
  x.nodes + remaining (R.view a) ≤ d ∧ x.uses + rewrites (R.view a) ≤ q

/-- Admission is tested as soon as each intermediate result is produced. -/
def admitted (d q : ℕ) : {a : C} → Tree R source a → Prop
  | _, .leaf h => fits d q (.leaf h : Tree R source _)
  | _, .step h x => admitted d q x ∧ fits d q (.step h x)
  | _, .join h x y => admitted d q x ∧ admitted d q y ∧ fits d q (.join h x y)

theorem admitted_iff (d q : ℕ) (x : Tree R source a) : admitted d q x ↔ fits d q x := by
  induction x with
  | leaf => rfl
  | step h x ih =>
    rw [admitted, ih]
    have b := unary_budget (R.unary h)
    simp only [fits, nodes, uses]
    omega
  | join h x y ih jh =>
    rw [admitted, ih, jh]
    have b := binary_budget (R.binary h)
    have hx := x.nodes_pos
    have hy := y.nodes_pos
    simp only [fits, nodes, uses]
    omega

theorem refutation (empty : R.view a = 0) (d q : ℕ) (x : Tree R source a) :
    x.nodes = x.inputs + 1 ∧
    (admitted d q x ↔ x.nodes ≤ d ∧ x.uses ≤ q) := by
  have b := x.balance
  simp [empty, weight] at b
  simp [b, admitted_iff, fits, empty, remaining, rewrites, weight]

end Tree

/-- Costs compare componentwise. A longer proof with fewer rewrites
must survive unless some available proof dominates it on both axes. -/
abbrev Table (C : Type*) := C → ℕ → ℕ → Prop

def Covers (T : Table C) (a : C) (n r : ℕ) :=
  ∃ i j, T a i j ∧ i ≤ n ∧ j ≤ r

def Affordable (d q : ℕ) (a : C) (n r : ℕ) :=
  n + remaining (R.view a) ≤ d ∧ r + rewrites (R.view a) ≤ q

/-- Local closure needs only the available representatives. In
particular, the two parents may be two uses of a single table entry. -/
structure Closed (T : Table C) (d q : ℕ) : Prop where
  start : ∀ {a}, source a → Affordable R d q a 1 0 → Covers T a 1 0
  next : ∀ {a b n r}, T a n r → R.one a b → Affordable R d q b (n+1) r →
    Covers T b (n+1) r
  pair : ∀ {a b c n r m s k}, T a n r → T b m s → R.two a b c k →
    Affordable R d q c (n+m+1) (r+s+k) → Covers T c (n+m+1) (r+s+k)

variable {R source} {T : Table C} {d q : ℕ}

theorem Closed.covers (closed : Closed R source T d q) {a}
    (p : Tree R source a) (ok : p.fits d q) : Covers T a p.nodes p.uses := by
  induction p with
  | leaf h => exact closed.start h ok
  | step h x ih =>
    obtain ⟨parent, child⟩ := (Tree.admitted_iff d q _).mpr ok
    obtain ⟨i, j, entry, hi, hj⟩ := ih ((Tree.admitted_iff d q x).mp parent)
    simp only [Tree.fits, Tree.nodes, Tree.uses] at child
    obtain ⟨n, w, kept, _, _⟩ := closed.next entry h (by unfold Affordable; omega)
    exact ⟨n, w, kept, by simp only [Tree.nodes]; omega, by simp only [Tree.uses]; omega⟩
  | join h x y ih jh =>
    obtain ⟨left, right, child⟩ := (Tree.admitted_iff d q _).mpr ok
    obtain ⟨i, j, l, li, lj⟩ := ih ((Tree.admitted_iff d q x).mp left)
    obtain ⟨m, s, r, rm, rs⟩ := jh ((Tree.admitted_iff d q y).mp right)
    simp only [Tree.fits, Tree.nodes, Tree.uses] at child
    obtain ⟨n, w, kept, _, _⟩ := closed.pair l r h (by unfold Affordable; omega)
    exact ⟨n, w, kept, by simp only [Tree.nodes]; omega, by simp only [Tree.uses]; omega⟩

/-- A missing empty clause in a closed table excludes proofs within
these two bounds. This makes no satisfiability claim. -/
theorem Closed.no_refutation (closed : Closed R source T d q) {a : C}
    (empty : R.view a = 0) (missing : ∀ i j, ¬ T a i j) (p : Tree R source a) :
    d < p.nodes ∨ q < p.uses := by
  by_contra! h
  obtain ⟨i, j, entry, _, _⟩ :=
    closed.covers p ((Tree.admitted_iff d q p).mp ((p.refutation empty d q).2.mpr h))
  exact missing i j entry

section Ground

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)]

def kind (l : Lit (GroundTerm sig)) :=
  if l.negative then disequation else equation

/-- The ground ordered calculus, including its term and maximality conditions. -/
def ground : Rules (Clause (GroundTerm sig)) where
  view := Multiset.map kind
  one := Inference none
  two a b c k := Inference (some a) b c ∧ k = 1
  unary := by
    intro a b step
    cases step with
    | eqRes c l sign =>
      simp [kind, sign]
      exact Unary.delete _
    | eqFact c l m pos pos' =>
      simp [kind, pos, pos']
      exact Unary.eqFactor _
  binary := by
    rintro a b c k ⟨step, rfl⟩
    cases step with
    | posSup d e l ctx lt max sign =>
      simp [kind, sign, Lit.pos]
      exact Binary.rewrite _ _ _
    | negSup d e l ctx lt max sign =>
      simp [kind, sign, Lit.pos]
      exact Binary.rewrite _ _ _

theorem ground_admission {input : Clause (GroundTerm sig) → Prop}
    (p : Tree ground input 0) (d q : ℕ) :
    p.nodes = p.inputs + 1 ∧
    (p.admitted d q ↔ p.nodes ≤ d ∧ p.uses ≤ q) :=
  p.refutation (by simp [ground]) d q

variable {input : Clause (GroundTerm sig) → Prop}

theorem ground_sound {c : Clause (GroundTerm sig)} (p : Tree ground input c) (I : Congruence sig)
    (models : ∀ a, input a → Models I.rel a) : Models I.rel c := by
  induction p with
  | leaf h => exact models _ h
  | step h _ ih => exact Inference.sound h I (by simp) ih
  | join h _ _ ih jh =>
    exact Inference.sound h.1 I (by simpa using ih) jh

variable [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)]

/-- Exhausting a *single* finite budget is inconclusive. Increasing the
node bound with floor(n / 2) rewrite tokens is refutationally complete
for the ground calculus. Each witness passes the local test everywhere. -/
theorem ground_complete :
    (¬ ∃ I : Congruence sig, ∀ a, input a → Models I.rel a) ↔
    ∃ (n : ℕ) (p : Tree ground input 0), p.admitted n (n / 2) := by
  constructor
  · intro inconsistent
    let N : Set (Clause (GroundTerm sig)) := {a | Nonempty (Tree ground input a)}
    have closed : Saturated N := by
      intro side main concl step side_mem main_mem
      obtain ⟨right⟩ := main_mem
      apply RedundantInference.of_mem step
      cases side with
      | none => exact ⟨.step step right⟩
      | some a =>
        obtain ⟨left⟩ := side_mem a (by simp)
        exact ⟨.join (k := 1) ⟨step, rfl⟩ left right⟩
    have noModel : ¬ ∃ I : Congruence sig, ∀ a ∈ N, Models I.rel a := by
      rintro ⟨I, models⟩
      exact inconsistent ⟨I, fun a h => models a ⟨.leaf h⟩⟩
    obtain ⟨p⟩ := empty_mem_of_unsatisfiable closed noModel
    refine ⟨p.nodes, p, (ground_admission p _ _).2.mpr ⟨le_rfl, ?_⟩⟩
    have := p.twice_uses
    omega
  · rintro ⟨_, p, _⟩ ⟨I, models⟩
    exact not_models_zero _ (ground_sound p I models)

/-- Coverage plus a witness for each stored entry allows arbitrary
ties between equal-cost proofs and discarding dominated entries. -/
theorem ground_tables
    (tables : ℕ → Table (Clause (GroundTerm sig)))
    (closed : ∀ n, Closed ground input (tables n) n (n / 2))
    (valid : ∀ n a i j, tables n a i j → Nonempty (Tree ground input a)) :
    (¬ ∃ I : Congruence sig, ∀ a, input a → Models I.rel a) ↔
      ∃ n i j, tables n 0 i j := by
  constructor
  · intro inconsistent
    obtain ⟨n, p, admitted⟩ := ground_complete.mp inconsistent
    obtain ⟨i, j, hit, _, _⟩ := (closed n).covers p ((Tree.admitted_iff _ _ p).mp admitted)
    exact ⟨n, i, j, hit⟩
  · rintro ⟨n, i, j, hit⟩ ⟨I, models⟩
    obtain ⟨p⟩ := valid n 0 i j hit
    exact not_models_zero _ (ground_sound p I models)

end Ground

example : remaining {pos, neg, equation, equation} = 8 := by decide
example : remaining {neg, neg} > 3 := by decide
example : rewrites {neg, disequation} = 0 := by decide
example : rewrites {equation, disequation} ≠ 0 := by decide

#print axioms Tree.balance
#print axioms Tree.admitted_iff
#print axioms Tree.twice_uses
#print axioms Closed.no_refutation
#print axioms ground_admission
#print axioms ground_sound
#print axioms ground_complete
#print axioms ground_tables

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Budget
