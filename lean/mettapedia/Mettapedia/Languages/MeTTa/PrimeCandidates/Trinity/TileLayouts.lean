module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.VectorPositions
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

/-!
# A blank and a row of tiles

A template takes a blank followed by n variables. Its output tells
which input occurrence to read at each of the n+1 positions. The
intended result inserts the blank at the declared position, retaining
the variables in order. Tile assignments are constrained separately
by a question about each pair.

First prove the positional test complete for the template. Then
describe the exact answer multiplicity of a search with an arbitrary
family of template occurrences. Duplicate facts remain distinct.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.TileLayouts

open Mettapedia.TypeTheory.IndexedPolynomial VectorExample VectorRepresentation
open VectorPositions

noncomputable section

variable {n : ℕ} {A : Type}

/-- Zero reads the blank. The other slots read the tiles in order. -/
def table (p : Fin (n+1)) : Fin (n+1) → Fin (n+1) :=
  Fin.insertNth p 0 Fin.succ

def insert (p : Fin (n+1)) : Operation (n+1) (n+1) :=
  fun _ v => (entries _).symm (Fin.insertNth p (entries _ v 0) (fun j => entries _ v j.succ))

theorem inserted (p : Fin (n+1)) (v : VectorP A (n+1)) :
    insert p A v = gather (table p) A v := by
  apply (entries _).injective
  funext i
  rw [read_gather]
  induction i using p.succAboveCases <;> simp [insert, table]

theorem natural_insert (p : Fin (n+1)) : Natural (insert p) := by
  have eq : insert p = gather (table p) := funext fun _ => funext (inserted p)
  rw [eq]
  exact natural_gather _

/-- One open row denotes a universal law exactly when its action on
positions has the required order, even for inputs with repetitions. -/
theorem test (p : Fin (n+1)) (cells : Fin (n+1) → Fin (n+1)) :
    (∀ X v, insert p X v = gather cells X v) ↔
      insert p (Fin (n+1)) (numbers (n+1)) = (entries _).symm cells := by
  rw [agrees_iff (natural_insert p) (natural_gather _), recover]
  exact (entries _).eq_symm_apply.symm

def Constraints (a : Fin n → Fin n) : Prop :=
  ∀ i j, i < j → a i ≠ a j

theorem assignments (a : Fin n → Fin n) :
    Constraints a ↔ Function.Bijective a := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro neq
    refine ⟨?_, rfl⟩
    intro i j same
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (neq i j lt same).elim
    · exact eq
    · exact (neq j i gt same.symm).elim
  · exact fun h i j lt eq => lt.ne (h.1 eq)

def board (p : Fin (n+1)) (a : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.insertNth p 0 (fun j => (a j).succ)

@[simp] theorem blank (p : Fin (n+1)) (a : Fin n → Fin n) : board p a p = 0 := by
  simp [board]

@[simp] theorem tile (p : Fin (n+1)) (a : Fin n → Fin n) (i : Fin n) :
    board p a (p.succAbove i) = (a i).succ := by
  simp [board]

theorem at_blank (p : Fin (n+1)) (a : Fin n → Fin n) (j : Fin (n+1)) :
    board p a j = 0 ↔ j = p := by
  induction j using p.succAboveCases
  · simp
  · simp [Fin.succAbove_ne]

/-- The gap and all input occurrences are recovered, without a
distinctness assumption on the input. -/
theorem unique {p q : Fin (n+1)} {a b : Fin n → Fin n}
    (eq : board p a = board q b) : p = q ∧ a = b := by
  have same : p = q := (at_blank q b p).mp (by rw [← eq, blank])
  subst q
  refine ⟨rfl, ?_⟩
  funext i
  simpa using congrFun eq (p.succAbove i)

theorem legal (p : Fin (n+1)) (a : Fin n → Fin n) :
    Function.Bijective (board p a) ↔ Constraints a := by
  rw [Fintype.bijective_iff_injective_and_card, assignments,
      Fintype.bijective_iff_injective_and_card]
  simp only [and_true, Function.Injective]
  constructor
  · intro inj i j eq
    have same := @inj (p.succAbove i) (p.succAbove j) (by simp [eq])
    exact p.succAbove_right_injective same
  · intro inj i j eq
    induction i using p.succAboveCases <;>
      induction j using p.succAboveCases <;> simp_all
    · exact Fin.succ_ne_zero _ eq.symm
    · exact inj eq

def place (t : Fin (n+1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (board t.1 t.2)
    ((legal ..).mpr ((assignments _).mpr t.2.bijective))

theorem place_bijective (n : ℕ) : Function.Bijective (place (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b eq
    have same := unique (p := a.1) (q := b.1) (a := a.2) (b := b.2)
      (congrArg (fun e : Equiv.Perm (Fin (n+1)) => e.toFun) eq)
    exact Prod.ext same.1 (Equiv.ext (congrFun same.2))
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The order and orientation of the comparisons are immaterial for
assignments. A loop makes even the identity assignment fail. If just
one pair is missing we can identify its endpoints. -/
theorem comparisons (edge : Fin n → Fin n → Prop) :
    (∀ a : Fin n → Fin n, (∀ i j, edge i j → a i ≠ a j) ↔ Constraints a) ↔
      (∀ i, ¬edge i i) ∧ (∀ i j, i ≠ j → edge i j ∨ edge j i) := by
  constructor
  · intro testEdges
    have ir : ∀ i, ¬edge i i := by
      intro i loop
      exact (testEdges id).mpr (fun _ _ lt => lt.ne) i i loop rfl
    refine ⟨ir, ?_⟩
    intro i j diff
    by_contra missing
    let a : Fin n → Fin n := fun k => if k = j then i else k
    have sat : ∀ u v, edge u v → a u ≠ a v := by
      intro u v h same
      by_cases hu : u = j
      · subst u
        by_cases hv : v = j
        · exact ir j (hv ▸ h)
        · have e : i = v := by simpa [a, hv] using same
          exact missing (.inr (e.symm ▸ h))
      · by_cases hv : v = j
        · subst v
          have e : u = i := by simpa [a, hu] using same
          exact missing (.inl (e ▸ h))
        · have e : u = v := by simpa [a, hu, hv] using same
          exact ir v (e ▸ h)
    have inj := ((assignments a).mp ((testEdges a).mp sat)).1
    exact diff (inj (by simp [a]))
  · rintro ⟨ir, covers⟩ a
    constructor
    · intro sat i j lt
      rcases covers i j lt.ne with e | e
      · exact sat i j e
      · exact (sat j i e).symm
    · intro valid i j e same
      exact ir j (((assignments _).mp valid).1 same ▸ e)

section Occurrences

variable {R : Type}

/-- The two components of a successful occurrence are the identity
of the template and the assignment satisfying the comparisons. -/
def answer (row : R → Fin (n+1)) (e : R × Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) := place (row e.1, e.2)

/-- A board's multiplicity is exactly the multiplicity of the template
for its blank. No finiteness assumption on the source of rows is needed. -/
def occurrences (row : R → Fin (n+1)) (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    {e // answer row e = place (p,a)} ≃ {r // row r = p} where
  toFun e := ⟨e.val.1, congrArg Prod.fst ((place_bijective n).1 e.property)⟩
  invFun r := ⟨(r.val, a), by simp [answer, r.property]⟩
  left_inv e := by
    apply Subtype.ext
    change (e.val.1, a) = e.val
    have eq : (row e.val.1, e.val.2) = (p,a) := (place_bijective n).1 e.property
    exact Prod.ext rfl (congrArg (fun t : Fin (n+1) × Equiv.Perm (Fin n) => t.2) eq).symm
  right_inv r := by
    apply Subtype.ext
    rfl

theorem once_per_board (row : R → Fin (n+1)) :
    Function.Bijective (answer row) ↔ Function.Bijective row := by
  constructor
  · intro valid
    constructor
    · intro r s same
      have eq : answer row (r, Equiv.refl _) = answer row (s, Equiv.refl _) := by
        simp [answer, same]
      exact congrArg Prod.fst (valid.1 eq)
    · intro p
      obtain ⟨e, he⟩ := valid.2 (place (p, Equiv.refl _))
      exact ⟨e.1, congrArg Prod.fst ((place_bijective n).1 he)⟩
  · intro all
    constructor
    · intro e f same
      have eq : (row e.1, e.2) = (row f.1, f.2) := (place_bijective n).1 same
      exact Prod.ext (all.1 (congrArg Prod.fst eq)) (congrArg (fun t : Fin (n+1) × Equiv.Perm (Fin n) => t.2) eq)
    · intro out
      obtain ⟨⟨p, a⟩, rfl⟩ := (place_bijective n).2 out
      obtain ⟨r, rfl⟩ := all.2 p
      exact ⟨(r,a), rfl⟩

/-- The expected factorial count alone passes a collection made
entirely of copies of the first row. The second slot is missing. -/
theorem count_is_insufficient (n : ℕ) :
    Fintype.card (Fin (n+2) × Equiv.Perm (Fin (n+1))) = (n+2).factorial ∧
    ¬ Function.Bijective (answer (n := n+1) (fun _ : Fin (n+2) => 0)) := by
  constructor
  · simpa only [Fintype.card_perm, Fintype.card_fin] using
      Fintype.card_of_bijective (place_bijective (n+1))
  · rw [once_per_board]
    intro all
    obtain ⟨_, eq⟩ := all.2 1
    exact zero_ne_one eq

end Occurrences

section ScopedRows

/-- Substitution sends the blank to zero and the tile variables to
the assigned labels. A template's cells address the resulting vector. -/
def substitution (a : Fin n → Fin n) : VectorP (Fin (n+1)) (n+1) :=
  (entries _).symm (Fin.cons 0 (fun i => (a i).succ))

theorem interpret (p : Fin (n+1)) (cells : Fin (n+1) → Fin (n+1))
    (ok : insert p (Fin (n+1)) (numbers (n+1)) = (entries _).symm cells)
    (a : Fin n → Fin n) :
    entries _ (gather cells _ (substitution a)) = board p a := by
  rw [← (test p cells).mpr ok _ (substitution a)]
  funext i
  induction i using p.succAboveCases <;> simp [insert, substitution]

variable {R : Type}

/-- The comparison relation has one fact for each unequal pair. An
occurrence of a template is independent of its text and slot number. -/
structure Source (R : Type) (n : ℕ) where
  edge : Fin n → Fin n → Prop
  position : R → Fin (n+1)
  cells : R → Fin (n+1) → Fin (n+1)

namespace Source

variable (s : Source R n)

abbrev Match := R × {a : Fin n → Fin n // ∀ i j, s.edge i j → a i ≠ a j}

def run (e : s.Match) : Fin (n+1) → Fin (n+1) :=
  entries _ (gather (s.cells e.1) _ (substitution e.2.val))

structure Checked : Prop where
  loopless : ∀ i, ¬s.edge i i
  covers : ∀ i j, i ≠ j → s.edge i j ∨ s.edge j i
  tested : ∀ r, insert (s.position r) (Fin (n+1)) (numbers (n+1)) =
    (entries _).symm (s.cells r)

/-- Reindex operational witnesses by the row occurrence and the
permutation forced by the complete conjunction of comparisons. -/
def matchesEquiv (h : s.Checked) : s.Match ≃ R × Equiv.Perm (Fin n) where
  toFun e := (e.1, Equiv.ofBijective e.2.val <|
    (assignments _).mp (((comparisons _).mpr ⟨h.loopless, h.covers⟩ _).mp e.2.property))
  invFun u := (u.1, ⟨u.2, ((comparisons _).mpr ⟨h.loopless, h.covers⟩ _).mpr
    ((assignments u.2).mpr u.2.bijective)⟩)
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Equiv.ext fun _ => rfl)

theorem correspondence (h : s.Checked) (e : s.Match) :
    s.run e = answer s.position (s.matchesEquiv h e) :=
  interpret _ _ (h.tested e.1) e.2.val

/-- Each checked row contributes n! answers, independent of its slot. -/
theorem multiplicity (h : s.Checked) [Fintype R] [Fintype s.Match] :
    Fintype.card s.Match = Fintype.card R * n.factorial := by
  rw [Fintype.card_congr (s.matchesEquiv h), Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fin]

theorem sound (h : s.Checked) (e : s.Match) : Function.Bijective (s.run e) := by
  rw [run, interpret _ _ (h.tested e.1), legal]
  exact ((comparisons _).mpr ⟨h.loopless, h.covers⟩ e.2.val).mp e.2.property

theorem hit (h : s.Checked) (e : s.Match) (p : Fin (n+1)) (a : Fin n → Fin n) :
    s.run e = board p a ↔ s.position e.1 = p ∧ e.2.val = a := by
  rw [run, interpret _ _ (h.tested e.1)]
  exact ⟨unique, fun same => by rw [same.1, same.2]⟩

/-- The actual matching substitution and the blank position can be
recovered from the observed board. The only remaining choice is which
occurrence supplied that position. -/
def fibre (h : s.Checked) (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    {e : s.Match // s.run e = board p a} ≃ {r // s.position r = p} where
  toFun e := ⟨e.val.1, ((s.hit h e.val p a).mp e.property).1⟩
  invFun r :=
    let assignment := ((comparisons s.edge).mpr ⟨h.loopless,h.covers⟩ a).mpr
      ((assignments a).mpr a.bijective)
    ⟨(r.val, ⟨a,assignment⟩), (s.hit h _ p a).mpr ⟨r.property, rfl⟩⟩
  left_inv e := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact ((s.hit h _ p a).mp e.property).2.symm
  right_inv _ := Subtype.ext rfl

theorem all_boards (h : s.Checked) :
    (∀ y : Equiv.Perm (Fin (n+1)), ∃! e : s.Match, s.run e = y) ↔
      Function.Bijective s.position := by
  have one (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
      (∃! e : s.Match, s.run e = board p a) ↔ ∃! r, s.position r = p := by
    let eq := s.fibre h p a
    constructor
    · rintro ⟨e, he, only⟩
      refine ⟨e.1, ((s.hit h _ p a).mp he).1, ?_⟩
      intro r hr
      exact congrArg Prod.fst (only _ (eq.symm ⟨r, hr⟩).property)
    · rintro ⟨r, hr, only⟩
      let e := eq.symm ⟨r, hr⟩
      refine ⟨e.val, e.property, ?_⟩
      intro x hx
      have same : eq ⟨x, hx⟩ = eq e := by
        rw [show e = eq.symm ⟨r, hr⟩ from rfl, Equiv.apply_symm_apply]
        exact Subtype.ext (only _ (eq ⟨x, hx⟩).property)
      exact congrArg Subtype.val (eq.injective same)
  constructor
  · intro every
    have once (p : Fin (n+1)) : ∃! r, s.position r = p :=
      (one p (Equiv.refl _)).mp (every (place (p, Equiv.refl _)))
    exact ⟨fun x y eq => (once _).unique eq rfl, fun p => (once p).exists⟩
  · intro bij y
    obtain ⟨⟨p,a⟩, rfl⟩ := (place_bijective n).2 y
    obtain ⟨r, eq⟩ := bij.2 p
    exact (one p a).mpr ⟨r, eq, fun _ same => bij.1 (same.trans eq.symm)⟩

end Source

end ScopedRows

end

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.TileLayouts
