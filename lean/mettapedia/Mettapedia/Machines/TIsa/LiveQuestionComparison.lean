module

public import Mettapedia.Machines.TIsa.Scalar
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallMachine

/-!
# Comparing the request at a live call

The caller and the book can have different encoders, for example after
an edit. Sound rejection only needs agreement on identical questions.
Using one word comparison as the entire test also requires separation
of the different questions which can actually meet at the site.

This concerns the request comparison. It does not encode the functions
stored in the book or the suspended continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.LiveQuestionComparison

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings LiveCalls

variable {Q : Type}

/-- The exact domain of agreement can be smaller than a Cartesian product. -/
theorem compares_on (caller book : Q → Word) (pairs : Q → Q → Prop) :
    (∀ x y, pairs x y →
      (Comparison.equal.evaluate (caller x) (book y) = true ↔ x = y)) ↔
    ((∀ x, pairs x x → caller x = book x) ∧
     (∀ x y, pairs x y → x ≠ y → caller x ≠ book y)) := by
  simp only [Comparison.evaluate, beq_iff_eq]
  constructor
  · intro test
    exact ⟨fun x xx => (test x x xx).mpr rfl,
      fun x y xy different h => different ((test x y xy).mp h)⟩
  · rintro ⟨same, different⟩ x y pair
    constructor
    · exact fun h => Classical.byContradiction fun ne => different x y pair ne h
    · rintro rfl
      exact same _ pair

theorem all_pairs (key : Q → Word) :
    (∀ x y, Comparison.equal.evaluate (key x) (key y) = true ↔ x = y) ↔
      Function.Injective key := by
  simp only [Comparison.evaluate, beq_iff_eq]
  exact ⟨fun h _ _ e => (h _ _).mp e, fun h _ _ => h.eq_iff⟩

/-- An intern table may contain repeated entries. -/
def index [DecidableEq Q] (rows : List Q) (q : Q) : Word :=
  BitVec.ofNat 64 (rows.idxOf q)

theorem index_iff [DecidableEq Q] {rows : List Q} (fits : rows.length ≤ 2 ^ 64)
    {x y : Q} (hx : x ∈ rows) (hy : y ∈ rows) :
    index rows x = index rows y ↔ x = y := by
  refine ⟨fun eq => ?_, fun h => congrArg (index rows) h⟩
  have v := congrArg BitVec.toNat eq
  simp only [index, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx) fits),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hy) fits)] at v
  exact (List.idxOf_inj hx).mp v

/-- A possibly colliding key can short-circuit unsuccessful comparisons. -/
def confirm [DecidableEq Q] (key : Q → Word) (x y : Q) :=
  if Comparison.equal.evaluate (key x) (key y) then decide (x = y) else false

theorem confirm_iff [DecidableEq Q] (key : Q → Word) (x y : Q) :
    confirm key x y = true ↔ x = y := by
  by_cases h : x = y
  · subst y
    simp [confirm, Comparison.evaluate]
  · simp [confirm,h]

section Calls

variable {T O P Y S G : Type} [DecidableEq Q]
  (inspect : View Q Y S) (s : Access.Readout (T ⊕ Row O P Q Y S) O G)
  {i j : O} (o : O) {x : S} {q : Q} {k : Y → S} {b : Book P Q Y} (p : P)
  (task : s.slot i = some (.inr (.task j x))) (h : inspect x = some (.inl (q,k)))
  (lib : s.slot j = some (.inr (.library b)))

include task h lib in
/-- This characterizes replacing the last test in an actual invocation, including
the answer given to the continuation and the original operation count. -/
theorem substitution_iff (caller book : Q → Word) :
    (run inspect s (i,o,some p) =
      if Comparison.equal.evaluate (caller q) (book (b p).1) then
        (some (j,k (b p).2),8) else (none,7)) ↔
      (caller q = book (b p).1 ↔ q = (b p).1) := by
  rw [asked inspect s o p task h lib]
  by_cases yes : q = (b p).1
  · simp [yes, Comparison.evaluate]
  · simp [yes, Comparison.evaluate]

include task h lib in
theorem with_index {rows : List Q} (fits : rows.length ≤ 2 ^ 64)
    (hx : q ∈ rows) (hy : (b p).1 ∈ rows) :
    run inspect s (i,o,some p) =
      if Comparison.equal.evaluate (index rows q) (index rows (b p).1) then
        (some (j,k (b p).2),8) else (none,7) :=
  (substitution_iff inspect s o p task h lib _ _).mpr (index_iff fits hx hy)

end Calls

namespace Controls

theorem wrap :
    let a := 7
    let b := 2 ^ 64 + 7
    let low : Nat → Word := BitVec.ofNat 64
    Comparison.equal.evaluate (low a) (low b) = true ∧ a ≠ b ∧
    confirm low a b = false := by decide +kernel

/-- Even injective encoders on each side permit both error directions
if the caller and book do not use the same dictionary. -/
theorem reordered :
    index [7,8] 7 = index [8,7] 8 ∧ index [7,8] 8 ≠ index [8,7] 8 ∧
    index [7,8] 7 ≠ index [7,8] 8 ∧ index [8,7] 7 ≠ index [8,7] 8 := by
  decide +kernel

theorem outside : index [7,8] 9 = index [7,8] 10 := by decide +kernel

end Controls

end Mettapedia.Machines.TIsa.LiveQuestionComparison
