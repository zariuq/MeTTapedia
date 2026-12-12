module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.TestedRewriting
public import Mettapedia.Computability.CellularAutomata.Ring

/-!
# Rows of a cellular automaton on a ring

A row of tcalc is an expression of words. At the one first-order frame of `Presentation.Schematic`, a row
`(h a₁ … aₖ)` is the head word `name h` applied to its items in turn (`tuple`), and a pattern is the same
with terms (`tupleP`). The instance of a pattern is the row of its items' instances (`inst_tupleP`), and the
unknowns of a pattern are those of its items (`mem_vars_tupleP`).

The words of a ring automaton are constants `sym k`: a position `j` of the ring `ZMod n` is `sym j.val`
(`posE`, injective when `n ≠ 0`). The ring itself is the bag of its rows `(right i j)`, one for each
position and its right neighbour (`ringBag`); a row `(right a b)` of it is a position and the next one
(`mem_ringBag`). A row determines its head and items (`tuple_eq_tuple`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata

open Mettapedia.Logic.LP
open NamesOnTheStep (Expr)
open Presentation.Schematic

/-! ## Rows and patterns of words -/

/-- **A row**: the head word `name h` applied to the items in turn. -/
def tuple (h : ℕ) (items : List Expr) : Expr := items.foldl Expr.app (Expr.name h)

theorem tuple_append_singleton (h : ℕ) (items : List Expr) (e : Expr) :
    tuple h (items ++ [e]) = .app (tuple h items) e := by
  simp [tuple, List.foldl_append]

/-- **A row determines its head and its items.** -/
@[simp] theorem tuple_eq_tuple {h h' : ℕ} {items items' : List Expr} :
    tuple h items = tuple h' items' ↔ h = h' ∧ items = items' := by
  constructor
  · intro same
    induction items using List.reverseRecOn generalizing items' with
    | nil =>
        rcases List.eq_nil_or_concat items' with rfl | ⟨init, last, rfl⟩
        · exact ⟨Expr.name.inj same, rfl⟩
        · rw [List.concat_eq_append, tuple_append_singleton] at same
          simp [tuple] at same
    | append_singleton init last ih =>
        rcases List.eq_nil_or_concat items' with rfl | ⟨init', last', rfl⟩
        · rw [tuple_append_singleton] at same
          simp [tuple] at same
        · rw [List.concat_eq_append]
          rw [List.concat_eq_append, tuple_append_singleton, tuple_append_singleton, Expr.app.injEq] at same
          obtain ⟨heads, rest⟩ := ih same.1
          exact ⟨heads, by rw [rest, same.2]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- An application of patterns. -/
def apT (f a : Tm) : Tm := .app .app (args2 f a)

/-- **A pattern**: the head word applied to the item patterns in turn. -/
def tupleP (h : ℕ) (items : List Tm) : Tm := items.foldl apT (.const (.name h))

theorem inst_apT (θ : ℕ → Expr) (f a : Tm) : inst θ (apT f a) = .app (inst θ f) (inst θ a) := rfl

theorem inst_foldl (θ : ℕ → Expr) :
    ∀ (items : List Tm) (base : Tm),
      inst θ (items.foldl apT base) = (items.map (inst θ)).foldl Expr.app (inst θ base)
  | [], _ => rfl
  | p :: ps, base => by
      rw [List.foldl_cons, inst_foldl θ ps (apT base p), inst_apT]
      rfl

/-- **The instance of a pattern is the row of its items' instances.** -/
@[simp] theorem inst_tupleP (θ : ℕ → Expr) (h : ℕ) (items : List Tm) :
    inst θ (tupleP h items) = tuple h (items.map (inst θ)) :=
  inst_foldl θ items _

theorem mem_vars_foldl {x : ℕ} :
    ∀ (items : List Tm) (base : Tm), x ∈ Term.freeVars (σ := rowSig) (items.foldl apT base) →
      x ∈ Term.freeVars (σ := rowSig) base ∨ ∃ t ∈ items, x ∈ Term.freeVars (σ := rowSig) t
  | [], _, member => Or.inl member
  | p :: ps, base, member => by
      rcases mem_vars_foldl ps (apT base p) member with inApp | ⟨t, inside, vars⟩
      · rcases mem_vars_app_cases inApp with inBase | inP
        · exact Or.inl inBase
        · exact Or.inr ⟨p, List.mem_cons_self, inP⟩
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ inside, vars⟩

/-- **The unknowns of a pattern are those of its items.** -/
theorem mem_vars_tupleP {x : ℕ} {h : ℕ} {items : List Tm}
    (member : x ∈ Term.freeVars (σ := rowSig) (tupleP h items)) :
    ∃ t ∈ items, x ∈ Term.freeVars (σ := rowSig) t := by
  rcases mem_vars_foldl items _ member with inHead | found
  · exact absurd inHead not_mem_vars_const
  · exact found

/-! ## Words of the ring -/

variable {n : ℕ}

/-- **A position of the ring, as a word.** -/
def posE (j : ZMod n) : Expr := .sym j.val

theorem posE_injective [NeZero n] : Function.Injective (posE (n := n)) := fun _ _ same =>
  ZMod.val_injective n (Expr.sym.inj same)

/-- **`(right i j)`**: position `j` is to the right of position `i`. -/
def rightRow (i j : ZMod n) : Expr := tuple 1 [posE i, posE j]

/-- The pattern `(right x y)`. -/
def rightP (x y : Tm) : Tm := tupleP 1 [x, y]

/-- **The ring**: one row `(right i (i + 1))` for each position. -/
noncomputable def ringBag (n : ℕ) [NeZero n] : Multiset Expr :=
  (Finset.univ : Finset (ZMod n)).val.map fun i => rightRow i (i + 1)

/-- **A row `(right a b)` of the ring is a position and the next one.** -/
theorem mem_ringBag [NeZero n] {a b : Expr} :
    tuple 1 [a, b] ∈ ringBag n ↔ ∃ i : ZMod n, posE i = a ∧ posE (i + 1) = b := by
  simp [ringBag, rightRow]

/-- The ring has no duplicate rows. -/
theorem ringBag_nodup [NeZero n] : (ringBag n).Nodup := by
  refine Multiset.Nodup.map (fun i j same => ?_) (Finset.nodup _)
  simp only [rightRow, tuple_eq_tuple, List.cons.injEq] at same
  exact posE_injective same.2.1

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
