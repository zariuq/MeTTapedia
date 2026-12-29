module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Generations

/-!
# Cellular automata on finite neighbourhoods, synchronized by their data

`Generations` runs an automaton of radius one on a ring. This module states the same theory for any finite
set of cells with `d` neighbour functions and a local rule reading a cell and its `d` neighbours
(`Automaton`). The ring of radius one is the instance `d = 2` (`ofRing`, `ofRing_value`). Hexagonal Life on a
torus is the instance `d = 6` (`CellularAutomata.HexLife`).

## The program

    (transform tick (read (cell $g $j $c) (next $g $h) (table $c $v0 .. $v(d-1) $v)
                     (nbr 0 $j $i0) .. (nbr (d-1) $j $i(d-1))
                     (cell $g $i0 $v0) .. (cell $g $i(d-1) $v(d-1)))
      (absent (cell $h $j $w))
      (make (cell $h $j $v)))

The neighbour relation is data: one row `(nbr k c n)` for each direction `k` and cell `c`. So is the local
rule: one row `(table c v0 .. v(d-1) v)` per neighbourhood.

## The theorems

* `rewrites_iff`: a rewrite of the program makes exactly one **ready** cell: not yet made, of a generation at
  most `T`, with the cell and its `d` neighbours of the generation before made. Its value is `value`.
* The run theory is stated once, for any step and any reading of its states as sets of made cells that
  makes one ready cell per step (`StepsByReady`): `path_reads`, `path_length_le`, `maximal_path`,
  `exists_maximal_path`. **Every maximal run from the first generation has `|C| * T` steps and ends in the
  box of every cell of generations `0` to `T`.**
* `stepsByReady_core`: the core step over the program, its states read as bags, is such a step. The same
  theory serves programs whose neighbour relation is given another way (`HexLife`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata

open Mettapedia.Logic.LP
open NamesOnTheStep (Expr)
open Presentation.Schematic
open LogicOverTheStep.StepSpan (Succ)
open Mettapedia.Computability.CellularAutomata

namespace Neighbourhoods

/-! ## Automata on finite neighbourhoods -/

/-- **An automaton on finite neighbourhoods**: `d` neighbour functions on a finite set of cells, a local rule
reading a cell and its neighbours, a horizon, words for values and cells, and the first generation. -/
structure Automaton (α C : Type) [Fintype C] [DecidableEq C] where
  d : ℕ
  nbr : Fin d → C → C
  rule : α → (Fin d → α) → α
  T : ℕ
  code : α ↪ ℕ
  place : C ↪ ℕ
  start : C → α

namespace Automaton

variable {α C : Type} [Fintype C] [DecidableEq C] (M : Automaton α C)

/-- **The generations**: the first, then the local rule at every cell and its neighbours. -/
def value : ℕ → C → α
  | 0, c => M.start c
  | g + 1, c => M.rule (value g c) fun k => value g (M.nbr k c)

theorem value_succ (g : ℕ) (c : C) : M.value (g + 1) c = M.rule (M.value g c) fun k => M.value g (M.nbr k c) :=
  rfl

/-! ## Made cells -/

/-- The cells of generations `0` to `T`. -/
def box : Finset (ℕ × C) := Finset.range (M.T + 1) ×ˢ Finset.univ

/-- The cells of the first generation. -/
def firstRow (_M : Automaton α C) : Finset (ℕ × C) := {0} ×ˢ Finset.univ

/-- **A valid set of made cells**: the first generation, within the box. -/
def Valid (S : Finset (ℕ × C)) : Prop := M.firstRow ⊆ S ∧ S ⊆ M.box

/-- **A ready cell**: of a generation at most `T`, not yet made, the cell and its neighbours below made. -/
def Ready (S : Finset (ℕ × C)) (g : ℕ) (c : C) : Prop :=
  g < M.T ∧ (g, c) ∈ S ∧ (∀ k, (g, M.nbr k c) ∈ S) ∧ (g + 1, c) ∉ S

theorem valid_firstRow : M.Valid M.firstRow := by
  refine ⟨subset_refl _, fun p inside => ?_⟩
  simp only [firstRow, box, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
    Finset.mem_range] at inside ⊢
  omega

theorem valid_insert {S : Finset (ℕ × C)} (valid : M.Valid S) {g : ℕ} {c : C} (ready : M.Ready S g c) :
    M.Valid (insert (g + 1, c) S) := by
  refine ⟨valid.1.trans (Finset.subset_insert _ _), Finset.insert_subset ?_ valid.2⟩
  simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  exact Nat.succ_lt_succ ready.1

theorem card_insert_ready {S : Finset (ℕ × C)} {g : ℕ} {c : C} (ready : M.Ready S g c) :
    (insert (g + 1, c) S).card = S.card + 1 :=
  Finset.card_insert_of_notMem ready.2.2.2

theorem card_box : M.box.card = (M.T + 1) * Fintype.card C := by
  simp [box, Finset.card_product]

theorem card_firstRow : M.firstRow.card = Fintype.card C := by
  simp [firstRow]

/-- **Where no cell is ready, every cell of the box is made.** -/
theorem eq_box_of_not_ready {S : Finset (ℕ × C)} (valid : M.Valid S) (none : ∀ g c, ¬ M.Ready S g c) :
    S = M.box := by
  refine Finset.Subset.antisymm valid.2 fun p inBox => ?_
  by_contra missing
  classical
  have exists_missing : ∃ h, ∃ c : C, (h, c) ∈ M.box ∧ (h, c) ∉ S := ⟨p.1, p.2, inBox, missing⟩
  obtain ⟨c, inBox', missing'⟩ := Nat.find_spec exists_missing
  have least : ∀ h < Nat.find exists_missing, ∀ c' : C, (h, c') ∈ M.box → (h, c') ∈ S := by
    intro h below c' inside
    by_contra notIn
    exact Nat.find_min exists_missing below ⟨c', inside, notIn⟩
  have bounded : Nat.find exists_missing ≤ M.T := by
    have inRange := (Finset.mem_product.mp inBox').1
    rw [Finset.mem_range] at inRange
    omega
  cases hfind : Nat.find exists_missing with
  | zero =>
      rw [hfind] at missing'
      exact missing' (valid.1 (by simp [firstRow]))
  | succ g =>
      rw [hfind] at missing' bounded least
      have inBoxBelow : ∀ c' : C, (g, c') ∈ M.box := fun c' => by
        simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        omega
      exact none g c ⟨by omega, least g (by omega) _ (inBoxBelow _),
        fun k => least g (by omega) _ (inBoxBelow _), missing'⟩

/-! ## Runs of any step that makes one ready cell at a time -/

section Runs

variable {State : Type*}

/-- **A step that makes one ready cell at a time**, for a reading of its states as sets of made cells: every
step from a state that reads as a valid set makes one ready cell, and every ready cell is made by a step. -/
structure StepsByReady (Step : State → State → Prop) (Reads : State → Finset (ℕ × C) → Prop) : Prop where
  backward : ∀ {s s' : State} {S : Finset (ℕ × C)}, M.Valid S → Reads s S → Step s s' →
    ∃ g c, M.Ready S g c ∧ Reads s' (insert (g + 1, c) S)
  forward : ∀ {s : State} {S : Finset (ℕ × C)} {g : ℕ} {c : C}, M.Valid S → Reads s S → M.Ready S g c →
    ∃ s', Step s s' ∧ Reads s' (insert (g + 1, c) S)

/-- Paths of a relation, with their length. -/
inductive Path (Step : State → State → Prop) : ℕ → State → State → Prop
  | refl (s : State) : Path Step 0 s s
  | tail {k : ℕ} {s s' s'' : State} : Path Step k s s' → Step s' s'' → Path Step (k + 1) s s''

theorem Path.cons {Step : State → State → Prop} {s s₁ : State} (first : Step s s₁) :
    ∀ {k : ℕ} {s' : State}, Path Step k s₁ s' → Path Step (k + 1) s s'
  | _, _, .refl _ => (Path.refl s).tail first
  | _, _, .tail rest last => (Path.cons first rest).tail last

theorem path_of_reflTransGen {Step : State → State → Prop} {s s' : State}
    (path : Relation.ReflTransGen Step s s') : ∃ k, Path Step k s s' := by
  induction path with
  | refl => exact ⟨0, .refl s⟩
  | tail _ last ih =>
      obtain ⟨k, path⟩ := ih
      exact ⟨k + 1, path.tail last⟩

variable {M} {Step : State → State → Prop} {Reads : State → Finset (ℕ × C) → Prop}
  (steps : M.StepsByReady Step Reads)
include steps

/-- **Along a path, each step makes one ready cell.** -/
theorem path_reads {k : ℕ} {s s' : State} (path : Path Step k s s') {S : Finset (ℕ × C)} (valid : M.Valid S)
    (reads : Reads s S) : ∃ S', M.Valid S' ∧ Reads s' S' ∧ S'.card = S.card + k := by
  induction path with
  | refl => exact ⟨S, valid, reads, rfl⟩
  | tail _ last ih =>
      obtain ⟨S₁, valid₁, reads₁, card₁⟩ := ih reads
      obtain ⟨g, c, ready, reads₂⟩ := steps.backward valid₁ reads₁ last
      exact ⟨_, M.valid_insert valid₁ ready, reads₂, by rw [M.card_insert_ready ready, card₁]; rfl⟩

/-- **No path from the first generation is longer than `|C| * T`.** -/
theorem path_length_le {k : ℕ} {s s' : State} (path : Path Step k s s') (reads : Reads s M.firstRow) :
    k ≤ Fintype.card C * M.T := by
  obtain ⟨S', valid, -, card⟩ := path_reads steps path M.valid_firstRow reads
  have within := Finset.card_le_card valid.2
  rw [card, card_firstRow, card_box] at within
  nlinarith [within]

/-- **A state with no step is one where no cell is ready.** -/
theorem not_ready_of_stuck {s : State} {S : Finset (ℕ × C)} (valid : M.Valid S) (reads : Reads s S)
    (stuck : ∀ s', ¬ Step s s') : ∀ g c, ¬ M.Ready S g c := by
  intro g c ready
  obtain ⟨s', step, -⟩ := steps.forward valid reads ready
  exact stuck s' step

/-- **Every maximal path from the first generation has `|C| * T` steps and ends in the box.** -/
theorem maximal_path {k : ℕ} {s s' : State} (path : Path Step k s s') (reads : Reads s M.firstRow)
    (stuck : ∀ s'', ¬ Step s' s'') : k = Fintype.card C * M.T ∧ Reads s' M.box := by
  obtain ⟨S', valid, last, card⟩ := path_reads steps path M.valid_firstRow reads
  have full : S' = M.box := M.eq_box_of_not_ready valid (not_ready_of_stuck steps valid last stuck)
  subst full
  rw [card_box, card_firstRow] at card
  refine ⟨?_, last⟩
  have : (M.T + 1) * Fintype.card C = Fintype.card C * M.T + Fintype.card C := by ring
  omega

/-- **A maximal path exists** from every state that reads as a valid set. -/
theorem exists_maximal_path :
    ∀ (gap : ℕ) {s : State} {S : Finset (ℕ × C)}, M.box.card - S.card = gap → M.Valid S → Reads s S →
      ∃ k s', Path Step k s s' ∧ ∀ s'', ¬ Step s' s''
  | 0, s, S, gap, valid, reads => by
      refine ⟨0, s, .refl s, fun s' step => ?_⟩
      obtain ⟨g, c, ready, -⟩ := steps.backward valid reads step
      have within := Finset.card_le_card (M.valid_insert valid ready).2
      rw [M.card_insert_ready ready] at within
      omega
  | gap + 1, s, S, gapEq, valid, reads => by
      by_cases someReady : ∃ g c, M.Ready S g c
      · obtain ⟨g, c, ready⟩ := someReady
        obtain ⟨s₁, step, reads₁⟩ := steps.forward valid reads ready
        have gap' : M.box.card - (insert (g + 1, c) S).card = gap := by
          rw [M.card_insert_ready ready]
          omega
        obtain ⟨k, s', path, stuck⟩ := exists_maximal_path gap gap' (M.valid_insert valid ready) reads₁
        exact ⟨k + 1, s', Path.cons step path, stuck⟩
      · refine ⟨0, s, .refl s, fun s' step => ?_⟩
        obtain ⟨g, c, ready, -⟩ := steps.backward valid reads step
        exact someReady ⟨g, c, ready⟩

end Runs

end Automaton

/-! ## The program -/

/-- The pattern `(cell g j v)`. -/
def cellP (g j v : Tm) : Tm := tupleP 0 [g, j, v]

/-- The pattern `(nbr k j i)`. -/
def nbrP (k : ℕ) (j i : Tm) : Tm := tupleP 1 [.const (.sym k), j, i]

/-- The pattern `(next g h)`. -/
def nextP (g h : Tm) : Tm := tupleP 2 [g, h]

/-- The pattern `(table c v0 .. v(d-1) v)`. -/
def tableP (c : Tm) (vs : List Tm) (v : Tm) : Tm := tupleP 3 (c :: vs ++ [v])

/-- The reads of the rule `tick`: the cell, the next generation, the table, and for each direction its neighbour
and the neighbour's cell. -/
def tickReads (d : ℕ) : List Tm :=
  [cellP (.var 0) (.var 1) (.var 2), nextP (.var 0) (.var 3),
    tableP (.var 2) (List.ofFn fun k : Fin d => .var (6 + d + k)) (.var 4)] ++
    List.ofFn (fun k : Fin d => nbrP k (.var 1) (.var (6 + k))) ++
    List.ofFn (fun k : Fin d => cellP (.var 0) (.var (6 + k)) (.var (6 + d + k)))

/-- **The rule `tick`** for `d` neighbours. Unknowns: `$g = 0`, `$j = 1`, `$c = 2`, `$h = 3`, `$v = 4`, `$w = 5`,
`$i_k = 6 + k`, `$v_k = 6 + d + k`. -/
def tickRule (d : ℕ) : SRule :=
  ⟨PUnit.unit, ⟨[], tickReads d, [], [.predicate .none (cellP (.var 3) (.var 1) (.var 5))],
    [cellP (.var 3) (.var 1) (.var 4)]⟩, []⟩

/-- **The program**: the one rule. -/
def program (d : ℕ) : List SRule := [tickRule d]

theorem mem_vars_foldl_of {x : ℕ} :
    ∀ (items : List Tm) (base : Tm), (x ∈ Term.freeVars (σ := rowSig) base ∨
      ∃ t ∈ items, x ∈ Term.freeVars (σ := rowSig) t) → x ∈ Term.freeVars (σ := rowSig) (items.foldl apT base)
  | [], _, .inl inBase => inBase
  | [], _, .inr ⟨_, inside, _⟩ => absurd inside List.not_mem_nil
  | p :: ps, base, found => by
      refine mem_vars_foldl_of ps (apT base p) ?_
      rcases found with inBase | ⟨t, inside, vars⟩
      · exact Or.inl (mem_vars_head inBase)
      · rcases List.mem_cons.mp inside with rfl | later
        · exact Or.inl (mem_vars_tail vars)
        · exact Or.inr ⟨t, later, vars⟩

theorem mem_vars_tupleP_of {x h : ℕ} {items : List Tm} {t : Tm} (inside : t ∈ items)
    (vars : x ∈ Term.freeVars (σ := rowSig) t) : x ∈ Term.freeVars (σ := rowSig) (tupleP h items) :=
  mem_vars_foldl_of items _ (Or.inr ⟨t, inside, vars⟩)

theorem bound_tick_one (d : ℕ) : Bound (tickRule d) 1 :=
  ⟨cellP (.var 0) (.var 1) (.var 2), by simp [tickRule, tickReads],
    mem_vars_tupleP_of (t := .var 1) (by simp) (mem_vars_var.mpr rfl)⟩

theorem bound_tick_three (d : ℕ) : Bound (tickRule d) 3 :=
  ⟨nextP (.var 0) (.var 3), by simp [tickRule, tickReads],
    mem_vars_tupleP_of (t := .var 3) (by simp) (mem_vars_var.mpr rfl)⟩

theorem bound_tick_four (d : ℕ) : Bound (tickRule d) 4 :=
  ⟨tableP (.var 2) (List.ofFn fun k : Fin d => .var (6 + d + k)) (.var 4), by simp [tickRule, tickReads],
    mem_vars_tupleP_of (t := .var 4) (by simp) (mem_vars_var.mpr rfl)⟩

/-- The absence's own unknown `$w` is bound by no pattern. -/
theorem not_bound_five (d : ℕ) : ¬ Bound (tickRule d) 5 := by
  rintro ⟨t, member, vars⟩
  simp only [tickRule, List.nil_append, tickReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn] at member
  have small : ∀ {ts : List Tm} {h : ℕ}, (∀ s ∈ ts, ∀ y ∈ Term.freeVars (σ := rowSig) s, y ≠ 5) →
      5 ∉ Term.freeVars (σ := rowSig) (tupleP h ts) := by
    intro ts h each inside
    obtain ⟨s, inTs, inS⟩ := mem_vars_tupleP inside
    exact each s inTs 5 inS rfl
  have var : ∀ {y z : ℕ}, z ≠ 5 → y ∈ Term.freeVars (σ := rowSig) (.var z : Tm) → y ≠ 5 := by
    intro y z ne inside
    rw [mem_vars_var.mp inside]
    exact ne
  have konst : ∀ {y k : ℕ}, y ∈ Term.freeVars (σ := rowSig) (.const (.sym k) : Tm) → y ≠ 5 :=
    fun inside => absurd inside not_mem_vars_const
  rcases member with ((rfl | rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · refine small ?_ vars
    intro s inside y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl <;> exact var (by decide)
  · refine small ?_ vars
    intro s inside y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> exact var (by decide)
  · refine small ?_ vars
    intro s inside y
    simp only [List.mem_cons, List.mem_append, List.mem_ofFn, List.not_mem_nil, or_false] at inside
    rcases inside with (rfl | ⟨k, rfl⟩) | rfl
    · exact var (by decide)
    · exact var (by omega)
    · exact var (by decide)
  · refine small ?_ vars
    intro s inside y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact konst
    · exact var (by decide)
    · exact var (by omega)
  · refine small ?_ vars
    intro s inside y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact var (by decide)
    · exact var (by omega)
    · exact var (by omega)

theorem tickRule_fragment (d : ℕ) : RangeRestrictedTested (tickRule d) := by
  refine ⟨rfl, fun t member x vars => ?_⟩
  simp only [boundWritten, tickRule, List.map_nil, List.append_nil, List.flatMap_cons, List.flatMap_nil,
    boundTerms, List.nil_append, List.mem_singleton] at member
  subst member
  obtain ⟨s, inside, inS⟩ := mem_vars_tupleP vars
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · rw [mem_vars_var.mp inS]
    exact bound_tick_three d
  · rw [mem_vars_var.mp inS]
    exact bound_tick_one d
  · rw [mem_vars_var.mp inS]
    exact bound_tick_four d

theorem program_fragment (d : ℕ) : ∀ r ∈ program d, RangeRestrictedTested r := by
  intro r member
  rw [List.mem_singleton.mp member]
  exact tickRule_fragment d

/-! ## Rows of an automaton -/

namespace Automaton

variable {α C : Type} [Fintype C] [DecidableEq C] (M : Automaton α C)

/-- A value, as a word. -/
def valE (a : α) : Expr := .sym (M.code a)

/-- A cell, as a word. -/
def placeE (c : C) : Expr := .sym (M.place c)

/-- A generation, as a word. -/
def genE (g : ℕ) : Expr := .sym g

theorem valE_injective : Function.Injective M.valE := fun _ _ same => M.code.injective (Expr.sym.inj same)

theorem placeE_injective : Function.Injective M.placeE := fun _ _ same => M.place.injective (Expr.sym.inj same)

theorem genE_injective : Function.Injective genE := fun _ _ same => Expr.sym.inj same

/-- `(cell g c a)`. -/
def cellRow (g : ℕ) (c : C) (a : α) : Expr := tuple 0 [genE g, M.placeE c, M.valE a]

/-- `(nbr k c n)` for the neighbour `n` of `c` in direction `k`. -/
def nbrRow (k : Fin M.d) (c : C) : Expr := tuple 1 [.sym k, M.placeE c, M.placeE (M.nbr k c)]

/-- `(next g h)`. -/
def nextRow (g : ℕ) : Expr := tuple 2 [genE g, genE (g + 1)]

/-- `(table c v0 .. v(d-1) v)`. -/
def tableRow (a : α) (vs : Fin M.d → α) : Expr :=
  tuple 3 (M.valE a :: List.ofFn (M.valE ∘ vs) ++ [M.valE (M.rule a vs)])

variable [Fintype α]

/-- The table: one row per neighbourhood. -/
noncomputable def tableBag : Multiset Expr :=
  (Finset.univ : Finset (α × (Fin M.d → α))).val.map fun x => M.tableRow x.1 x.2

/-- The neighbour relation: one row per direction and cell. -/
noncomputable def nbrBag : Multiset Expr := (Finset.univ : Finset (Fin M.d × C)).val.map fun x => M.nbrRow x.1 x.2

/-- The generations. -/
noncomputable def nextBag : Multiset Expr := (Finset.range M.T).val.map nextRow

/-- The cells of a set, each with its value. -/
noncomputable def cellBag (S : Finset (ℕ × C)) : Multiset Expr :=
  S.val.map fun p => M.cellRow p.1 p.2 (M.value p.1 p.2)

/-- **The bag of a set of made cells**: the table, the neighbour relation, the generations and the cells. -/
noncomputable def bag (S : Finset (ℕ × C)) : Multiset Expr := M.tableBag + M.nbrBag + M.nextBag + M.cellBag S

theorem mem_bag_cell {S : Finset (ℕ × C)} {a b c : Expr} :
    tuple 0 [a, b, c] ∈ M.bag S ↔ ∃ p ∈ S, genE p.1 = a ∧ M.placeE p.2 = b ∧ M.valE (M.value p.1 p.2) = c := by
  simp [bag, tableBag, nbrBag, nextBag, cellBag, tableRow, nbrRow, nextRow, cellRow]

theorem mem_bag_nbr {S : Finset (ℕ × C)} {a b c : Expr} :
    tuple 1 [a, b, c] ∈ M.bag S ↔ ∃ (k : Fin M.d) (c' : C), .sym k = a ∧ M.placeE c' = b ∧ M.placeE (M.nbr k c') = c := by
  simp [bag, tableBag, nbrBag, nextBag, cellBag, tableRow, nbrRow, nextRow, cellRow]

theorem mem_bag_next {S : Finset (ℕ × C)} {a b : Expr} :
    tuple 2 [a, b] ∈ M.bag S ↔ ∃ g < M.T, genE g = a ∧ genE (g + 1) = b := by
  simp [bag, tableBag, nbrBag, nextBag, cellBag, tableRow, nbrRow, nextRow, cellRow]

theorem mem_bag_table {S : Finset (ℕ × C)} {items : List Expr} :
    tuple 3 items ∈ M.bag S ↔
      ∃ (a : α) (vs : Fin M.d → α), M.valE a :: List.ofFn (M.valE ∘ vs) ++ [M.valE (M.rule a vs)] = items := by
  simp [bag, tableBag, nbrBag, nextBag, cellBag, tableRow, nbrRow, nextRow, cellRow]

theorem bag_insert {S : Finset (ℕ × C)} {p : ℕ × C} (fresh : p ∉ S) :
    M.bag (insert p S) = M.cellRow p.1 p.2 (M.value p.1 p.2) ::ₘ M.bag S := by
  simp only [bag, cellBag, Finset.insert_val_of_notMem fresh, Multiset.map_cons, Multiset.add_cons]

/-! ## The rewrites of the program -/

/-- The instantiation of the rule `tick` that makes the cell `c` of generation `m + 1`. -/
noncomputable def tickθ (m : ℕ) (c : C) (x : ℕ) : Expr :=
  if x < 6 then [genE m, M.placeE c, M.valE (M.value m c), genE (m + 1), M.valE (M.value (m + 1) c), .sym 0].getD x
    (.sym 0)
  else if h : x - 6 < M.d then M.placeE (M.nbr ⟨x - 6, h⟩ c)
  else if h' : x - 6 - M.d < M.d then M.valE (M.value m (M.nbr ⟨x - 6 - M.d, h'⟩ c))
  else .sym 0

omit [Fintype α] in
theorem tickθ_neighbour (m : ℕ) (c : C) (k : Fin M.d) : M.tickθ m c (6 + k) = M.placeE (M.nbr k c) := by
  unfold tickθ
  have first : ¬ 6 + (k : ℕ) < 6 := by omega
  have second : 6 + (k : ℕ) - 6 < M.d := by omega
  simp only [first, second, ↓reduceIte, ↓reduceDIte]
  exact congrArg (fun i => M.placeE (M.nbr i c)) (Fin.ext (by simp))

omit [Fintype α] in
theorem tickθ_value (m : ℕ) (c : C) (k : Fin M.d) :
    M.tickθ m c (6 + M.d + k) = M.valE (M.value m (M.nbr k c)) := by
  unfold tickθ
  have first : ¬ 6 + M.d + ↑k < 6 := by omega
  have second : ¬ 6 + M.d + ↑k - 6 < M.d := by omega
  have third : 6 + M.d + ↑k - 6 - M.d < M.d := by omega
  simp only [first, second, third, ↓reduceIte, ↓reduceDIte]
  exact congrArg (fun i => M.valE (M.value m (M.nbr i c))) (Fin.ext (by simp; omega))

/-- **A rewrite of the program makes one ready cell, with its value; every ready cell is made by one.** -/
theorem rewrites_iff (S : Finset (ℕ × C)) (bag' : Multiset Expr) :
    TestedRewrites (program M.d) (M.bag S) bag' ↔
      ∃ g c, M.Ready S g c ∧ bag' = M.bag (insert (g + 1, c) S) := by
  constructor
  · rintro ⟨r, member, θ, rest, split, readsIn, -, checks, rfl⟩
    obtain rfl := List.mem_singleton.mp member
    have restEq : rest = M.bag S := by simpa [tickRule] using split
    subst restEq
    have readAt : ∀ q ∈ tickReads M.d, inst θ q ∈ M.bag S := readsIn
    have c0 := readAt (cellP (.var 0) (.var 1) (.var 2)) (by simp [tickReads])
    have nx := readAt (nextP (.var 0) (.var 3)) (by simp [tickReads])
    have tb := readAt (tableP (.var 2) (List.ofFn fun k : Fin M.d => .var (6 + M.d + k)) (.var 4))
      (by simp [tickReads])
    have nb : ∀ k : Fin M.d, inst θ (nbrP k (.var 1) (.var (6 + k))) ∈ M.bag S := fun k =>
      readAt _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
    have cn : ∀ k : Fin M.d, inst θ (cellP (.var 0) (.var (6 + k)) (.var (6 + M.d + k))) ∈ M.bag S := fun k =>
      readAt _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
    simp only [cellP, nextP, tableP, inst_tupleP, List.map_cons, List.map_nil, List.map_append, List.map_ofFn,
      inst] at c0 nx tb
    obtain ⟨p, inS, gp, jp, vp⟩ := M.mem_bag_cell.mp c0
    obtain ⟨m, below, ng, nh⟩ := M.mem_bag_next.mp nx
    obtain ⟨a₀, vs, table⟩ := M.mem_bag_table.mp tb
    have pm : p.1 = m := genE_injective (gp.trans ng.symm)
    have neighbour : ∀ k : Fin M.d, θ (6 + k) = M.placeE (M.nbr k p.2) := by
      intro k
      have this := nb k
      simp only [nbrP, inst_tupleP, List.map_cons, List.map_nil, inst] at this
      obtain ⟨k', c', ks, cs, ns⟩ := M.mem_bag_nbr.mp this
      have kk : k' = k := Fin.ext (Expr.sym.inj ks)
      have cc : c' = p.2 := M.placeE_injective (cs.trans jp.symm)
      subst kk cc
      exact ns.symm
    have neighbourValue : ∀ k : Fin M.d, θ (6 + M.d + k) = M.valE (M.value m (M.nbr k p.2)) ∧
        (m, M.nbr k p.2) ∈ S := by
      intro k
      have this := cn k
      simp only [cellP, inst_tupleP, List.map_cons, List.map_nil, inst] at this
      obtain ⟨q, inQ, gq, jq, vq⟩ := M.mem_bag_cell.mp this
      have qm : q.1 = m := genE_injective (gq.trans (gp.symm.trans (congrArg genE pm)))
      have qc : q.2 = M.nbr k p.2 := M.placeE_injective (jq.trans (neighbour k))
      have qEq : q = (m, M.nbr k p.2) := Prod.ext qm qc
      subst qEq
      exact ⟨vq.symm, inQ⟩
    simp only [List.cons_append, List.cons.injEq] at table
    obtain ⟨headEq, rest⟩ := table
    have lengths : (List.ofFn (M.valE ∘ vs)).length = (List.ofFn fun k : Fin M.d => θ (6 + M.d + ↑k)).length := by
      simp
    obtain ⟨middle, lastEq⟩ := List.append_inj rest lengths
    have lastEq' : M.valE (M.rule a₀ vs) = θ 4 := List.singleton_inj.mp lastEq
    have a₀Eq : a₀ = M.value m p.2 := M.valE_injective (headEq.trans (vp.symm.trans (by rw [pm])))
    have vsEq : vs = fun k => M.value m (M.nbr k p.2) := by
      funext k
      have := congrArg (fun l => l[k.1]?) middle
      simp only [List.getElem?_ofFn, Function.comp] at this
      have entry : M.valE (vs k) = θ (6 + M.d + k) := by simpa [inst] using this
      exact M.valE_injective (entry.trans (neighbourValue k).1)
    have made : θ 4 = M.valE (M.value (m + 1) p.2) := by
      rw [← lastEq', a₀Eq, vsEq, value_succ]
    have absent : (m + 1, p.2) ∉ S := by
      intro inside
      have test := checks (.predicate .none (cellP (.var 3) (.var 1) (.var 5))) (by simp [tickRule])
      refine test (Function.update θ 5 (M.valE (M.value (m + 1) p.2))) (fun x bound => ?_) ?_
      · have notW : x ≠ 5 := fun same => not_bound_five M.d (same ▸ bound)
        exact Function.update_of_ne notW _ _
      · simp only [cellP, inst_tupleP, List.map_cons, List.map_nil, inst, Function.update_of_ne
          (show (3 : ℕ) ≠ 5 by decide), Function.update_of_ne (show (1 : ℕ) ≠ 5 by decide),
          Function.update_self]
        rw [← nh, ← jp]
        exact M.mem_bag_cell.mpr ⟨(m + 1, p.2), inside, rfl, rfl, rfl⟩
    refine ⟨m, p.2, ⟨below, pm ▸ inS, fun k => (neighbourValue k).2, absent⟩, ?_⟩
    rw [M.bag_insert absent]
    simp only [tickRule, cellP, inst_tupleP, List.map_cons, List.map_nil, inst, Multiset.coe_singleton,
      Multiset.singleton_add]
    rw [← nh, ← jp, made]
    rfl
  · rintro ⟨m, c, ⟨below, here, around, absent⟩, rfl⟩
    let θ := M.tickθ m c
    refine ⟨tickRule M.d, List.mem_singleton_self _, θ, M.bag S, by simp [tickRule], ?_,
      fun e member => by simp [tickRule] at member, ?_, ?_⟩
    · intro q member
      change q ∈ tickReads M.d at member
      simp only [tickReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at member
      rcases member with ((rfl | rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · simp only [cellP, inst_tupleP, List.map_cons, List.map_nil, inst]
        exact M.mem_bag_cell.mpr ⟨(m, c), here, rfl, rfl, rfl⟩
      · simp only [nextP, inst_tupleP, List.map_cons, List.map_nil, inst]
        exact M.mem_bag_next.mpr ⟨m, below, rfl, rfl⟩
      · simp only [tableP, inst_tupleP, List.map_cons, List.map_append, List.map_ofFn, List.map_nil, inst]
        refine M.mem_bag_table.mpr ⟨M.value m c, fun k => M.value m (M.nbr k c), ?_⟩
        simp only [List.cons_append, List.cons.injEq]
        refine ⟨rfl, ?_⟩
        congr 1
        apply List.ext_getElem (by simp)
        intro i one two
        simp only [List.getElem_ofFn, Function.comp]
        exact (M.tickθ_value m c ⟨i, by simpa using one⟩).symm
      · simp only [nbrP, inst_tupleP, List.map_cons, List.map_nil, inst]
        exact M.mem_bag_nbr.mpr ⟨k, c, rfl, rfl, (M.tickθ_neighbour m c k).symm⟩
      · simp only [cellP, inst_tupleP, List.map_cons, List.map_nil, inst]
        exact M.mem_bag_cell.mpr ⟨(m, M.nbr k c), around k, rfl, (M.tickθ_neighbour m c k).symm,
          (M.tickθ_value m c k).symm⟩
    · intro check member
      simp only [tickRule, List.mem_singleton] at member
      subst member
      intro θ' agree inside
      simp only [cellP, inst_tupleP, List.map_cons, List.map_nil, inst, agree 3 (bound_tick_three M.d),
        agree 1 (bound_tick_one M.d)] at inside
      obtain ⟨p, inS, gp, jp, -⟩ := M.mem_bag_cell.mp inside
      have same : p = (m + 1, c) :=
        Prod.ext (genE_injective (gp : genE p.1 = genE (m + 1))) (M.placeE_injective (jp : M.placeE p.2 = M.placeE c))
      exact absent (same ▸ inS)
    · rw [M.bag_insert absent]
      simp only [tickRule, cellP, inst_tupleP, List.map_cons, List.map_nil, inst, Multiset.coe_singleton,
        Multiset.singleton_add]
      rfl

/-! ## The core step makes one ready cell at a time -/

variable {O : Type} [DecidableEq O]

/-- **The core step over the program**, its states read as the bags of sets of made cells, makes one ready cell
at a time. -/
theorem stepsByReady_core [Infinite O] :
    M.StepsByReady (Succ (schematicStep O (program M.d)).toStep) fun s S => ReadsBag s (M.bag S) where
  backward := by
    rintro s _ S - reads ⟨g, admitted, rfl⟩
    obtain ⟨bag', rewrites, reads'⟩ := readsBag_backward_tested (program_fragment M.d) reads g admitted
    obtain ⟨m, c, ready, rfl⟩ := (M.rewrites_iff S bag').mp rewrites
    exact ⟨m, c, ready, reads'⟩
  forward := by
    intro s S m c _ reads ready
    obtain ⟨g, admitted, reads'⟩ := readsBag_forward_tested (program_fragment M.d) reads
      ((M.rewrites_iff S _).mpr ⟨m, c, ready, rfl⟩)
    exact ⟨_, ⟨g, admitted, rfl⟩, reads'⟩

/-- **Every maximal run of the core step from the first generation has `|C| * T` firings and ends in a state that
reads as the box of every cell of generations `0` to `T`.** -/
theorem maximal_run [Infinite O] {k : ℕ} {s s' : SState O}
    (path : Path (Succ (schematicStep O (program M.d)).toStep) k s s') (reads : ReadsBag s (M.bag M.firstRow))
    (stuck : ∀ s'', ¬ Succ (schematicStep O (program M.d)).toStep s' s'') :
    k = Fintype.card C * M.T ∧ ReadsBag s' (M.bag M.box) :=
  maximal_path (M.stepsByReady_core (O := O)) path reads stuck

/-- **A maximal run exists** from the first generation. -/
theorem exists_maximal_run [Infinite O] {s : SState O} (reads : ReadsBag s (M.bag M.firstRow)) :
    ∃ k s', Path (Succ (schematicStep O (program M.d)).toStep) k s s' ∧
      ∀ s'', ¬ Succ (schematicStep O (program M.d)).toStep s' s'' :=
  exists_maximal_path (M.stepsByReady_core (O := O)) _ rfl M.valid_firstRow reads

/-- The cells of the box are in the final bag exactly with their values. -/
theorem mem_bag_box (g : ℕ) (c : C) (a : α) :
    M.cellRow g c a ∈ M.bag M.box ↔ g ≤ M.T ∧ a = M.value g c := by
  rw [cellRow, mem_bag_cell]
  constructor
  · rintro ⟨p, inside, gp, jp, vp⟩
    have same : p = (g, c) := Prod.ext (genE_injective gp) (M.placeE_injective jp)
    subst same
    simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at inside
    exact ⟨by omega, (M.valE_injective vp).symm⟩
  · rintro ⟨below, rfl⟩
    refine ⟨(g, c), ?_, rfl, rfl, rfl⟩
    simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega

end Automaton

/-! ## The ring of radius one is the instance `d = 2` -/

/-- **The ring automaton as an automaton on neighbourhoods**: the left neighbour in direction `0`, the right
one in direction `1`. -/
def ofRing {α : Type} (M : CellularAutomata.Automaton α) : Automaton α (ZMod M.n) where
  d := 2
  nbr k j := if k = 0 then j - 1 else j + 1
  rule c vs := M.rule (vs 0) c (vs 1)
  T := M.T
  code := M.code
  place := ⟨ZMod.val, ZMod.val_injective M.n⟩
  start := M.start

theorem ofRing_value {α : Type} (M : CellularAutomata.Automaton α) :
    ∀ (g : ℕ) (j : ZMod M.n), (ofRing M).value g j = M.value g j
  | 0, j => by
      show M.start j = ringGeneration M.rule M.start 0 j
      rw [ringGeneration_zero]
  | g + 1, j => by
      rw [Automaton.value_succ, CellularAutomata.Automaton.value_succ]
      simp only [ofRing_value M g]
      rfl

#print axioms Automaton.eq_box_of_not_ready
#print axioms Automaton.path_reads
#print axioms Automaton.maximal_path
#print axioms Automaton.exists_maximal_path
#print axioms tickRule_fragment
#print axioms Automaton.rewrites_iff
#print axioms Automaton.stepsByReady_core
#print axioms Automaton.maximal_run
#print axioms Automaton.exists_maximal_run
#print axioms Automaton.mem_bag_box
#print axioms ofRing_value

end Neighbourhoods

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
