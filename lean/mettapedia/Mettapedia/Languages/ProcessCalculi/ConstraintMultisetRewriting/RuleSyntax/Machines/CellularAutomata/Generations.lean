module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Rows

/-!
# A cellular automaton synchronized by its data

The program `r110_generations.tcalc` runs Rule 110 on a ring with the generation in every cell row:

    (transform tick (read (cell $g $i $l) (cell $g $j $c) (cell $g $k $r) (right $i $j) (right $j $k)
                     (next $g $h) (r110 $l $c $r $v))
      (absent (cell $h $j $w))
      (make (cell $h $j $v)))

`tickRule` is this rule, with the table row `(table l c r v)` for `(r110 l c r v)`. It does not depend on the
automaton: the ring, the horizon and the local rule are data (`Automaton`), held by the rows `(right i j)`,
`(next g h)` for `g < T`, and one row `(table l c r v)` for each neighbourhood. The rule only reads and makes,
and its absence reads the entry state. The step is `RuleSyntax.step`, one match at a time (the discipline
`one`), read on bags by `TestedRewriting`.

## On bags (`testedRewrites_iff`)

A bag of the program holds the static rows and the cells of a set `S` of coordinates, each with its value in
`ringGeneration` (`Automaton.bag`). A rewrite makes exactly one cell that is **ready**: not yet made, of a
generation at most `T`, with its three cells of the generation before made (`Automaton.Ready`). Its value is
the local rule at those three cells, which is `ringGeneration` there (`ringGeneration_succ_apply`).

## The theorems

* `maximal_run`: **every maximal run of the step from the first generation has exactly `n * T` firings, each
  making one new cell, and ends in a state that reads as the bag of every cell of generations `0` to `T`**:
  one store, whatever the order of the firings.
* `exists_maximal_run`: a maximal run exists from every such state; `run_length_le`: no run is longer.
* `mem_bag_box`, `bag_box_nodup`: that store holds, at each cell of the box, the value of `ringGeneration`
  and no other, once; by `generation_eq_lineOf` it is `generation` of the periodic line.
* `applications_compared`: the run applies the local rule `n * T` times; main8's tabulated executor computes
  the `n` cells of generation `T` with `n * T ^ 2` applications, the recursive one with
  `n * ((3 ^ T - 1) / 2)`.
* `rule110_final`: the instance of `r110_generations.tcalc`, Rule 110 on eight cells to generation four.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata

open Mettapedia.Logic.LP
open NamesOnTheStep (Expr)
open Presentation.Schematic
open Mettapedia.Computability.CellularAutomata

namespace Generations

/-! ## The program -/

/-- The unknowns `$g $i $l $j $c $k $r $h $v $w`. -/
abbrev uG : Tm := .var 0
abbrev uI : Tm := .var 1
abbrev uL : Tm := .var 2
abbrev uJ : Tm := .var 3
abbrev uC : Tm := .var 4
abbrev uK : Tm := .var 5
abbrev uR : Tm := .var 6
abbrev uH : Tm := .var 7
abbrev uV : Tm := .var 8
abbrev uW : Tm := .var 9

/-- The pattern `(cell g j v)`. -/
def cellP (g j v : Tm) : Tm := tupleP 0 [g, j, v]

/-- The pattern `(next g h)`. -/
def nextP (g h : Tm) : Tm := tupleP 2 [g, h]

/-- The pattern `(table l c r v)`. -/
def tableP (l c r v : Tm) : Tm := tupleP 3 [l, c, r, v]

/-- **The rule `tick`**: read three cells of one generation at neighbouring positions, the next generation
and the table row of their values; if the cell of the next generation is absent, make it. -/
def tickRule : SRule :=
  ⟨PUnit.unit, ⟨[], [cellP uG uI uL, cellP uG uJ uC, cellP uG uK uR, rightP uI uJ, rightP uJ uK, nextP uG uH,
    tableP uL uC uR uV], [], [.predicate .none (cellP uH uJ uW)], [cellP uH uJ uV]⟩, []⟩

/-- **The program**: the one rule. -/
def program : List SRule := [tickRule]

theorem tickRule_fragment : RangeRestrictedTested tickRule :=
  (testedFragment_iff tickRule).mp (by decide)

theorem program_fragment : ∀ r ∈ program, RangeRestrictedTested r := by
  intro r member
  rw [List.mem_singleton.mp member]
  exact tickRule_fragment

/-- The absence's own unknown `$w` is bound by no pattern. -/
theorem not_bound_w : ¬ Bound tickRule 9 := by
  rintro ⟨t, member, vars⟩
  have listed : ∀ t ∈ tickRule.body.take ++ tickRule.body.read, 9 ∉ unknowns t := by decide
  exact listed t member (mem_unknowns t vars)

theorem bound_h : Bound tickRule 7 :=
  ⟨nextP uG uH, by simp [tickRule], vars_of_mem_unknowns _ (by decide)⟩

theorem bound_j : Bound tickRule 3 :=
  ⟨cellP uG uJ uC, by simp [tickRule], vars_of_mem_unknowns _ (by decide)⟩

end Generations

/-! ## Automata and their bags -/

/-- **A ring automaton with a horizon**: `n` cells, generations `0` to `T`, an alphabet coded by words, a
local rule, and the first generation. -/
structure Automaton (α : Type) where
  n : ℕ
  [nonzero : NeZero n]
  T : ℕ
  code : α ↪ ℕ
  rule : LocalRule α
  start : ZMod n → α

attribute [instance] Automaton.nonzero

namespace Automaton

variable {α : Type} (M : Automaton α)

/-- A value of the alphabet, as a word. -/
def valE (a : α) : Expr := .sym (M.code a)

/-- A generation, as a word. -/
def genE (g : ℕ) : Expr := .sym g

theorem valE_injective : Function.Injective M.valE := fun _ _ same => M.code.injective (Expr.sym.inj same)

theorem genE_injective : Function.Injective genE := fun _ _ same => Expr.sym.inj same

/-- **The value of a cell**: the generation of the ring. -/
def value (g : ℕ) (j : ZMod M.n) : α := ringGeneration M.rule M.start g j

/-- **A cell of the next generation**, from the three cells below it. -/
theorem value_succ (g : ℕ) (j : ZMod M.n) :
    M.value (g + 1) j = M.rule (M.value g (j - 1)) (M.value g j) (M.value g (j + 1)) :=
  ringGeneration_succ_apply M.rule M.start g j

/-- **`(cell g j v)`**. -/
def cellRow (g : ℕ) (j : ZMod M.n) (a : α) : Expr := tuple 0 [genE g, posE j, M.valE a]

/-- **`(next g h)`**. -/
def nextRow (g : ℕ) : Expr := tuple 2 [genE g, genE (g + 1)]

/-- **`(table l c r v)`**. -/
def tableRow (l c r : α) : Expr := tuple 3 [M.valE l, M.valE c, M.valE r, M.valE (M.rule l c r)]

/-- The coordinates of the box: generations `0` to `T` at every position. -/
def box : Finset (ℕ × ZMod M.n) := Finset.range (M.T + 1) ×ˢ Finset.univ

/-- The coordinates of the first generation. -/
def firstRow : Finset (ℕ × ZMod M.n) := {0} ×ˢ Finset.univ

/-! ## Valid and ready cells -/

/-- **A valid set of coordinates**: the first generation, within the box. -/
def Valid (S : Finset (ℕ × ZMod M.n)) : Prop := M.firstRow ⊆ S ∧ S ⊆ M.box

/-- **A ready cell**: of a generation at most `T`, not yet made, its three cells below made. -/
def Ready (S : Finset (ℕ × ZMod M.n)) (g : ℕ) (j : ZMod M.n) : Prop :=
  g < M.T ∧ (g, j - 1) ∈ S ∧ (g, j) ∈ S ∧ (g, j + 1) ∈ S ∧ (g + 1, j) ∉ S

theorem valid_firstRow : M.Valid M.firstRow := by
  refine ⟨subset_refl _, fun p inside => ?_⟩
  simp only [firstRow, box, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
    Finset.mem_range] at inside ⊢
  omega

theorem valid_insert {S : Finset (ℕ × ZMod M.n)} (valid : M.Valid S) {g : ℕ} {j : ZMod M.n}
    (ready : M.Ready S g j) : M.Valid (insert (g + 1, j) S) := by
  refine ⟨valid.1.trans (Finset.subset_insert _ _), Finset.insert_subset ?_ valid.2⟩
  simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  exact Nat.succ_lt_succ ready.1

theorem card_insert_ready {S : Finset (ℕ × ZMod M.n)} {g : ℕ} {j : ZMod M.n} (ready : M.Ready S g j) :
    (insert (g + 1, j) S).card = S.card + 1 :=
  Finset.card_insert_of_notMem ready.2.2.2.2

theorem card_box : M.box.card = (M.T + 1) * M.n := by
  simp [box, Finset.card_product, ZMod.card]

theorem card_firstRow : M.firstRow.card = M.n := by
  simp [firstRow, ZMod.card]

/-- **Where no cell is ready, every cell of the box is made.** The least generation with a missing cell
would have a ready cell. -/
theorem eq_box_of_not_ready {S : Finset (ℕ × ZMod M.n)} (valid : M.Valid S)
    (none : ∀ g j, ¬ M.Ready S g j) : S = M.box := by
  refine Finset.Subset.antisymm valid.2 fun p inBox => ?_
  by_contra missing
  classical
  have exists_missing : ∃ h, ∃ j : ZMod M.n, (h, j) ∈ M.box ∧ (h, j) ∉ S := ⟨p.1, p.2, inBox, missing⟩
  obtain ⟨j, inBox', missing'⟩ := Nat.find_spec exists_missing
  have least : ∀ h < Nat.find exists_missing, ∀ i : ZMod M.n, (h, i) ∈ M.box → (h, i) ∈ S := by
    intro h below i inside
    by_contra notIn
    exact Nat.find_min exists_missing below ⟨i, inside, notIn⟩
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
      have inBoxBelow : ∀ i : ZMod M.n, (g, i) ∈ M.box := fun i => by
        simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        omega
      exact none g j ⟨by omega, least g (by omega) _ (inBoxBelow _), least g (by omega) _ (inBoxBelow _),
        least g (by omega) _ (inBoxBelow _), missing'⟩

variable [Fintype α]

/-- The table of the local rule: one row per neighbourhood. -/
noncomputable def tableBag : Multiset Expr :=
  (Finset.univ : Finset (α × α × α)).val.map fun x => M.tableRow x.1 x.2.1 x.2.2

/-- The generations: one row `(next g (g + 1))` for each `g < T`. -/
noncomputable def nextBag : Multiset Expr := (Finset.range M.T).val.map nextRow

/-- The cells of a set of coordinates, each with its value. -/
noncomputable def cellBag (S : Finset (ℕ × ZMod M.n)) : Multiset Expr :=
  S.val.map fun p => M.cellRow p.1 p.2 (M.value p.1 p.2)

/-- **The bag of a set of coordinates**: the table, the ring, the generations, and the cells. -/
noncomputable def bag (S : Finset (ℕ × ZMod M.n)) : Multiset Expr :=
  M.tableBag + ringBag M.n + M.nextBag + M.cellBag S

/-! ## Reading rows of a bag -/

theorem mem_bag_cell {S : Finset (ℕ × ZMod M.n)} {a b c : Expr} :
    tuple 0 [a, b, c] ∈ M.bag S ↔ ∃ p ∈ S, genE p.1 = a ∧ posE p.2 = b ∧ M.valE (M.value p.1 p.2) = c := by
  simp [bag, tableBag, ringBag, nextBag, cellBag, tableRow, rightRow, nextRow, cellRow]

theorem mem_bag_right {S : Finset (ℕ × ZMod M.n)} {a b : Expr} :
    tuple 1 [a, b] ∈ M.bag S ↔ ∃ i : ZMod M.n, posE i = a ∧ posE (i + 1) = b := by
  simp [bag, tableBag, ringBag, nextBag, cellBag, tableRow, rightRow, nextRow, cellRow]

theorem mem_bag_next {S : Finset (ℕ × ZMod M.n)} {a b : Expr} :
    tuple 2 [a, b] ∈ M.bag S ↔ ∃ g < M.T, genE g = a ∧ genE (g + 1) = b := by
  simp [bag, tableBag, ringBag, nextBag, cellBag, tableRow, rightRow, nextRow, cellRow]

theorem mem_bag_table {S : Finset (ℕ × ZMod M.n)} {a b c d : Expr} :
    tuple 3 [a, b, c, d] ∈ M.bag S ↔
      ∃ l m r : α, M.valE l = a ∧ M.valE m = b ∧ M.valE r = c ∧ M.valE (M.rule l m r) = d := by
  simp [bag, tableBag, ringBag, nextBag, cellBag, tableRow, rightRow, nextRow, cellRow]

/-- Inserting a new cell adds its row. -/
theorem bag_insert {S : Finset (ℕ × ZMod M.n)} {p : ℕ × ZMod M.n} (fresh : p ∉ S) :
    M.bag (insert p S) = M.cellRow p.1 p.2 (M.value p.1 p.2) ::ₘ M.bag S := by
  simp only [bag, cellBag, Finset.insert_val_of_notMem fresh, Multiset.map_cons, Multiset.add_cons]

/-! ## The rewrites of the program on bags -/

/-- **A rewrite of the program makes one ready cell, with its value; every ready cell is made by one.** -/
theorem testedRewrites_iff (S : Finset (ℕ × ZMod M.n)) (bag' : Multiset Expr) :
    TestedRewrites Generations.program (M.bag S) bag' ↔
      ∃ g j, M.Ready S g j ∧ bag' = M.bag (insert (g + 1, j) S) := by
  open Generations in
  constructor
  · rintro ⟨r, member, θ, rest, split, readsIn, -, checks, rfl⟩
    obtain rfl := List.mem_singleton.mp member
    have restEq : rest = M.bag S := by simpa [tickRule] using split
    subst restEq
    have readAt : ∀ q ∈ tickRule.body.read, inst θ q ∈ M.bag S := readsIn
    have c1 := readAt (cellP uG uI uL) (by simp [tickRule])
    have c2 := readAt (cellP uG uJ uC) (by simp [tickRule])
    have c3 := readAt (cellP uG uK uR) (by simp [tickRule])
    have r1 := readAt (rightP uI uJ) (by simp [tickRule])
    have r2 := readAt (rightP uJ uK) (by simp [tickRule])
    have nx := readAt (nextP uG uH) (by simp [tickRule])
    have tb := readAt (tableP uL uC uR uV) (by simp [tickRule])
    simp only [cellP, rightP, nextP, tableP, inst_tupleP, List.map_cons, List.map_nil, inst] at c1 c2 c3 r1 r2 nx tb
    obtain ⟨p1, in1, g1, j1, v1⟩ := M.mem_bag_cell.mp c1
    obtain ⟨p2, in2, g2, j2, v2⟩ := M.mem_bag_cell.mp c2
    obtain ⟨p3, in3, g3, j3, v3⟩ := M.mem_bag_cell.mp c3
    obtain ⟨a, ra, rb⟩ := M.mem_bag_right.mp r1
    obtain ⟨b, sb, sc⟩ := M.mem_bag_right.mp r2
    obtain ⟨m, below, ng, nh⟩ := M.mem_bag_next.mp nx
    obtain ⟨l, c, r, tl, tc, tr, tv⟩ := M.mem_bag_table.mp tb
    have ab : b = a + 1 := posE_injective (sb.trans rb.symm)
    have e1 : p1 = (m, a) := Prod.ext (genE_injective (g1.trans ng.symm)) (posE_injective (j1.trans ra.symm))
    have e2 : p2 = (m, a + 1) := Prod.ext (genE_injective (g2.trans ng.symm)) (posE_injective (j2.trans rb.symm))
    have e3 : p3 = (m, a + 1 + 1) := by
      refine Prod.ext (genE_injective (g3.trans ng.symm)) (posE_injective (j3.trans ?_))
      rw [← sc, ab]
    subst e1 e2 e3
    have hl : l = M.value m a := M.valE_injective (tl.trans v1.symm)
    have hc : c = M.value m (a + 1) := M.valE_injective (tc.trans v2.symm)
    have hr : r = M.value m (a + 1 + 1) := M.valE_injective (tr.trans v3.symm)
    have made : θ 8 = M.valE (M.value (m + 1) (a + 1)) := by
      rw [← tv, hl, hc, hr, value_succ, add_sub_cancel_right]
    have absent : (m + 1, a + 1) ∉ S := by
      intro inside
      have test := checks (.predicate .none (cellP uH uJ uW)) (by simp [tickRule])
      refine test (Function.update θ 9 (M.valE (M.value (m + 1) (a + 1)))) (fun x bound => ?_) ?_
      · have notW : x ≠ 9 := fun same => not_bound_w (same ▸ bound)
        exact Function.update_of_ne notW _ _
      · simp only [cellP, inst_tupleP, List.map_cons, List.map_nil, inst, Function.update_of_ne
          (show (7 : ℕ) ≠ 9 by decide), Function.update_of_ne (show (3 : ℕ) ≠ 9 by decide),
          Function.update_self]
        rw [← nh, ← rb]
        exact M.mem_bag_cell.mpr ⟨(m + 1, a + 1), inside, rfl, rfl, rfl⟩
    refine ⟨m, a + 1, ⟨below, by rwa [add_sub_cancel_right], in2, in3, absent⟩, ?_⟩
    rw [M.bag_insert absent]
    simp only [tickRule, cellP, inst_tupleP, List.map_cons, List.map_nil, inst, Multiset.coe_singleton,
      Multiset.singleton_add]
    rw [← nh, ← rb, made]
    rfl
  · rintro ⟨m, j, ⟨below, left, here, right, absent⟩, rfl⟩
    let θ : ℕ → Expr := fun x =>
      [genE m, posE (j - 1), M.valE (M.value m (j - 1)), posE j, M.valE (M.value m j), posE (j + 1),
        M.valE (M.value m (j + 1)), genE (m + 1), M.valE (M.value (m + 1) j)].getD x (.sym 0)
    refine ⟨tickRule, List.mem_singleton_self _, θ, M.bag S, by simp [tickRule], ?_,
      fun e member => by simp [tickRule] at member, ?_, ?_⟩
    · intro q member
      simp only [tickRule, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [cellP, rightP, nextP, tableP, inst_tupleP, List.map_cons, List.map_nil, inst]
      · exact M.mem_bag_cell.mpr ⟨_, left, rfl, rfl, rfl⟩
      · exact M.mem_bag_cell.mpr ⟨_, here, rfl, rfl, rfl⟩
      · exact M.mem_bag_cell.mpr ⟨_, right, rfl, rfl, rfl⟩
      · exact M.mem_bag_right.mpr ⟨j - 1, rfl, by rw [sub_add_cancel]; rfl⟩
      · exact M.mem_bag_right.mpr ⟨j, rfl, rfl⟩
      · exact M.mem_bag_next.mpr ⟨m, below, rfl, rfl⟩
      · refine M.mem_bag_table.mpr ⟨_, _, _, rfl, rfl, rfl, ?_⟩
        show _ = M.valE (M.value (m + 1) j)
        rw [value_succ]
    · intro c member
      simp only [tickRule, List.mem_singleton] at member
      subst member
      intro θ' agree inside
      simp only [cellP, inst_tupleP, List.map_cons, List.map_nil, inst, agree 7 bound_h,
        agree 3 bound_j] at inside
      obtain ⟨p, inS, gp, jp, -⟩ := M.mem_bag_cell.mp inside
      have : p = (m + 1, j) :=
        Prod.ext (genE_injective (gp : genE p.1 = genE (m + 1))) (posE_injective (jp : posE p.2 = posE j))
      exact absent (this ▸ inS)
    · rw [M.bag_insert absent]
      simp only [tickRule, cellP, inst_tupleP, List.map_cons, List.map_nil, inst, Multiset.coe_singleton,
        Multiset.singleton_add]
      rfl

/-! ## The store a maximal run ends in -/

/-- The cells of the box are in the final bag exactly with their values. -/
theorem mem_bag_box (g : ℕ) (j : ZMod M.n) (a : α) :
    M.cellRow g j a ∈ M.bag M.box ↔ g ≤ M.T ∧ a = M.value g j := by
  rw [cellRow, mem_bag_cell]
  constructor
  · rintro ⟨p, inside, gp, jp, vp⟩
    have same : p = (g, j) := Prod.ext (genE_injective gp) (posE_injective jp)
    subst same
    simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at inside
    exact ⟨by omega, (M.valE_injective vp).symm⟩
  · rintro ⟨below, rfl⟩
    refine ⟨(g, j), ?_, rfl, rfl, rfl⟩
    simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega

/-- **Each row of a bag is there once**: in particular every cell of the box is made once. -/
theorem bag_nodup [DecidableEq α] (S : Finset (ℕ × ZMod M.n)) : (M.bag S).Nodup := by
  have table : M.tableBag.Nodup := by
    refine Multiset.Nodup.map (fun x y same => ?_) (Finset.nodup _)
    simp only [tableRow, tuple, List.foldl_cons, List.foldl_nil, Expr.app.injEq] at same
    exact Prod.ext (M.valE_injective same.1.1.1.2) (Prod.ext (M.valE_injective same.1.1.2)
      (M.valE_injective same.1.2))
  have next : M.nextBag.Nodup := by
    refine Multiset.Nodup.map (fun g g' same => ?_) (Finset.nodup _)
    simp only [nextRow, tuple, List.foldl_cons, List.foldl_nil, Expr.app.injEq] at same
    exact genE_injective same.1.2
  have cells : (M.cellBag S).Nodup := by
    refine Multiset.Nodup.map (fun p q same => ?_) (Finset.nodup _)
    simp only [cellRow, tuple, List.foldl_cons, List.foldl_nil, Expr.app.injEq] at same
    exact Prod.ext (genE_injective same.1.1.2) (posE_injective same.1.2)
  refine Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr ⟨table,
    ringBag_nodup, ?_⟩, next, ?_⟩, cells, ?_⟩
  · refine Multiset.disjoint_left.mpr fun {e} inTable inRing => ?_
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp inTable
    obtain ⟨i, -, same⟩ := Multiset.mem_map.mp inRing
    simp [tableRow, rightRow, tuple] at same
  · refine Multiset.disjoint_left.mpr fun {e} inFirst inNext => ?_
    obtain ⟨g, -, rfl⟩ := Multiset.mem_map.mp inNext
    rcases Multiset.mem_add.mp inFirst with inTable | inRing
    · obtain ⟨x, -, same⟩ := Multiset.mem_map.mp inTable
      simp [tableRow, nextRow, tuple] at same
    · obtain ⟨i, -, same⟩ := Multiset.mem_map.mp inRing
      simp [rightRow, nextRow, tuple] at same
  · refine Multiset.disjoint_left.mpr fun {e} inFirst inCells => ?_
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp inCells
    rcases Multiset.mem_add.mp inFirst with inStatic | inNext
    · rcases Multiset.mem_add.mp inStatic with inTable | inRing
      · obtain ⟨x, -, same⟩ := Multiset.mem_map.mp inTable
        simp [tableRow, cellRow, tuple] at same
      · obtain ⟨i, -, same⟩ := Multiset.mem_map.mp inRing
        simp [rightRow, cellRow, tuple] at same
    · obtain ⟨g, -, same⟩ := Multiset.mem_map.mp inNext
      simp [nextRow, cellRow, tuple] at same

/-! ## Runs of the step -/

variable {O : Type} [DecidableEq O]

/-- **Along a run, each firing makes one ready cell**: from a state that reads as the bag of a valid set, the
run ends in a state that reads as the bag of a valid set with as many more cells as the run has firings. -/
theorem run_reads :
    ∀ {s : SState O} (r : Interface.Step.Run (schematicStep O Generations.program).toStep s)
      (S : Finset (ℕ × ZMod M.n)), M.Valid S → ReadsBag s (M.bag S) →
      ∃ S', M.Valid S' ∧ ReadsBag r.last (M.bag S') ∧ S'.card = S.card + r.word.length
  | _, .nil _, S, valid, reads => ⟨S, valid, reads, rfl⟩
  | _, .cons g admitted rest, S, valid, reads => by
      obtain ⟨bag', rewrites, reads'⟩ :=
        readsBag_backward_tested Generations.program_fragment reads g admitted
      obtain ⟨m, j, ready, rfl⟩ := (M.testedRewrites_iff S bag').mp rewrites
      obtain ⟨S', valid', last, card⟩ := run_reads rest _ (M.valid_insert valid ready) reads'
      refine ⟨S', valid', last, ?_⟩
      rw [card, M.card_insert_ready ready]
      show S.card + 1 + rest.word.length = S.card + (rest.word.length + 1)
      omega

/-- **No run from the first generation is longer than `n * T` firings.** -/
theorem run_length_le {s : SState O} (reads : ReadsBag s (M.bag M.firstRow))
    (r : Interface.Step.Run (schematicStep O Generations.program).toStep s) :
    r.word.length ≤ M.n * M.T := by
  obtain ⟨S', valid, -, card⟩ := M.run_reads r M.firstRow M.valid_firstRow reads
  have within := Finset.card_le_card valid.2
  rw [card, card_firstRow, card_box] at within
  rw [Nat.mul_comm]
  nlinarith [within]

/-- **Every maximal run of the step from the first generation has exactly `n * T` firings, and ends in a
state that reads as the bag of every cell of generations `0` to `T`.** -/
theorem maximal_run [Infinite O] {s : SState O} (reads : ReadsBag s (M.bag M.firstRow))
    (r : Interface.Step.Run (schematicStep O Generations.program).toStep s)
    (maximal : ∀ g : Firing O E (Program.ofList Generations.program) r.last.frame,
      ¬ (schematicStep O Generations.program).Admits (s := r.last) g) :
    r.word.length = M.n * M.T ∧ ReadsBag r.last (M.bag M.box) := by
  obtain ⟨S', valid, last, card⟩ := M.run_reads r M.firstRow M.valid_firstRow reads
  have noRewrite := (stuck_iff_tested Generations.program_fragment last).mp maximal
  have full : S' = M.box := M.eq_box_of_not_ready valid fun g j ready =>
    noRewrite _ ((M.testedRewrites_iff S' _).mpr ⟨g, j, ready, rfl⟩)
  subst full
  rw [card_box, card_firstRow] at card
  refine ⟨?_, last⟩
  have : (M.T + 1) * M.n = M.n * M.T + M.n := by ring
  omega

/-- **A maximal run exists** from every state that reads as the bag of a valid set. -/
theorem exists_maximal_run [Infinite O] :
    ∀ (k : ℕ) (S : Finset (ℕ × ZMod M.n)), M.box.card - S.card = k → M.Valid S →
      ∀ {s : SState O}, ReadsBag s (M.bag S) →
        ∃ r : Interface.Step.Run (schematicStep O Generations.program).toStep s,
          ∀ g : Firing O E (Program.ofList Generations.program) r.last.frame,
            ¬ (schematicStep O Generations.program).Admits (s := r.last) g := by
  intro k
  induction k with
  | zero =>
      intro S gap valid s reads
      refine ⟨.nil s, ?_⟩
      refine (stuck_iff_tested Generations.program_fragment reads).mpr fun bag' rewrites => ?_
      obtain ⟨g, j, ready, -⟩ := (M.testedRewrites_iff S bag').mp rewrites
      have within := Finset.card_le_card (M.valid_insert valid ready).2
      rw [M.card_insert_ready ready] at within
      omega
  | succ k ih =>
      intro S gap valid s reads
      by_cases someReady : ∃ g j, M.Ready S g j
      · obtain ⟨g, j, ready⟩ := someReady
        obtain ⟨f, admitted, reads'⟩ := readsBag_forward_tested Generations.program_fragment reads
          ((M.testedRewrites_iff S _).mpr ⟨g, j, ready, rfl⟩)
        have gap' : M.box.card - (insert (g + 1, j) S).card = k := by
          rw [M.card_insert_ready ready]
          omega
        obtain ⟨rest, stuck⟩ := ih _ gap' (M.valid_insert valid ready) reads'
        exact ⟨.cons f admitted rest, stuck⟩
      · refine ⟨.nil s, (stuck_iff_tested Generations.program_fragment reads).mpr fun bag' rewrites => ?_⟩
        obtain ⟨g, j, ready, -⟩ := (M.testedRewrites_iff S bag').mp rewrites
        exact someReady ⟨g, j, ready⟩

/-! ## Counts against main8's executors -/

omit [Fintype α] in
/-- **Applications of the local rule.** A maximal run applies it once per made cell, `n * T` times. main8's
tabulated executor computes the `n` cells of generation `T` of the periodic line with `n * T ^ 2`
applications, the recursive one with `n * ((3 ^ T - 1) / 2)`; both compute the cells of the run. -/
theorem applications_compared (j : ZMod M.n) :
    tabulateCell M.rule (lineOf M.start) M.T (j.cast : ℤ) = ([M.value M.T j], M.T * M.T) ∧
      recursive M.rule (lineOf M.start) M.T (j.cast : ℤ) = (M.value M.T j, (3 ^ M.T - 1) / 2) ∧
      M.n * M.T ≤ M.n * (M.T * M.T) ∧ (2 ≤ M.T → M.n * M.T < M.n * (M.T * M.T)) := by
  have cell : generation M.rule (lineOf M.start) M.T (j.cast : ℤ) = M.value M.T j := by
    rw [← lineOf_ringGeneration]
    simp [lineOf, value]
  refine ⟨by rw [tabulateCell_correct, cell], Prod.ext (by rw [recursive_correct, cell])
    (recursive_applications _ _ _ _), Nat.mul_le_mul_left _ (Nat.le_mul_self _), fun two => ?_⟩
  have positive : 0 < M.n := Nat.pos_of_ne_zero (NeZero.ne M.n)
  exact Nat.mul_lt_mul_of_pos_left (by nlinarith) positive

end Automaton

/-! ## Rule 110 on eight cells -/

namespace Generations

/-- The words of `Bool`: `0` and `1`. -/
def boolCode : Bool ↪ ℕ := ⟨fun b => if b then 1 else 0, fun a b same => by cases a <;> cases b <;> simp_all⟩

/-- **`r110_generations.tcalc`**: Rule 110 on eight cells, generations `0` to `4`, from the last cell live. -/
def rule110Ring : Automaton Bool := ⟨8, 4, boolCode, rule110, lastOfEight⟩

/-- **Its maximal runs**: thirty-two firings, and the store of the five generations the tcalc run prints. -/
theorem rule110_final {O : Type} [DecidableEq O] [Infinite O] {s : SState O}
    (reads : ReadsBag s (rule110Ring.bag rule110Ring.firstRow))
    (r : Interface.Step.Run (schematicStep O program).toStep s)
    (maximal : ∀ g : Firing O E (Program.ofList program) r.last.frame,
      ¬ (schematicStep O program).Admits (s := r.last) g) :
    r.word.length = 32 ∧ ReadsBag r.last (rule110Ring.bag rule110Ring.box) ∧
      ((List.range 5).map fun g => ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod 8)).map (rule110Ring.value g)) =
        [[false, false, false, false, false, false, false, true],
         [false, false, false, false, false, false, true, true],
         [false, false, false, false, false, true, true, true],
         [false, false, false, false, true, true, false, true],
         [false, false, false, true, true, true, true, true]] := by
  obtain ⟨length, final⟩ := rule110Ring.maximal_run reads r maximal
  exact ⟨length, final, rule110_ring8⟩

end Generations

#print axioms Generations.tickRule_fragment
#print axioms Automaton.testedRewrites_iff
#print axioms Automaton.eq_box_of_not_ready
#print axioms Automaton.mem_bag_box
#print axioms Automaton.bag_nodup
#print axioms Automaton.run_reads
#print axioms Automaton.run_length_le
#print axioms Automaton.maximal_run
#print axioms Automaton.exists_maximal_run
#print axioms Automaton.applications_compared
#print axioms Generations.rule110_final

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
