module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Neighbourhoods
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts.Variants

/-!
# Hexagonal Life

MORK's MM2 hexlife tutorial and its tcalc port run Life on a hexagonal grid with the rule B2/S2: a cell lives
in the next generation exactly when two of its six neighbours live. This module states it in three ways.

## On a torus, as an instance of `Neighbourhoods` (`d = 6`)

* `hexLife T start`: the cells `ZMod 6 × ZMod 6` in axial coordinates, the six neighbours `c + hexOffset k`,
  the rule `lifeRule` (B2/S2).
* `oscillator`: from the three cells `(2,1) (1,2) (1,3)`, generation 1 is `(1,2) (1,1) (0,3)` and generation 2
  is generation 0: a period-2 oscillator. These are the states MM2 (`hexlife_09.mm2`) and the tcalc port
  print, in axial coordinates.
* `maximal_run`: every maximal run of the core step from the first generation has `36 * T` firings and ends
  in the box of every generation (`Neighbourhoods.Automaton.maximal_run`).

## The neighbour relation, three ways

* **Ground rows, per direction**: `216` rows `(nbr k c n)` (`nbrBag_card`), read by the one rule `tick`, with the
  `128` rows of the table (`tableBag_card`).
* **Ground rows, per cell**: the tcalc port's `36` rows `(hex c n0 .. n5)` (`portRow`); their neighbour lists are
  the six directions in order (`portRow_neighbours`).
* **Six schematic facts on the plane**, as MM2 states them (`mm2Fact i j` for the ordered pairs of distinct
  coordinates): `(neighbors (.. (S $x_i) ..) (.. (S $x_j) ..))`. `mm2Fact_iff`: a ground row
  `(neighbors X Y)` of cube coordinates in unary is an instance of `mm2Fact i j` exactly when `X_i` is
  positive and `Y` moves one unit from coordinate `i` to coordinate `j`. So a fact matches only where its
  `(S _)` shapes allow: a cell on the boundary of the plane has fewer neighbours, with no extra rows.
  `axial_moves`: the six moves are the six axial offsets of the torus. The facts read the same neighbour
  relation as the rows, on the cells where it is defined.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata

open Mettapedia.Logic.LP
open NamesOnTheStep (Expr)
open Presentation.Schematic
open LogicOverTheStep.StepSpan (Succ)

namespace HexLife

/-! ## Hexagonal Life on a torus -/

/-- The cells of the `6 × 6` torus, in axial coordinates. -/
abbrev Cell := ZMod 6 × ZMod 6

/-- **The six directions**, in the order of the tcalc port's rows. -/
def hexOffset : Fin 6 → Cell := ![(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]

/-- **B2/S2**: a cell lives next exactly when two of its neighbours live. -/
def lifeRule (_ : Bool) (neighbours : Fin 6 → Bool) : Bool := (List.finRange 6).countP neighbours == 2

/-- Cells as words: `6 q + r`. -/
def place : Cell ↪ ℕ :=
  ⟨fun c => 6 * c.1.val + c.2.val, fun c c' same => by
    have r : c.2.val < 6 := ZMod.val_lt c.2
    have r' : c'.2.val < 6 := ZMod.val_lt c'.2
    have q : c.1.val = c'.1.val := by simp only at same; omega
    have s : c.2.val = c'.2.val := by simp only at same; omega
    exact Prod.ext (ZMod.val_injective 6 q) (ZMod.val_injective 6 s)⟩

/-- **Hexagonal Life on the torus**, to generation `T`, from a first generation. -/
def hexLife (T : ℕ) (start : Cell → Bool) : Neighbourhoods.Automaton Bool Cell where
  d := 6
  nbr k c := c + hexOffset k
  rule := lifeRule
  T := T
  code := Generations.boolCode
  place := place
  start := start

/-- The three cells of `hexlife_09.mm2` and the tcalc port: `(2,1,1) (1,2,1) (1,3,0)` in cube coordinates. -/
def seeds (c : Cell) : Bool := c = (2, 1) || c = (1, 2) || c = (1, 3)

/-- **A period-2 oscillator**: generation 1 is `(1,2) (1,1) (0,3)`, which MM2 and the tcalc port print as
`(1,2,1) (1,1,2) (0,3,1)`, and generation 2 is generation 0. -/
theorem oscillator (T : ℕ) :
    (∀ c : Cell, (hexLife T seeds).value 1 c = (c = (1, 2) || c = (1, 1) || c = (0, 3))) ∧
      ∀ c : Cell, (hexLife T seeds).value 2 c = seeds c := by
  have one : ∀ c, (hexLife T seeds).value 1 c = lifeRule (seeds c) fun k => seeds (c + hexOffset k) :=
    fun _ => rfl
  have two : ∀ c, (hexLife T seeds).value 2 c =
      lifeRule (lifeRule (seeds c) fun k => seeds (c + hexOffset k)) fun k =>
        lifeRule (seeds (c + hexOffset k)) fun k' => seeds (c + hexOffset k + hexOffset k') :=
    fun _ => rfl
  simp only [one, two]
  constructor <;> decide

/-- **Every maximal run of the core step from the first generation has `36 * T` firings and ends in the box.** -/
theorem maximal_run {O : Type} [DecidableEq O] [Infinite O] (T : ℕ) (start : Cell → Bool) {k : ℕ}
    {s s' : SState O} (path : Neighbourhoods.Automaton.Path
      (Succ (schematicStep O (Neighbourhoods.program 6)).toStep) k s s')
    (reads : ReadsBag s ((hexLife T start).bag (hexLife T start).firstRow))
    (stuck : ∀ s'', ¬ Succ (schematicStep O (Neighbourhoods.program 6)).toStep s' s'') :
    k = 36 * T ∧ ReadsBag s' ((hexLife T start).bag (hexLife T start).box) :=
  (hexLife T start).maximal_run path reads stuck

/-! ## Rows -/

/-- **`216` neighbour rows**, one per direction and cell. -/
theorem nbrBag_card (T : ℕ) (start : Cell → Bool) : Multiset.card (hexLife T start).nbrBag = 216 := by
  show Multiset.card ((Finset.univ : Finset (Fin 6 × Cell)).val.map fun x => (hexLife T start).nbrRow x.1 x.2) = 216
  rw [Multiset.card_map]
  change Finset.card (Finset.univ : Finset (Fin 6 × Cell)) = 216
  simp [Finset.card_univ, ZMod.card]

/-- **`128` table rows**, one per neighbourhood. -/
theorem tableBag_card (T : ℕ) (start : Cell → Bool) : Multiset.card (hexLife T start).tableBag = 128 := by
  show Multiset.card ((Finset.univ : Finset (Bool × (Fin 6 → Bool))).val.map
    fun x => (hexLife T start).tableRow x.1 x.2) = 128
  rw [Multiset.card_map]
  change Finset.card (Finset.univ : Finset (Bool × (Fin 6 → Bool))) = 128
  simp [Finset.card_univ]

/-- **The tcalc port's row for a cell**: `(hex c n0 .. n5)`, its six neighbours in order. -/
def portRow (T : ℕ) (start : Cell → Bool) (c : Cell) : Expr :=
  tuple 9 ((hexLife T start).placeE c :: List.ofFn fun k => (hexLife T start).placeE ((hexLife T start).nbr k c))

/-- **`36` port rows.** -/
theorem portRows_card : Fintype.card Cell = 36 := rfl

/-- **The port's neighbour lists are the six directions in order.** -/
theorem portRow_neighbours (T : ℕ) (start : Cell → Bool) (c : Cell) (k : Fin 6) :
    (hexLife T start).nbr k c = c + hexOffset k := rfl

/-- The first row of the tcalc port, `(hex (c 0 0) (c 1 0) (c 5 0) (c 0 1) (c 0 5) (c 1 5) (c 5 1))`. -/
theorem portRow_origin : (List.ofFn fun k => ((0, 0) : Cell) + hexOffset k) =
    [(1, 0), (5, 0), (0, 1), (0, 5), (1, 5), (5, 1)] := by
  decide

/-! ## Six schematic facts on the plane -/

/-- A natural number in unary: `Z`, `(S Z)`, `(S (S Z))`, ... -/
def unary : ℕ → Expr
  | 0 => .sym 0
  | n + 1 => .app (.sym 1) (unary n)

theorem unary_injective : Function.Injective unary := by
  intro m n same
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => cases same
  | succ m ih => cases n with
    | zero => cases same
    | succ n => exact congrArg Nat.succ (ih (Expr.app.inj same).2)

/-- **Cube coordinates in unary**: `(x0 x1 x2)`. -/
def cubeE (x : Fin 3 → ℕ) : Expr := tuple 7 (List.ofFn fun p => unary (x p))

/-- The pattern `(S t)`. -/
def sP (t : Tm) : Tm := apT (.const (.sym 1)) t

/-- The pattern of a cube whose coordinate `i` is `(S $x_i)` and every other coordinate `p` is `$x_p`. -/
def cubeP (i : Fin 3) : Tm := tupleP 7 (List.ofFn fun p : Fin 3 => if p = i then sP (.var p) else .var p)

/-- **The MM2 fact moving one unit from coordinate `i` to coordinate `j`**:
`(neighbors (.. (S $x_i) ..) (.. (S $x_j) ..))`. -/
def mm2Fact (i j : Fin 3) : Tm := tupleP 8 [cubeP i, cubeP j]

/-- The six facts of `hexlife_08.mm2`, in its order. -/
def mm2Facts : Fin 6 → Tm := ![mm2Fact 0 1, mm2Fact 0 2, mm2Fact 1 0, mm2Fact 1 2, mm2Fact 2 0, mm2Fact 2 1]

/-- **The move from coordinate `i` to coordinate `j`**, where coordinate `i` is positive. -/
def move (i j : Fin 3) (x : Fin 3 → ℕ) : Fin 3 → ℕ :=
  Function.update (Function.update x i (x i - 1)) j (x j + 1)

theorem inst_cubeP (θ : ℕ → Expr) (i : Fin 3) :
    inst θ (cubeP i) = tuple 7 (List.ofFn fun p : Fin 3 => if p = i then .app (.sym 1) (θ p) else θ p) := by
  unfold cubeP
  rw [inst_tupleP, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext p
  simp only [Function.comp]
  split_ifs <;> rfl

theorem unary_pred {n : ℕ} {e : Expr} (same : Expr.app (.sym 1) e = unary n) : n ≠ 0 ∧ e = unary (n - 1) := by
  cases n with
  | zero => cases same
  | succ n => exact ⟨Nat.succ_ne_zero n, (Expr.app.inj same).2⟩

/-- **A cube's coordinates, read through the pattern of coordinate `i`.** -/
theorem cubeP_iff (θ : ℕ → Expr) (i : Fin 3) (x : Fin 3 → ℕ) :
    inst θ (cubeP i) = cubeE x ↔ x i ≠ 0 ∧ ∀ p : Fin 3, θ p = unary (if p = i then x p - 1 else x p) := by
  rw [inst_cubeP, cubeE, tuple_eq_tuple]
  simp only [true_and, List.ofFn_inj]
  constructor
  · intro same
    have at_i := congrFun same i
    simp only [ite_true] at at_i
    obtain ⟨positive, θi⟩ := unary_pred at_i
    refine ⟨positive, fun p => ?_⟩
    by_cases equal : p = i
    · subst equal
      simpa using θi
    · have at_p := congrFun same p
      simp only [equal, ite_false] at at_p ⊢
      exact at_p
  · rintro ⟨positive, values⟩
    funext p
    by_cases equal : p = i
    · subst equal
      simp only [ite_true, values p]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero positive
      rw [hn]
      rfl
    · simp only [equal, ite_false, values p]

/-- **A ground row is an instance of the fact from `i` to `j` exactly when it is a move**: coordinate `i` of the
first cube is positive, and the second cube moves one unit from coordinate `i` to coordinate `j`. -/
theorem mm2Fact_iff {i j : Fin 3} (distinct : i ≠ j) (x y : Fin 3 → ℕ) :
    (∃ θ : ℕ → Expr, inst θ (mm2Fact i j) = tuple 8 [cubeE x, cubeE y]) ↔ x i ≠ 0 ∧ y = move i j x := by
  unfold mm2Fact
  simp only [inst_tupleP, List.map_cons, List.map_nil, tuple_eq_tuple, true_and, List.cons.injEq, and_true]
  constructor
  · rintro ⟨θ, first, second⟩
    obtain ⟨positive, values⟩ := (cubeP_iff θ i x).mp first
    obtain ⟨positiveY, valuesY⟩ := (cubeP_iff θ j y).mp second
    refine ⟨positive, funext fun p => ?_⟩
    have same := (values p).symm.trans (valuesY p)
    have numbers := unary_injective same
    unfold move
    by_cases pj : p = j
    · subst pj
      have pi : p ≠ i := fun h => distinct (h ▸ rfl)
      simp only [pi, ite_false, ite_true] at numbers
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne pj]
      by_cases pi : p = i
      · subst pi
        simp only [pj, ite_true, ite_false] at numbers
        rw [Function.update_self]
        omega
      · simp only [pi, pj, ite_false] at numbers
        rw [Function.update_of_ne pi]
        exact numbers.symm
  · rintro ⟨positive, rfl⟩
    let θ : ℕ → Expr := fun n => if h : n < 3 then
      unary (if (⟨n, h⟩ : Fin 3) = i then x ⟨n, h⟩ - 1 else x ⟨n, h⟩) else .sym 0
    have θp : ∀ p : Fin 3, θ p = unary (if p = i then x p - 1 else x p) := by
      intro p
      simp only [θ, p.2, ↓reduceDIte, Fin.eta]
    refine ⟨θ, (cubeP_iff θ i x).mpr ⟨positive, θp⟩, (cubeP_iff θ j (move i j x)).mpr ⟨?_, fun p => ?_⟩⟩
    · simp [move]
    · rw [θp p]
      congr 1
      unfold move
      by_cases pj : p = j
      · subst pj
        have pi : p ≠ i := fun h => distinct (h ▸ rfl)
        simp only [pi, ite_false, ite_true, Function.update_self]
        omega
      · rw [Function.update_of_ne pj]
        by_cases pi : p = i
        · subst pi
          simp only [pj, ite_true, ite_false, Function.update_self]
        · simp only [pi, pj, ite_false, Function.update_of_ne pi]

/-- **On the boundary a fact does not match**: where coordinate `i` is zero, no instance of the fact from `i`
starts at the cell. -/
theorem mm2Fact_boundary {i j : Fin 3} (distinct : i ≠ j) (x y : Fin 3 → ℕ) (zero : x i = 0) :
    ¬ ∃ θ : ℕ → Expr, inst θ (mm2Fact i j) = tuple 8 [cubeE x, cubeE y] :=
  fun found => ((mm2Fact_iff distinct x y).mp found).1 zero

/-- The six facts are the six ordered pairs of distinct coordinates. -/
theorem mm2Facts_pairs : ∀ k : Fin 6, ∃ i j : Fin 3, i ≠ j ∧ mm2Facts k = mm2Fact i j := by
  intro k
  fin_cases k
  · exact ⟨0, 1, by decide, rfl⟩
  · exact ⟨0, 2, by decide, rfl⟩
  · exact ⟨1, 0, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩
  · exact ⟨2, 0, by decide, rfl⟩
  · exact ⟨2, 1, by decide, rfl⟩

/-- The axial difference of a move: the change of the first two coordinates. -/
def axialMove (i j : Fin 3) : ℤ × ℤ :=
  (if j = 0 then 1 else if i = 0 then -1 else 0, if j = 1 then 1 else if i = 1 then -1 else 0)

/-- **The six moves are the six axial offsets of the torus**, in the order of `hexOffset`. -/
theorem axial_moves :
    ([axialMove 2 0, axialMove 0 2, axialMove 2 1, axialMove 1 2, axialMove 1 0, axialMove 0 1] : List (ℤ × ℤ)) =
      [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)] := by
  decide

/-- The facts leave the program's other rows alone: a fact is apart from every row whose head word differs. -/
theorem inst_applyTerm (θ : ℕ → Expr) (u : Subst rowSig) :
    ∀ t : Tm, inst θ (u.applyTerm t) = inst (fun x => inst θ (u x)) t
  | .var _ => rfl
  | .const (.sym _) => rfl
  | .const (.name _) => rfl
  | .app .app ts => by
      show Expr.app _ _ = Expr.app _ _
      rw [inst_applyTerm θ u (ts head), inst_applyTerm θ u (ts tail)]
  | .app .code ts => by
      show Expr.code _ = Expr.code _
      rw [inst_applyTerm θ u (ts body)]

/-- The facts leave the program's other rows alone: a fact is apart from every row whose head word differs. -/
theorem mm2Fact_apart (i j : Fin 3) {h : ℕ} (different : h ≠ 8) (items : List Tm) :
    SchematicFacts.Apart (tupleP h items) (mm2Fact i j) := by
  intro σ τ same
  have heads := congrArg (inst fun _ => .sym 0) same
  rw [inst_applyTerm, inst_applyTerm, mm2Fact, inst_tupleP, inst_tupleP, tuple_eq_tuple] at heads
  exact different heads.1

#print axioms oscillator
#print axioms maximal_run
#print axioms nbrBag_card
#print axioms tableBag_card
#print axioms mm2Fact_iff
#print axioms mm2Fact_boundary
#print axioms axial_moves
#print axioms mm2Fact_apart

end HexLife

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
