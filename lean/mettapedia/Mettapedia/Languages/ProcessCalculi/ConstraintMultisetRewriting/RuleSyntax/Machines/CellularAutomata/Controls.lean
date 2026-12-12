module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.BirthDeath
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Generations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Singletons

/-!
# What does not synchronize a cellular automaton: four controls

A cellular automaton is synchronized by its data (`Generations`) or by the step `every` (`BirthDeath`). Each
control below removes one of the two and exhibits a concrete witness, on the ring of eight cells of
`r110_two_rules.tcalc` and `r110_generations.tcalc`, with Rule 110.

* **(a) The birth and death rules fired one at a time** (`one_leaves_the_orbit`): from `(on 7)`, three firings
  of the step of the program (the discipline `one`) reach a state that reads as the ring with cells `5` and
  `7` live, which is no generation of the automaton (`not_a_generation`; the twenty generations before the
  orbit repeats are `orbit`). A single firing changes one cell (`born_rewrites`, `die_rewrites`). This is the
  counterpart of `rule110_snapshot_matters`.
* **(b) A bag of individually enabled matches** (`synchronous_partial`): at the ring `5 6 7`, the bag of the
  one birth at `4` is admitted under each reading of joint admission (joint information, own information,
  members on their own), and leads to `4 5 6 7`, not to the next generation `4 5 7`; it is not admitted as
  `every`, which must also kill `6`.
* **(c) The generation dropped from the row** (`dropped_order_dependent`): the rule that takes `(cell j c)`,
  reads its neighbours' cells and the table, and makes `(cell j v)`, fired once at `5` and once at `6`, in
  the two orders, reaches two different stores from `(cell 7 1)`. This is the counterpart of
  `rule110_position_only_unsound`.
* **(d) Neighbours read, not counted** (`reading_no_every`): the rule `die` that reads `(on i)` and `(on k)`
  has no step of `every` at `4 5 6 7`, at any state that reads as it: its match at `5` reads `(on 6)`, which
  its match at `6` takes, and completeness puts both in every bag. At the same rings the program that counts
  has a step (`BirthDeath.every_step`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata

open Mettapedia.Logic.LP
open NamesOnTheStep (Expr)
open Presentation.Schematic
open Mettapedia.Computability.CellularAutomata
open JointFirings (Bag)

namespace BirthDeath

/-! ## One cell at a time -/

variable {n : ℕ} [NeZero n]

theorem onBag_update_true {ring : ZMod n → Bool} {j : ZMod n} (dead : ring j = false) :
    onBag (Function.update ring j true) = onRow j ::ₘ onBag ring := by
  unfold onBag
  have filterEq : (Finset.univ.filter fun i => Function.update ring j true i = true) =
      insert j (Finset.univ.filter fun i => ring i = true) := by
    ext i
    by_cases same : i = j
    · subst same
      simp
    · simp [same]
  have notIn : j ∉ Finset.univ.filter fun i => ring i = true := by simp [dead]
  rw [filterEq, Finset.insert_val_of_notMem notIn, Multiset.map_cons, Multiset.add_cons]

theorem onBag_update_false {ring : ZMod n → Bool} {j : ZMod n} (live : ring j = true) :
    onBag ring = onRow j ::ₘ onBag (Function.update ring j false) := by
  unfold onBag
  have filterEq : (Finset.univ.filter fun i => ring i = true) =
      insert j (Finset.univ.filter fun i => Function.update ring j false i = true) := by
    ext i
    by_cases same : i = j
    · subst same
      simp [live]
    · simp [same]
  have notIn : j ∉ Finset.univ.filter fun i => Function.update ring j false i = true := by simp
  rw [filterEq, Finset.insert_val_of_notMem notIn, Multiset.map_cons, Multiset.add_cons]

theorem onBag_injective : Function.Injective (onBag (n := n)) := by
  intro ring ring' same
  funext j
  have iff : ring j = true ↔ ring' j = true := by rw [← onRow_mem, ← onRow_mem, same]
  cases h : ring j <;> cases h' : ring' j <;> simp_all

/-- **A birth fired alone makes one cell live.** -/
theorem born_rewrites {born die : List Cube} {c : Cube} (inside : c ∈ born) {ring : ZMod n → Bool}
    {j : ZMod n} (dead : ring j = false) (cov : covers c (ring (j - 1)) (ring (j + 1)) = true) :
    TestedRewrites (program born die) (onBag ring) (onBag (Function.update ring j true)) := by
  refine ⟨bornRule c, List.mem_append_left _ (List.mem_map_of_mem inside), around j, onBag ring,
    by simp [bornRule], fun q member => inst_around_right ring j member,
    fun e member => by simp [bornRule] at member, fun ch member => ?_, ?_⟩
  · rcases List.mem_cons.mp member with rfl | asked
    · rw [testHolds_none_of_bound (bound_onP (bound_of_reads (r := bornRule c) rfl).1), inst_onP_var]
      show onRow j ∉ onBag ring
      rw [onRow_mem, dead]
      simp
    · exact (asks_iff rfl (around_left c j) (around_right c j)).mpr cov ch asked
  · rw [onBag_update_true dead]
    simp only [bornRule, List.map_cons, List.map_nil, inst_onP_var, Multiset.coe_singleton,
      Multiset.singleton_add]
    rfl

/-- **A death fired alone kills one cell.** -/
theorem die_rewrites {born die : List Cube} {c : Cube} (inside : c ∈ die) {ring : ZMod n → Bool}
    {j : ZMod n} (live : ring j = true) (cov : covers c (ring (j - 1)) (ring (j + 1)) = true) :
    TestedRewrites (program born die) (onBag ring) (onBag (Function.update ring j false)) := by
  refine ⟨dieRule c, List.mem_append_right _ (List.mem_map_of_mem inside), around j,
    onBag (Function.update ring j false), ?_, fun q member => inst_around_right _ j member,
    fun e member => by simp [dieRule] at member, (asks_iff rfl (around_left c j) (around_right c j)).mpr cov,
    by simp [dieRule]⟩
  rw [onBag_update_false live]
  simp only [dieRule, List.map_cons, List.map_nil, inst_onP_var, Multiset.coe_singleton, Multiset.singleton_add]
  rfl

end BirthDeath

namespace Controls

open BirthDeath

/-! ## The rings of eight cells -/

theorem pred_ne (j : ZMod 8) : j - 1 ≠ j := by revert j; decide

theorem succ_ne (j : ZMod 8) : j + 1 ≠ j := by revert j; decide

/-- The ring of eight cells with the given live cells. -/
def liveAt (cells : List ℕ) : ZMod 8 → Bool := fun k => cells.contains k.val

/-- **The orbit of `(on 7)` under Rule 110**: twenty generations, after which it repeats from the fourth. -/
def orbit : List (ZMod 8 → Bool) :=
  [[7], [6, 7], [5, 6, 7], [4, 5, 7], [3, 4, 5, 6, 7], [2, 3, 7], [1, 2, 3, 6, 7], [0, 1, 3, 5, 6, 7],
    [1, 2, 3, 4, 5], [0, 1, 5], [0, 1, 4, 5, 7], [1, 3, 4, 5, 6, 7], [0, 1, 2, 3, 7], [3, 6, 7],
    [2, 3, 5, 6, 7], [1, 2, 3, 4, 5, 7], [0, 1, 5, 6, 7], [1, 4, 5], [0, 1, 3, 4, 5],
    [0, 1, 2, 3, 5, 7]].map liveAt

theorem orbit_closed : ∀ x ∈ orbit, ringTick rule110 x ∈ orbit := by decide +kernel

/-- **Every generation of `(on 7)` is in the orbit.** -/
theorem generation_mem_orbit (time : ℕ) : ringGeneration rule110 lastOfEight time ∈ orbit := by
  induction time with
  | zero =>
      rw [ringGeneration_zero]
      decide +kernel
  | succ time ih =>
      rw [ringGeneration_succ]
      exact orbit_closed _ ih

/-- The ring with cells `5` and `7` live. -/
def fiveAndSeven : ZMod 8 → Bool := liveAt [5, 7]

/-- **`5 7` is no generation of `(on 7)`.** -/
theorem not_a_generation (time : ℕ) : ringGeneration rule110 lastOfEight time ≠ fiveAndSeven := by
  intro same
  have inside := generation_mem_orbit time
  rw [same] at inside
  revert inside
  decide +kernel

/-! ## (a) One firing at a time -/

/-- The program of `r110_two_rules.tcalc`. -/
abbrev twoRules : List SRule := program rule110Born rule110Die

/-- **The two rules fired one at a time leave the orbit**: from `(on 7)`, a birth at `6`, a birth at `5`
and a death at `6` reach `5 7`, which is no generation. -/
theorem one_leaves_the_orbit {O : Type} [DecidableEq O] [Infinite O] {s : SState O}
    (reads : ReadsBag s (onBag lastOfEight)) :
    ∃ r : Interface.Step.Run (schematicStep O twoRules).toStep s,
      r.word.length = 3 ∧ ReadsBag r.last (onBag fiveAndSeven) ∧
        ∀ time, ringGeneration rule110 lastOfEight time ≠ fiveAndSeven := by
  have fragment := program_fragment rule110Born rule110Die
  have born6 := born_rewrites (born := rule110Born) (die := rule110Die) (c := (none, some true)) (List.mem_singleton_self _)
    (ring := lastOfEight) (j := 6)
    (by decide) (by decide)
  obtain ⟨g₁, admitted₁, reads₁⟩ := readsBag_forward_tested fragment reads born6
  have born5 := born_rewrites (born := rule110Born) (die := rule110Die) (c := (none, some true)) (List.mem_singleton_self _)
    (ring := Function.update lastOfEight 6 true) (j := 5) (by decide) (by decide)
  obtain ⟨g₂, admitted₂, reads₂⟩ := readsBag_forward_tested fragment reads₁ born5
  have die6 := die_rewrites (born := rule110Born) (die := rule110Die) (c := (some true, some true)) (List.mem_singleton_self _)
    (ring := Function.update (Function.update lastOfEight 6 true) 5 true) (j := 6) (by decide) (by decide)
  obtain ⟨g₃, admitted₃, reads₃⟩ := readsBag_forward_tested fragment reads₂ die6
  have final : Function.update (Function.update (Function.update lastOfEight 6 true) 5 true) 6 false =
      fiveAndSeven := by decide
  rw [final] at reads₃
  exact ⟨.cons g₁ admitted₁ (.cons g₂ admitted₂ (.cons g₃ admitted₃ (.nil _))), rfl, reads₃,
    not_a_generation⟩

/-! ## (b) A bag of individually enabled matches -/

/-- The ring `5 6 7`, the second generation of `(on 7)`. -/
def fiveSixSeven : ZMod 8 → Bool := liveAt [5, 6, 7]

/-- **A partial update is admitted under every reading of joint admission, and is not the step of the
automaton**: at `5 6 7`, the bag of the one birth at `4`. -/
theorem synchronous_partial {O : Type} [DecidableEq O] [Infinite O] {s : SState O}
    (reads : ReadsBag s (onBag fiveSixSeven)) :
    ∃ f : Bag O E (Program.ofList twoRules) s.frame,
      f.members ≠ [] ∧ f.Admits X s ∧ f.AdmitsOwn X s ∧ f.AdmitsSnapshot X s ∧
        ReadsBag (f.result X s) (onBag (liveAt [4, 5, 6, 7])) ∧
        liveAt [4, 5, 6, 7] ≠ ringTick rule110 fiveSixSeven ∧
        ¬ f.AdmitsEvery X s {r | r ∈ twoRules} := by
  have born4 := born_rewrites (born := rule110Born) (die := rule110Die) (c := (none, some true)) (List.mem_singleton_self _)
    (ring := fiveSixSeven) (j := 4)
    (by decide) (by decide)
  obtain ⟨g, admitted, after⟩ := readsBag_forward_tested (program_fragment _ _) reads born4
  have updated : Function.update fiveSixSeven 4 true = liveAt [4, 5, 6, 7] := by decide
  rw [updated] at after
  have notTick : liveAt [4, 5, 6, 7] ≠ ringTick rule110 fiveSixSeven := by decide +kernel
  have admitted' : g.Admits X s := admitted
  refine ⟨Bag.single g, List.cons_ne_nil _ _, (Bag.single_admits_iff X s g).mpr admitted',
    (Bag.admitsOwn_single X s (JointFirings.Member.ofFiring g)).mpr admitted',
    (Bag.admitsSnapshot_single X s (JointFirings.Member.ofFiring g)).mpr admitted', ?_, notTick, fun every => ?_⟩
  · rw [Bag.single_result]
    exact after
  · obtain ⟨-, results⟩ := every_step rule110_apart.1 rule110_apart.2 reads
    have tick := results _ every
    rw [rule110_cubes, Bag.single_result] at tick
    have readsSingle := after
    obtain ⟨consistent, readsAs⟩ := ReadsBag.readsAs readsSingle
    exact notTick (onBag_injective (readsAs_unique consistent readsAs (ReadsBag.readsAs tick).2))

end Controls

/-! ## (c) The generation dropped from the row -/

namespace Dropped

open BirthDeath (onRow)

/-- A value of `Bool`, as a word: `0` or `1`. -/
def valB (b : Bool) : Expr := .sym (if b then 1 else 0)

/-- **`(cell j v)`**, without a generation. -/
def cellRow {n : ℕ} (j : ZMod n) (b : Bool) : Expr := tuple 0 [posE j, valB b]

/-- The table of Rule 110. -/
def tableBag : Multiset Expr :=
  ((([false, true] : List Bool).flatMap fun l => ([false, true] : List Bool).flatMap fun c =>
    ([false, true] : List Bool).map fun r => tuple 3 [valB l, valB c, valB r, valB (rule110 l c r)]) :
      List Expr)

/-- **A ring of cells updated in place**: the ring, the table, and one cell row per position. -/
noncomputable def cellsBag {n : ℕ} [NeZero n] (ring : ZMod n → Bool) : Multiset Expr :=
  ringBag n + tableBag + (Finset.univ : Finset (ZMod n)).val.map fun j => cellRow j (ring j)

abbrev uJ : Tm := .var 0
abbrev uC : Tm := .var 1
abbrev uI : Tm := .var 2
abbrev uL : Tm := .var 3
abbrev uK : Tm := .var 4
abbrev uR : Tm := .var 5
abbrev uV : Tm := .var 6

/-- The pattern `(cell j v)`. -/
def cellP (j v : Tm) : Tm := tupleP 0 [j, v]

/-- **The rule with the generation dropped**: take a cell, read its neighbours' cells and the table row, make
the cell with its new value. -/
def updateRule : SRule :=
  ⟨PUnit.unit, ⟨[cellP uJ uC], [cellP uI uL, cellP uK uR, rightP uI uJ, rightP uJ uK,
    tupleP 3 [uL, uC, uR, uV]], [], [], [cellP uJ uV]⟩, []⟩

def program : List SRule := [updateRule]

theorem program_fragment : ∀ r ∈ program, RangeRestrictedTested r := by
  intro r member
  rw [List.mem_singleton.mp member]
  exact (testedFragment_iff _).mp (by decide)

variable {n : ℕ} [NeZero n]

theorem cellsBag_split (ring : ZMod n → Bool) (j : ZMod n) :
    cellsBag ring = cellRow j (ring j) ::ₘ (ringBag n + tableBag +
      (Finset.univ.erase j).val.map fun i => cellRow i (ring i)) := by
  unfold cellsBag
  rw [← Multiset.add_cons, ← Multiset.map_cons (fun i => cellRow i (ring i)), Finset.erase_val,
    Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ j))]

theorem valB_injective : Function.Injective valB := by
  intro a b same
  cases a <;> cases b <;> simp_all [valB]

theorem cell_mem_cellsBag (ring : ZMod n → Bool) (j : ZMod n) : cellRow j (ring j) ∈ cellsBag ring :=
  Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ j))))

theorem eq_of_cell_mem {ring : ZMod n → Bool} {j : ZMod n} {b : Bool} (inside : cellRow j b ∈ cellsBag ring) :
    ring j = b := by
  rcases Multiset.mem_add.mp inside with inStatic | inCells
  · rcases Multiset.mem_add.mp inStatic with inRing | inTable
    · obtain ⟨i, -, same⟩ := Multiset.mem_map.mp inRing
      simp [rightRow, cellRow] at same
    · simp [tableBag, cellRow] at inTable
  · obtain ⟨i, -, same⟩ := Multiset.mem_map.mp inCells
    simp only [cellRow, tuple_eq_tuple, List.cons.injEq, true_and, and_true] at same
    rw [← posE_injective same.1]
    exact valB_injective same.2

/-- **A store of cells in place determines the ring.** -/
theorem cellsBag_injective : Function.Injective (cellsBag (n := n)) := fun ring ring' same =>
  funext fun j => (eq_of_cell_mem (by rw [← same]; exact cell_mem_cellsBag ring j)).symm

/-- **One update in place rewrites one cell**, from the cells around it as they are now. -/
theorem update_rewrites (ring : ZMod n → Bool) (j : ZMod n) (left : j - 1 ≠ j) (right : j + 1 ≠ j) :
    TestedRewrites program (cellsBag ring)
      (cellsBag (Function.update ring j (rule110 (ring (j - 1)) (ring j) (ring (j + 1))))) := by
  set v := rule110 (ring (j - 1)) (ring j) (ring (j + 1)) with hv
  let θ : ℕ → Expr := fun x =>
    [posE j, valB (ring j), posE (j - 1), valB (ring (j - 1)), posE (j + 1), valB (ring (j + 1)), valB v].getD x
      (.sym 0)
  let rest : Multiset Expr := ringBag n + tableBag + (Finset.univ.erase j).val.map fun i => cellRow i (ring i)
  have restSame : (Finset.univ.erase j).val.map (fun i => cellRow i (Function.update ring j v i)) =
      (Finset.univ.erase j).val.map fun i => cellRow i (ring i) :=
    Multiset.map_congr rfl fun i inside => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_val.mp inside))]
  have cellIn : ∀ i, i ≠ j → cellRow i (ring i) ∈ rest := fun i other =>
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr
      (Finset.mem_erase.mpr ⟨other, Finset.mem_univ i⟩))))
  refine ⟨updateRule, List.mem_singleton_self _, θ, rest, ?_, fun q member => ?_,
    fun e member => by simp [updateRule] at member, fun c member => by simp [updateRule] at member, ?_⟩
  · rw [cellsBag_split ring j]
    simp only [updateRule, cellP, List.map_cons, List.map_nil, inst_tupleP, inst, Multiset.coe_singleton,
      Multiset.singleton_add]
    rfl
  · simp only [updateRule, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact cellIn (j - 1) left
    · exact cellIn (j + 1) right
    · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ?_)))
      show tuple 1 [posE (j - 1), posE j] ∈ ringBag n
      exact mem_ringBag.mpr ⟨j - 1, rfl, by rw [sub_add_cancel]⟩
    · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ?_)))
      show tuple 1 [posE j, posE (j + 1)] ∈ ringBag n
      exact mem_ringBag.mpr ⟨j, rfl, rfl⟩
    · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
      show tuple 3 [valB (ring (j - 1)), valB (ring j), valB (ring (j + 1)), valB v] ∈ tableBag
      rw [hv]
      cases ring (j - 1) <;> cases ring j <;> cases ring (j + 1) <;> decide
  · rw [cellsBag_split _ j, Function.update_self, restSame]
    simp only [updateRule, cellP, List.map_cons, List.map_nil, inst_tupleP, inst, Multiset.coe_singleton,
      Multiset.singleton_add]
    rfl

/-- The ring of eight cells with cell `7` live. -/
def lastOnly : ZMod 8 → Bool := lastOfEight

/-- **With the generation dropped, the order decides**: from `(cell 7 1)`, updating `6` then `5` and
updating `5` then `6` reach two different stores. -/
theorem dropped_order_dependent {O : Type} [DecidableEq O] [Infinite O] {s : SState O}
    (reads : ReadsBag s (cellsBag lastOnly)) :
    ∃ (first second : Interface.Step.Run (schematicStep O program).toStep s) (one two : ZMod 8 → Bool),
      first.word.length = 2 ∧ second.word.length = 2 ∧
        ReadsBag first.last (cellsBag one) ∧ ReadsBag second.last (cellsBag two) ∧
        cellsBag one ≠ cellsBag two := by
  have step := fun (ring : ZMod 8 → Bool) (j : ZMod 8) =>
    update_rewrites ring j (Controls.pred_ne j) (Controls.succ_ne j)
  obtain ⟨g₁, a₁, r₁⟩ := readsBag_forward_tested program_fragment reads (step lastOnly 6)
  obtain ⟨g₂, a₂, r₂⟩ := readsBag_forward_tested program_fragment r₁ (step _ 5)
  obtain ⟨h₁, b₁, q₁⟩ := readsBag_forward_tested program_fragment reads (step lastOnly 5)
  obtain ⟨h₂, b₂, q₂⟩ := readsBag_forward_tested program_fragment q₁ (step _ 6)
  exact ⟨.cons g₁ a₁ (.cons g₂ a₂ (.nil _)), .cons h₁ b₁ (.cons h₂ b₂ (.nil _)), _, _, rfl, rfl, r₂, q₂,
    fun same => absurd (congrFun (cellsBag_injective same) 5) (by decide)⟩

end Dropped

/-! ## (d) Neighbours read, not counted -/

namespace Reading

open BirthDeath (onRow onBag onP uI uJ uK around occ occ_spec onRow_mem inst_onP_var inst_rightP_var
  onRow_ne_right onRow_injective)

/-- **Death that reads its neighbours**: take a live cell, read the two neighbours' rows `(on i)`, `(on k)`. -/
def dieRead : SRule :=
  ⟨PUnit.unit, ⟨[onP uJ], [rightP uI uJ, rightP uJ uK, onP uI, onP uK], [], [], []⟩, []⟩

/-- **Birth that reads its neighbour.** -/
def bornRead : SRule :=
  ⟨PUnit.unit, ⟨[], [rightP uJ uK, onP uK], [], [.predicate .none (onP uJ)], [onP uJ]⟩, []⟩

def program : List SRule := [dieRead, bornRead]

theorem program_fragment : ∀ r ∈ program, RangeRestrictedTested r := by
  intro r member
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact (testedFragment_iff _).mp (by decide)

/-- The ring `4 5 6 7`. -/
def fourToSeven : ZMod 8 → Bool := Controls.liveAt [4, 5, 6, 7]

variable {O : Type} [DecidableEq O] [Infinite O] {s : SState O} {rows : O → Expr}

omit [DecidableEq O] in
/-- **The death at a position whose three cells live is a match**, reading its neighbours' rows. -/
theorem dieRead_matches (bagEq : s.present.val.map rows = onBag fourToSeven) (j : ZMod 8)
    (live : fourToSeven (j - 1) = true ∧ fourToSeven j = true ∧ fourToSeven (j + 1) = true) :
    Matches s rows dieRead (around j) [occ s.present rows (onRow j)]
      [occ s.present rows (rightRow (j - 1) j), occ s.present rows (rightRow j (j + 1)),
        occ s.present rows (onRow (j - 1)), occ s.present rows (onRow (j + 1))] := by
  have inBag : ∀ {e}, e ∈ onBag fourToSeven → e ∈ s.present.val.map rows := fun inside => by rw [bagEq]; exact inside
  have rightIn : ∀ i : ZMod 8, rightRow i (i + 1) ∈ onBag fourToSeven := fun i =>
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))
  have r1 := occ_spec (W := s.present) (rows := rows) (inBag (by
    have := rightIn (j - 1)
    rwa [sub_add_cancel] at this))
  have r2 := occ_spec (W := s.present) (rows := rows) (inBag (rightIn j))
  have o0 := occ_spec (W := s.present) (rows := rows) (inBag (onRow_mem.mpr live.2.1))
  have o1 := occ_spec (W := s.present) (rows := rows) (inBag (onRow_mem.mpr live.1))
  have o2 := occ_spec (W := s.present) (rows := rows) (inBag (onRow_mem.mpr live.2.2))
  refine ⟨List.nodup_singleton _, fun o inside => by rw [List.mem_singleton.mp inside]; exact o0.1, ?_, ?_, ?_, ?_,
    fun e member => by simp [dieRead] at member, fun c member => by simp [dieRead] at member⟩
  · intro o inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact r1.1
    · exact r2.1
    · exact o1.1
    · exact o2.1
  · intro o inside taken
    rw [List.mem_singleton.mp taken] at inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with same | same | same | same
    · have := congrArg rows same
      rw [r1.2, o0.2] at this
      exact onRow_ne_right j (posE (j - 1)) (posE j) (by rw [this]; rfl)
    · have := congrArg rows same
      rw [r2.2, o0.2] at this
      exact onRow_ne_right j (posE j) (posE (j + 1)) (by rw [this]; rfl)
    · have := congrArg rows same
      rw [o1.2, o0.2] at this
      exact Controls.pred_ne j (onRow_injective this).symm
    · have := congrArg rows same
      rw [o2.2, o0.2] at this
      exact Controls.succ_ne j (onRow_injective this).symm
  · show [inst (around j) (onP uJ)] = [rows (occ s.present rows (onRow j))]
    rw [o0.2, inst_onP_var]
    rfl
  · show [inst (around j) (rightP uI uJ), inst (around j) (rightP uJ uK), inst (around j) (onP uI),
      inst (around j) (onP uK)] = [rows _, rows _, rows _, rows _]
    rw [r1.2, r2.2, o1.2, o2.2, inst_rightP_var, inst_rightP_var, inst_onP_var, inst_onP_var]
    rfl

/-- **With neighbours read, `every` has no step**: at every state that reads as `4 5 6 7`, the death at `5`
reads `(on 6)`, which the death at `6` takes. -/
theorem reading_no_every (reads : ReadsBag s (onBag fourToSeven)) :
    ∀ f : Bag O E (Program.ofList program) s.frame, ¬ f.AdmitsEvery X s {r | r ∈ program} := by
  obtain ⟨rows, readsRows, bagEq⟩ := reads
  have member : dieRead ∈ program := List.mem_cons_self
  -- the death rule that reads its neighbours is the first entry of the program
  let site : (Program.ofList program).Occurrences dieRead := ⟨none, rfl⟩
  have fragment := program_fragment dieRead member
  have m5 := dieRead_matches bagEq 5 (by decide)
  have m6 := dieRead_matches bagEq 6 (by decide)
  obtain ⟨a5, -⟩ := admitted_of_matches readsRows site fragment m5 le_rfl List.nodup_nil rfl
    (fun o inside => absurd inside List.not_mem_nil)
  obtain ⟨a6, -⟩ := admitted_of_matches readsRows site fragment m6 le_rfl List.nodup_nil rfl
    (fun o inside => absurd inside List.not_mem_nil)
  have o6 := occ_spec (W := s.present) (rows := rows) (by rw [bagEq]; exact onRow_mem.mpr (by decide : fourToSeven 6 = true))
  have o5 := occ_spec (W := s.present) (rows := rows) (by rw [bagEq]; exact onRow_mem.mpr (by decide : fourToSeven 5 = true))
  refine no_every_of_conflict X (g := ⟨dieRead, site, PUnit.unit, shift (stateBound s), ⟨_, _, []⟩, []⟩)
    (g' := ⟨dieRead, site, PUnit.unit, shift (stateBound s), ⟨_, _, []⟩, []⟩) member member a5 a6 ?_
    (o := occ s.present rows (onRow 6)) (List.mem_singleton_self _) (Or.inr ?_)
  · intro same
    have taken := congrArg (fun k : (Program.ofList program).Site × List O × List O => k.2.1) same
    simp only [JointFirings.firingKey, List.cons.injEq, and_true] at taken
    have := congrArg rows taken
    rw [o5.2, o6.2] at this
    exact absurd (onRow_injective this) (by decide)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))

end Reading

#print axioms BirthDeath.born_rewrites
#print axioms BirthDeath.die_rewrites
#print axioms Controls.not_a_generation
#print axioms Controls.one_leaves_the_orbit
#print axioms Controls.synchronous_partial
#print axioms Dropped.update_rewrites
#print axioms Dropped.dropped_order_dependent
#print axioms Reading.reading_no_every

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
