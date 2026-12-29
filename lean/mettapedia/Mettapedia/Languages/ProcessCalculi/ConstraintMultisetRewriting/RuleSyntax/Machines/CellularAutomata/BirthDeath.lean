module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SimultaneousRewriting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Rows
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.AnswerCounts

/-!
# A cellular automaton synchronized by the step: birth and death under `every`

The program `r110_two_rules.tcalc` runs Rule 110 in place, a live cell being the row `(on j)`:

    (transform die (take (on $j)) (read (right $i $j) (right $j $k)) (count 1 (on $i)) (count 1 (on $k)))
    (transform born (read (right $j $k)) (absent (on $j)) (count 1 (on $k)) (make (on $j)))

## Birth and death over cubes

A rule of radius one over `Bool` is written by conditions on the two neighbours. A **cube** `(a, b)` asks,
of the left and of the right neighbour, nothing (`none`), that it lives (`some true`: `(count 1 (on x))`) or
that it is dead (`some false`: `(absent (on x))`). For a birth cube, `bornRule` makes a dead cell live; for
a death cube, `dieRule` takes a live one. A rule reads the rows `(right i j)` and `(right j k)` it needs to
find the neighbours it asks about, and at least one, so that its cell is bound (`neighbours`). The local rule
of lists of cubes (`cubeRule`): a live cell survives unless a death cube covers its neighbours; a dead cell is
born when a birth cube does.

* `cubeRule_points`: **every rule of radius one over `Bool` is the rule of its own points**, one cube per
  neighbourhood, birth where a dead cell becomes live and death where a live cell dies (`points_apart`).
* `rule110_cubes`: Rule 110 is one birth cube, a live right neighbour, and one death cube, two live
  neighbours; `born_tcalc` and `die_tcalc` are the two rules of the tcalc program, word for word.

## One step of `every` is one generation (`every_step`)

For lists of birth and death cubes, each apart (no neighbourhood covered twice), at every state that reads
as a ring with its live cells (`onBag`): a bag admitted as `every` exists, and every one leads to a state
that reads as the ring with the live cells of `ringTick (cubeRule born die)`. Its members are jointly
enabled because no member reads a row a member takes: a neighbourhood is asked by counts and absences, which
read the entry state, never by reads of `(on x)` rows (`readApart`).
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

/-! ## Cubes -/

/-- **A condition on the two neighbours**: of each, nothing, live (`some true`) or dead (`some false`). -/
abbrev Cube := Option Bool × Option Bool

/-- A cube covers a neighbourhood when each neighbour it asks about is as it asks. -/
def covers (c : Cube) (l r : Bool) : Bool := c.1.all (· == l) && c.2.all (· == r)

/-- **The local rule of birth and death cubes**: a live cell survives unless a death cube covers its
neighbours; a dead cell is born when a birth cube does. -/
def cubeRule (born die : List Cube) : LocalRule Bool := fun l c r =>
  if c then !(die.any fun d => covers d l r) else born.any fun b => covers b l r

/-- **Cubes apart**: no neighbourhood is covered by two of them. -/
def Apart (cubes : List Cube) : Prop :=
  cubes.Pairwise fun c d => ∀ l r, ¬ (covers c l r = true ∧ covers d l r = true)

instance (cubes : List Cube) : Decidable (Apart cubes) := by
  unfold Apart
  infer_instance

/-- The four neighbourhoods. -/
def neighbourhoods : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- **The points of a condition**: one cube for each neighbourhood where it holds. -/
def points (p : Bool → Bool → Bool) : List Cube :=
  (neighbourhoods.filter fun x => p x.1 x.2).map fun x => (some x.1, some x.2)

theorem any_points (p : Bool → Bool → Bool) (l r : Bool) :
    (points p).any (fun d => covers d l r) = p l r := by
  cases l <;> cases r <;>
    simp only [points, neighbourhoods, List.filter, covers, Option.all] <;>
    cases p false false <;> cases p false true <;> cases p true false <;> cases p true true <;> rfl

/-- **Every rule of radius one over `Bool` is the rule of its points.** -/
theorem cubeRule_points (rule : LocalRule Bool) :
    cubeRule (points fun l r => rule l false r) (points fun l r => !rule l true r) = rule := by
  funext l c r
  cases c <;> simp [cubeRule, any_points]

/-- **Points are apart.** -/
theorem points_apart (p : Bool → Bool → Bool) : Apart (points p) := by
  have all : Apart (neighbourhoods.map fun x => (some x.1, some x.2)) := by decide
  exact all.sublist ((List.filter_sublist).map _)

/-- Two cubes that both cover a neighbourhood are not apart. -/
theorem not_apart_overlap : ¬ Apart [(none, some true), (some true, none)] := by decide

/-- The birth cube of Rule 110: a live right neighbour. -/
def rule110Born : List Cube := [(none, some true)]

/-- The death cube of Rule 110: two live neighbours. -/
def rule110Die : List Cube := [(some true, some true)]

/-- **Rule 110 is one birth cube and one death cube.** -/
theorem rule110_cubes : cubeRule rule110Born rule110Die = rule110 := by
  funext l c r
  cases l <;> cases c <;> cases r <;> rfl

theorem rule110_apart : Apart rule110Born ∧ Apart rule110Die := by decide

/-! ## The rows and the rules -/

variable {n : ℕ}

/-- **`(on j)`**: the cell at position `j` lives. -/
def onRow (j : ZMod n) : Expr := tuple 4 [posE j]

/-- **A ring with its live cells.** -/
noncomputable def onBag [NeZero n] (ring : ZMod n → Bool) : Multiset Expr :=
  ringBag n + (Finset.univ.filter fun j => ring j = true).val.map onRow

/-- The unknowns `$i $j $k`. -/
abbrev uI : Tm := .var 0
abbrev uJ : Tm := .var 1
abbrev uK : Tm := .var 2

/-- The pattern `(on x)`. -/
def onP (x : Tm) : Tm := tupleP 4 [x]

/-- What a cube asks of one neighbour: nothing, `(count 1 (on x))`, or `(absent (on x))`. -/
def ask : Option Bool → Tm → List (Check Tm)
  | none, _ => []
  | some true, x => [.count (onP x) 1]
  | some false, x => [.predicate .none (onP x)]

/-- **The rows a cube reads**: `(right i j)` when it asks of the left neighbour, `(right j k)` when it asks
of the right one or of neither. -/
def neighbours (c : Cube) : List Tm :=
  (if c.1.isSome then [rightP uI uJ] else []) ++ (if c.2.isSome || c.1.isNone then [rightP uJ uK] else [])

/-- **Birth**: a dead cell whose neighbours the cube covers is made live. -/
def bornRule (c : Cube) : SRule :=
  ⟨PUnit.unit, ⟨[], neighbours c, [], .predicate .none (onP uJ) :: (ask c.1 uI ++ ask c.2 uK), [onP uJ]⟩, []⟩

/-- **Death**: a live cell whose neighbours the cube covers is taken. -/
def dieRule (c : Cube) : SRule :=
  ⟨PUnit.unit, ⟨[onP uJ], neighbours c, [], ask c.1 uI ++ ask c.2 uK, []⟩, []⟩

/-- **The program of lists of birth and death cubes.** -/
def program (born die : List Cube) : List SRule := born.map bornRule ++ die.map dieRule

/-- **The rule `born` of `r110_two_rules.tcalc`.** -/
theorem born_tcalc : bornRule (none, some true) =
    ⟨PUnit.unit, ⟨[], [rightP uJ uK], [], [.predicate .none (onP uJ), .count (onP uK) 1], [onP uJ]⟩, []⟩ := rfl

/-- **The rule `die` of `r110_two_rules.tcalc`.** -/
theorem die_tcalc : dieRule (some true, some true) =
    ⟨PUnit.unit, ⟨[onP uJ], [rightP uI uJ, rightP uJ uK], [], [.count (onP uI) 1, .count (onP uK) 1], []⟩, []⟩ :=
  rfl

theorem bornRule_fragment (c : Cube) : RangeRestrictedTested (bornRule c) :=
  (testedFragment_iff _).mp (by revert c; decide)

theorem dieRule_fragment (c : Cube) : RangeRestrictedTested (dieRule c) :=
  (testedFragment_iff _).mp (by revert c; decide)

theorem program_fragment (born die : List Cube) : ∀ r ∈ program born die, RangeRestrictedTested r := by
  intro r member
  rcases List.mem_append.mp member with inBorn | inDie
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp inBorn
    exact bornRule_fragment c
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp inDie
    exact dieRule_fragment c

/-! ## One site per cube -/

/-- Every cube covers a neighbourhood: the one it asks about, `false` where it asks nothing. -/
theorem covers_getD (c : Cube) : covers c (c.1.getD false) (c.2.getD false) = true := by
  rcases c with ⟨_ | _ | _, _ | _ | _⟩ <;> rfl

/-- **Cubes apart are distinct.** -/
theorem Apart.nodup {cubes : List Cube} (apart : Apart cubes) : cubes.Nodup :=
  List.Pairwise.imp (fun {c d} apartCD same => by
    subst same
    exact apartCD _ _ ⟨covers_getD c, covers_getD c⟩) apart

/-- Two cubes with the same birth rule are the same cube: a cube asking about one neighbour asks it of
the cell on that side, which its rule names apart from the other. -/
theorem bornRule_injective : Function.Injective bornRule := by
  intro c d same
  rcases c with ⟨_ | _ | _, _ | _ | _⟩ <;> rcases d with ⟨_ | _ | _, _ | _ | _⟩ <;>
    first
    | rfl
    | (simp [bornRule, ask, neighbours] at same; done)
    | (simp [bornRule, ask, neighbours] at same
       exact absurd (congrArg (inst Expr.sym) same.2) (by simp [onP, rightP, inst]))

/-- Two cubes with the same death rule are the same cube. -/
theorem dieRule_injective : Function.Injective dieRule := by
  intro c d same
  rcases c with ⟨_ | _ | _, _ | _ | _⟩ <;> rcases d with ⟨_ | _ | _, _ | _ | _⟩ <;>
    first
    | rfl
    | (simp [dieRule, ask, neighbours] at same; done)
    | (simp [dieRule, ask, neighbours] at same
       exact absurd (congrArg (inst Expr.sym) same.2) (by simp [onP, rightP, inst]))

/-- A birth rule takes nothing and a death rule takes its cell: no birth rule is a death rule. -/
theorem bornRule_ne_dieRule (c d : Cube) : bornRule c ≠ dieRule d := fun same => by
  have taken := congrArg (fun r : SRule => r.body.take.length) same
  simp [bornRule, dieRule] at taken

/-- **The program of cubes apart has no repetition**: each of its rules has one site. -/
theorem program_nodup {born die : List Cube} (bornApart : Apart born) (dieApart : Apart die) :
    (program born die).Nodup := by
  refine (bornApart.nodup.map bornRule_injective).append (dieApart.nodup.map dieRule_injective) ?_
  intro r inBorn inDie
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp inBorn
  obtain ⟨d, -, same⟩ := List.mem_map.mp inDie
  exact bornRule_ne_dieRule c d same.symm

/-- The site of the birth rule of a cube of the list. -/
noncomputable def bornOccurrence {born die : List Cube} {c : Cube} (inside : c ∈ born) :
    (Program.ofList (program born die)).Occurrences (bornRule c) :=
  (Program.exists_occurrence_ofList (List.mem_append_left _ (List.mem_map_of_mem inside))).some

/-- The site of the death rule of a cube of the list. -/
noncomputable def dieOccurrence {born die : List Cube} {c : Cube} (inside : c ∈ die) :
    (Program.ofList (program born die)).Occurrences (dieRule c) :=
  (Program.exists_occurrence_ofList (List.mem_append_right _ (List.mem_map_of_mem inside))).some

/-! ## Reading the ring -/

section Ring

variable [NeZero n]

theorem mem_onBag_right {ring : ZMod n → Bool} {a b : Expr} :
    tuple 1 [a, b] ∈ onBag ring ↔ ∃ i : ZMod n, posE i = a ∧ posE (i + 1) = b := by
  simp [onBag, onRow, ringBag, rightRow]

theorem mem_onBag_on {ring : ZMod n → Bool} {a : Expr} :
    tuple 4 [a] ∈ onBag ring ↔ ∃ j : ZMod n, ring j = true ∧ posE j = a := by
  simp [onBag, onRow, ringBag, rightRow]

theorem onRow_mem {ring : ZMod n → Bool} {j : ZMod n} : onRow j ∈ onBag ring ↔ ring j = true := by
  rw [onRow, mem_onBag_on]
  constructor
  · rintro ⟨i, live, same⟩
    rwa [posE_injective same] at live
  · exact fun live => ⟨j, live, rfl⟩

theorem onRow_injective : Function.Injective (onRow (n := n)) := fun i j same => by
  simp only [onRow, tuple_eq_tuple, List.cons.injEq, and_true, true_and] at same
  exact posE_injective same

omit [NeZero n] in
theorem onRow_ne_right (j : ZMod n) (a b : Expr) : onRow j ≠ tuple 1 [a, b] := by
  simp [onRow]

theorem onBag_nodup (ring : ZMod n → Bool) : (onBag ring).Nodup := by
  refine Multiset.nodup_add.mpr ⟨ringBag_nodup, Multiset.Nodup.map (fun i j same => onRow_injective same)
    (Finset.nodup _), Multiset.disjoint_left.mpr fun {e} inRing inOn => ?_⟩
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp inOn
  obtain ⟨i, -, same⟩ := Multiset.mem_map.mp inRing
  exact onRow_ne_right j _ _ same.symm

theorem count_onRow (ring : ZMod n → Bool) (j : ZMod n) :
    (onBag ring).count (onRow j) = if ring j = true then 1 else 0 := by
  split_ifs with live
  · exact Multiset.count_eq_one_of_mem (onBag_nodup ring) (onRow_mem.mpr live)
  · exact Multiset.count_eq_zero.mpr fun inside => live (onRow_mem.mp inside)

end Ring

/-! ## What the rules ask -/

theorem inst_onP_var (θ : ℕ → Expr) (x : ℕ) : inst θ (onP (.var x)) = tuple 4 [θ x] := by
  simp [onP, inst]

theorem inst_rightP_var (θ : ℕ → Expr) (x y : ℕ) : inst θ (rightP (.var x) (.var y)) = tuple 1 [θ x, θ y] := by
  simp [rightP, inst]

theorem bound_onP {r : SRule} {x : ℕ} (bound : Bound r x) :
    ∀ y ∈ Term.freeVars (σ := rowSig) (onP (.var x)), Bound r y := by
  intro y vars
  obtain ⟨t, inside, inT⟩ := mem_vars_tupleP vars
  rw [List.mem_singleton.mp inside] at inT
  rw [mem_vars_var.mp inT]
  exact bound

/-- **What a cube asks of one neighbour, read at a ring**, where the neighbour's position is bound. -/
theorem ask_holds [NeZero n] {r : SRule} {θ : ℕ → Expr} {ring : ZMod n → Bool} {x : ℕ} {p : ZMod n}
    (a : Option Bool) (value : a.isSome = true → θ x = posE p) (bound : a.isSome = true → Bound r x) :
    (∀ ch ∈ ask a (.var x), TestHolds r θ (onBag ring) ch) ↔ a.all (· == ring p) = true := by
  rcases a with _ | ⟨_ | _⟩
  · simp [ask]
  · have instEq : inst θ (onP (.var x)) = onRow p := by rw [inst_onP_var, value rfl]; rfl
    simp only [ask, List.mem_singleton, forall_eq]
    rw [testHolds_none_of_bound (bound_onP (bound rfl)), instEq, onRow_mem]
    cases ring p <;> simp
  · have instEq : inst θ (onP (.var x)) = onRow p := by rw [inst_onP_var, value rfl]; rfl
    simp only [ask, List.mem_singleton, forall_eq, TestHolds]
    rw [instEq, count_onRow]
    cases ring p <;> simp

theorem neighbours_cases {c : Cube} {p : Tm} (inside : p ∈ neighbours c) :
    p = rightP uI uJ ∨ p = rightP uJ uK := by
  unfold neighbours at inside
  split_ifs at inside <;> simp_all

theorem left_read {c : Cube} (some' : c.1.isSome = true) : rightP uI uJ ∈ neighbours c := by
  simp [neighbours, some']

theorem right_read {c : Cube} (some' : c.2.isSome = true) : rightP uJ uK ∈ neighbours c := by
  simp [neighbours, some']

theorem some_read (c : Cube) : rightP uI uJ ∈ neighbours c ∨ rightP uJ uK ∈ neighbours c := by
  rcases c with ⟨_ | a, _ | b⟩ <;> simp [neighbours]

theorem bound_of_reads {r : SRule} {c : Cube} (reads : r.body.read = neighbours c) :
    Bound r 1 ∧ (c.1.isSome = true → Bound r 0) ∧ (c.2.isSome = true → Bound r 2) := by
  have boundIn : ∀ p ∈ neighbours c, ∀ x ∈ unknowns p, Bound r x := fun p inside x has =>
    ⟨p, List.mem_append_right _ (reads ▸ inside), vars_of_mem_unknowns p has⟩
  refine ⟨?_, fun some' => boundIn _ (left_read some') 0 (by decide),
    fun some' => boundIn _ (right_read some') 2 (by decide)⟩
  rcases some_read c with inside | inside
  · exact boundIn _ inside 1 (by decide)
  · exact boundIn _ inside 1 (by decide)

/-- **The neighbourhood of a position**: `$i $j $k` at `j - 1`, `j`, `j + 1`. -/
def around (j : ZMod n) : ℕ → Expr
  | 0 => posE (j - 1)
  | 1 => posE j
  | 2 => posE (j + 1)
  | _ => .sym 0

theorem inst_around_right [NeZero n] (ring : ZMod n → Bool) (j : ZMod n) {c : Cube} {p : Tm}
    (inside : p ∈ neighbours c) : inst (around j) p ∈ onBag ring := by
  rcases neighbours_cases inside with rfl | rfl
  · rw [inst_rightP_var, mem_onBag_right]
    exact ⟨j - 1, rfl, by rw [sub_add_cancel]; rfl⟩
  · rw [inst_rightP_var, mem_onBag_right]
    exact ⟨j, rfl, rfl⟩

/-- **The rows a match reads determine its position.** -/
theorem decode_neighbours [NeZero n] {ring : ZMod n → Bool} {θ : ℕ → Expr} (c : Cube)
    (inBag : ∀ p ∈ neighbours c, inst θ p ∈ onBag ring) :
    ∃ j : ZMod n, θ 1 = posE j ∧ ∀ p ∈ neighbours c, inst θ p = inst (around j) p := by
  have instIJ : inst θ (rightP uI uJ) = tuple 1 [θ 0, θ 1] := inst_rightP_var θ 0 1
  have instJK : inst θ (rightP uJ uK) = tuple 1 [θ 1, θ 2] := inst_rightP_var θ 1 2
  have aroundIJ : ∀ j : ZMod n, inst (around j) (rightP uI uJ) = tuple 1 [posE (j - 1), posE j] :=
    fun j => inst_rightP_var _ 0 1
  have aroundJK : ∀ j : ZMod n, inst (around j) (rightP uJ uK) = tuple 1 [posE j, posE (j + 1)] :=
    fun j => inst_rightP_var _ 1 2
  rcases some_read c with leftIn | rightIn
  · obtain ⟨i, e0, e1⟩ := mem_onBag_right.mp (by rw [← instIJ]; exact inBag _ leftIn)
    refine ⟨i + 1, e1.symm, fun p inside => ?_⟩
    rcases neighbours_cases inside with rfl | rfl
    · rw [instIJ, aroundIJ, add_sub_cancel_right, ← e0, ← e1]
    · obtain ⟨i', f1, f2⟩ := mem_onBag_right.mp (by rw [← instJK]; exact inBag _ inside)
      have same : i' = i + 1 := posE_injective (f1.trans e1.symm)
      rw [instJK, aroundJK, ← f1, ← f2, same]
  · obtain ⟨i, e1, e2⟩ := mem_onBag_right.mp (by rw [← instJK]; exact inBag _ rightIn)
    refine ⟨i, e1.symm, fun p inside => ?_⟩
    rcases neighbours_cases inside with rfl | rfl
    · obtain ⟨i', f0, f1⟩ := mem_onBag_right.mp (by rw [← instIJ]; exact inBag _ inside)
      have same : i' + 1 = i := posE_injective (f1.trans e1.symm)
      rw [instIJ, aroundIJ, ← f0, ← f1, ← same, add_sub_cancel_right]
    · rw [instJK, aroundJK, ← e1, ← e2]

/-! ## Occurrences of rows -/

section Lookup

variable {O : Type} [Nonempty O]

/-- **The occurrence of a row** among the present identities. -/
noncomputable def occ (W : Finset O) (rows : O → Expr) (e : Expr) : O := by
  classical
  exact if found : ∃ o ∈ W, rows o = e then found.choose else Classical.arbitrary O

theorem occ_spec {W : Finset O} {rows : O → Expr} {e : Expr} (inside : e ∈ W.val.map rows) :
    occ W rows e ∈ W ∧ rows (occ W rows e) = e := by
  classical
  have found : ∃ o ∈ W, rows o = e := by
    obtain ⟨o, member, same⟩ := Multiset.mem_map.mp inside
    exact ⟨o, Finset.mem_val.mp member, same⟩
  unfold occ
  rw [dite_eq_left found]
  exact found.choose_spec

theorem occ_rows {W : Finset O} {rows : O → Expr} (nodup : (W.val.map rows).Nodup) {o : O} (present : o ∈ W) :
    occ W rows (rows o) = o := by
  obtain ⟨inW, same⟩ := occ_spec (W := W) (rows := rows) (Multiset.mem_map_of_mem rows (Finset.mem_val.mpr present))
  exact Multiset.inj_on_of_nodup_map nodup _ (Finset.mem_val.mpr inW) _ (Finset.mem_val.mpr present) same

end Lookup

/-! ## The matches at a ring -/

/-- The cube of a list that covers a neighbourhood, if one does. -/
def covering (cubes : List Cube) (l r : Bool) : Option {c // c ∈ cubes} :=
  cubes.attach.find? fun c => covers c.1 l r

theorem covering_spec {cubes : List Cube} {l r : Bool} {c : {c // c ∈ cubes}} (found : covering cubes l r = some c) :
    covers c.1 l r = true := by
  unfold covering at found
  have holds := List.find?_some found
  simpa using holds

theorem covering_isSome (cubes : List Cube) (l r : Bool) :
    (covering cubes l r).isSome = cubes.any fun c => covers c l r := by
  rw [Bool.eq_iff_iff, covering, List.find?_isSome, List.any_eq_true]
  constructor
  · rintro ⟨⟨c, inside⟩, -, cov⟩
    exact ⟨c, inside, cov⟩
  · rintro ⟨c, inside, cov⟩
    exact ⟨⟨c, inside⟩, List.mem_attach _ _, cov⟩

theorem covering_eq {cubes : List Cube} (apart : Apart cubes) {c : Cube} (inside : c ∈ cubes) {l r : Bool}
    (cov : covers c l r = true) : covering cubes l r = some ⟨c, inside⟩ := by
  have some' : (covering cubes l r).isSome = true := by
    rw [covering_isSome]
    exact List.any_eq_true.mpr ⟨c, inside, cov⟩
  obtain ⟨⟨c', inside'⟩, found⟩ := Option.isSome_iff_exists.mp some'
  have cov' := covering_spec found
  by_cases same : c' = c
  · subst same
    exact found
  · exfalso
    have : Std.Symm fun c d : Cube => ∀ l r, ¬ (covers c l r = true ∧ covers d l r = true) :=
      ⟨fun _ _ apartCD l r both => apartCD l r ⟨both.2, both.1⟩⟩
    exact apart.forall inside' inside same l r ⟨cov', cov⟩

section Matches

variable [NeZero n] {O : Type} [DecidableEq O] [Nonempty O] (s : SState O) (rows : O → Expr)
  (born die : List Cube) (ring : ZMod n → Bool)

/-- The occurrences a cube reads at a position. -/
noncomputable def readsOf (c : Cube) (j : ZMod n) : List O :=
  (neighbours c).map fun p => occ s.present rows (inst (around j) p)

/-- **The match at a position**: death of a live cell, or birth of a dead one, by the covering cube. -/
noncomputable def planAt (j : ZMod n) : Option (Planned O (program born die)) :=
  if ring j = true then
    (covering die (ring (j - 1)) (ring (j + 1))).map fun c =>
      ⟨dieRule c.1, dieOccurrence c.2, around j, [occ s.present rows (onRow j)], readsOf s rows c.1 j⟩
  else
    (covering born (ring (j - 1)) (ring (j + 1))).map fun c =>
      ⟨bornRule c.1, bornOccurrence c.2, around j, [], readsOf s rows c.1 j⟩

/-- **The matches at a ring**, one position after another. -/
noncomputable def plan : List (Planned O (program born die)) :=
  (Finset.univ : Finset (ZMod n)).toList.filterMap (planAt s rows born die ring)

variable {s rows born die ring}

omit [DecidableEq O] in
theorem mem_plan {p : Planned O (program born die)} :
    p ∈ plan s rows born die ring ↔ ∃ j, planAt s rows born die ring j = some p := by
  simp [plan]

omit [NeZero n] [DecidableEq O] in
/-- What the match at a position is. -/
theorem planAt_cases {j : ZMod n} {p : Planned O (program born die)} (found : planAt s rows born die ring j = some p) :
    (ring j = true ∧ ∃ c ∈ die, covers c (ring (j - 1)) (ring (j + 1)) = true ∧ p.rule = dieRule c ∧
        p.taken = [occ s.present rows (onRow j)] ∧ p.read = readsOf s rows c j) ∨
      (ring j = false ∧ ∃ c ∈ born, covers c (ring (j - 1)) (ring (j + 1)) = true ∧ p.rule = bornRule c ∧
        p.taken = [] ∧ p.read = readsOf s rows c j) := by
  unfold planAt at found
  split_ifs at found with live
  · obtain ⟨⟨c, inside⟩, cov, rfl⟩ := Option.map_eq_some_iff.mp found
    exact Or.inl ⟨live, c, inside, covering_spec cov, rfl, rfl, rfl⟩
  · obtain ⟨⟨c, inside⟩, cov, rfl⟩ := Option.map_eq_some_iff.mp found
    exact Or.inr ⟨by simpa using live, c, inside, covering_spec cov, rfl, rfl, rfl⟩

omit [NeZero n] [DecidableEq O] in
theorem planAt_θ {j : ZMod n} {p : Planned O (program born die)} (found : planAt s rows born die ring j = some p) :
    p.θ = around j := by
  unfold planAt at found
  split_ifs at found <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp found <;> rfl

/-- The checks of a cube at a position hold exactly when it covers the neighbourhood. -/
theorem asks_iff {r : SRule} {c : Cube} (reads : r.body.read = neighbours c) {θ : ℕ → Expr} {j : ZMod n}
    (left : c.1.isSome = true → θ 0 = posE (j - 1)) (right : c.2.isSome = true → θ 2 = posE (j + 1)) :
    (∀ ch ∈ ask c.1 uI ++ ask c.2 uK, TestHolds r θ (onBag ring) ch) ↔
      covers c (ring (j - 1)) (ring (j + 1)) = true := by
  obtain ⟨-, boundI, boundK⟩ := bound_of_reads reads
  rw [covers, Bool.and_eq_true, ← ask_holds c.1 left boundI, ← ask_holds c.2 right boundK]
  simp only [List.mem_append]
  constructor
  · intro holds
    exact ⟨fun ch inside => holds ch (Or.inl inside), fun ch inside => holds ch (Or.inr inside)⟩
  · rintro ⟨first, second⟩ ch (inside | inside)
    · exact first ch inside
    · exact second ch inside

omit [NeZero n] in
theorem around_left (c : Cube) (j : ZMod n) : c.1.isSome = true → around j 0 = posE (j - 1) := fun _ => rfl

omit [NeZero n] in
theorem around_right (c : Cube) (j : ZMod n) : c.2.isSome = true → around j 2 = posE (j + 1) := fun _ => rfl

omit [NeZero n] [DecidableEq O] in
/-- What the match at a position makes: nothing for a death, the live cell for a birth. -/
theorem planAt_produced {j : ZMod n} {p : Planned O (program born die)}
    (found : planAt s rows born die ring j = some p) :
    p.produced = if ring j = true then [] else [onRow j] := by
  unfold planAt at found
  split_ifs at found with live
  · obtain ⟨⟨c, inside⟩, -, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [ite_eq_left live]
    rfl
  · obtain ⟨⟨c, inside⟩, -, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [ite_eq_right live]
    show [inst (around j) (onP uJ)] = [onRow j]
    rw [inst_onP_var]
    rfl

variable (bagEq : s.present.val.map rows = onBag ring)
include bagEq

omit [DecidableEq O] [Nonempty O] in
theorem rows_nodup : (s.present.val.map rows).Nodup := bagEq ▸ onBag_nodup ring

omit [DecidableEq O] in
theorem readsOf_rows (c : Cube) (j : ZMod n) :
    (readsOf s rows c j).map rows = (neighbours c).map (inst (around j)) := by
  unfold readsOf
  rw [List.map_map]
  refine List.map_congr_left fun p inside => ?_
  exact (occ_spec (by rw [bagEq]; exact inst_around_right ring j inside)).2

omit [DecidableEq O] in
theorem readsOf_present (c : Cube) (j : ZMod n) : ∀ o ∈ readsOf s rows c j, o ∈ s.present := by
  intro o inside
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp inside
  exact (occ_spec (by rw [bagEq]; exact inst_around_right ring j member)).1

omit [DecidableEq O] in
theorem readsOf_right (c : Cube) (j : ZMod n) : ∀ o ∈ readsOf s rows c j, ∃ a b, rows o = tuple 1 [a, b] := by
  intro o inside
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp inside
  rw [(occ_spec (W := s.present) (rows := rows) (by rw [bagEq]; exact inst_around_right ring j member)).2]
  rcases neighbours_cases member with rfl | rfl
  · exact ⟨_, _, inst_rightP_var _ 0 1⟩
  · exact ⟨_, _, inst_rightP_var _ 1 2⟩

omit [DecidableEq O] in
/-- **Each planned match is a match.** -/
theorem plan_matches : ∀ p ∈ plan s rows born die ring, Matches s rows p.rule p.θ p.taken p.read := by
  intro p inside
  obtain ⟨j, found⟩ := mem_plan.mp inside
  have θEq := planAt_θ found
  rcases planAt_cases found with ⟨live, c, -, cov, ruleEq, takenEq, readEq⟩ | ⟨dead, c, -, cov, ruleEq, takenEq, readEq⟩
  · rw [ruleEq, takenEq, readEq, θEq]
    have onIn : onRow j ∈ s.present.val.map rows := by rw [bagEq]; exact onRow_mem.mpr live
    obtain ⟨occIn, occRow⟩ := occ_spec onIn
    refine ⟨List.nodup_singleton _, fun o inside => by rw [List.mem_singleton.mp inside]; exact occIn,
      readsOf_present bagEq c j, fun o inRead inTaken => ?_, ?_, (readsOf_rows bagEq c j).symm,
      fun e inside => by simp [dieRule] at inside, ?_⟩
    · obtain ⟨a, b, rightRow'⟩ := readsOf_right bagEq c j o inRead
      rw [List.mem_singleton.mp inTaken, occRow] at rightRow'
      exact onRow_ne_right j a b rightRow'
    · show [inst (around j) (onP uJ)] = [rows (occ s.present rows (onRow j))]
      rw [occRow, inst_onP_var]
      rfl
    · show ∀ ch ∈ ask c.1 uI ++ ask c.2 uK, TestHolds (dieRule c) (around j) (s.present.val.map rows) ch
      rw [bagEq]
      exact (asks_iff rfl (around_left c j) (around_right c j)).mpr cov
  · rw [ruleEq, takenEq, readEq, θEq]
    refine ⟨List.nodup_nil, fun o inside => absurd inside List.not_mem_nil, readsOf_present bagEq c j,
      fun o _ inTaken => absurd inTaken List.not_mem_nil, rfl, (readsOf_rows bagEq c j).symm,
      fun e inside => by simp [bornRule] at inside, ?_⟩
    show ∀ ch ∈ .predicate .none (onP uJ) :: (ask c.1 uI ++ ask c.2 uK),
      TestHolds (bornRule c) (around j) (s.present.val.map rows) ch
    rw [bagEq]
    intro ch member
    rcases List.mem_cons.mp member with rfl | asked
    · rw [testHolds_none_of_bound (bound_onP (bound_of_reads (r := bornRule c) rfl).1), inst_onP_var]
      show onRow j ∉ onBag ring
      rw [onRow_mem, dead]
      simp
    · exact (asks_iff rfl (around_left c j) (around_right c j)).mpr cov ch asked

omit [DecidableEq O] in
/-- **The planned matches are every match**, at every site of the program: cubes apart give each rule one
site, the one its planned match uses. -/
theorem plan_complete (bornApart : Apart born) (dieApart : Apart die) :
    ∀ (i : (Program.ofList (program born die)).Site) θ taken read,
      Matches s rows ((Program.ofList (program born die)).rule i) θ taken read →
      (i, taken, read) ∈ (plan s rows born die ring).map Planned.key := by
  intro i θ taken read matched
  have oneSite := Program.occurrences_ofList_subsingleton (program_nodup bornApart dieApart)
  generalize atSite : (Program.ofList (program born die)).rule i = r at matched
  have member : r ∈ program born die := Program.mem_ofList.mp ⟨i, atSite⟩
  have readsIn : ∀ p ∈ r.body.read, inst θ p ∈ onBag ring := by
    intro p inside
    have lengths : r.body.read.length = read.length := by
      rw [← List.length_map (f := inst θ), matched.reads, List.length_map]
    obtain ⟨o, pair⟩ := exists_zip_of_mem lengths inside
    have rowEq : inst θ p = rows o := pairs_of_map_eq matched.reads (p, o) pair
    rw [rowEq, ← bagEq]
    exact Multiset.mem_map_of_mem rows (Finset.mem_val.mpr (matched.read_present o (List.of_mem_zip pair).2))
  have readsAt : ∀ (c : Cube) (j : ZMod n), r.body.read = neighbours c →
      (∀ p ∈ neighbours c, inst θ p = inst (around j) p) → read = readsOf s rows c j := by
    intro c j readEq agree
    have rowsEq : read.map rows = (readsOf s rows c j).map rows := by
      rw [← matched.reads, readsOf_rows bagEq, readEq]
      exact List.map_congr_left agree
    have back : ∀ l : List O, (∀ o ∈ l, o ∈ s.present) → (l.map rows).map (occ s.present rows) = l := by
      intro l present
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun o inside => occ_rows (rows_nodup bagEq) (present o inside)
    rw [← back read matched.read_present, rowsEq, back _ (readsOf_present bagEq c j)]
  have sides : ∀ (c : Cube) (j : ZMod n), r.body.read = neighbours c →
      (∀ p ∈ neighbours c, inst θ p = inst (around j) p) →
      (c.1.isSome = true → θ 0 = posE (j - 1)) ∧ (c.2.isSome = true → θ 2 = posE (j + 1)) := by
    intro c j _ agree
    refine ⟨fun some' => ?_, fun some' => ?_⟩
    · have := agree _ (left_read some')
      rw [inst_rightP_var, inst_rightP_var, tuple_eq_tuple] at this
      exact (List.cons.inj this.2).1
    · have := agree _ (right_read some')
      rw [inst_rightP_var, inst_rightP_var, tuple_eq_tuple] at this
      exact (List.cons.inj (List.cons.inj this.2).2).1
  rcases List.mem_append.mp member with inBorn | inDie
  · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp inBorn
    obtain ⟨j, θj, agree⟩ := decode_neighbours c fun p inP => readsIn p inP
    have takenNil : taken = [] := by
      have := matched.takes
      simp only [bornRule, List.map_nil] at this
      exact List.map_eq_nil_iff.mp this.symm
    have readEq := readsAt c j rfl agree
    obtain ⟨left, right⟩ := sides c j rfl agree
    have checks : ∀ ch ∈ (bornRule c).body.checks, TestHolds (bornRule c) θ (onBag ring) ch := by
      rw [← bagEq]
      exact matched.checks
    have dead : ring j = false := by
      have absent := checks _ List.mem_cons_self
      rw [testHolds_none_of_bound (bound_onP (bound_of_reads (r := bornRule c) rfl).1), inst_onP_var, θj] at absent
      have : ¬ ring j = true := fun live => absent (onRow_mem.mpr live)
      simpa using this
    have cov := (asks_iff rfl left right).mp fun ch asked => checks ch (List.mem_cons_of_mem _ asked)
    have found : planAt s rows born die ring j = some ⟨bornRule c, bornOccurrence inside,
        around j, [], readsOf s rows c j⟩ := by
      unfold planAt
      rw [ite_eq_right (by simp [dead]), covering_eq bornApart inside cov]
      rfl
    refine List.mem_map.mpr ⟨_, mem_plan.mpr ⟨j, found⟩, ?_⟩
    rw [takenNil, readEq]
    exact congrArg (fun site : (Program.ofList (program born die)).Occurrences (bornRule c) =>
      (site.1, ([] : List O), readsOf s rows c j)) (@Subsingleton.elim _ (oneSite (bornRule c)) _ ⟨i, atSite⟩)
  · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp inDie
    obtain ⟨j, θj, agree⟩ := decode_neighbours c fun p inP => readsIn p inP
    have readEq := readsAt c j rfl agree
    obtain ⟨left, right⟩ := sides c j rfl agree
    obtain ⟨o, takenEq, rowO⟩ : ∃ o, taken = [o] ∧ rows o = onRow j := by
      have := matched.takes
      simp only [dieRule, List.map_cons, List.map_nil] at this
      obtain ⟨o, rfl⟩ : ∃ o, taken = [o] := by
        have length := congrArg List.length this
        simp only [List.length_cons, List.length_nil, List.length_map] at length
        exact List.length_eq_one_iff.mp length.symm
      refine ⟨o, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
      rw [← this, inst_onP_var, θj]
      rfl
    have present := matched.taken_present o (by rw [takenEq]; exact List.mem_singleton_self o)
    have live : ring j = true := by
      rw [← onRow_mem, ← bagEq, ← rowO]
      exact Multiset.mem_map_of_mem rows (Finset.mem_val.mpr present)
    have checks : ∀ ch ∈ (dieRule c).body.checks, TestHolds (dieRule c) θ (onBag ring) ch := by
      rw [← bagEq]
      exact matched.checks
    have cov := (asks_iff rfl left right).mp checks
    have occEq : occ s.present rows (onRow j) = o := by
      rw [← rowO]
      exact occ_rows (rows_nodup bagEq) present
    have found : planAt s rows born die ring j = some ⟨dieRule c, dieOccurrence inside,
        around j, [occ s.present rows (onRow j)], readsOf s rows c j⟩ := by
      unfold planAt
      rw [ite_eq_left live, covering_eq dieApart inside cov]
      rfl
    refine List.mem_map.mpr ⟨_, mem_plan.mpr ⟨j, found⟩, ?_⟩
    rw [takenEq, readEq, occEq]
    exact congrArg (fun site : (Program.ofList (program born die)).Occurrences (dieRule c) =>
      (site.1, [o], readsOf s rows c j)) (@Subsingleton.elim _ (oneSite (dieRule c)) _ ⟨i, atSite⟩)

omit [DecidableEq O] in
/-- **The planned matches have distinct keys**: a key determines the position. -/
theorem plan_keys_nodup : ((plan s rows born die ring).map Planned.key).Nodup := by
  unfold plan
  rw [List.map_filterMap]
  refine List.Nodup.filterMap ?_ (Finset.nodup_toList _)
  intro j j' k inJ inJ'
  obtain ⟨p, found, rfl⟩ := Option.map_eq_some_iff.mp inJ
  obtain ⟨p', found', same⟩ := Option.map_eq_some_iff.mp inJ'
  have matched := plan_matches bagEq p (mem_plan.mpr ⟨j, found⟩)
  have matched' := plan_matches bagEq p' (mem_plan.mpr ⟨j', found'⟩)
  have ruleEq : p'.rule = p.rule := p'.occurrence.2.symm.trans
    ((congrArg (Program.ofList (program born die)).rule (congrArg Prod.fst same)).trans p.occurrence.2)
  have takenEq : p'.taken = p.taken := congrArg (fun k => k.2.1) same
  have readEq : p'.read = p.read := congrArg (fun k => k.2.2) same
  rw [ruleEq, takenEq, readEq] at matched'
  have bound : Bound p.rule 1 := by
    rcases planAt_cases found with ⟨-, c, -, -, ruleC, -⟩ | ⟨-, c, -, -, ruleC, -⟩ <;>
      rw [ruleC] <;> exact (bound_of_reads rfl).1
  have agree := matched.agree matched' 1 bound
  rw [planAt_θ found, planAt_θ found'] at agree
  exact posE_injective agree

omit [DecidableEq O] in
theorem plan_nodup : (plan s rows born die ring).Nodup :=
  List.Nodup.of_map _ (plan_keys_nodup bagEq)

omit [DecidableEq O] bagEq in
/-- What the matches take: the live cells that die. -/
theorem mem_plan_taken {o : O} :
    o ∈ (plan s rows born die ring).flatMap Planned.taken ↔
      ∃ j, ring j = true ∧ (covering die (ring (j - 1)) (ring (j + 1))).isSome = true ∧
        o = occ s.present rows (onRow j) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, inside, inTaken⟩
    obtain ⟨j, found⟩ := mem_plan.mp inside
    rcases planAt_cases found with ⟨live, c, inDie, cov, -, takenEq, -⟩ | ⟨-, _, -, -, -, takenEq, -⟩
    · rw [takenEq] at inTaken
      refine ⟨j, live, ?_, List.mem_singleton.mp inTaken⟩
      rw [covering_isSome]
      exact List.any_eq_true.mpr ⟨c, inDie, cov⟩
    · rw [takenEq] at inTaken
      exact absurd inTaken List.not_mem_nil
  · rintro ⟨j, live, some', rfl⟩
    obtain ⟨c, found⟩ := Option.isSome_iff_exists.mp some'
    have atJ : planAt s rows born die ring j = some ⟨dieRule c.1,
        dieOccurrence c.2, around j, [occ s.present rows (onRow j)],
        readsOf s rows c.1 j⟩ := by
      unfold planAt
      rw [ite_eq_left live, found]
      rfl
    exact ⟨_, mem_plan.mpr ⟨j, atJ⟩, List.mem_singleton_self _⟩

omit [DecidableEq O] bagEq in
/-- What the matches make: the dead cells that are born. -/
theorem mem_plan_produced {e : Expr} :
    e ∈ (plan s rows born die ring).flatMap Planned.produced ↔
      ∃ j, ring j = false ∧ (covering born (ring (j - 1)) (ring (j + 1))).isSome = true ∧ e = onRow j := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, inside, inProduced⟩
    obtain ⟨j, found⟩ := mem_plan.mp inside
    have θEq := planAt_θ found
    rcases planAt_cases found with ⟨live, _, -, -, -, -⟩ | ⟨dead, c, inBorn, cov, -, -⟩
    · rw [planAt_produced found, ite_eq_left live] at inProduced
      exact absurd inProduced List.not_mem_nil
    · refine ⟨j, dead, ?_, ?_⟩
      · rw [covering_isSome]
        exact List.any_eq_true.mpr ⟨c, inBorn, cov⟩
      · rw [planAt_produced found, ite_eq_right (by simp [dead])] at inProduced
        exact List.mem_singleton.mp inProduced
  · rintro ⟨j, dead, some', rfl⟩
    obtain ⟨c, found⟩ := Option.isSome_iff_exists.mp some'
    have atJ : planAt s rows born die ring j = some ⟨bornRule c.1,
        bornOccurrence c.2, around j, [], readsOf s rows c.1 j⟩ := by
      unfold planAt
      rw [ite_eq_right (by simp [dead]), found]
      rfl
    refine ⟨_, mem_plan.mpr ⟨j, atJ⟩, ?_⟩
    show onRow j ∈ (bornRule c.1).body.produce.map (inst (around j))
    simp only [bornRule, List.map_cons, List.map_nil, List.mem_singleton, inst_onP_var]
    rfl

/-- **The rows after every match at once are the ring at the next generation.** -/
theorem simultaneous_eq :
    simultaneous s rows (plan s rows born die ring) = onBag (ringTick (cubeRule born die) ring) := by
  have nodupRows := rows_nodup bagEq
  have tickAt : ∀ j, ringTick (cubeRule born die) ring j = true ↔
      (ring j = true ∧ (covering die (ring (j - 1)) (ring (j + 1))).isSome = false) ∨
        (ring j = false ∧ (covering born (ring (j - 1)) (ring (j + 1))).isSome = true) := by
    intro j
    rw [ringTick_apply, cubeRule, covering_isSome, covering_isSome]
    cases ring j <;> simp
  have inBag : ∀ {e : Expr}, e ∈ s.present.val.map rows ↔ e ∈ onBag ring := by
    intro e
    rw [bagEq]
  refine (Multiset.Nodup.ext ?_ (onBag_nodup _)).mpr fun e => ?_
  · -- the rows after are distinct
    refine Multiset.nodup_add.mpr ⟨Multiset.nodup_of_le (Multiset.map_le_map
      (Finset.val_le_iff.mpr Finset.sdiff_subset)) nodupRows, ?_, ?_⟩
    · rw [Multiset.coe_nodup, List.nodup_flatMap]
      refine ⟨fun p inside => ?_, (plan_nodup bagEq).pairwise_of_forall_ne fun p inP p' inP' differ => ?_⟩
      · obtain ⟨j, found⟩ := mem_plan.mp inside
        rw [planAt_produced found]
        split_ifs <;> simp
      · refine List.disjoint_left.mpr fun {e} inE inE' => differ ?_
        obtain ⟨j, found⟩ := mem_plan.mp inP
        obtain ⟨j', found'⟩ := mem_plan.mp inP'
        have rowOf : ∀ {q : Planned O (program born die)} {i : ZMod n}, planAt s rows born die ring i = some q →
            e ∈ q.produced → e = onRow i := by
          intro q i foundQ inQ
          rw [planAt_produced foundQ] at inQ
          split_ifs at inQ
          · exact absurd inQ List.not_mem_nil
          · exact List.mem_singleton.mp inQ
        have same : j = j' := onRow_injective ((rowOf found inE).symm.trans (rowOf found' inE'))
        rw [same, found'] at found
        exact Option.some.inj found.symm
    · refine Multiset.disjoint_left.mpr fun {e} inLeft inRight => ?_
      obtain ⟨j, dead, -, rfl⟩ := mem_plan_produced |>.mp (Multiset.mem_coe.mp inRight)
      obtain ⟨o, inO, rowO⟩ := Multiset.mem_map.mp inLeft
      have : onRow j ∈ onBag ring := by
        rw [← bagEq, ← rowO]
        exact Multiset.mem_map_of_mem rows (Finset.mem_val.mpr (Finset.mem_sdiff.mp (Finset.mem_val.mp inO)).1)
      rw [onRow_mem, dead] at this
      exact Bool.false_ne_true this
  · -- membership
    unfold simultaneous
    rw [Multiset.mem_add, Multiset.mem_coe, mem_plan_produced]
    have notTaken : ∀ o ∈ s.present, o ∉ ((plan s rows born die ring).flatMap Planned.taken).toFinset ↔
        ¬ ∃ j, ring j = true ∧ (covering die (ring (j - 1)) (ring (j + 1))).isSome = true ∧ rows o = onRow j := by
      intro o present
      rw [List.mem_toFinset, mem_plan_taken]
      constructor
      · rintro notIn ⟨j, live, some', rowO⟩
        exact notIn ⟨j, live, some', by rw [← rowO, occ_rows nodupRows present]⟩
      · rintro notIn ⟨j, live, some', rfl⟩
        exact notIn ⟨j, live, some', (occ_spec (W := s.present) (rows := rows) (by rw [bagEq]; exact onRow_mem.mpr live)).2⟩
    constructor
    · rintro (inLeft | ⟨j, dead, some', rfl⟩)
      · obtain ⟨o, inO, rfl⟩ := Multiset.mem_map.mp inLeft
        obtain ⟨present, notIn⟩ := Finset.mem_sdiff.mp (Finset.mem_val.mp inO)
        have stays := (notTaken o present).mp notIn
        have inOld : rows o ∈ onBag ring := inBag.mp (Multiset.mem_map_of_mem rows (Finset.mem_val.mpr present))
        rcases Multiset.mem_add.mp inOld with inRing | inOn
        · exact Multiset.mem_add.mpr (Or.inl inRing)
        · obtain ⟨j, liveFilter, rowEq⟩ := Multiset.mem_map.mp inOn
          have live : ring j = true := (Finset.mem_filter.mp (Finset.mem_val.mp liveFilter)).2
          have survives : (covering die (ring (j - 1)) (ring (j + 1))).isSome = false := by
            by_contra dies
            exact stays ⟨j, live, by simpa only [Bool.not_eq_false] using dies, rowEq.symm⟩
          rw [← rowEq]
          exact (onRow_mem (ring := ringTick (cubeRule born die) ring)).mpr ((tickAt j).mpr (Or.inl ⟨live, survives⟩))
      · exact (onRow_mem (ring := ringTick (cubeRule born die) ring)).mpr ((tickAt j).mpr (Or.inr ⟨dead, some'⟩))
    · intro inNew
      rcases Multiset.mem_add.mp inNew with inRing | inOn
      · left
        have old : e ∈ s.present.val.map rows := inBag.mpr (Multiset.mem_add.mpr (Or.inl inRing))
        obtain ⟨o, inO, rfl⟩ := Multiset.mem_map.mp old
        have present := Finset.mem_val.mp inO
        refine Multiset.mem_map_of_mem rows (Finset.mem_val.mpr (Finset.mem_sdiff.mpr ⟨present,
          (notTaken o present).mpr ?_⟩))
        rintro ⟨j, -, -, rowO⟩
        obtain ⟨i, -, same⟩ := Multiset.mem_map.mp inRing
        rw [rowO] at same
        exact onRow_ne_right j _ _ same.symm
      · obtain ⟨j, tickFilter, rfl⟩ := Multiset.mem_map.mp inOn
        have tick := (Finset.mem_filter.mp (Finset.mem_val.mp tickFilter)).2
        rcases (tickAt j).mp tick with ⟨live, survives⟩ | ⟨dead, some'⟩
        · left
          have old : onRow j ∈ s.present.val.map rows := inBag.mpr (onRow_mem.mpr live)
          obtain ⟨o, inO, rowO⟩ := Multiset.mem_map.mp old
          have present := Finset.mem_val.mp inO
          rw [← rowO]
          refine Multiset.mem_map_of_mem rows (Finset.mem_val.mpr (Finset.mem_sdiff.mpr ⟨present,
            (notTaken o present).mpr ?_⟩))
          rintro ⟨j', live', some', rowO'⟩
          have same : j' = j := onRow_injective (rowO'.symm.trans rowO)
          rw [same, survives] at some'
          exact Bool.false_ne_true some'
        · exact Or.inr ⟨j, dead, some', rfl⟩

end Matches

/-! ## One step of `every` is one generation -/

/-- **One step of `every` maps a ring to the ring at the next generation.** For lists of birth and death
cubes, each apart, at every state that reads as a ring with its live cells: a bag admitted as `every` over the
program exists, and every such bag leads to a state that reads as the ring with the live cells of `ringTick`. -/
theorem every_step [NeZero n] {O : Type} [DecidableEq O] [Infinite O] {born die : List Cube}
    (bornApart : Apart born) (dieApart : Apart die) {ring : ZMod n → Bool} {s : SState O}
    (reads : ReadsBag s (onBag ring)) :
    (∃ f : Bag O E (Program.ofList (program born die)) s.frame, f.AdmitsEvery X s {r | r ∈ program born die}) ∧
      ∀ f : Bag O E (Program.ofList (program born die)) s.frame, f.AdmitsEvery X s {r | r ∈ program born die} →
        ReadsBag (f.result X s) (onBag (ringTick (cubeRule born die) ring)) := by
  obtain ⟨rows, reads, bagEq⟩ := reads
  have matched := plan_matches (born := born) (die := die) bagEq
  have complete := plan_complete bagEq bornApart dieApart
  have distinct := plan_keys_nodup (born := born) (die := die) bagEq
  refine ⟨every_of_matches reads (program_fragment born die) _ matched complete distinct ?_ ?_, fun f every => ?_⟩
  · -- no occurrence is taken twice
    rw [List.nodup_flatMap]
    refine ⟨fun p inside => ?_, (plan_nodup bagEq).pairwise_of_forall_ne fun p inP p' inP' differ => ?_⟩
    · obtain ⟨j, found⟩ := mem_plan.mp inside
      rcases planAt_cases found with ⟨-, _, -, -, -, takenEq, -⟩ | ⟨-, _, -, -, -, takenEq, -⟩ <;>
        rw [takenEq] <;> simp
    · refine List.disjoint_left.mpr fun {o} inO inO' => differ ?_
      obtain ⟨j, found⟩ := mem_plan.mp inP
      obtain ⟨j', found'⟩ := mem_plan.mp inP'
      have takenAt : ∀ {q : Planned O (program born die)} {i : ZMod n}, planAt s rows born die ring i = some q →
          o ∈ q.taken → rows o = onRow i := by
        intro q i foundQ inQ
        rcases planAt_cases foundQ with ⟨live, _, -, -, -, takenEq, -⟩ | ⟨-, _, -, -, -, takenEq, -⟩
        · rw [takenEq, List.mem_singleton] at inQ
          rw [inQ]
          exact (occ_spec (W := s.present) (rows := rows) (by rw [bagEq]; exact onRow_mem.mpr live)).2
        · rw [takenEq] at inQ
          exact absurd inQ List.not_mem_nil
      have same : j = j' := onRow_injective ((takenAt found inO).symm.trans (takenAt found' inO'))
      rw [same, found'] at found
      exact Option.some.inj found.symm
  · -- no match reads an occurrence another takes
    intro p inP p' inP' o inRead inTaken
    obtain ⟨j, found⟩ := mem_plan.mp inP
    obtain ⟨j', found'⟩ := mem_plan.mp inP'
    have readRow : ∃ a b, rows o = tuple 1 [a, b] := by
      rcases planAt_cases found with ⟨-, c, -, -, -, -, readEq⟩ | ⟨-, c, -, -, -, -, readEq⟩ <;>
        rw [readEq] at inRead <;> exact readsOf_right bagEq c j o inRead
    obtain ⟨a, b, rowO⟩ := readRow
    rcases planAt_cases found' with ⟨live, _, -, -, -, takenEq, -⟩ | ⟨-, _, -, -, -, takenEq, -⟩
    · rw [takenEq, List.mem_singleton] at inTaken
      rw [inTaken, (occ_spec (W := s.present) (rows := rows) (by rw [bagEq]; exact onRow_mem.mpr live)).2] at rowO
      exact onRow_ne_right j' a b rowO
    · rw [takenEq] at inTaken
      exact absurd inTaken List.not_mem_nil
  · have result := every_result reads (program_fragment born die) _ matched complete distinct every
    rwa [simultaneous_eq bagEq] at result

/-- **Rule 110 in place, under `every`**: one step from a ring maps it to its `tick`. -/
theorem rule110_every_step [NeZero n] {O : Type} [DecidableEq O] [Infinite O] {ring : ZMod n → Bool}
    {s : SState O} (reads : ReadsBag s (onBag ring)) :
    (∃ f : Bag O E (Program.ofList (program rule110Born rule110Die)) s.frame,
        f.AdmitsEvery X s {r | r ∈ program rule110Born rule110Die}) ∧
      ∀ f : Bag O E (Program.ofList (program rule110Born rule110Die)) s.frame,
        f.AdmitsEvery X s {r | r ∈ program rule110Born rule110Die} →
          ReadsBag (f.result X s) (onBag (ringTick rule110 ring)) := by
  have step := every_step rule110_apart.1 rule110_apart.2 reads
  rwa [rule110_cubes] at step

/-- **Every rule of radius one over `Bool`, under `every`**, by its birth and death points. -/
theorem every_step_points [NeZero n] {O : Type} [DecidableEq O] [Infinite O] (rule : LocalRule Bool)
    {ring : ZMod n → Bool} {s : SState O} (reads : ReadsBag s (onBag ring)) :
    let born := points fun l r => rule l false r
    let die := points fun l r => !rule l true r
    (∃ f : Bag O E (Program.ofList (program born die)) s.frame, f.AdmitsEvery X s {r | r ∈ program born die}) ∧
      ∀ f : Bag O E (Program.ofList (program born die)) s.frame, f.AdmitsEvery X s {r | r ∈ program born die} →
        ReadsBag (f.result X s) (onBag (ringTick rule ring)) := by
  intro born die
  have step := every_step (points_apart _) (points_apart _) reads (born := born) (die := die)
  rwa [cubeRule_points] at step

end BirthDeath

#print axioms BirthDeath.cubeRule_points
#print axioms BirthDeath.points_apart
#print axioms BirthDeath.rule110_cubes
#print axioms BirthDeath.bornRule_fragment
#print axioms BirthDeath.plan_matches
#print axioms BirthDeath.plan_complete
#print axioms BirthDeath.plan_keys_nodup
#print axioms BirthDeath.simultaneous_eq
#print axioms BirthDeath.every_step
#print axioms BirthDeath.rule110_every_step
#print axioms BirthDeath.every_step_points

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
