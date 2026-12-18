module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Toolkit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Outcomes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.PositionSystems
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.FrameLaws

/-!
# A value-driven strategy selector through live revisions of one definition

One source program, the selector of the executable control, with a definition `(color)` that is
revised while the run is paused:

```
(= (color) red)                       ; revised to blue, then to green
(= (use Share $code) (delay $x (run $code) (let $a (force $x) (let $b (force $x) (Pair $a $b)))))
(= (use Fresh $code) (let $a (run $code) (let $b (run $code) (Pair $a $b))))
(= (use Value $code) (let $v (run $code) (let $a $v (let $b $v (Pair $a $b)))))
!(use Share (color))                  ; or Fresh, or Value
```

The mode value selects the strategy through the equations of `use`; `(color)` is passed as data and
run where the chosen equation runs it. A revision is a change of the program between two runs: the run
pauses at a configuration and resumes under the revised program.

The schedule revises `(color)` from `red` to `blue` after the call has entered its equation and
before the first use, and from `blue` to `green` between the two uses. Each run has one live
alternative: the alternatives other equations make are dead (`dead_of_mode`, `dead_color_of_use`,
`dead_use_of_color`) and never move.

| mode | first use | second use | theorem |
|---|---|---|---|
| `Value` (by value) | red | red | `value_red_red` |
| `Share` (by need) | blue | blue | `share_blue_blue` |
| `Fresh` (by name) | blue | green | `fresh_blue_green` |

**Exactly what changes** (`what_changes`): whatever revision `col` of `(color)` is current when the run
resumes at the second pause, the outcomes from there are exactly `{(Pair blue blue)}` by need,
`{(Pair red red)}` by value, and `{(Pair blue col)}` by name: every run reaches the stated end and no
other quiescent configuration (`share_outcomes`, `value_outcomes`, `fresh_outcomes`, from
`share_runs`, `value_runs`, `fresh_runs`). The edit reaches exactly the second use, and only under
resampling; the paused alternative keeps its cell, its bound value and its store. The inversions
are generic in the discipline (`step_of_live`, `letStart_inv`, `run_inv`, `apply_inv`, …).

**Every finite bag of values as the operand, on every run.** Revise `(color)` to
`(superpose v₁ … vₙ)` (`bagBody vs`, any closed values, any multiplicities; the empty result for
`n = 0`). The outcomes are exactly:

* by need and by value, the diagonal of the bag, `(Pair v v)` for each value (`share_bag`, `value_bag`);
* by name, the square of the bag, `(Pair v w)` for each pair of values (`fresh_bag`);
* for the combined query and for the mode evaluated once, the square and the diagonal together
  (`both_bag`, `let_bag`).

**Where sharing is needed for the two uses to agree** (`uses_equal_by_strategy`): by need and by value
every answer of every run pairs a value with itself; by name this holds exactly when all the values of
the operand are equal. Substituting the operand at each use, together with an observable choice,
breaks the equality of the two uses; sharing or evaluating once keeps it.

**For every operand at all** (`share_keeps_uses_equal`, `value_keeps_uses_equal`): whatever `(color)` is
revised to, with choices, failures, writes, allocations or further demands, every finished live
alternative of every run of `(use Share (color))` and of `(use Value (color))` answers a pair whose two
components are equal in every solution of its store. Nothing is assumed of the operand: the frames
below a running computation are kept and stores only grow (`FrameLaws`), so an invariant on the
continuation (`ShareShape`, `ValueShape`) follows any computation run above it. A second demand of the
shared cell either reads the cell or runs a pending computation entailed to be it, and both keep the
equality. By name the equality fails already for `(superpose 1 2)` (`name_breaks_uses_equal`).
Observed through the answers, every reading of every answer of every quiescent run is a pair of one
value with itself (`outcomes_diagonal`, from `reading_pair`: a reading of a pair is a pair of
readings); by name not (`name_outcomes_not_diagonal`).
The same holds **across live revisions** (`uses_equal_across_revisions`): however `(color)` is
redefined, at whichever steps and however often (`RevisedRuns`), the two uses of a shared or once
evaluated operand stay equal, while by name one revision between the uses separates them
(`what_changes`).

The earlier queries are instances: `(superpose 1 2)` is the bag `[1, 2]` (`twoBody_eq`), giving the 2, 4
and 6 bags (`share2_outcomes`, `fresh4_outcomes`, `six_outcomes`, `value2_outcomes`); the empty revision
is the empty bag (`stopped_outcomes`). By value and by need agree on every run (`value_share_agree`),
although the live revision separates them (`what_changes`).

The alternatives interleave through the shared scope counter, so no single schedule exists. The
outcomes come from a *prediction system* (`PositionSystems.PredictionSystem`): every live alternative
stands at a position predicting the answers it will give, with a rank. Moves conserve the prediction,
lower the rank of every alternative they make, and leave only dead alternatives besides; alternatives
short of their end can move; finished ones answer their prediction. Then every run is finite
(`PredictionSystem.acc`, `PredictionSystem.no_infinite_run`), every quiescent run answers exactly the
prediction, and some run is quiescent (`PredictionSystem.answer_outcomes`). One system covers the whole
program for every bag (`BPos`, `bagSystem`): its positions carry the scopes of the call, the delayed
cell and each bound name, the values, and the part of the bag still to be chosen, so the same positions
serve every interleaving, every query and every bag.

**The mode evaluated once** (`let_outcomes`, `let_bag`): with the mode bound by a `let` before one
call, `(let $m (superpose Share Fresh) (use $m (color)))`, the outcomes are exactly those of
`(superpose (use Fresh (color)) (use Share (color)))`. The equations of `use` dispatch on the bound
value through the store (`ModeArg`): the equation of the other mode makes a dead alternative
(`dead_of_bound`).

**Stopped versus absent; the unused operand** (`stopped_outcomes`, `absent_outcomes`): under the empty
revision `(= (color) (empty))`, the empty bag, each strategy stops when it first runs `(color)`, and the
call answers nothing. A call with a mode no equation knows, `(use Other (color))`, is not stopped: it answers itself,
as data, whatever `(color)` is revised to, and its operand is never run.

**By name, effects multiply with the operand's choices** (`writes_by_strategy_bag`): for the operand
that writes once and then chooses among any bag `vs` (`writeBody vs`), by need and by value every
quiescent run answers the diagonal and has written one row; by name it answers the square and has
written `1 + n` rows. The writing revision below is the instance `writeBody [1]` (`addBody_eq`).

**Writes: an observer between answers and live revision** (`writes_by_strategy`,
`answers_identify_strategies`): under the writing revision `(= (color) (add-atom &seen tick 1))` every
strategy answers `(Pair 1 1)`, but by need the row is written once, at the first demand, by name once
per use, and by value once, at the call; a call no equation knows writes nothing. The writes are
observed by a prediction system that also predicts the writes still to come
(`PredictionSystem.ofCount`, `PredictionSystem.count_outcomes`, observer `EffectOutcomes`). So three observers refine one another: the
answers identify the three strategies, the writes separate resampling, and the live revision separates
all three.

**Resuming keeps the effects made, restarting repeats them** (`resume_versus_restart_writes`): under the
writing revision, pause a run anywhere. Resumed, every quiescent run has written in all one row by
need, two by name and one by value, as from the start; re-issued in the paused world, the query writes
as many again on top of the rows already written.

**Resuming is not restarting, for every strategy** (`resume_not_restart_all`, `resume_not_restart`):
revise `(color)` from `red` to `blue` before the first use and to `green` between the uses. Resumed,
the strategies answer exactly `(Pair blue blue)`, `(Pair blue green)` and `(Pair red red)`
(`what_changes`). Restarted under `green`, each answers exactly `(Pair green green)`
(`restart_outcomes`, since each colour program is the one-value bag, `colorBody_eq`). A paused
alternative is entered: its cell, its bound value and its store persist.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLiveRevision

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit PositionSystems FrameLaws

def supply : ℕ → MClosed := fun _ => csym "space"

/-- The trivial discipline with its type language on the nose. -/
abbrev D : Discipline MSig [] () := ⟨MTy, fun _ _ => True⟩

abbrev sp : MClosed → Multiset (Row mkeys [] ()) := fun _ => 0

/-! ## The program -/

/-- The call of the revised definition. -/
def color : MData := tuple [sym "color"]

/-- **The revised definition** `(= (color) col)`. -/
def colorE (col : String) : Equation mkeys [] () MTy := ⟨[100], color, .ret (sym col)⟩

def codeS : MData := foD [] [101] 0
def xS : MData := foD [] [1, 101, 0] 0
def aS : MData := foD [] [1, 101, 1] 0
def bS : MData := foD [] [1, 101, 2] 0

/-- Sharing: the code runs once, at the first demand, and both uses read the shared cell. -/
def shareBody : Comp mkeys [] () MTy :=
  .delay [1, 101, 0] xS (.run codeS)
    (.let_ [1, 101, 1] aS (.force xS)
      (.let_ [1, 101, 2] bS (.force xS) (.ret (tuple [sym "Pair", aS, bS]))))

def shareE : Equation mkeys [] () MTy := ⟨[101], tuple [sym "use", sym "Share", codeS], shareBody⟩

def codeF : MData := foD [] [102] 0
def aF : MData := foD [] [1, 102, 1] 0
def bF : MData := foD [] [1, 102, 2] 0

/-- Resampling: the code runs at each use. -/
def freshBody : Comp mkeys [] () MTy :=
  .let_ [1, 102, 1] aF (.run codeF)
    (.let_ [1, 102, 2] bF (.run codeF) (.ret (tuple [sym "Pair", aF, bF])))

def freshE : Equation mkeys [] () MTy := ⟨[102], tuple [sym "use", sym "Fresh", codeF], freshBody⟩

def codeV : MData := foD [] [103] 0
def vV : MData := foD [] [1, 103, 0] 0
def aV : MData := foD [] [1, 103, 1] 0
def bV : MData := foD [] [1, 103, 2] 0

/-- By value: the code runs once, at the call, before either use. -/
def valueBody : Comp mkeys [] () MTy :=
  .let_ [1, 103, 0] vV (.run codeV)
    (.let_ [1, 103, 1] aV (.ret vV)
      (.let_ [1, 103, 2] bV (.ret vV) (.ret (tuple [sym "Pair", aV, bV]))))

def valueE : Equation mkeys [] () MTy := ⟨[103], tuple [sym "use", sym "Value", codeV], valueBody⟩

/-- **The program at a revision of `(color)`.** Running data calls it. -/
def P (col : String) : Program mkeys [] () MTy := ⟨[colorE col, shareE, freshE, valueE], fun t => .apply t⟩

/-- The call selecting a strategy by the value `mode`. -/
def call (mode : String) : MData := tuple [sym "use", sym mode, color]

def query (mode : String) : Comp mkeys [] () MTy := .apply (call mode)

def start (mode : String) : Config mkeys [] () MTy := Config.initial sp (query mode)

/-! ## Steps with dead alternatives beside the live one -/

variable {Q : Program mkeys [] () MTy}

theorem step_live {w w' : World mkeys [] ()} {b b' : Branch mkeys [] () MTy}
    {rest : Multiset (Branch mkeys [] () MTy)} (live : Solvable b.store)
    (moved : Move D Q supply w b w' {b'}) : Step D Q supply ⟨w, b ::ₘ rest⟩ ⟨w', b' ::ₘ rest⟩ :=
  Step.of_eq rfl (by rw [Multiset.singleton_add]) live moved

/-- An alternative whose equation selects another mode is dead. -/
theorem dead_of_mode {K : List (Constraint mkeys [] ())} {m m' : String} {x y : MData}
    (member : (tuple [sym "use", sym m, x], tuple [sym "use", sym m', y]) ∈ K) (different : m ≠ m') :
    ¬ Solvable K := by
  rintro ⟨X, target, σ, solved⟩
  have same : tupleAt [instantiate σ (sym "use"), instantiate σ (sym m), instantiate σ x] =
      tupleAt [instantiate σ (sym "use"), instantiate σ (sym m'), instantiate σ y] := solved _ member
  have modes := (tuple3_inj same).2.1
  change (Term.op (Sum.inl (MOp.sym m)) .nil : Term (signature MSig target) [] ()) =
    Term.op (Sum.inl (MOp.sym m')) .nil at modes
  cases modes
  exact different rfl

/-- The alternatives a call of `use` makes from the equation of `(color)` are dead. -/
theorem dead_color_of_use {K : List (Constraint mkeys [] ())} {t : MData} {x y : MData}
    (member : (color, tuple [t, x, y]) ∈ K) : ¬ Solvable K :=
  dead_of_length member (by simp)

/-- The alternatives a call of `(color)` makes from the equations of `use` are dead. -/
theorem dead_use_of_color {K : List (Constraint mkeys [] ())} {m : String} {x : MData}
    (member : (tuple [sym "use", sym m, x], color) ∈ K) : ¬ Solvable K :=
  dead_of_length member (by simp)

/-- The alternatives a call makes, one per equation, with the live one first. -/
abbrev cb (n : ℕ) (K : List (Constraint mkeys [] ())) (t : MData) (fs : List (Frame mkeys [] () MTy))
    (ps : List (MData × Comp mkeys [] () MTy)) (e : Equation mkeys [] () MTy) : Branch mkeys [] () MTy :=
  callBranch D n K t fs ps e

theorem bag_color (col : String) (n : ℕ) (K : List (Constraint mkeys [] ())) (fs ps) :
    (((P col).equations.map (cb n K color fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K color fs ps (colorE col) ::ₘ
        (cb n K color fs ps shareE ::ₘ cb n K color fs ps freshE ::ₘ cb n K color fs ps valueE ::ₘ 0) :=
  rfl

theorem bag_share (col : String) (n : ℕ) (K : List (Constraint mkeys [] ())) (fs ps) :
    (((P col).equations.map (cb n K (call "Share") fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K (call "Share") fs ps shareE ::ₘ
        (cb n K (call "Share") fs ps (colorE col) ::ₘ cb n K (call "Share") fs ps freshE ::ₘ
          cb n K (call "Share") fs ps valueE ::ₘ 0) := by
  have listed : (((P col).equations.map (cb n K (call "Share") fs ps) : List _) :
      Multiset (Branch mkeys [] () MTy)) =
      cb n K (call "Share") fs ps (colorE col) ::ₘ cb n K (call "Share") fs ps shareE ::ₘ
        cb n K (call "Share") fs ps freshE ::ₘ cb n K (call "Share") fs ps valueE ::ₘ 0 := rfl
  rw [listed]
  exact Multiset.cons_swap _ _ _

/-! ## Sharing: the cell is filled at the first demand -/

def code0 : MData := foD [0] [101] 0
def callS0 : List (Constraint mkeys [] ()) := [] ++ [(tuple [sym "use", sym "Share", code0], call "Share")]

/-- The alternatives the call of `use Share` left dead. -/
def deadS : Multiset (Branch mkeys [] () MTy) :=
  cb 0 [] (call "Share") [] [] (colorE "red") ::ₘ cb 0 [] (call "Share") [] [] freshE ::ₘ
    cb 0 [] (call "Share") [] [] valueE ::ₘ 0

/-- The body of `use Share` after the call and the opening of its cell. -/
def restS : Comp mkeys [] () MTy :=
  ((Comp.let_ [1, 101, 1] aS (.force xS)
    (.let_ [1, 101, 2] bS (.force xS) (.ret (tuple [sym "Pair", aS, bS])))).inst (copyAt mkeys 0)).inst
      (openAt mkeys [1, 101, 0] 1)

def cellS : MData := foD [1, 0] [1, 101, 0] 0

/-- **Paused before the first use**: the cell is open and nothing has run the code. -/
def pause1S : Config mkeys [] () MTy :=
  ⟨⟨2, 0, sp⟩, ⟨callS0, .eval restS, [], [(cellS, .run code0)]⟩ ::ₘ deadS⟩

theorem live_callS0 : Solvable callS0 :=
  ⟨Empty, noNames, closeNames [(([0], [101], 0), ctuple [csym "color"])] (csym "a"), by decide⟩

theorem share_red : Runs D (P "red") supply (start "Share") pause1S := by
  have matched : ∃ e ∈ (P "red").equations,
      Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, call "Share")]) :=
    ⟨shareE, by simp [P], live_callS0⟩
  refine Relation.ReflTransGen.head (step_one live_nil (.apply _ _ _ _ _ matched)) ?_
  rw [bag_share]
  exact Relation.ReflTransGen.single (step_live live_callS0 (.delay _ _ _ _ _ _ _ _))

/-- The code the call of `use Share` holds is `(color)`. -/
theorem callS0_entails {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (solved : Models σ callS0) : σ (fo [0] [101] 0) = instantiate σ color := by
  have first := solved _ (List.mem_singleton_self _)
  have triple : tupleAt [instantiate σ (sym "use"), instantiate σ (sym "Share"), σ (fo [0] [101] 0)] =
      tupleAt [instantiate σ (sym "use"), instantiate σ (sym "Share"), instantiate σ color] := by
    rw [← instantiate_foD σ [0] [101] 0]
    exact first
  exact (tuple3_inj triple).2.2

def θS : Assignment (fam mkeys) (fam mkeys) := bindNames [(([0], [101], 0), color)]

theorem principal_callS0 : Principal callS0 θS := by
  refine principal_bindNames (by decide) ?_
  intro entry member X target σ models
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact callS0_entails σ models

def aS0 : MData := foD [0] [1, 101, 1] 0
def bS0 : MData := foD [0] [1, 101, 2] 0
def aS3 : MData := foD [3, 0] [1, 101, 1] 0
def bS4 : MData := foD [4, 0] [1, 101, 2] 0

def k2S : Comp mkeys [] () MTy := .let_ [1, 101, 2] bS0 (.force cellS) (.ret (tuple [sym "Pair", aS0, bS0]))
def frameA : Frame mkeys [] () MTy := .bindTo [1, 101, 1] aS0 k2S

/-- The alternatives the call of `(color)` left dead at the first demand. -/
def deadColorS : Multiset (Branch mkeys [] () MTy) :=
  cb 2 callS0 color [.memo cellS, frameA] [] shareE ::ₘ cb 2 callS0 color [.memo cellS, frameA] [] freshE ::ₘ
    cb 2 callS0 color [.memo cellS, frameA] [] valueE ::ₘ 0

def storeS2 : List (Constraint mkeys [] ()) :=
  ((callS0 ++ [(color, color)]) ++ [(cellS, sym "blue")]) ++ [(aS3, sym "blue")]

/-- **Paused between the two uses**: the cell holds `blue` and the first use has read it. -/
def pause2S : Config mkeys [] () MTy :=
  ⟨⟨4, 0, sp⟩, ⟨storeS2, .eval (.let_ [1, 101, 2] bS0 (.force cellS) (.ret (tuple [sym "Pair", aS3, bS0]))),
    [], []⟩ ::ₘ (deadColorS + deadS)⟩

theorem live_storeS2 : Solvable storeS2 :=
  ⟨Empty, noNames, closeNames [(([0], [101], 0), ctuple [csym "color"]),
    (([1, 0], [1, 101, 0], 0), csym "blue"), (([3, 0], [1, 101, 1], 0), csym "blue")] (csym "a"), by decide⟩

theorem share_blue : Runs D (P "blue") supply pause1S pause2S := by
  have live1 : Solvable ((callS0 ++ [(color, color)]) ++ [(cellS, sym "blue")]) := solvable_of_append live_storeS2
  have live2 : Solvable (callS0 ++ [(color, color)]) := solvable_of_append live1
  have matched : ∃ e ∈ (P "blue").equations,
      Solvable (callS0 ++ [(instantiate (copyAt mkeys 2) e.lhs, color)]) :=
    ⟨colorE "blue", by simp [P], live2⟩
  refine Relation.ReflTransGen.head (step_live live_callS0 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live_callS0
    (.forcePending _ _ _ cellS _ _ [] [] (fun _ _ _ => rfl))) ?_
  refine Relation.ReflTransGen.head (step_live live_callS0 (.run _ _ _ _ _ θS principal_callS0)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq rfl rfl live_callS0 (.apply _ _ _ _ _ matched)) ?_
  change Relation.ReflTransGen (Step D (P "blue") supply)
    ⟨⟨3, 0, sp⟩, cb 2 callS0 color [.memo cellS, frameA] [] (colorE "blue") ::ₘ (deadColorS + deadS)⟩ pause2S
  refine Relation.ReflTransGen.head (step_live live2 (.ret _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live2 (.memo _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.single ?_
  exact step_live live1 (.letBind _ _ _ _ _ _ _ _)

def storeS3 : List (Constraint mkeys [] ()) := storeS2 ++ [(bS4, cellS)]

/-- **Sharing, finished.** -/
def finalS : Config mkeys [] () MTy :=
  ⟨⟨5, 0, sp⟩, ⟨storeS3, .value (tuple [sym "Pair", aS3, bS4]), [], []⟩ ::ₘ (deadColorS + deadS)⟩

theorem live_storeS3 : Solvable storeS3 :=
  ⟨Empty, noNames, closeNames [(([0], [101], 0), ctuple [csym "color"]),
    (([1, 0], [1, 101, 0], 0), csym "blue"), (([3, 0], [1, 101, 1], 0), csym "blue"),
    (([4, 0], [1, 101, 2], 0), csym "blue")] (csym "a"), by decide⟩

/-- **The second use reads the cell**: the program is not consulted, so this holds at every revision. -/
theorem share_resume (col : String) : Runs D (P col) supply pause2S finalS := by
  refine Relation.ReflTransGen.head (step_live live_storeS2 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head
    (step_live live_storeS2 (.forceDone _ _ _ _ _ (fun _ member => by cases member))) ?_
  refine Relation.ReflTransGen.head (step_live live_storeS2 (.letBind _ _ _ _ _ _ _ _)) ?_
  exact Relation.ReflTransGen.single (step_live live_storeS3 (.ret _ _ _ _ _))

theorem deadS_dead : ∀ b ∈ deadS, ¬ Solvable b.store := by
  intro b member
  simp only [deadS, Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_color_of_use (t := sym "use") (x := sym "Share") (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_of_mode (m := "Fresh") (m' := "Share") (x := foD [0] [102] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · exact dead_of_mode (m := "Value") (m' := "Share") (x := foD [0] [103] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

theorem deadColorS_dead : ∀ b ∈ deadColorS, ¬ Solvable b.store := by
  intro b member
  simp only [deadColorS, Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_use_of_color (m := "Share") (x := foD [2] [101] 0)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_use_of_color (m := "Fresh") (x := foD [2] [102] 0)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_use_of_color (m := "Value") (x := foD [2] [103] 0)
      (List.mem_append_right _ (List.mem_singleton_self _))

theorem finalS_quiescent (col : String) : Config.Quiescent (D := D) (P col) supply finalS :=
  Config.quiescent_of_finished fun b member live => by
    simp only [finalS, Multiset.mem_cons, Multiset.mem_add] at member
    rcases member with rfl | member | member
    · exact ⟨rfl, _, rfl⟩
    · exact absurd live (deadColorS_dead b member)
    · exact absurd live (deadS_dead b member)

theorem finalS_determines :
    Determines storeS3 (tuple [sym "Pair", aS3, bS4]) (ctuple [csym "Pair", csym "blue", csym "blue"]) := by
  refine ⟨live_storeS3, fun target σ solved => ?_⟩
  have cell := solved (cellS, sym "blue") (by simp [storeS3, storeS2])
  have first := solved (aS3, sym "blue") (by simp [storeS3, storeS2])
  have second := solved (bS4, cellS) (by simp [storeS3])
  show tupleAt [symAt "Pair", instantiate σ aS3, instantiate σ bS4] = _
  rw [first, second, cell]
  rfl

theorem finalS_answers :
    Config.answers (D := D) finalS = {{ctuple [csym "Pair", csym "blue", csym "blue"]}} := by
  rw [finalS, answers_cons_finished (D := D) ⟨rfl, _, rfl⟩ live_storeS3,
    answers_of_dead _ (fun b member => by
      rcases Multiset.mem_add.mp member with member | member
      · exact deadColorS_dead b member
      · exact deadS_dead b member),
    answer_of_determines rfl finalS_determines]
  rfl

/-- **Sharing: blue at both uses.** Paused before the first use while `(color)` is revised from red to
blue, and between the uses while it is revised to green, the run ends with `(Pair blue blue)`: the
first demand fills the cell under the current definition, and the second reads the cell. -/
theorem share_blue_blue :
    Runs D (P "red") supply (start "Share") pause1S ∧ Runs D (P "blue") supply pause1S pause2S ∧
      Runs D (P "green") supply pause2S finalS ∧ Config.Quiescent (D := D) (P "green") supply finalS ∧
      Config.answers (D := D) finalS = {{ctuple [csym "Pair", csym "blue", csym "blue"]}} :=
  ⟨share_red, share_blue, share_resume "green", finalS_quiescent "green", finalS_answers⟩

/-! ## Resampling: the code runs at each use -/

theorem bag_fresh (col : String) (n : ℕ) (K : List (Constraint mkeys [] ())) (fs ps) :
    (((P col).equations.map (cb n K (call "Fresh") fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K (call "Fresh") fs ps freshE ::ₘ
        (cb n K (call "Fresh") fs ps (colorE col) ::ₘ cb n K (call "Fresh") fs ps shareE ::ₘ
          cb n K (call "Fresh") fs ps valueE ::ₘ 0) := by
  have listed : (((P col).equations.map (cb n K (call "Fresh") fs ps) : List _) :
      Multiset (Branch mkeys [] () MTy)) =
      cb n K (call "Fresh") fs ps (colorE col) ::ₘ cb n K (call "Fresh") fs ps shareE ::ₘ
        cb n K (call "Fresh") fs ps freshE ::ₘ cb n K (call "Fresh") fs ps valueE ::ₘ 0 := rfl
  rw [listed, Multiset.cons_swap (cb n K (call "Fresh") fs ps shareE), Multiset.cons_swap _ (cb n K (call "Fresh") fs ps freshE)]

def codeF0 : MData := foD [0] [102] 0
def callF0 : List (Constraint mkeys [] ()) := [] ++ [(tuple [sym "use", sym "Fresh", codeF0], call "Fresh")]

def deadF : Multiset (Branch mkeys [] () MTy) :=
  cb 0 [] (call "Fresh") [] [] (colorE "red") ::ₘ cb 0 [] (call "Fresh") [] [] shareE ::ₘ
    cb 0 [] (call "Fresh") [] [] valueE ::ₘ 0

/-- **Paused before the first use**: the call has entered the equation of `use Fresh`. -/
def pause1F : Config mkeys [] () MTy :=
  ⟨⟨1, 0, sp⟩, cb 0 [] (call "Fresh") [] [] freshE ::ₘ deadF⟩

theorem live_callF0 : Solvable callF0 :=
  ⟨Empty, noNames, closeNames [(([0], [102], 0), ctuple [csym "color"])] (csym "a"), by decide⟩

theorem fresh_red : Runs D (P "red") supply (start "Fresh") pause1F := by
  have matched : ∃ e ∈ (P "red").equations,
      Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, call "Fresh")]) :=
    ⟨freshE, by simp [P], live_callF0⟩
  refine Relation.ReflTransGen.head (step_one live_nil (.apply _ _ _ _ _ matched)) ?_
  rw [bag_fresh]
  exact .refl

theorem callF0_entails {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (solved : Models σ callF0) : σ (fo [0] [102] 0) = instantiate σ color := by
  have first := solved _ (List.mem_singleton_self _)
  have triple : tupleAt [instantiate σ (sym "use"), instantiate σ (sym "Fresh"), σ (fo [0] [102] 0)] =
      tupleAt [instantiate σ (sym "use"), instantiate σ (sym "Fresh"), instantiate σ color] := by
    rw [← instantiate_foD σ [0] [102] 0]
    exact first
  exact (tuple3_inj triple).2.2

def θF : Assignment (fam mkeys) (fam mkeys) := bindNames [(([0], [102], 0), color)]

/-- The principal solution after the first use. -/
def θF2 : Assignment (fam mkeys) (fam mkeys) :=
  bindNames [(([0], [102], 0), color), (([2, 0], [1, 102, 1], 0), sym "blue")]

theorem principal_of_callF0 {K : List (Constraint mkeys [] ())} (solved : Models θF K)
    (entails : ∀ {X : Type} (target : X → MetaArity MSig) (σ : Assignment (fam mkeys) target),
      Models σ K → Models σ callF0) : Principal K θF := by
  refine principal_bindNames solved ?_
  intro entry member X target σ models
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact callF0_entails σ (entails target σ models)

def aF0 : MData := foD [0] [1, 102, 1] 0
def bF0 : MData := foD [0] [1, 102, 2] 0
def aF2 : MData := foD [2, 0] [1, 102, 1] 0
def bF4 : MData := foD [4, 0] [1, 102, 2] 0

def k2F : Comp mkeys [] () MTy := .let_ [1, 102, 2] bF0 (.run codeF0) (.ret (tuple [sym "Pair", aF0, bF0]))
def frameAF : Frame mkeys [] () MTy := .bindTo [1, 102, 1] aF0 k2F

def deadColorF1 : Multiset (Branch mkeys [] () MTy) :=
  cb 1 callF0 color [frameAF] [] shareE ::ₘ cb 1 callF0 color [frameAF] [] freshE ::ₘ
    cb 1 callF0 color [frameAF] [] valueE ::ₘ 0

def storeF2 : List (Constraint mkeys [] ()) := (callF0 ++ [(color, color)]) ++ [(aF2, sym "blue")]

/-- **Paused between the two uses**: the first use has run `(color)` and read `blue`. -/
def pause2F : Config mkeys [] () MTy :=
  ⟨⟨3, 0, sp⟩, ⟨storeF2, .eval (.let_ [1, 102, 2] bF0 (.run codeF0) (.ret (tuple [sym "Pair", aF2, bF0]))),
    [], []⟩ ::ₘ (deadColorF1 + deadF)⟩

theorem live_storeF2 : Solvable storeF2 :=
  ⟨Empty, noNames, closeNames [(([0], [102], 0), ctuple [csym "color"]),
    (([2, 0], [1, 102, 1], 0), csym "blue")] (csym "a"), by decide⟩

theorem fresh_blue : Runs D (P "blue") supply pause1F pause2F := by
  have live1 : Solvable (callF0 ++ [(color, color)]) := solvable_of_append live_storeF2
  have principal : Principal callF0 θF := principal_of_callF0 (by decide) fun _ _ models => models
  have matched : ∃ e ∈ (P "blue").equations,
      Solvable (callF0 ++ [(instantiate (copyAt mkeys 1) e.lhs, color)]) :=
    ⟨colorE "blue", by simp [P], live1⟩
  refine Relation.ReflTransGen.head (step_live live_callF0 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live_callF0 (.run _ _ _ _ _ θF principal)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq rfl rfl live_callF0 (.apply _ _ _ _ _ matched)) ?_
  change Relation.ReflTransGen (Step D (P "blue") supply)
    ⟨⟨2, 0, sp⟩, cb 1 callF0 color [frameAF] [] (colorE "blue") ::ₘ (deadColorF1 + deadF)⟩ pause2F
  refine Relation.ReflTransGen.head (step_live live1 (.ret _ _ _ _ _)) ?_
  exact Relation.ReflTransGen.single (step_live live1 (.letBind _ _ _ _ _ _ _ _))

def frameBF : Frame mkeys [] () MTy := .bindTo [1, 102, 2] bF0 (.ret (tuple [sym "Pair", aF2, bF0]))

def deadColorF3 : Multiset (Branch mkeys [] () MTy) :=
  cb 3 storeF2 color [frameBF] [] shareE ::ₘ cb 3 storeF2 color [frameBF] [] freshE ::ₘ
    cb 3 storeF2 color [frameBF] [] valueE ::ₘ 0

def storeF3 (col : String) : List (Constraint mkeys [] ()) :=
  (storeF2 ++ [(color, color)]) ++ [(bF4, sym col)]

/-- **Resampling, finished** under the revision `col` of the second use. -/
def finalF (col : String) : Config mkeys [] () MTy :=
  ⟨⟨5, 0, sp⟩, ⟨storeF3 col, .value (tuple [sym "Pair", aF2, bF4]), [], []⟩ ::ₘ
    (deadColorF3 + (deadColorF1 + deadF))⟩

theorem live_storeF3 (col : String) : Solvable (storeF3 col) :=
  ⟨Empty, noNames, closeNames [(([0], [102], 0), ctuple [csym "color"]),
    (([2, 0], [1, 102, 1], 0), csym "blue"), (([4, 0], [1, 102, 2], 0), csym col)] (csym "a"), by
      intro e member
      simp only [storeF3, storeF2, callF0, List.nil_append, List.cons_append, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl⟩

/-- **The second use runs `(color)` again**: it reads the definition current at the resumption. -/
theorem fresh_resume (col : String) : Runs D (P col) supply pause2F (finalF col) := by
  have live1 : Solvable (storeF2 ++ [(color, color)]) := solvable_of_append (live_storeF3 col)
  have principal : Principal storeF2 θF2 := by
    refine principal_bindNames (by decide) ?_
    intro entry member X target σ models
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact callF0_entails σ fun e member => models e (by
        simp only [storeF2, List.mem_append]; exact Or.inl (Or.inl member))
    · exact (instantiate_foD σ [2, 0] [1, 102, 1] 0).symm.trans
        (models (aF2, sym "blue") (by simp [storeF2]))
  have matched : ∃ e ∈ (P col).equations,
      Solvable (storeF2 ++ [(instantiate (copyAt mkeys 3) e.lhs, color)]) :=
    ⟨colorE col, by simp [P], live1⟩
  refine Relation.ReflTransGen.head (step_live live_storeF2 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live_storeF2 (.run _ _ _ _ _ θF2 principal)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq rfl rfl live_storeF2 (.apply _ _ _ _ _ matched)) ?_
  change Relation.ReflTransGen (Step D (P col) supply)
    ⟨⟨4, 0, sp⟩, cb 3 storeF2 color [frameBF] [] (colorE col) ::ₘ (deadColorF3 + (deadColorF1 + deadF))⟩
      (finalF col)
  refine Relation.ReflTransGen.head (step_live live1 (.ret _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live1 (.letBind _ _ _ _ _ _ _ _)) ?_
  exact Relation.ReflTransGen.single (step_live (live_storeF3 col) (.ret _ _ _ _ _))

theorem deadF_dead : ∀ b ∈ deadF, ¬ Solvable b.store := by
  intro b member
  simp only [deadF, Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_color_of_use (t := sym "use") (x := sym "Fresh") (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_of_mode (m := "Share") (m' := "Fresh") (x := foD [0] [101] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · exact dead_of_mode (m := "Value") (m' := "Fresh") (x := foD [0] [103] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

theorem deadColorF_dead (n : ℕ) (K : List (Constraint mkeys [] ())) (fs) :
    ∀ b ∈ (cb n K color fs [] shareE ::ₘ cb n K color fs [] freshE ::ₘ cb n K color fs [] valueE ::ₘ 0 :
      Multiset (Branch mkeys [] () MTy)), ¬ Solvable b.store := by
  intro b member
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_use_of_color (m := "Share") (x := foD [n] [101] 0)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_use_of_color (m := "Fresh") (x := foD [n] [102] 0)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_use_of_color (m := "Value") (x := foD [n] [103] 0)
      (List.mem_append_right _ (List.mem_singleton_self _))

theorem finalF_dead :
    ∀ b ∈ deadColorF3 + (deadColorF1 + deadF), ¬ Solvable b.store := by
  intro b member
  rcases Multiset.mem_add.mp member with member | member
  · exact deadColorF_dead 3 storeF2 [frameBF] b member
  rcases Multiset.mem_add.mp member with member | member
  · exact deadColorF_dead 1 callF0 [frameAF] b member
  · exact deadF_dead b member

theorem finalF_quiescent (col col' : String) : Config.Quiescent (D := D) (P col') supply (finalF col) :=
  Config.quiescent_of_finished fun b member live => by
    simp only [finalF, Multiset.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨rfl, _, rfl⟩
    · exact absurd live (finalF_dead b member)

theorem finalF_determines (col : String) :
    Determines (storeF3 col) (tuple [sym "Pair", aF2, bF4]) (ctuple [csym "Pair", csym "blue", csym col]) := by
  refine ⟨live_storeF3 col, fun target σ solved => ?_⟩
  have first := solved (aF2, sym "blue") (by simp [storeF3, storeF2])
  have second := solved (bF4, sym col) (by simp [storeF3])
  show tupleAt [symAt "Pair", instantiate σ aF2, instantiate σ bF4] = _
  rw [first, second]
  rfl

theorem finalF_answers (col : String) :
    Config.answers (D := D) (finalF col) = {{ctuple [csym "Pair", csym "blue", csym col]}} := by
  rw [finalF, answers_cons_finished (D := D) ⟨rfl, _, rfl⟩ (live_storeF3 col),
    answers_of_dead _ finalF_dead, answer_of_determines rfl (finalF_determines col)]
  rfl

/-- **Resampling: blue, then green.** Under the same schedule the run ends with `(Pair blue green)`:
each use runs `(color)` under the definition current at that use. -/
theorem fresh_blue_green :
    Runs D (P "red") supply (start "Fresh") pause1F ∧ Runs D (P "blue") supply pause1F pause2F ∧
      Runs D (P "green") supply pause2F (finalF "green") ∧
      Config.Quiescent (D := D) (P "green") supply (finalF "green") ∧
      Config.answers (D := D) (finalF "green") = {{ctuple [csym "Pair", csym "blue", csym "green"]}} :=
  ⟨fresh_red, fresh_blue, fresh_resume "green", finalF_quiescent "green" "green", finalF_answers "green"⟩

/-! ## By value: the code runs at the call -/

theorem bag_value (col : String) (n : ℕ) (K : List (Constraint mkeys [] ())) (fs ps) :
    (((P col).equations.map (cb n K (call "Value") fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K (call "Value") fs ps valueE ::ₘ
        (cb n K (call "Value") fs ps (colorE col) ::ₘ cb n K (call "Value") fs ps shareE ::ₘ
          cb n K (call "Value") fs ps freshE ::ₘ 0) := by
  have listed : (((P col).equations.map (cb n K (call "Value") fs ps) : List _) :
      Multiset (Branch mkeys [] () MTy)) =
      cb n K (call "Value") fs ps (colorE col) ::ₘ cb n K (call "Value") fs ps shareE ::ₘ
        cb n K (call "Value") fs ps freshE ::ₘ cb n K (call "Value") fs ps valueE ::ₘ 0 := rfl
  rw [listed, Multiset.cons_swap (cb n K (call "Value") fs ps freshE),
    Multiset.cons_swap (cb n K (call "Value") fs ps shareE),
    Multiset.cons_swap (cb n K (call "Value") fs ps (colorE col))]

def codeV0 : MData := foD [0] [103] 0
def callV0 : List (Constraint mkeys [] ()) := [] ++ [(tuple [sym "use", sym "Value", codeV0], call "Value")]

def deadV : Multiset (Branch mkeys [] () MTy) :=
  cb 0 [] (call "Value") [] [] (colorE "red") ::ₘ cb 0 [] (call "Value") [] [] shareE ::ₘ
    cb 0 [] (call "Value") [] [] freshE ::ₘ 0

theorem live_callV0 : Solvable callV0 :=
  ⟨Empty, noNames, closeNames [(([0], [103], 0), ctuple [csym "color"])] (csym "a"), by decide⟩

theorem callV0_entails {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (solved : Models σ callV0) : σ (fo [0] [103] 0) = instantiate σ color := by
  have first := solved _ (List.mem_singleton_self _)
  have triple : tupleAt [instantiate σ (sym "use"), instantiate σ (sym "Value"), σ (fo [0] [103] 0)] =
      tupleAt [instantiate σ (sym "use"), instantiate σ (sym "Value"), instantiate σ color] := by
    rw [← instantiate_foD σ [0] [103] 0]
    exact first
  exact (tuple3_inj triple).2.2

def θV : Assignment (fam mkeys) (fam mkeys) := bindNames [(([0], [103], 0), color)]

theorem principal_callV0 : Principal callV0 θV := by
  refine principal_bindNames (by decide) ?_
  intro entry member X target σ models
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact callV0_entails σ models

def vV0 : MData := foD [0] [1, 103, 0] 0
def aV0 : MData := foD [0] [1, 103, 1] 0
def bV0 : MData := foD [0] [1, 103, 2] 0
def vV2 : MData := foD [2, 0] [1, 103, 0] 0
def aV3 : MData := foD [3, 0] [1, 103, 1] 0
def bV4 : MData := foD [4, 0] [1, 103, 2] 0

def kV : Comp mkeys [] () MTy :=
  .let_ [1, 103, 1] aV0 (.ret vV0) (.let_ [1, 103, 2] bV0 (.ret vV0) (.ret (tuple [sym "Pair", aV0, bV0])))
def frameVV : Frame mkeys [] () MTy := .bindTo [1, 103, 0] vV0 kV

def deadColorV1 : Multiset (Branch mkeys [] () MTy) :=
  cb 1 callV0 color [frameVV] [] shareE ::ₘ cb 1 callV0 color [frameVV] [] freshE ::ₘ
    cb 1 callV0 color [frameVV] [] valueE ::ₘ 0

def storeV1 : List (Constraint mkeys [] ()) := (callV0 ++ [(color, color)]) ++ [(vV2, sym "red")]

/-- **Paused before the first use**: by value, the code already ran, under `red`. -/
def pause1V : Config mkeys [] () MTy :=
  ⟨⟨3, 0, sp⟩, ⟨storeV1, .eval (.let_ [1, 103, 1] aV0 (.ret vV2)
      (.let_ [1, 103, 2] bV0 (.ret vV2) (.ret (tuple [sym "Pair", aV0, bV0])))), [], []⟩ ::ₘ
    (deadColorV1 + deadV)⟩

theorem live_storeV1 : Solvable storeV1 :=
  ⟨Empty, noNames, closeNames [(([0], [103], 0), ctuple [csym "color"]),
    (([2, 0], [1, 103, 0], 0), csym "red")] (csym "a"), by decide⟩

theorem value_red : Runs D (P "red") supply (start "Value") pause1V := by
  have live1 : Solvable (callV0 ++ [(color, color)]) := solvable_of_append live_storeV1
  have matched : ∃ e ∈ (P "red").equations,
      Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, call "Value")]) :=
    ⟨valueE, by simp [P], live_callV0⟩
  have matchedColor : ∃ e ∈ (P "red").equations,
      Solvable (callV0 ++ [(instantiate (copyAt mkeys 1) e.lhs, color)]) :=
    ⟨colorE "red", by simp [P], live1⟩
  refine Relation.ReflTransGen.head (step_one live_nil (.apply _ _ _ _ _ matched)) ?_
  rw [bag_value]
  refine Relation.ReflTransGen.head (step_live live_callV0 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live_callV0 (.run _ _ _ _ _ θV principal_callV0)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq rfl rfl live_callV0 (.apply _ _ _ _ _ matchedColor)) ?_
  change Relation.ReflTransGen (Step D (P "red") supply)
    ⟨⟨2, 0, sp⟩, cb 1 callV0 color [frameVV] [] (colorE "red") ::ₘ (deadColorV1 + deadV)⟩ pause1V
  refine Relation.ReflTransGen.head (step_live live1 (.ret _ _ _ _ _)) ?_
  exact Relation.ReflTransGen.single (step_live live1 (.letBind _ _ _ _ _ _ _ _))

def storeV2 : List (Constraint mkeys [] ()) := storeV1 ++ [(aV3, vV2)]

/-- **Paused between the two uses.** -/
def pause2V : Config mkeys [] () MTy :=
  ⟨⟨4, 0, sp⟩, ⟨storeV2, .eval (.let_ [1, 103, 2] bV0 (.ret vV2) (.ret (tuple [sym "Pair", aV3, bV0]))),
    [], []⟩ ::ₘ (deadColorV1 + deadV)⟩

theorem live_storeV2 : Solvable storeV2 :=
  ⟨Empty, noNames, closeNames [(([0], [103], 0), ctuple [csym "color"]),
    (([2, 0], [1, 103, 0], 0), csym "red"), (([3, 0], [1, 103, 1], 0), csym "red")] (csym "a"), by decide⟩

/-- The first use reads the bound value: the program is not consulted. -/
theorem value_first (col : String) : Runs D (P col) supply pause1V pause2V := by
  refine Relation.ReflTransGen.head (step_live live_storeV1 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live_storeV1 (.ret _ _ _ _ _)) ?_
  exact Relation.ReflTransGen.single (step_live live_storeV1 (.letBind _ _ _ _ _ _ _ _))

def storeV3 : List (Constraint mkeys [] ()) := storeV2 ++ [(bV4, vV2)]

/-- **By value, finished.** -/
def finalV : Config mkeys [] () MTy :=
  ⟨⟨5, 0, sp⟩, ⟨storeV3, .value (tuple [sym "Pair", aV3, bV4]), [], []⟩ ::ₘ (deadColorV1 + deadV)⟩

theorem live_storeV3 : Solvable storeV3 :=
  ⟨Empty, noNames, closeNames [(([0], [103], 0), ctuple [csym "color"]),
    (([2, 0], [1, 103, 0], 0), csym "red"), (([3, 0], [1, 103, 1], 0), csym "red"),
    (([4, 0], [1, 103, 2], 0), csym "red")] (csym "a"), by decide⟩

/-- The second use reads the bound value too. -/
theorem value_resume (col : String) : Runs D (P col) supply pause2V finalV := by
  refine Relation.ReflTransGen.head (step_live live_storeV2 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live_storeV2 (.ret _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_live live_storeV2 (.letBind _ _ _ _ _ _ _ _)) ?_
  exact Relation.ReflTransGen.single (step_live live_storeV3 (.ret _ _ _ _ _))

theorem deadV_dead : ∀ b ∈ deadV, ¬ Solvable b.store := by
  intro b member
  simp only [deadV, Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_color_of_use (t := sym "use") (x := sym "Value") (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_of_mode (m := "Share") (m' := "Value") (x := foD [0] [101] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · exact dead_of_mode (m := "Fresh") (m' := "Value") (x := foD [0] [102] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

theorem finalV_dead : ∀ b ∈ deadColorV1 + deadV, ¬ Solvable b.store := by
  intro b member
  rcases Multiset.mem_add.mp member with member | member
  · exact deadColorF_dead 1 callV0 [frameVV] b member
  · exact deadV_dead b member

theorem finalV_quiescent (col : String) : Config.Quiescent (D := D) (P col) supply finalV :=
  Config.quiescent_of_finished fun b member live => by
    simp only [finalV, Multiset.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨rfl, _, rfl⟩
    · exact absurd live (finalV_dead b member)

theorem finalV_determines :
    Determines storeV3 (tuple [sym "Pair", aV3, bV4]) (ctuple [csym "Pair", csym "red", csym "red"]) := by
  refine ⟨live_storeV3, fun target σ solved => ?_⟩
  have value := solved (vV2, sym "red") (by simp [storeV3, storeV2, storeV1])
  have first := solved (aV3, vV2) (by simp [storeV3, storeV2])
  have second := solved (bV4, vV2) (by simp [storeV3])
  show tupleAt [symAt "Pair", instantiate σ aV3, instantiate σ bV4] = _
  rw [first, second, value]
  rfl

theorem finalV_answers :
    Config.answers (D := D) finalV = {{ctuple [csym "Pair", csym "red", csym "red"]}} := by
  rw [finalV, answers_cons_finished (D := D) ⟨rfl, _, rfl⟩ live_storeV3,
    answers_of_dead _ finalV_dead, answer_of_determines rfl finalV_determines]
  rfl

/-- **By value: red at both uses.** The code ran at the call, under `red`, before either revision. -/
theorem value_red_red :
    Runs D (P "red") supply (start "Value") pause1V ∧ Runs D (P "blue") supply pause1V pause2V ∧
      Runs D (P "green") supply pause2V finalV ∧ Config.Quiescent (D := D) (P "green") supply finalV ∧
      Config.answers (D := D) finalV = {{ctuple [csym "Pair", csym "red", csym "red"]}} :=
  ⟨value_red, value_first "blue", value_resume "green", finalV_quiescent "green", finalV_answers⟩

/-! ## Exact resumption: every run from the second pause -/

section Inversion

variable {D' : Discipline MSig [] ()} {Q' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
  {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () D'.Ty)}
  {ps : List (MData × Comp mkeys [] () D'.Ty)} {bs : Multiset (Branch mkeys [] () D'.Ty)}

/-- **With every other alternative dead, a step moves the live one.** -/
theorem step_of_live {b : Branch mkeys [] () D'.Ty} {dead : Multiset (Branch mkeys [] () D'.Ty)}
    (all : ∀ d ∈ dead, ¬ Solvable d.store) {C : Config mkeys [] () D'.Ty}
    (step : Step D' Q' supply' ⟨w, b ::ₘ dead⟩ C) :
    ∃ w' bs, Move D' Q' supply' w b w' bs ∧ C = ⟨w', bs + dead⟩ := by
  obtain ⟨w₀, w', b', rest, bs, same, rfl, live, moved⟩ := step_live_cases step
  injection same with hw hbag
  subst hw
  rcases Multiset.cons_eq_cons.mp hbag with ⟨rfl, rfl⟩ | ⟨_, cs, hdead, _⟩
  · exact ⟨w', bs, moved, rfl⟩
  · exact absurd live (all b' (hdead ▸ Multiset.mem_cons_self _ _))

theorem letStart_inv {s : List ℕ} {p : MData} {c k : Comp mkeys [] () D'.Ty}
    (moved : Move D' Q' supply' w ⟨K, .eval (.let_ s p c k), fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .eval c, .bindTo s p k :: fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem ret_inv {t : MData} (moved : Move D' Q' supply' w ⟨K, .eval (.ret t), fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .value t, fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem letBind_inv {v p : MData} {s : List ℕ} {k : Comp mkeys [] () D'.Ty}
    (moved : Move D' Q' supply' w ⟨K, .value v, .bindTo s p k :: fs, ps⟩ w' bs) :
    w' = w.fresh ∧ bs = {⟨K ++ [(instantiate (openAt mkeys s w.scope) p, v)],
      .eval (k.inst (openAt mkeys s w.scope)), fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem forceDone_inv {x : MData} (empty : ps = [])
    (moved : Move D' Q' supply' w ⟨K, .eval (.force x), fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .value x, fs, ps⟩} := by
  cases moved with
  | forcePending => simp at empty
  | forceDone => exact ⟨rfl, rfl⟩

theorem finished_inv {t : MData} (moved : Move D' Q' supply' w ⟨K, .value t, [], ps⟩ w' bs) : False := by
  cases moved

theorem run_inv {t : MData} (moved : Move D' Q' supply' w ⟨K, .eval (.run t), fs, ps⟩ w' bs) :
    ∃ θ, Principal K θ ∧ w' = w ∧ bs = {⟨K, .eval (Q'.reflect (instantiate θ t)), fs, ps⟩} := by
  cases moved with
  | run _ _ _ _ θ principal => exact ⟨θ, principal, rfl, rfl⟩

theorem apply_inv {t : MData} (moved : Move D' Q' supply' w ⟨K, .eval (.apply t), fs, ps⟩ w' bs)
    (some : ∃ e ∈ Q'.equations, Solvable (K ++ [(instantiate (copyAt mkeys w.scope) e.lhs, t)])) :
    w' = w.fresh ∧ bs = ((Q'.equations.map (callBranch D' w.scope K t fs ps) : List _) :
      Multiset (Branch mkeys [] () D'.Ty)) := by
  cases moved with
  | apply => exact ⟨rfl, rfl⟩
  | unmatched _ _ _ _ noMatch =>
      obtain ⟨e, member, live⟩ := some
      exact absurd live (noMatch e member)

/-- A configuration whose live alternative moves is not quiescent. -/
theorem not_quiescent_of_move {b : Branch mkeys [] () D'.Ty} {rest : Multiset (Branch mkeys [] () D'.Ty)}
    (live : Solvable b.store) (moved : Move D' Q' supply' w b w' bs) :
    ¬ Config.Quiescent (D := D') Q' supply' ⟨w, b ::ₘ rest⟩ :=
  fun quiescent => quiescent b (Multiset.mem_cons_self _ _) live w' bs moved

end Inversion

/-! ### Sharing resumes without consulting the program -/

def deadSAll : Multiset (Branch mkeys [] () MTy) := deadColorS + deadS

theorem deadSAll_dead : ∀ b ∈ deadSAll, ¬ Solvable b.store := fun b member => by
  rcases Multiset.mem_add.mp member with member | member
  · exact deadColorS_dead b member
  · exact deadS_dead b member

def frameBS : Frame mkeys [] () MTy := .bindTo [1, 101, 2] bS0 (.ret (tuple [sym "Pair", aS3, bS0]))

def s1 : Config mkeys [] () MTy := ⟨⟨4, 0, sp⟩, ⟨storeS2, .eval (.force cellS), [frameBS], []⟩ ::ₘ deadSAll⟩
def s2 : Config mkeys [] () MTy := ⟨⟨4, 0, sp⟩, ⟨storeS2, .value cellS, [frameBS], []⟩ ::ₘ deadSAll⟩
def s3 : Config mkeys [] () MTy :=
  ⟨⟨5, 0, sp⟩, ⟨storeS3, .eval (.ret (tuple [sym "Pair", aS3, bS4])), [], []⟩ ::ₘ deadSAll⟩

theorem share_step0 (col : String) {C} (step : Step D (P col) supply pause2S C) : C = s1 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadSAll_dead step
  obtain ⟨rfl, rfl⟩ := letStart_inv moved
  rfl

theorem share_step1 (col : String) {C} (step : Step D (P col) supply s1 C) : C = s2 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadSAll_dead step
  obtain ⟨rfl, rfl⟩ := forceDone_inv rfl moved
  rfl

theorem share_step2 (col : String) {C} (step : Step D (P col) supply s2 C) : C = s3 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadSAll_dead step
  obtain ⟨rfl, rfl⟩ := letBind_inv moved
  rfl

theorem share_step3 (col : String) {C} (step : Step D (P col) supply s3 C) : C = finalS := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadSAll_dead step
  obtain ⟨rfl, rfl⟩ := ret_inv moved
  rfl

theorem share_step4 (col : String) {C} (step : Step D (P col) supply finalS C) : False := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadSAll_dead step
  exact finished_inv moved

/-- **Every run from the second pause stays on one path**, at every revision. -/
theorem share_runs (col : String) {C} (run : Runs D (P col) supply pause2S C) :
    C = pause2S ∨ C = s1 ∨ C = s2 ∨ C = s3 ∨ C = finalS := by
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inl rfl
  obtain rfl := share_step0 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inl rfl)
  obtain rfl := share_step1 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inl rfl))
  obtain rfl := share_step2 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inr (.inl rfl)))
  obtain rfl := share_step3 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, _⟩
  · exact .inr (.inr (.inr (.inr rfl)))
  exact (share_step4 col step).elim

/-- **Exact resumption for sharing**: at every revision, the outcomes from the second pause are
exactly `{(Pair blue blue)}`, with or without an edit. -/
theorem share_outcomes (col : String) :
    SharedWorld.Outcomes D (P col) supply pause2S = {{{ctuple [csym "Pair", csym "blue", csym "blue"]}}} := by
  ext A
  simp only [SharedWorld.Outcomes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, run, quiescent, rfl⟩
    rcases share_runs col run with rfl | rfl | rfl | rfl | rfl
    · exact absurd quiescent (not_quiescent_of_move live_storeS2 (.letStart _ _ _ _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move live_storeS2
        (.forceDone _ _ _ _ _ (fun _ member => by cases member)))
    · exact absurd quiescent (not_quiescent_of_move live_storeS2 (.letBind _ _ _ _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move live_storeS3 (.ret _ _ _ _ _))
    · exact finalS_answers
  · rintro rfl
    exact ⟨finalS, share_resume col, finalS_quiescent col, finalS_answers⟩

/-! ### Resampling resumes under the current definition -/

def deadFAll : Multiset (Branch mkeys [] () MTy) := deadColorF1 + deadF

theorem deadFAll_dead : ∀ b ∈ deadFAll, ¬ Solvable b.store := fun b member => by
  rcases Multiset.mem_add.mp member with member | member
  · exact deadColorF_dead 1 callF0 [frameAF] b member
  · exact deadF_dead b member

theorem deadF3All_dead : ∀ b ∈ deadColorF3 + deadFAll, ¬ Solvable b.store := finalF_dead

def f1 : Config mkeys [] () MTy := ⟨⟨3, 0, sp⟩, ⟨storeF2, .eval (.run codeF0), [frameBF], []⟩ ::ₘ deadFAll⟩
def f2 : Config mkeys [] () MTy := ⟨⟨3, 0, sp⟩, ⟨storeF2, .eval (.apply color), [frameBF], []⟩ ::ₘ deadFAll⟩
def f3 (col : String) : Config mkeys [] () MTy :=
  ⟨⟨4, 0, sp⟩, cb 3 storeF2 color [frameBF] [] (colorE col) ::ₘ (deadColorF3 + deadFAll)⟩
def f4 (col : String) : Config mkeys [] () MTy :=
  ⟨⟨4, 0, sp⟩, ⟨storeF2 ++ [(color, color)], .value (sym col), [frameBF], []⟩ ::ₘ (deadColorF3 + deadFAll)⟩
def f5 (col : String) : Config mkeys [] () MTy :=
  ⟨⟨5, 0, sp⟩, ⟨storeF3 col, .eval (.ret (tuple [sym "Pair", aF2, bF4])), [], []⟩ ::ₘ (deadColorF3 + deadFAll)⟩

/-- Every solution of the store reads the held code as `(color)`. -/
theorem code_of_storeF2 {θ : Assignment (fam mkeys) (fam mkeys)} (solved : Models θ storeF2) :
    instantiate θ codeF0 = color := by
  rw [codeF0, instantiate_foD]
  exact callF0_entails θ fun e member => solved e (by
    simp only [storeF2, List.mem_append]; exact Or.inl (Or.inl member))

theorem fresh_step0 (col : String) {C} (step : Step D (P col) supply pause2F C) : C = f1 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadFAll_dead step
  obtain ⟨rfl, rfl⟩ := letStart_inv moved
  rfl

theorem fresh_step1 (col : String) {C} (step : Step D (P col) supply f1 C) : C = f2 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadFAll_dead step
  obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
  have code := code_of_storeF2 principal.1
  change (⟨⟨3, 0, sp⟩, {⟨storeF2, .eval (.apply (instantiate θ codeF0)), [frameBF], []⟩} + deadFAll⟩ :
    Config mkeys [] () MTy) = f2
  rw [code]
  rfl

theorem fresh_step2 (col : String) {C} (step : Step D (P col) supply f2 C) : C = f3 col := by
  have live1 : Solvable (storeF2 ++ [(color, color)]) := solvable_of_append (live_storeF3 col)
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadFAll_dead step
  obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorE col, by simp [P], live1⟩
  rfl

theorem fresh_step3 (col : String) {C} (step : Step D (P col) supply (f3 col) C) : C = f4 col := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadF3All_dead step
  obtain ⟨rfl, rfl⟩ := ret_inv moved
  rfl

theorem fresh_step4 (col : String) {C} (step : Step D (P col) supply (f4 col) C) : C = f5 col := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadF3All_dead step
  obtain ⟨rfl, rfl⟩ := letBind_inv moved
  rfl

theorem fresh_step5 (col : String) {C} (step : Step D (P col) supply (f5 col) C) : C = finalF col := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadF3All_dead step
  obtain ⟨rfl, rfl⟩ := ret_inv moved
  rfl

theorem fresh_step6 (col : String) {C} (step : Step D (P col) supply (finalF col) C) : False := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live deadF3All_dead step
  exact finished_inv moved

theorem fresh_runs (col : String) {C} (run : Runs D (P col) supply pause2F C) :
    C = pause2F ∨ C = f1 ∨ C = f2 ∨ C = f3 col ∨ C = f4 col ∨ C = f5 col ∨ C = finalF col := by
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inl rfl
  obtain rfl := fresh_step0 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inl rfl)
  obtain rfl := fresh_step1 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inl rfl))
  obtain rfl := fresh_step2 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inr (.inl rfl)))
  obtain rfl := fresh_step3 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  obtain rfl := fresh_step4 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  obtain rfl := fresh_step5 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, _⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  exact (fresh_step6 col step).elim

/-- **Exact resumption for resampling**: at the revision `col` current at the resumption, the outcomes
from the second pause are exactly `{(Pair blue col)}`. -/
theorem fresh_outcomes (col : String) :
    SharedWorld.Outcomes D (P col) supply pause2F = {{{ctuple [csym "Pair", csym "blue", csym col]}}} := by
  have live1 : Solvable (storeF2 ++ [(color, color)]) := solvable_of_append (live_storeF3 col)
  ext A
  simp only [SharedWorld.Outcomes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, run, quiescent, rfl⟩
    rcases fresh_runs col run with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd quiescent (not_quiescent_of_move live_storeF2 (.letStart _ _ _ _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move live_storeF2 (.run _ _ _ _ _ θF2 (by
        refine principal_bindNames (by decide) ?_
        intro entry member X target σ models
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact callF0_entails σ fun e member => models e (by
            simp only [storeF2, List.mem_append]; exact Or.inl (Or.inl member))
        · exact (instantiate_foD σ [2, 0] [1, 102, 1] 0).symm.trans
            (models (aF2, sym "blue") (by simp [storeF2])))))
    · exact absurd quiescent (not_quiescent_of_move live_storeF2
        (.apply _ _ _ _ _ ⟨colorE col, by simp [P], live1⟩))
    · exact absurd quiescent (not_quiescent_of_move live1 (.ret _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move live1 (.letBind _ _ _ _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move (live_storeF3 col) (.ret _ _ _ _ _))
    · exact finalF_answers col
  · rintro rfl
    exact ⟨finalF col, fresh_resume col, finalF_quiescent col col, finalF_answers col⟩

/-! ### By value resumes without consulting the program -/

def frameBV : Frame mkeys [] () MTy := .bindTo [1, 103, 2] bV0 (.ret (tuple [sym "Pair", aV3, bV0]))
def deadVAll : Multiset (Branch mkeys [] () MTy) := deadColorV1 + deadV

def v1 : Config mkeys [] () MTy := ⟨⟨4, 0, sp⟩, ⟨storeV2, .eval (.ret vV2), [frameBV], []⟩ ::ₘ deadVAll⟩
def v2 : Config mkeys [] () MTy := ⟨⟨4, 0, sp⟩, ⟨storeV2, .value vV2, [frameBV], []⟩ ::ₘ deadVAll⟩
def v3 : Config mkeys [] () MTy :=
  ⟨⟨5, 0, sp⟩, ⟨storeV3, .eval (.ret (tuple [sym "Pair", aV3, bV4])), [], []⟩ ::ₘ deadVAll⟩

theorem value_step0 (col : String) {C} (step : Step D (P col) supply pause2V C) : C = v1 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live finalV_dead step
  obtain ⟨rfl, rfl⟩ := letStart_inv moved
  rfl

theorem value_step1 (col : String) {C} (step : Step D (P col) supply v1 C) : C = v2 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live finalV_dead step
  obtain ⟨rfl, rfl⟩ := ret_inv moved
  rfl

theorem value_step2 (col : String) {C} (step : Step D (P col) supply v2 C) : C = v3 := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live finalV_dead step
  obtain ⟨rfl, rfl⟩ := letBind_inv moved
  rfl

theorem value_step3 (col : String) {C} (step : Step D (P col) supply v3 C) : C = finalV := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live finalV_dead step
  obtain ⟨rfl, rfl⟩ := ret_inv moved
  rfl

theorem value_step4 (col : String) {C} (step : Step D (P col) supply finalV C) : False := by
  obtain ⟨w', bs, moved, rfl⟩ := step_of_live finalV_dead step
  exact finished_inv moved

theorem value_runs (col : String) {C} (run : Runs D (P col) supply pause2V C) :
    C = pause2V ∨ C = v1 ∨ C = v2 ∨ C = v3 ∨ C = finalV := by
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inl rfl
  obtain rfl := value_step0 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inl rfl)
  obtain rfl := value_step1 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inl rfl))
  obtain rfl := value_step2 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, run⟩
  · exact .inr (.inr (.inr (.inl rfl)))
  obtain rfl := value_step3 col step
  rcases Relation.ReflTransGen.cases_head run with rfl | ⟨c, step, _⟩
  · exact .inr (.inr (.inr (.inr rfl)))
  exact (value_step4 col step).elim

/-- **Exact resumption by value**: at every revision, the outcomes from the second pause are exactly
`{(Pair red red)}`. -/
theorem value_outcomes (col : String) :
    SharedWorld.Outcomes D (P col) supply pause2V = {{{ctuple [csym "Pair", csym "red", csym "red"]}}} := by
  ext A
  simp only [SharedWorld.Outcomes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, run, quiescent, rfl⟩
    rcases value_runs col run with rfl | rfl | rfl | rfl | rfl
    · exact absurd quiescent (not_quiescent_of_move live_storeV2 (.letStart _ _ _ _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move live_storeV2 (.ret _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move live_storeV2 (.letBind _ _ _ _ _ _ _ _))
    · exact absurd quiescent (not_quiescent_of_move live_storeV3 (.ret _ _ _ _ _))
    · exact finalV_answers
  · rintro rfl
    exact ⟨finalV, value_resume col, finalV_quiescent col, finalV_answers⟩

/-! ## What a revision at the second pause changes -/

/-- **Exactly what changes**: whatever revision of `(color)` is current when the run resumes between
the two uses, sharing and by value answer as before, `(Pair blue blue)` and `(Pair red red)`, and
resampling answers `(Pair blue col)`: the edit reaches exactly the second use, and only under
resampling. -/
theorem what_changes (col : String) :
    SharedWorld.Outcomes D (P col) supply pause2S = {{{ctuple [csym "Pair", csym "blue", csym "blue"]}}} ∧
      SharedWorld.Outcomes D (P col) supply pause2V = {{{ctuple [csym "Pair", csym "red", csym "red"]}}} ∧
      SharedWorld.Outcomes D (P col) supply pause2F = {{{ctuple [csym "Pair", csym "blue", csym col]}}} :=
  ⟨share_outcomes col, value_outcomes col, fresh_outcomes col⟩

/-! ## A nondeterministic revision: the 2, 4 and 6 bags -/

/-- The definition of `(color)` with any body. -/
def colorAt (body : Comp mkeys [] () MTy) : Equation mkeys [] () MTy := ⟨[100], color, body⟩

/-- The program with any body for `(color)`. -/
def Pat (body : Comp mkeys [] () MTy) : Program mkeys [] () MTy :=
  ⟨[colorAt body, shareE, freshE, valueE], fun t => .apply t⟩

theorem P_eq (col : String) : P col = Pat (.ret (sym col)) := rfl

/-- The nondeterministic revision `(= (color) (superpose 1 2))`. -/
def twoBody : Comp mkeys [] () MTy := .choice (.ret (num 1)) (.ret (num 2))

theorem bagAt_color (body : Comp mkeys [] () MTy) (n : ℕ) (K : List (Constraint mkeys [] ())) (fs ps) :
    (((Pat body).equations.map (cb n K color fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K color fs ps (colorAt body) ::ₘ
        (cb n K color fs ps shareE ::ₘ cb n K color fs ps freshE ::ₘ cb n K color fs ps valueE ::ₘ 0) :=
  rfl

/-! ### Sharing: one choice per alternative, read twice -/

def aSAt (n : ℕ) : MData := foD [n, 0] [1, 101, 1] 0
def bSAt (n : ℕ) : MData := foD [n, 0] [1, 101, 2] 0

/-- An alternative after the choice inside the first demand, holding `v`. -/
def shareStart (v : MData) : Branch mkeys [] () MTy :=
  ⟨callS0 ++ [(color, color)], .eval (.ret v), [.memo cellS, frameA], []⟩

def shareStore (v : MData) (n : ℕ) : List (Constraint mkeys [] ()) :=
  (((callS0 ++ [(color, color)]) ++ [(cellS, v)]) ++ [(aSAt n, v)]) ++ [(bSAt (n + 1), cellS)]

def shareFin (v : MData) (n : ℕ) : Branch mkeys [] () MTy :=
  ⟨shareStore v n, .value (tuple [sym "Pair", aSAt n, bSAt (n + 1)]), [], []⟩

/-- **One alternative fills the cell and reads it twice**; the program is not consulted. -/
theorem share_branch (v : MData) (n : ℕ) (live : Solvable (shareStore v n)) :
    Runs D Q supply ⟨⟨n, 0, sp⟩, {shareStart v}⟩ ⟨⟨n + 2, 0, sp⟩, {shareFin v n}⟩ := by
  have live3 := solvable_of_append live
  have live2 := solvable_of_append live3
  have live1 := solvable_of_append live2
  refine Relation.ReflTransGen.head (step_one live1 (.ret _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_one live1 (.memo _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_one live2 (.letBind _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (step_one live3 (.letStart _ _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head
    (step_one live3 (.forceDone _ _ _ _ _ (fun _ member => by cases member))) ?_
  refine Relation.ReflTransGen.head (step_one live3 (.letBind _ _ _ _ _ _ _ _)) ?_
  exact Relation.ReflTransGen.single (step_one live (.ret _ _ _ _ _))

/-! ### Resampling: a choice at each use -/

def deadColorAt (n : ℕ) (K : List (Constraint mkeys [] ())) (fs : List (Frame mkeys [] () MTy)) :
    Multiset (Branch mkeys [] () MTy) :=
  cb n K color fs [] shareE ::ₘ cb n K color fs [] freshE ::ₘ cb n K color fs [] valueE ::ₘ 0

/-! ### Sharing entered at any scope -/

def codeSAt (k : ℕ) : MData := foD [k] [101] 0
def aS0At (k : ℕ) : MData := foD [k] [1, 101, 1] 0
def bS0At (k : ℕ) : MData := foD [k] [1, 101, 2] 0
def aSIn (k n : ℕ) : MData := foD [n, k] [1, 101, 1] 0
def bSIn (k n : ℕ) : MData := foD [n, k] [1, 101, 2] 0

/-! ### The 6 bag: the mode chosen once per alternative -/

/-- The combined query: `(superpose (use Fresh (color)) (use Share (color)))`. -/
def query6 : Comp mkeys [] () MTy := .choice (.apply (call "Fresh")) (.apply (call "Share"))

def start6 : Config mkeys [] () MTy := Config.initial sp query6

/-! ## Inversions of the remaining moves -/

section Inversion2

variable {D' : Discipline MSig [] ()} {Q' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
  {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () D'.Ty)}
  {ps : List (MData × Comp mkeys [] () D'.Ty)} {bs : Multiset (Branch mkeys [] () D'.Ty)}

theorem memo_inv {v x : MData} (moved : Move D' Q' supply' w ⟨K, .value v, .memo x :: fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K ++ [(x, v)], .value v, fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

end Inversion2

section Inversion3

variable {D' : Discipline MSig [] ()} {Q' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
  {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () D'.Ty)}
  {ps : List (MData × Comp mkeys [] () D'.Ty)} {bs : Multiset (Branch mkeys [] () D'.Ty)}

theorem delay_inv {s : List ℕ} {x : MData} {c k : Comp mkeys [] () D'.Ty}
    (moved : Move D' Q' supply' w ⟨K, .eval (.delay s x c k), fs, ps⟩ w' bs) :
    w' = w.fresh ∧ bs = {⟨K, .eval (k.inst (openAt mkeys s w.scope)), fs,
      (instantiate (openAt mkeys s w.scope) x, c) :: ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem choice_inv {c d : Comp mkeys [] () D'.Ty}
    (moved : Move D' Q' supply' w ⟨K, .eval (.choice c d), fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .eval c, fs, ps⟩, ⟨K, .eval d, fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem split_singleton {α : Type} {before after : List α} {a b : α} (h : before ++ a :: after = [b]) :
    before = [] ∧ a = b ∧ after = [] := by
  rcases before with _ | ⟨_, before⟩
  · simpa using h
  · simp at h

/-- Forcing the one pending cell runs its suspended computation. -/
theorem forceOne_inv {x : MData} {c : Comp mkeys [] () D'.Ty} (hps : ps = [(x, c)])
    (moved : Move D' Q' supply' w ⟨K, .eval (.force x), fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .eval c, .memo x :: fs, []⟩} := by
  cases moved with
  | forcePending =>
      obtain ⟨h1, h2, h3⟩ := split_singleton hps
      subst h1 h3
      injection h2 with h4 h5
      subst h4 h5
      exact ⟨rfl, rfl⟩
  | forceDone _ _ _ _ none =>
      subst hps
      exact ((none (x, c) (List.mem_singleton_self _)) (fun _ _ _ => rfl)).elim

end Inversion3

/-- The answer `(Pair v w)`. -/
def pairAnswer (v w : Int) : Set MClosed := {ctuple [csym "Pair", cnum v, cnum w]}

/-! ## Every run of the selector, at any interleaving -/

section Interleaved

open scoped Classical

variable {Q : Program mkeys [] () MTy}

/-! ### How the mode reaches the call -/

/-- The name the mode is bound to, at scope `j`. -/
def mVar : MData := foD [] [7] 0
def mAt (j : ℕ) : MData := foD [j] [7] 0

/-- The call of `use` with the mode `x` and the held code `(color)`. -/
def useOf (x : MData) : MData := tuple [sym "use", x, color]

/-- **The mode evaluated once**: `(let $m (superpose Share Fresh) (use $m (color)))`. -/
def modeChoice : Comp mkeys [] () MTy := .choice (.ret (sym "Share")) (.ret (sym "Fresh"))
def modeFrame : Frame mkeys [] () MTy := .bindTo [7] mVar (.apply (useOf mVar))
def letQuery : Comp mkeys [] () MTy := .let_ [7] mVar modeChoice (.apply (useOf mVar))

/-- **How the mode reaches the call**: written in it, or bound before it to a name at scope `j`. -/
inductive ModeArg (mode : String) : List (Constraint mkeys [] ()) → MData → Prop
  | written : ModeArg mode [] (sym mode)
  | bound (j : ℕ) : ModeArg mode ([] ++ [(mAt j, sym mode)]) (mAt j)

/-! ### The positions of the selector program -/

/-- Sharing, called at scope `k` after the head `H`, its cell delayed at scope `d`. -/
def cellAt (k d : ℕ) : MData := foD [d, k] [1, 101, 0] 0
def k2At (k d : ℕ) : Comp mkeys [] () MTy :=
  .let_ [1, 101, 2] (bS0At k) (.force (cellAt k d)) (.ret (tuple [sym "Pair", aS0At k, bS0At k]))
def frameAt (k d : ℕ) : Frame mkeys [] () MTy := .bindTo [1, 101, 1] (aS0At k) (k2At k d)
def restAt (k d : ℕ) : Comp mkeys [] () MTy := .let_ [1, 101, 1] (aS0At k) (.force (cellAt k d)) (k2At k d)
def pendAt (k d : ℕ) : List (MData × Comp mkeys [] () MTy) := [(cellAt k d, .run (codeSAt k))]
def memoAt (k d : ℕ) : List (Frame mkeys [] () MTy) := [.memo (cellAt k d), frameAt k d]
def frameBSAt (k n : ℕ) : Frame mkeys [] () MTy :=
  .bindTo [1, 101, 2] (bS0At k) (.ret (tuple [sym "Pair", aSIn k n, bS0At k]))
def callSIn (H : List (Constraint mkeys [] ())) (x : MData) (k : ℕ) : List (Constraint mkeys [] ()) :=
  H ++ [(tuple [sym "use", sym "Share", codeSAt k], useOf x)]
def colorStoreS (H : List (Constraint mkeys [] ())) (x : MData) (k : ℕ) : List (Constraint mkeys [] ()) :=
  callSIn H x k ++ [(color, color)]
/-- Resampling, called at scope `c` after the head `H`. -/
def codeFAt (c : ℕ) : MData := foD [c] [102] 0
def aFc (c : ℕ) : MData := foD [c] [1, 102, 1] 0
def bFc (c : ℕ) : MData := foD [c] [1, 102, 2] 0
def k2FAt (c : ℕ) : Comp mkeys [] () MTy :=
  .let_ [1, 102, 2] (bFc c) (.run (codeFAt c)) (.ret (tuple [sym "Pair", aFc c, bFc c]))
def frameAFAt (c : ℕ) : Frame mkeys [] () MTy := .bindTo [1, 102, 1] (aFc c) (k2FAt c)
def aFIn (c n : ℕ) : MData := foD [n, c] [1, 102, 1] 0
def bFIn (c m : ℕ) : MData := foD [m, c] [1, 102, 2] 0
def frameBFAt (c n : ℕ) : Frame mkeys [] () MTy :=
  .bindTo [1, 102, 2] (bFc c) (.ret (tuple [sym "Pair", aFIn c n, bFc c]))
def callFIn (H : List (Constraint mkeys [] ())) (x : MData) (c : ℕ) : List (Constraint mkeys [] ()) :=
  H ++ [(tuple [sym "use", sym "Fresh", codeFAt c], useOf x)]
def colorStoreF (H : List (Constraint mkeys [] ())) (x : MData) (c : ℕ) : List (Constraint mkeys [] ()) :=
  callFIn H x c ++ [(color, color)]
/-- By value, called at scope `k`. -/
def codeVAt (k : ℕ) : MData := foD [k] [103] 0
def callVIn (k : ℕ) : List (Constraint mkeys [] ()) :=
  [] ++ [(tuple [sym "use", sym "Value", codeVAt k], call "Value")]
def valueRest : Comp mkeys [] () MTy :=
  .let_ [1, 103, 1] aV (.ret vV) (.let_ [1, 103, 2] bV (.ret vV) (.ret (tuple [sym "Pair", aV, bV])))
def frameVAt (k : ℕ) : Frame mkeys [] () MTy :=
  .bindTo [1, 103, 0] (foD [k] [1, 103, 0] 0) (valueRest.inst (copyAt mkeys k))

def vIn (k n : ℕ) : MData := foD [n, k] [1, 103, 0] 0
def aVc (k : ℕ) : MData := foD [k] [1, 103, 1] 0
def bVc (k : ℕ) : MData := foD [k] [1, 103, 2] 0
def aVIn (k n : ℕ) : MData := foD [n, k] [1, 103, 1] 0
def bVIn (k m : ℕ) : MData := foD [m, k] [1, 103, 2] 0
def restV2 (k n : ℕ) : Comp mkeys [] () MTy :=
  .let_ [1, 103, 2] (bVc k) (.ret (vIn k n)) (.ret (tuple [sym "Pair", aVc k, bVc k]))
def restV1 (k n : ℕ) : Comp mkeys [] () MTy := .let_ [1, 103, 1] (aVc k) (.ret (vIn k n)) (restV2 k n)
def restV3 (k n n' : ℕ) : Comp mkeys [] () MTy :=
  .let_ [1, 103, 2] (bVc k) (.ret (vIn k n)) (.ret (tuple [sym "Pair", aVIn k n', bVc k]))
def frameVB (k n' : ℕ) : Frame mkeys [] () MTy :=
  .bindTo [1, 103, 2] (bVc k) (.ret (tuple [sym "Pair", aVIn k n', bVc k]))
def colorStoreV (k : ℕ) : List (Constraint mkeys [] ()) := callVIn k ++ [(color, color)]
/-- The answers of sharing, and of resampling after a first choice of `v`. -/
def shareBag : Multiset (Set MClosed) := {pairAnswer 1 1} + {pairAnswer 2 2}
def freshHalf (v : Int) : Multiset (Set MClosed) := {pairAnswer v 1} + {pairAnswer v 2}
def freshBag : Multiset (Set MClosed) := freshHalf 1 + freshHalf 2

/-! ### Live, dead, principal -/

theorem bagAt_shareOf (body : Comp mkeys [] () MTy) (n : ℕ) (K : List (Constraint mkeys [] ())) (t : MData)
    (fs ps) : (((Pat body).equations.map (cb n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K t fs ps shareE ::ₘ (cb n K t fs ps (colorAt body) ::ₘ cb n K t fs ps freshE ::ₘ
        cb n K t fs ps valueE ::ₘ 0) := by
  have listed : (((Pat body).equations.map (cb n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K t fs ps (colorAt body) ::ₘ cb n K t fs ps shareE ::ₘ cb n K t fs ps freshE ::ₘ
        cb n K t fs ps valueE ::ₘ 0 := rfl
  rw [listed]
  exact Multiset.cons_swap _ _ _

theorem bagAt_freshOf (body : Comp mkeys [] () MTy) (n : ℕ) (K : List (Constraint mkeys [] ())) (t : MData)
    (fs ps) : (((Pat body).equations.map (cb n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K t fs ps freshE ::ₘ (cb n K t fs ps (colorAt body) ::ₘ cb n K t fs ps shareE ::ₘ
        cb n K t fs ps valueE ::ₘ 0) := by
  have listed : (((Pat body).equations.map (cb n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K t fs ps (colorAt body) ::ₘ cb n K t fs ps shareE ::ₘ cb n K t fs ps freshE ::ₘ
        cb n K t fs ps valueE ::ₘ 0 := rfl
  rw [listed, Multiset.cons_swap (cb n K t fs ps shareE), Multiset.cons_swap _ (cb n K t fs ps freshE)]

variable {H : List (Constraint mkeys [] ())} {x : MData}

/-- A call whose bound mode is another mode is dead. -/
theorem dead_of_bound {K : List (Constraint mkeys [] ())} {m m' : String} {x y z : MData}
    (bound : (x, sym m') ∈ K) (member : (tuple [sym "use", sym m, y], tuple [sym "use", x, z]) ∈ K)
    (different : m ≠ m') : ¬ Solvable K := by
  rintro ⟨X, target, σ, solved⟩
  have same : tupleAt [instantiate σ (sym "use"), instantiate σ (sym m), instantiate σ y] =
      tupleAt [instantiate σ (sym "use"), instantiate σ x, instantiate σ z] := solved _ member
  have named : instantiate σ x = instantiate σ (sym m') := solved _ bound
  have modes := (tuple3_inj same).2.1
  rw [named] at modes
  change (Term.op (Sum.inl (MOp.sym m)) .nil : Term (signature MSig target) [] ()) =
    Term.op (Sum.inl (MOp.sym m')) .nil at modes
  cases modes
  exact different rfl

theorem deadShareCallIn {body : Comp mkeys [] () MTy} (arg : ModeArg "Share" H x) (k : ℕ) :
    ∀ b ∈ (cb k H (useOf x) [] [] (colorAt body) ::ₘ cb k H (useOf x) [] [] freshE ::ₘ
      cb k H (useOf x) [] [] valueE ::ₘ 0 : Multiset (Branch mkeys [] () MTy)), ¬ Solvable b.store := by
  intro b member
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_color_of_use (t := sym "use") (x := x) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · cases arg with
    | written =>
        exact dead_of_mode (m := "Fresh") (m' := "Share") (x := foD [k] [102] 0) (y := color)
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
    | bound j =>
        exact dead_of_bound (m := "Fresh") (m' := "Share") (y := foD [k] [102] 0) (z := color)
          (List.mem_append_left _ (List.mem_singleton_self _))
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · cases arg with
    | written =>
        exact dead_of_mode (m := "Value") (m' := "Share") (x := foD [k] [103] 0) (y := color)
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
    | bound j =>
        exact dead_of_bound (m := "Value") (m' := "Share") (y := foD [k] [103] 0) (z := color)
          (List.mem_append_left _ (List.mem_singleton_self _))
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

theorem deadFreshCallIn {body : Comp mkeys [] () MTy} (arg : ModeArg "Fresh" H x) (c : ℕ) :
    ∀ b ∈ (cb c H (useOf x) [] [] (colorAt body) ::ₘ cb c H (useOf x) [] [] shareE ::ₘ
      cb c H (useOf x) [] [] valueE ::ₘ 0 : Multiset (Branch mkeys [] () MTy)), ¬ Solvable b.store := by
  intro b member
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_color_of_use (t := sym "use") (x := x) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · cases arg with
    | written =>
        exact dead_of_mode (m := "Share") (m' := "Fresh") (x := foD [c] [101] 0) (y := color)
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
    | bound j =>
        exact dead_of_bound (m := "Share") (m' := "Fresh") (y := foD [c] [101] 0) (z := color)
          (List.mem_append_left _ (List.mem_singleton_self _))
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · cases arg with
    | written =>
        exact dead_of_mode (m := "Value") (m' := "Fresh") (x := foD [c] [103] 0) (y := color)
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
    | bound j =>
        exact dead_of_bound (m := "Value") (m' := "Fresh") (y := foD [c] [103] 0) (z := color)
          (List.mem_append_left _ (List.mem_singleton_self _))
          (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

theorem bagAt_valueOf (body : Comp mkeys [] () MTy) (n : ℕ) (K : List (Constraint mkeys [] ())) (t : MData)
    (fs ps) : (((Pat body).equations.map (cb n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K t fs ps valueE ::ₘ (cb n K t fs ps (colorAt body) ::ₘ cb n K t fs ps shareE ::ₘ
        cb n K t fs ps freshE ::ₘ 0) := by
  have listed : (((Pat body).equations.map (cb n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
      cb n K t fs ps (colorAt body) ::ₘ cb n K t fs ps shareE ::ₘ cb n K t fs ps freshE ::ₘ
        cb n K t fs ps valueE ::ₘ 0 := rfl
  rw [listed, Multiset.cons_swap (cb n K t fs ps freshE) (cb n K t fs ps valueE),
    Multiset.cons_swap (cb n K t fs ps shareE) (cb n K t fs ps valueE),
    Multiset.cons_swap (cb n K t fs ps (colorAt body)) (cb n K t fs ps valueE)]

theorem deadValueCall (body : Comp mkeys [] () MTy) (k : ℕ) :
    ∀ b ∈ (cb k [] (call "Value") [] [] (colorAt body) ::ₘ cb k [] (call "Value") [] [] shareE ::ₘ
      cb k [] (call "Value") [] [] freshE ::ₘ 0 : Multiset (Branch mkeys [] () MTy)), ¬ Solvable b.store := by
  intro b member
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact dead_color_of_use (t := sym "use") (x := sym "Value") (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_of_mode (m := "Share") (m' := "Value") (x := foD [k] [101] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · exact dead_of_mode (m := "Fresh") (m' := "Value") (x := foD [k] [102] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

/-- Every solution of a call reads its held code as `(color)`. -/
theorem held_entails {K : List (Constraint mkeys [] ())} {mode : String} {sc site : List ℕ} {y : MData}
    {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (member : (tuple [sym "use", sym mode, foD sc site 0], useOf y) ∈ K) (solved : Models σ K) :
    σ (fo sc site 0) = instantiate σ color := by
  have first : instantiate σ (tuple [sym "use", sym mode, foD sc site 0]) = instantiate σ (useOf y) :=
    solved _ member
  have triple : tupleAt [instantiate σ (sym "use"), instantiate σ (sym mode), σ (fo sc site 0)] =
      tupleAt [instantiate σ (sym "use"), instantiate σ y, instantiate σ color] := by
    rw [← instantiate_foD σ sc site 0]
    exact first
  exact (tuple3_inj triple).2.2

theorem code_of_call {K : List (Constraint mkeys [] ())} {mode : String} {sc site : List ℕ} {y : MData}
    {θ : Assignment (fam mkeys) (fam mkeys)}
    (member : (tuple [sym "use", sym mode, foD sc site 0], useOf y) ∈ K) (solved : Models θ K) :
    instantiate θ (foD sc site 0) = color := by
  rw [instantiate_foD]
  exact held_entails θ member solved

/-- A solution reading the held code as `(color)` and the mode as `mode` solves the call. -/
theorem call_solvedAt {mode : String} {sc site : List ℕ} {y : MData} {θ : Assignment (fam mkeys) (fam mkeys)}
    (code : θ (fo sc site 0) = color) (named : instantiate θ y = instantiate θ (sym mode)) :
    instantiate θ (tuple [sym "use", sym mode, foD sc site 0]) = instantiate θ (useOf y) := by
  have held : instantiate θ (foD sc site 0) = instantiate θ color := by
    rw [instantiate_foD, code]
    rfl
  show tupleAt [instantiate θ (sym "use"), instantiate θ (sym mode), instantiate θ (foD sc site 0)] =
    tupleAt [instantiate θ (sym "use"), instantiate θ y, instantiate θ color]
  rw [held, named]

/-- **The call has a principal solution**, for both ways the mode reaches it. -/
theorem principal_callIn {mode : String} {site : List ℕ} (fresh : site ≠ [7]) (arg : ModeArg mode H x)
    (k : ℕ) : ∃ θ, Principal (H ++ [(tuple [sym "use", sym mode, foD [k] site 0], useOf x)]) θ := by
  cases arg with
  | written =>
      refine ⟨bindNames [(([k], site, 0), color)], principal_bindNames ?_ ?_⟩
      · intro e member
        simp only [List.nil_append, List.mem_singleton] at member
        subst member
        exact call_solvedAt (by simp [bindNames, List.lookup]) rfl
      · intro entry member X target σ models
        simp only [List.mem_singleton] at member
        subst member
        exact held_entails σ (List.mem_append_right _ (List.mem_singleton_self _)) models
  | bound j =>
      have different : (([j], [7], 0) : List ℕ × List ℕ × ℕ) ≠ ([k], site, 0) := by
        intro same
        simp only [Prod.mk.injEq] at same
        exact fresh same.2.1.symm
      have code : bindNames [(([k], site, 0), color), (([j], [7], 0), sym mode)] (fo [k] site 0) = color := by
        simp [bindNames, List.lookup]
      have named : bindNames [(([k], site, 0), color), (([j], [7], 0), sym mode)] (fo [j] [7] 0) =
          sym mode := by
        simp [bindNames, List.lookup, beq_eq_false_iff_ne.mpr different]
      refine ⟨bindNames [(([k], site, 0), color), (([j], [7], 0), sym mode)], principal_bindNames ?_ ?_⟩
      · intro e member
        simp only [List.nil_append, List.mem_append, List.mem_singleton] at member
        rcases member with rfl | rfl
        · show instantiate _ (mAt j) = instantiate _ (sym mode)
          rw [mAt, instantiate_foD, named]
          rfl
        · refine call_solvedAt code ?_
          rw [mAt, instantiate_foD, named]
          rfl
      · intro entry member X target σ models
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact held_entails σ (List.mem_append_right _ (List.mem_singleton_self _)) models
        · exact (instantiate_foD σ [j] [7] 0).symm.trans
            (models (mAt j, sym mode) (List.mem_append_left _ (List.mem_singleton_self _)))

theorem shareBag_eq :
    shareBag = {{ctuple [csym "Pair", cnum 2, cnum 2]}, {ctuple [csym "Pair", cnum 1, cnum 1]}} := by
  rw [shareBag, Multiset.singleton_add]
  exact Multiset.cons_swap _ _ _

theorem freshBag_eq : freshBag = {{ctuple [csym "Pair", cnum 1, cnum 1]}, {ctuple [csym "Pair", cnum 1, cnum 2]},
      {ctuple [csym "Pair", cnum 2, cnum 1]}, {ctuple [csym "Pair", cnum 2, cnum 2]}} := by
  simp only [freshBag, freshHalf, Multiset.singleton_add, Multiset.cons_add]
  rfl

theorem sixBag_eq : freshBag + shareBag = {{ctuple [csym "Pair", cnum 2, cnum 2]},
      {ctuple [csym "Pair", cnum 1, cnum 1]}, {ctuple [csym "Pair", cnum 1, cnum 1]},
      {ctuple [csym "Pair", cnum 1, cnum 2]}, {ctuple [csym "Pair", cnum 2, cnum 1]},
      {ctuple [csym "Pair", cnum 2, cnum 2]}} := by
  rw [add_comm]
  simp only [shareBag, freshBag, freshHalf, Multiset.singleton_add, Multiset.cons_add]
  exact Multiset.cons_swap _ _ _

/-- The mode evaluated once, by a `let`, before one call of `use`. -/
def startLet : Config mkeys [] () MTy := Config.initial sp letQuery

/-! ## Stopped versus absent, and the unused operand -/

section Inversion4

variable {D' : Discipline MSig [] ()} {Q' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
  {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () D'.Ty)}
  {ps : List (MData × Comp mkeys [] () D'.Ty)} {bs : Multiset (Branch mkeys [] () D'.Ty)}

theorem fail_inv (moved : Move D' Q' supply' w ⟨K, .eval .fail, fs, ps⟩ w' bs) : w' = w ∧ bs = 0 := by
  cases moved; exact ⟨rfl, rfl⟩

theorem unmatched_inv {t : MData} (moved : Move D' Q' supply' w ⟨K, .eval (.apply t), fs, ps⟩ w' bs)
    (none : ∀ e ∈ Q'.equations, ¬ Solvable (K ++ [(instantiate (copyAt mkeys w.scope) e.lhs, t)])) :
    w' = w ∧ bs = {⟨K, .value t, fs, ps⟩} := by
  cases moved with
  | apply _ _ _ _ matched =>
      obtain ⟨e, member, live⟩ := matched
      exact absurd live (none e member)
  | unmatched => exact ⟨rfl, rfl⟩

end Inversion4

/-- The call with a mode no equation knows, read back as data. -/
def otherAnswer : Set MClosed := {ctuple [csym "use", csym "Other", ctuple [csym "color"]]}

/-- No equation of `use` knows the mode `Other`, whatever `(color)` is. -/
theorem other_unmatched (body : Comp mkeys [] () MTy) (n : ℕ) :
    ∀ e ∈ (Pat body).equations, ¬ Solvable ([] ++ [(instantiate (copyAt mkeys n) e.lhs, call "Other")]) := by
  intro e member
  simp only [Pat, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact dead_color_of_use (t := sym "use") (x := sym "Other") (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _))
  · exact dead_of_mode (m := "Share") (m' := "Other") (x := foD [n] [101] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · exact dead_of_mode (m := "Fresh") (m' := "Other") (x := foD [n] [102] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · exact dead_of_mode (m := "Value") (m' := "Other") (x := foD [n] [103] 0) (y := color)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

inductive OtherPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | o0 : OtherPos ⟨[], .eval (.apply (call "Other")), [], []⟩ {otherAnswer} 1
  | o1 : OtherPos ⟨[], .value (call "Other"), [], []⟩ {otherAnswer} 0

/-- The positions of a call no equation knows, for any revision of `(color)`. -/
def otherSystem (body : Comp mkeys [] () MTy) : PredictionSystem D (Pat body) supply answers :=
  PredictionSystem.ofAnswers OtherPos
    (fun pos => by cases pos <;> exact live_nil)
    (fun pos moved => by
        cases pos with
        | o0 =>
            obtain ⟨-, rfl⟩ := unmatched_inv moved (other_unmatched body _)
            refine ⟨_, 0, _, ?_, Futures.single .o1, by simp, by simp⟩
            exact (add_zero _).symm
        | o1 => exact (finished_inv moved).elim)
    (fun pos unfinished w => by
        cases pos with
        | o0 => exact ⟨_, _, .unmatched _ _ _ _ _ (other_unmatched body w.scope)⟩
        | o1 => exact (unfinished ⟨rfl, _, rfl⟩).elim)
    (fun pos finished => by
        obtain ⟨frames, t, focus⟩ := finished
        cases pos with
        | o0 => simp_all
        | o1 =>
            have determined : Determines ([] : List (Constraint mkeys [] ())) (call "Other")
                (ctuple [csym "use", csym "Other", ctuple [csym "color"]]) :=
              ⟨live_nil, fun _ _ _ => rfl⟩
            rw [answer_of_determines rfl determined]
            rfl)

/-- **An absent equation, an unused operand**: a call of `use` with a mode no equation knows answers
itself, as data, whatever `(color)` is revised to; its operand is never run. -/
theorem absent_outcomes (body : Comp mkeys [] () MTy) :
    SharedWorld.Outcomes D (Pat body) supply (start "Other") = {{otherAnswer}} :=
  (otherSystem body).answer_outcomes ((otherSystem body).predicts_answers .o0)

/-! ## State effects: writes to a space -/

/-- The address of the space the revised `(color)` writes to. -/
def seenAddr : MClosed := csym "seen"
def spSeen : MData := Rigid.includeTerm (fam mkeys) seenAddr

/-- **The writes observed**: the rows at the address `seen`. -/
def writes (w : World mkeys [] ()) : ℕ := Multiset.card (w.spaces seenAddr)

/-- `(color)` revised to write the row `tick` and return `1`. -/
def addBody : Comp mkeys [] () MTy := .add spSeen (sym "tick") (.ret (num 1))

theorem address_of_ground {K : List (Constraint mkeys [] ())} {g h : MClosed}
    (addressed : Determines K (Rigid.includeTerm (fam mkeys) g) h) : h = g := by
  obtain ⟨⟨X, target, σ, solved⟩, reads⟩ := addressed
  have same := reads target σ solved
  rw [Rigid.instantiate_include] at same
  exact (Rigid.include_injective target _ _ same).symm

theorem seen_determined {K : List (Constraint mkeys [] ())} (live : Solvable K) :
    Determines K spSeen seenAddr :=
  ⟨live, fun _ σ _ => Rigid.instantiate_include σ seenAddr⟩

section Inversion5

variable {D' : Discipline MSig [] ()} {Q' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
  {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () D'.Ty)}
  {ps : List (MData × Comp mkeys [] () D'.Ty)} {bs : Multiset (Branch mkeys [] () D'.Ty)}

theorem add_inv {sp t : MData} {k : Comp mkeys [] () D'.Ty}
    (moved : Move D' Q' supply' w ⟨K, .eval (.add sp t k), fs, ps⟩ w' bs) :
    ∃ h, Determines K sp h ∧ w' = ⟨w.scope, w.handles, setSpace w.spaces h (w.spaces h + {⟨t, K⟩})⟩ ∧
      bs = {⟨K, .eval k, fs, ps⟩} := by
  cases moved
  rename_i h addressed
  exact ⟨h, addressed, rfl, rfl⟩

end Inversion5

/-- A write to `seen` adds one row there. -/
theorem writes_add {w : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {h : MClosed}
    (addressed : Determines K spSeen h) (t : MData) :
    writes ⟨w.scope, w.handles, setSpace w.spaces h (w.spaces h + {⟨t, K⟩})⟩ = writes w + 1 := by
  obtain rfl := address_of_ground addressed
  simp [writes, setSpace_same]

theorem writes_initial : writes ⟨0, 0, sp⟩ = 0 := rfl

/-- What the runs answer and write. -/
abbrev EffectOutcomes (Q : Program mkeys [] () MTy) (C₀ : Config mkeys [] () MTy) :
    Set (Multiset (Set MClosed) × ℕ) :=
  CountOutcomes D Q supply writes C₀

/-! ## Every finite bag of values as the operand -/

/-- Closed values as data. -/
def incl (g : MClosed) : MData := Rigid.includeTerm (fam mkeys) g

/-- **The operand `(superpose v₁ … vₙ)`**, returning each value once; the empty result for `n = 0`. -/
def bagBody : List MClosed → Comp mkeys [] () MTy
  | [] => .fail
  | [g] => .ret (incl g)
  | g :: h :: rest => .choice (.ret (incl g)) (bagBody (h :: rest))

theorem twoBody_eq : twoBody = bagBody [cnum 1, cnum 2] := rfl

/-- The answer `(Pair g h)`. -/
def pairOf (g h : MClosed) : Set MClosed := {ctuple [csym "Pair", g, h]}

theorem pairAnswer_eq (v w : Int) : pairAnswer v w = pairOf (cnum v) (cnum w) := rfl

/-- **The diagonal of a bag**: `(Pair g g)` for each value `g`. -/
def diagBag : List MClosed → Multiset (Set MClosed)
  | [] => 0
  | g :: rest => {pairOf g g} + diagBag rest

/-- The pairs with first component `g`, one for each value of the bag. -/
def rowBag (g : MClosed) : List MClosed → Multiset (Set MClosed)
  | [] => 0
  | h :: rest => {pairOf g h} + rowBag g rest

/-- **The square of a bag**: `(Pair g h)` for each pair of values. -/
def prodBag (vs : List MClosed) : List MClosed → Multiset (Set MClosed)
  | [] => 0
  | g :: rest => rowBag g vs + prodBag vs rest

/-- Sharing at scopes, with the value `g` in its cell. -/
def cellStoreG (H : List (Constraint mkeys [] ())) (x : MData) (k d : ℕ) (g : MClosed) :
    List (Constraint mkeys [] ()) :=
  colorStoreS H x k ++ [(cellAt k d, incl g)]
def aStoreG (H : List (Constraint mkeys [] ())) (x : MData) (k d : ℕ) (g : MClosed) (n : ℕ) :
    List (Constraint mkeys [] ()) :=
  cellStoreG H x k d g ++ [(aSIn k n, incl g)]
def bStoreG (H : List (Constraint mkeys [] ())) (x : MData) (k d : ℕ) (g : MClosed) (n m : ℕ) :
    List (Constraint mkeys [] ()) :=
  aStoreG H x k d g n ++ [(bSIn k m, cellAt k d)]

/-- Resampling at scopes, with the first value `g` and the second `h`. -/
def firstStoreG (H : List (Constraint mkeys [] ())) (x : MData) (c : ℕ) (g : MClosed) (n : ℕ) :
    List (Constraint mkeys [] ()) :=
  colorStoreF H x c ++ [(aFIn c n, incl g)]
def secondColorG (H : List (Constraint mkeys [] ())) (x : MData) (c : ℕ) (g : MClosed) (n : ℕ) :
    List (Constraint mkeys [] ()) :=
  firstStoreG H x c g n ++ [(color, color)]
def lastStoreG (H : List (Constraint mkeys [] ())) (x : MData) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed)
    (m : ℕ) : List (Constraint mkeys [] ()) :=
  secondColorG H x c g n ++ [(bFIn c m, incl h)]

/-- By value at scopes, with the value `g`. -/
def vStoreG (k : ℕ) (g : MClosed) (n : ℕ) : List (Constraint mkeys [] ()) := colorStoreV k ++ [(vIn k n, incl g)]
def vaStoreG (k : ℕ) (g : MClosed) (n n' : ℕ) : List (Constraint mkeys [] ()) :=
  vStoreG k g n ++ [(aVIn k n', vIn k n)]
def vbStoreG (k : ℕ) (g : MClosed) (n n' m : ℕ) : List (Constraint mkeys [] ()) :=
  vaStoreG k g n n' ++ [(bVIn k m, vIn k n)]

/-- A solution for the alternatives holding the value `g`, by site. -/
def closeSiteG (g : MClosed) : Assignment (fam mkeys) noNames := fun x =>
  Rigid.includeTerm noNames (match x with
    | ⟨_, ⟨[101], _, ([], ())⟩⟩ => ctuple [csym "color"]
    | ⟨_, ⟨[103], _, ([], ())⟩⟩ => ctuple [csym "color"]
    | ⟨_, ⟨[1, 101, 0], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[1, 101, 1], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[1, 101, 2], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[1, 103, 0], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[1, 103, 1], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[1, 103, 2], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[7], _, ([], ())⟩⟩ => csym "Share"
    | ⟨_, ⟨_, _, ([], ())⟩⟩ => csym "a"
    | ⟨_, ⟨_, _, (_, _)⟩⟩ => rename (Γ := []) (fun _ impossible => nomatch impossible) (csym "a"))

/-- A solution for an alternative holding `g` and then `h`, by site. -/
def closeSiteFG (g h : MClosed) : Assignment (fam mkeys) noNames := fun x =>
  Rigid.includeTerm noNames (match x with
    | ⟨_, ⟨[102], _, ([], ())⟩⟩ => ctuple [csym "color"]
    | ⟨_, ⟨[1, 102, 1], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[1, 102, 2], _, ([], ())⟩⟩ => h
    | ⟨_, ⟨[7], _, ([], ())⟩⟩ => csym "Fresh"
    | ⟨_, ⟨_, _, ([], ())⟩⟩ => csym "a"
    | ⟨_, ⟨_, _, (_, _)⟩⟩ => rename (Γ := []) (fun _ impossible => nomatch impossible) (csym "a"))

/-- **The positions of the selector for the operand `(superpose v₁ … vₙ)`**, at all scopes and for
both ways the mode reaches the call: each alternative's position predicts its answers. While the
operand runs, an alternative evaluating `(superpose)` of a suffix `vs'` of the values predicts the
answers of each of them. -/
inductive BPos (vs : List MClosed) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | both : BPos vs ⟨[], .eval query6, [], []⟩ (prodBag vs vs + diagBag vs) (4 * vs.length + 13)
  | l0 : BPos vs ⟨[], .eval letQuery, [], []⟩ (diagBag vs + prodBag vs vs) (6 * vs.length + 21)
  | l1 : BPos vs ⟨[], .eval modeChoice, [modeFrame], []⟩ (diagBag vs + prodBag vs vs) (6 * vs.length + 20)
  | ls2 : BPos vs ⟨[], .eval (.ret (sym "Share")), [modeFrame], []⟩ (diagBag vs) (2 * vs.length + 14)
  | lf2 : BPos vs ⟨[], .eval (.ret (sym "Fresh")), [modeFrame], []⟩ (prodBag vs vs) (4 * vs.length + 13)
  | ls3 : BPos vs ⟨[], .value (sym "Share"), [modeFrame], []⟩ (diagBag vs) (2 * vs.length + 13)
  | lf3 : BPos vs ⟨[], .value (sym "Fresh"), [modeFrame], []⟩ (prodBag vs vs) (4 * vs.length + 12)
  | s0 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) :
      BPos vs ⟨H, .eval (.apply (useOf x)), [], []⟩ (diagBag vs) (2 * vs.length + 12)
  | s1 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k : ℕ) :
      BPos vs (cb k H (useOf x) [] [] shareE) (diagBag vs) (2 * vs.length + 11)
  | s2 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      BPos vs ⟨callSIn H x k, .eval (restAt k d), [], pendAt k d⟩ (diagBag vs) (2 * vs.length + 10)
  | s3 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      BPos vs ⟨callSIn H x k, .eval (.force (cellAt k d)), [frameAt k d], pendAt k d⟩ (diagBag vs)
        (2 * vs.length + 9)
  | s4 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      BPos vs ⟨callSIn H x k, .eval (.run (codeSAt k)), memoAt k d, []⟩ (diagBag vs) (2 * vs.length + 8)
  | s5 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      BPos vs ⟨callSIn H x k, .eval (.apply color), memoAt k d, []⟩ (diagBag vs) (2 * vs.length + 7)
  | sOp {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (ws : List MClosed) :
      BPos vs ⟨colorStoreS H x k, .eval (bagBody ws), memoAt k d, []⟩ (diagBag ws) (2 * ws.length + 6)
  | s7 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) :
      BPos vs ⟨colorStoreS H x k, .eval (.ret (incl g)), memoAt k d, []⟩ {pairOf g g} 7
  | s8 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) :
      BPos vs ⟨colorStoreS H x k, .value (incl g), memoAt k d, []⟩ {pairOf g g} 6
  | s9 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) :
      BPos vs ⟨cellStoreG H x k d g, .value (incl g), [frameAt k d], []⟩ {pairOf g g} 5
  | s10 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n : ℕ) : BPos vs ⟨aStoreG H x k d g n,
      .eval (.let_ [1, 101, 2] (bS0At k) (.force (cellAt k d)) (.ret (tuple [sym "Pair", aSIn k n, bS0At k]))),
      [], []⟩ {pairOf g g} 4
  | s11 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n : ℕ) :
      BPos vs ⟨aStoreG H x k d g n, .eval (.force (cellAt k d)), [frameBSAt k n], []⟩ {pairOf g g} 3
  | s12 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n : ℕ) :
      BPos vs ⟨aStoreG H x k d g n, .value (cellAt k d), [frameBSAt k n], []⟩ {pairOf g g} 2
  | s13 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n m : ℕ) : BPos vs ⟨bStoreG H x k d g n m,
      .eval (.ret (tuple [sym "Pair", aSIn k n, bSIn k m])), [], []⟩ {pairOf g g} 1
  | s14 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n m : ℕ) : BPos vs ⟨bStoreG H x k d g n m,
      .value (tuple [sym "Pair", aSIn k n, bSIn k m]), [], []⟩ {pairOf g g} 0
  | f0 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) :
      BPos vs ⟨H, .eval (.apply (useOf x)), [], []⟩ (prodBag vs vs) (4 * vs.length + 11)
  | f1 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) :
      BPos vs (cb c H (useOf x) [] [] freshE) (prodBag vs vs) (4 * vs.length + 10)
  | f2 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) :
      BPos vs ⟨callFIn H x c, .eval (.run (codeFAt c)), [frameAFAt c], []⟩ (prodBag vs vs) (4 * vs.length + 9)
  | f3 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) :
      BPos vs ⟨callFIn H x c, .eval (.apply color), [frameAFAt c], []⟩ (prodBag vs vs) (4 * vs.length + 8)
  | fOp {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (ws : List MClosed) :
      BPos vs ⟨colorStoreF H x c, .eval (bagBody ws), [frameAFAt c], []⟩ (prodBag vs ws)
        (2 * ws.length + 2 * vs.length + 7)
  | f5 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) :
      BPos vs ⟨colorStoreF H x c, .eval (.ret (incl g)), [frameAFAt c], []⟩ (rowBag g vs) (2 * vs.length + 8)
  | f6 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) :
      BPos vs ⟨colorStoreF H x c, .value (incl g), [frameAFAt c], []⟩ (rowBag g vs) (2 * vs.length + 7)
  | f7 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) : BPos vs ⟨firstStoreG H x c g n,
      .eval (.let_ [1, 102, 2] (bFc c) (.run (codeFAt c)) (.ret (tuple [sym "Pair", aFIn c n, bFc c]))), [], []⟩
      (rowBag g vs) (2 * vs.length + 6)
  | f8 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
      BPos vs ⟨firstStoreG H x c g n, .eval (.run (codeFAt c)), [frameBFAt c n], []⟩ (rowBag g vs)
        (2 * vs.length + 5)
  | f9 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
      BPos vs ⟨firstStoreG H x c g n, .eval (.apply color), [frameBFAt c n], []⟩ (rowBag g vs)
        (2 * vs.length + 4)
  | fOp2 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (ws : List MClosed) :
      BPos vs ⟨secondColorG H x c g n, .eval (bagBody ws), [frameBFAt c n], []⟩ (rowBag g ws) (2 * ws.length + 2)
  | f11 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) :
      BPos vs ⟨secondColorG H x c g n, .eval (.ret (incl h)), [frameBFAt c n], []⟩ {pairOf g h} 3
  | f12 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) :
      BPos vs ⟨secondColorG H x c g n, .value (incl h), [frameBFAt c n], []⟩ {pairOf g h} 2
  | f13 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) (m : ℕ) :
      BPos vs ⟨lastStoreG H x c g n h m, .eval (.ret (tuple [sym "Pair", aFIn c n, bFIn c m])), [], []⟩
        {pairOf g h} 1
  | f14 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) (m : ℕ) :
      BPos vs ⟨lastStoreG H x c g n h m, .value (tuple [sym "Pair", aFIn c n, bFIn c m]), [], []⟩
        {pairOf g h} 0
  | v0 : BPos vs ⟨[], .eval (.apply (call "Value")), [], []⟩ (diagBag vs) (2 * vs.length + 12)
  | v1 (k : ℕ) : BPos vs (cb k [] (call "Value") [] [] valueE) (diagBag vs) (2 * vs.length + 11)
  | v2 (k : ℕ) : BPos vs ⟨callVIn k, .eval (.run (codeVAt k)), [frameVAt k], []⟩ (diagBag vs) (2 * vs.length + 10)
  | v3 (k : ℕ) : BPos vs ⟨callVIn k, .eval (.apply color), [frameVAt k], []⟩ (diagBag vs) (2 * vs.length + 9)
  | vOp (k : ℕ) (ws : List MClosed) :
      BPos vs ⟨colorStoreV k, .eval (bagBody ws), [frameVAt k], []⟩ (diagBag ws) (2 * ws.length + 8)
  | v5 (k : ℕ) (g : MClosed) : BPos vs ⟨colorStoreV k, .eval (.ret (incl g)), [frameVAt k], []⟩ {pairOf g g} 9
  | v6 (k : ℕ) (g : MClosed) : BPos vs ⟨colorStoreV k, .value (incl g), [frameVAt k], []⟩ {pairOf g g} 8
  | v7 (k : ℕ) (g : MClosed) (n : ℕ) : BPos vs ⟨vStoreG k g n, .eval (restV1 k n), [], []⟩ {pairOf g g} 7
  | v8 (k : ℕ) (g : MClosed) (n : ℕ) : BPos vs ⟨vStoreG k g n, .eval (.ret (vIn k n)),
      [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], []⟩ {pairOf g g} 6
  | v9 (k : ℕ) (g : MClosed) (n : ℕ) : BPos vs ⟨vStoreG k g n, .value (vIn k n),
      [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], []⟩ {pairOf g g} 5
  | v10 (k : ℕ) (g : MClosed) (n n' : ℕ) :
      BPos vs ⟨vaStoreG k g n n', .eval (restV3 k n n'), [], []⟩ {pairOf g g} 4
  | v11 (k : ℕ) (g : MClosed) (n n' : ℕ) :
      BPos vs ⟨vaStoreG k g n n', .eval (.ret (vIn k n)), [frameVB k n'], []⟩ {pairOf g g} 3
  | v12 (k : ℕ) (g : MClosed) (n n' : ℕ) :
      BPos vs ⟨vaStoreG k g n n', .value (vIn k n), [frameVB k n'], []⟩ {pairOf g g} 2
  | v13 (k : ℕ) (g : MClosed) (n n' m : ℕ) : BPos vs ⟨vbStoreG k g n n' m,
      .eval (.ret (tuple [sym "Pair", aVIn k n', bVIn k m])), [], []⟩ {pairOf g g} 1
  | v14 (k : ℕ) (g : MClosed) (n n' m : ℕ) : BPos vs ⟨vbStoreG k g n n' m,
      .value (tuple [sym "Pair", aVIn k n', bVIn k m]), [], []⟩ {pairOf g g} 0

theorem live_shareFinalG (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n m : ℕ) :
    Solvable (bStoreG H x k d g n m) := by
  refine ⟨Empty, noNames, closeSiteG g, fun e member => ?_⟩
  cases arg <;>
    simp only [bStoreG, aStoreG, cellStoreG, colorStoreS, callSIn, List.nil_append, List.mem_append,
      List.mem_singleton, or_assoc] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only; rw [incl, Rigid.instantiate_include]; simp only [cellAt, aSIn, instantiate_foD]; rfl)

theorem live_freshFinalG (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) (m : ℕ) :
    Solvable (lastStoreG H x c g n h m) := by
  refine ⟨Empty, noNames, closeSiteFG g h, fun e member => ?_⟩
  cases arg <;>
    simp only [lastStoreG, secondColorG, firstStoreG, colorStoreF, callFIn, List.nil_append,
      List.mem_append, List.mem_singleton, or_assoc] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only; rw [incl, Rigid.instantiate_include]; simp only [aFIn, bFIn, instantiate_foD]; rfl)

theorem live_valueFinalG (k : ℕ) (g : MClosed) (n n' m : ℕ) : Solvable (vbStoreG k g n n' m) := by
  refine ⟨Empty, noNames, closeSiteG g, fun e member => ?_⟩
  simp only [vbStoreG, vaStoreG, vStoreG, colorStoreV, callVIn, List.nil_append, List.mem_append,
    List.mem_singleton, or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only; rw [incl, Rigid.instantiate_include]; simp only [vIn, instantiate_foD]; rfl)

theorem live_callSIn (arg : ModeArg "Share" H x) (k : ℕ) : Solvable (callSIn H x k) :=
  solvable_of_append (solvable_of_append (solvable_of_append (solvable_of_append
    (live_shareFinalG arg k 0 (cnum 1) 0 0))))

theorem live_colorStoreS (arg : ModeArg "Share" H x) (k : ℕ) : Solvable (colorStoreS H x k) :=
  solvable_of_append (solvable_of_append (solvable_of_append (live_shareFinalG arg k 0 (cnum 1) 0 0)))

theorem live_callFIn (arg : ModeArg "Fresh" H x) (c : ℕ) : Solvable (callFIn H x c) :=
  solvable_of_append (solvable_of_append (solvable_of_append (solvable_of_append
    (live_freshFinalG arg c (cnum 1) 0 (cnum 1) 0))))

theorem live_colorStoreF (arg : ModeArg "Fresh" H x) (c : ℕ) : Solvable (colorStoreF H x c) :=
  solvable_of_append (solvable_of_append (solvable_of_append (live_freshFinalG arg c (cnum 1) 0 (cnum 1) 0)))

theorem live_callVIn (k : ℕ) : Solvable (callVIn k ++ [(color, color)]) :=
  ⟨Empty, noNames, closeSiteG (cnum 1), fun e member => by
    simp only [callVIn, List.nil_append, List.mem_append, List.mem_singleton] at member
    rcases member with rfl | rfl <;> rfl⟩

theorem live_secondColorG (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
    Solvable (secondColorG H x c g n) :=
  solvable_of_append (live_freshFinalG arg c g n g 0)

/-- **After the first use, resampling has a principal solution**, for any value. -/
theorem principal_firstInG (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
    ∃ θ, Principal (firstStoreG H x c g n) θ := by
  have firstKey : (([n, c], [1, 102, 1], 0) : List ℕ × List ℕ × ℕ) ≠ ([c], [102], 0) := by simp
  cases arg with
  | written =>
      have code : bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), incl g)]
          (fo [c] [102] 0) = color := by simp [bindNames, List.lookup]
      have first : bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), incl g)]
          (fo [n, c] [1, 102, 1] 0) = incl g := by
        simp [bindNames, List.lookup, beq_eq_false_iff_ne.mpr firstKey]
      refine ⟨bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), incl g)],
        principal_bindNames ?_ ?_⟩
      · intro e member
        simp only [firstStoreG, colorStoreF, callFIn, List.nil_append, List.mem_append,
          List.mem_singleton, or_assoc] at member
        rcases member with rfl | rfl | rfl
        · exact call_solvedAt code rfl
        · rfl
        · show instantiate _ (aFIn c n) = instantiate _ (incl g)
          rw [aFIn, instantiate_foD, first, incl, Rigid.instantiate_include]
      · intro entry member X target σ models
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact held_entails σ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_singleton_self _)))) models
        · exact (instantiate_foD σ [n, c] [1, 102, 1] 0).symm.trans
            (models (aFIn c n, incl g) (by simp [firstStoreG]))
  | bound j =>
      have modeKey : (([j], [7], 0) : List ℕ × List ℕ × ℕ) ≠ ([c], [102], 0) := by simp
      have modeKey' : (([j], [7], 0) : List ℕ × List ℕ × ℕ) ≠ ([n, c], [1, 102, 1], 0) := by simp
      have code : bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), incl g),
          (([j], [7], 0), sym "Fresh")] (fo [c] [102] 0) = color := by simp [bindNames, List.lookup]
      have first : bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), incl g),
          (([j], [7], 0), sym "Fresh")] (fo [n, c] [1, 102, 1] 0) = incl g := by
        simp [bindNames, List.lookup, beq_eq_false_iff_ne.mpr firstKey]
      have named : bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), incl g),
          (([j], [7], 0), sym "Fresh")] (fo [j] [7] 0) = sym "Fresh" := by
        simp [bindNames, List.lookup, beq_eq_false_iff_ne.mpr modeKey, beq_eq_false_iff_ne.mpr modeKey']
      refine ⟨bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), incl g),
        (([j], [7], 0), sym "Fresh")], principal_bindNames ?_ ?_⟩
      · intro e member
        simp only [firstStoreG, colorStoreF, callFIn, List.nil_append, List.mem_append,
          List.mem_singleton, or_assoc] at member
        rcases member with rfl | rfl | rfl | rfl
        · show instantiate _ (mAt j) = instantiate _ (sym "Fresh")
          rw [mAt, instantiate_foD, named]
          rfl
        · refine call_solvedAt code ?_
          rw [mAt, instantiate_foD, named]
          rfl
        · rfl
        · show instantiate _ (aFIn c n) = instantiate _ (incl g)
          rw [aFIn, instantiate_foD, first, incl, Rigid.instantiate_include]
      · intro entry member X target σ models
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact held_entails σ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_singleton_self _)))) models
        · exact (instantiate_foD σ [n, c] [1, 102, 1] 0).symm.trans
            (models (aFIn c n, incl g) (by simp [firstStoreG]))
        · exact (instantiate_foD σ [j] [7] 0).symm.trans
            (models (mAt j, sym "Fresh") (by simp [firstStoreG, colorStoreF, callFIn]))

/-- **Instantiation fixes the bag operand**: its values are closed. -/
theorem bagBody_inst (σ : Assignment (fam mkeys) (fam mkeys)) : ∀ vs : List MClosed, (bagBody vs).inst σ = bagBody vs
  | [] => rfl
  | [g] => by
      show Comp.ret (instantiate σ (incl g)) = Comp.ret (incl g)
      rw [incl, Rigid.instantiate_include]
  | g :: h :: rest => by
      show Comp.choice (Comp.ret (instantiate σ (incl g))) ((bagBody (h :: rest)).inst σ) =
        Comp.choice (Comp.ret (incl g)) (bagBody (h :: rest))
      rw [incl, Rigid.instantiate_include, bagBody_inst σ (h :: rest)]

/-- The alternative a call of `(color)` makes from its revised equation. -/
theorem cb_colorAt_bag (n : ℕ) (K : List (Constraint mkeys [] ())) (fs : List (Frame mkeys [] () MTy))
    (ps : List (MData × Comp mkeys [] () MTy)) (vs : List MClosed) :
    cb n K color fs ps (colorAt (bagBody vs)) = ⟨K ++ [(color, color)], .eval (bagBody vs), fs, ps⟩ := by
  show (⟨K ++ [(instantiate (copyAt mkeys n) color, color)], .eval ((bagBody vs).inst (copyAt mkeys n)), fs, ps⟩ :
    Branch mkeys [] () MTy) = _
  rw [bagBody_inst]
  rfl

theorem futures_single_zero {Pos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop}
    {b : Branch mkeys [] () MTy} {p r} (pos : Pos b p r) : Futures (D := D) Pos {b} (p + 0) {r} := by
  simpa using Futures.single (D := D) pos

theorem live_bpos {vs : List MClosed} {b : Branch mkeys [] () MTy} {G r} (pos : BPos vs b G r) :
    Solvable b.store := by
  cases pos with
  | both | l0 | l1 | ls2 | lf2 | ls3 | lf3 | v0 => exact live_nil
  | @s0 H x arg => exact solvable_of_append (live_callSIn arg 0)
  | @s1 H x arg k | @s2 H x arg k _ | @s3 H x arg k _ | @s4 H x arg k _ | @s5 H x arg k _ =>
      exact live_callSIn arg k
  | @sOp H x arg k _ _ | @s7 H x arg k _ _ | @s8 H x arg k _ _ => exact live_colorStoreS arg k
  | @s9 H x arg k d g => exact solvable_of_append (solvable_of_append (live_shareFinalG arg k d g 0 0))
  | @s10 H x arg k d g n | @s11 H x arg k d g n | @s12 H x arg k d g n =>
      exact solvable_of_append (live_shareFinalG arg k d g n 0)
  | @s13 H x arg k d g n m | @s14 H x arg k d g n m => exact live_shareFinalG arg k d g n m
  | @f0 H x arg => exact solvable_of_append (live_callFIn arg 0)
  | @f1 H x arg c | @f2 H x arg c | @f3 H x arg c => exact live_callFIn arg c
  | @fOp H x arg c _ | @f5 H x arg c _ | @f6 H x arg c _ => exact live_colorStoreF arg c
  | @f7 H x arg c g n | @f8 H x arg c g n | @f9 H x arg c g n =>
      exact solvable_of_append (solvable_of_append (live_freshFinalG arg c g n g 0))
  | @fOp2 H x arg c g n _ | @f11 H x arg c g n _ | @f12 H x arg c g n _ => exact live_secondColorG arg c g n
  | @f13 H x arg c g n h m | @f14 H x arg c g n h m => exact live_freshFinalG arg c g n h m
  | v1 k | v2 k | v3 k => exact solvable_of_append (live_callVIn k)
  | vOp k _ | v5 k _ | v6 k _ => exact live_callVIn k
  | v7 k g n | v8 k g n | v9 k g n => exact solvable_of_append (solvable_of_append (live_valueFinalG k g n 0 0))
  | v10 k g n n' | v11 k g n n' | v12 k g n n' => exact solvable_of_append (live_valueFinalG k g n n' 0)
  | v13 k g n n' m | v14 k g n n' m => exact live_valueFinalG k g n n' m

/-- **Every move of the selector for the operand `(superpose v₁ … vₙ)` conserves its prediction and
lowers its rank**, at any scope and for both ways the mode reaches the call. -/
theorem bpos_move {vs : List MClosed} {b : Branch mkeys [] () MTy} {G r} (pos : BPos vs b G r)
    {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () MTy)}
    (moved : Move D (Pat (bagBody vs)) supply w b w' bs) :
    ∃ L dead R, bs = L + dead ∧ Futures (D := D) (BPos vs) L G R ∧ (∀ s ∈ R, s < r) ∧
      ∀ d ∈ dead, ¬ Solvable d.store := by
  cases pos with
  | both =>
      obtain ⟨-, rfl⟩ := choice_inv moved
      refine ⟨_, 0, _, ?_, Futures.pair (.f0 .written) (.s0 .written), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | l0 =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.l1), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | l1 =>
      obtain ⟨-, rfl⟩ := choice_inv moved
      refine ⟨_, 0, _, ?_, Futures.pair (.ls2) (.lf2), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | ls2 =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.ls3), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | lf2 =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.lf3), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | ls3 =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s0 (.bound w.scope)), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | lf3 =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f0 (.bound w.scope)), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s0 H x arg =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨shareE, by simp [Pat], live_callSIn arg w.scope⟩
      refine ⟨{cb w.scope H (useOf x) [] [] shareE}, _, _, ?_, Futures.single (.s1 arg w.scope), by intro s hs; simp at hs ⊢; omega,
        deadShareCallIn (body := bagBody vs) arg w.scope⟩
      rw [bagAt_shareOf (bagBody vs) w.scope H (useOf x) [] [], Multiset.singleton_add]
  | @s1 H x arg k =>
      obtain ⟨-, rfl⟩ := delay_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s2 arg k w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s2 H x arg k d =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s3 arg k d), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s3 H x arg k d =>
      obtain ⟨-, rfl⟩ := forceOne_inv rfl moved
      refine ⟨_, 0, _, ?_, Futures.single (.s4 arg k d), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s4 H x arg k d =>
      obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
      have code : instantiate θ (codeSAt k) = color :=
        code_of_call (mode := "Share") (sc := [k]) (site := [101]) (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
      refine ⟨{⟨callSIn H x k, .eval (.apply color), memoAt k d, []⟩}, 0, _, ?_, Futures.single (.s5 arg k d),
        by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨callSIn H x k, .eval (.apply (instantiate θ (codeSAt k))), memoAt k d, []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | @s5 H x arg k d =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt (bagBody vs), by simp [Pat], live_colorStoreS arg k⟩
      refine ⟨{⟨colorStoreS H x k, .eval (bagBody vs), memoAt k d, []⟩}, deadColorAt w.scope (callSIn H x k) (memoAt k d), _, ?_,
        Futures.single (.sOp arg k d vs), by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (bagBody vs) w.scope (callSIn H x k) (memoAt k d) []).trans (by rw [cb_colorAt_bag, Multiset.singleton_add]; rfl)
  | @sOp H x arg k d ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · obtain ⟨-, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, rfl, Futures.zero, by simp, by simp⟩
      · obtain ⟨-, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, ?_, futures_single_zero (.s8 arg k d g), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨-, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, ?_, Futures.pair (.s7 arg k d g) (.sOp arg k d (h :: rest)), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | @s7 H x arg k d g =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s8 arg k d g), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s8 H x arg k d g =>
      obtain ⟨-, rfl⟩ := memo_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s9 arg k d g), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s9 H x arg k d g =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s10 arg k d g w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s10 H x arg k d g n =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s11 arg k d g n), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s11 H x arg k d g n =>
      obtain ⟨-, rfl⟩ := forceDone_inv rfl moved
      refine ⟨_, 0, _, ?_, Futures.single (.s12 arg k d g n), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s12 H x arg k d g n =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s13 arg k d g n w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s13 H x arg k d g n m =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.s14 arg k d g n m), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s14 H x arg k d g n m => exact (finished_inv moved).elim
  | @f0 H x arg =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨freshE, by simp [Pat], live_callFIn arg w.scope⟩
      refine ⟨{cb w.scope H (useOf x) [] [] freshE}, _, _, ?_, Futures.single (.f1 arg w.scope), by intro s hs; simp at hs ⊢; omega,
        deadFreshCallIn (body := bagBody vs) arg w.scope⟩
      rw [bagAt_freshOf (bagBody vs) w.scope H (useOf x) [] [], Multiset.singleton_add]
  | @f1 H x arg c =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f2 arg c), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f2 H x arg c =>
      obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
      have code : instantiate θ (codeFAt c) = color :=
        code_of_call (mode := "Fresh") (sc := [c]) (site := [102]) (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
      refine ⟨{⟨callFIn H x c, .eval (.apply color), [frameAFAt c], []⟩}, 0, _, ?_, Futures.single (.f3 arg c),
        by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨callFIn H x c, .eval (.apply (instantiate θ (codeFAt c))), [frameAFAt c], []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | @f3 H x arg c =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt (bagBody vs), by simp [Pat], live_colorStoreF arg c⟩
      refine ⟨{⟨colorStoreF H x c, .eval (bagBody vs), [frameAFAt c], []⟩}, deadColorAt w.scope (callFIn H x c) ([frameAFAt c]), _, ?_,
        Futures.single (.fOp arg c vs), by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (bagBody vs) w.scope (callFIn H x c) ([frameAFAt c]) []).trans (by rw [cb_colorAt_bag, Multiset.singleton_add]; rfl)
  | @fOp H x arg c ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · obtain ⟨-, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, rfl, Futures.zero, by simp, by simp⟩
      · obtain ⟨-, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, ?_, futures_single_zero (.f6 arg c g), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨-, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, ?_, Futures.pair (.f5 arg c g) (.fOp arg c (h :: rest)), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | @f5 H x arg c g =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f6 arg c g), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f6 H x arg c g =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f7 arg c g w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f7 H x arg c g n =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f8 arg c g n), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f8 H x arg c g n =>
      obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
      have code : instantiate θ (codeFAt c) = color :=
        code_of_call (mode := "Fresh") (sc := [c]) (site := [102]) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) principal.1
      refine ⟨{⟨firstStoreG H x c g n, .eval (.apply color), [frameBFAt c n], []⟩}, 0, _, ?_, Futures.single (.f9 arg c g n),
        by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨firstStoreG H x c g n, .eval (.apply (instantiate θ (codeFAt c))), [frameBFAt c n], []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | @f9 H x arg c g n =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt (bagBody vs), by simp [Pat], live_secondColorG arg c g n⟩
      refine ⟨{⟨secondColorG H x c g n, .eval (bagBody vs), [frameBFAt c n], []⟩}, deadColorAt w.scope (firstStoreG H x c g n) ([frameBFAt c n]), _, ?_,
        Futures.single (.fOp2 arg c g n vs), by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (bagBody vs) w.scope (firstStoreG H x c g n) ([frameBFAt c n]) []).trans (by rw [cb_colorAt_bag, Multiset.singleton_add]; rfl)
  | @fOp2 H x arg c g n ws =>
      rcases ws with _ | ⟨u, _ | ⟨u2, rest⟩⟩
      · obtain ⟨-, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, rfl, Futures.zero, by simp, by simp⟩
      · obtain ⟨-, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, ?_, futures_single_zero (.f12 arg c g n u), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨-, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, ?_, Futures.pair (.f11 arg c g n u) (.fOp2 arg c g n (u2 :: rest)), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | @f11 H x arg c g n h =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f12 arg c g n h), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f12 H x arg c g n h =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f13 arg c g n h w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f13 H x arg c g n h m =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.f14 arg c g n h m), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f14 H x arg c g n h m => exact (finished_inv moved).elim
  | v0 =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨valueE, by simp [Pat], solvable_of_append (live_callVIn w.scope)⟩
      refine ⟨{cb w.scope [] (call "Value") [] [] valueE}, _, _, ?_, Futures.single (.v1 w.scope), by intro s hs; simp at hs ⊢; omega,
        deadValueCall (bagBody vs) w.scope⟩
      exact (bagAt_valueOf (bagBody vs) w.scope [] (call "Value") [] []).trans (Multiset.singleton_add _ _).symm
  | v1 k =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v2 k), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v2 k =>
      obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
      have code : instantiate θ (codeVAt k) = color :=
        code_of_call (mode := "Value") (sc := [k]) (site := [103]) (y := sym "Value") (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
      refine ⟨{⟨callVIn k, .eval (.apply color), [frameVAt k], []⟩}, 0, _, ?_, Futures.single (.v3 k),
        by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨callVIn k, .eval (.apply (instantiate θ (codeVAt k))), [frameVAt k], []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | v3 k =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt (bagBody vs), by simp [Pat], live_callVIn k⟩
      refine ⟨{⟨colorStoreV k, .eval (bagBody vs), [frameVAt k], []⟩}, deadColorAt w.scope (callVIn k) ([frameVAt k]), _, ?_,
        Futures.single (.vOp k vs), by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (bagBody vs) w.scope (callVIn k) ([frameVAt k]) []).trans (by rw [cb_colorAt_bag, Multiset.singleton_add]; rfl)
  | vOp k ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · obtain ⟨-, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, rfl, Futures.zero, by simp, by simp⟩
      · obtain ⟨-, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, ?_, futures_single_zero (.v6 k g), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨-, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, ?_, Futures.pair (.v5 k g) (.vOp k (h :: rest)), by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | v5 k g =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v6 k g), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v6 k g =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v7 k g w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v7 k g n =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v8 k g n), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v8 k g n =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v9 k g n), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v9 k g n =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v10 k g n w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v10 k g n n' =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v11 k g n n'), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v11 k g n n' =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v12 k g n n'), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v12 k g n n' =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v13 k g n n' w.scope), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v13 k g n n' m =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, ?_, Futures.single (.v14 k g n n' m), by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v14 k g n n' m => exact (finished_inv moved).elim

/-- An alternative of the selector short of its end can move, for every bag operand. -/
theorem bpos_progress {vs : List MClosed} {b : Branch mkeys [] () MTy} {G r} (pos : BPos vs b G r)
    (unfinished : ¬ Branch.Finished (D := D) b) (w : World mkeys [] ()) :
    ∃ w' bs, Move D (Pat (bagBody vs)) supply w b w' bs := by
  cases pos with
  | both | l1 => exact ⟨_, _, .choice _ _ _ _ _ _⟩
  | l0 | s2 _ _ _ | s10 _ _ _ _ _ | f1 _ _ | f7 _ _ _ _ | v1 _ | v7 _ _ _ | v10 _ _ _ _ =>
      exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
  | ls2 | lf2 | s7 _ _ _ _ | s13 _ _ _ _ _ _ | f5 _ _ _ | f11 _ _ _ _ _ | f13 _ _ _ _ _ _ | v5 _ _
    | v8 _ _ _ | v11 _ _ _ _ | v13 _ _ _ _ _ => exact ⟨_, _, .ret _ _ _ _ _⟩
  | ls3 | lf3 | s9 _ _ _ _ | s12 _ _ _ _ _ | f6 _ _ _ | f12 _ _ _ _ _ | v6 _ _ | v9 _ _ _ | v12 _ _ _ _ =>
      exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
  | @s0 H x arg => exact ⟨_, _, .apply _ _ _ _ _ ⟨shareE, by simp [Pat], live_callSIn arg w.scope⟩⟩
  | s1 _ _ => exact ⟨_, _, .delay _ _ _ _ _ _ _ _⟩
  | @s3 H x arg k d => exact ⟨_, _, .forcePending _ _ _ (cellAt k d) _ _ [] [] (fun _ _ _ => rfl)⟩
  | @s4 H x arg k d =>
      obtain ⟨θ, principal⟩ := principal_callIn (site := [101]) (by decide) arg k
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | @s5 H x arg k d =>
      exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (bagBody vs), by simp [Pat], live_colorStoreS arg k⟩⟩
  | @sOp H x arg k d ws | @fOp H x arg k ws | @fOp2 H x arg k _ _ ws | vOp k ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · exact ⟨_, _, .fail _ _ _ _⟩
      · exact ⟨_, _, .ret _ _ _ _ _⟩
      · exact ⟨_, _, .choice _ _ _ _ _ _⟩
  | s8 _ _ _ _ => exact ⟨_, _, .memo _ _ _ _ _ _⟩
  | s11 _ _ _ _ _ => exact ⟨_, _, .forceDone _ _ _ _ _ (fun _ member => by cases member)⟩
  | s14 _ _ _ _ _ _ | f14 _ _ _ _ _ _ | v14 _ _ _ _ _ => exact (unfinished ⟨rfl, _, rfl⟩).elim
  | @f0 H x arg => exact ⟨_, _, .apply _ _ _ _ _ ⟨freshE, by simp [Pat], live_callFIn arg w.scope⟩⟩
  | @f2 H x arg c =>
      obtain ⟨θ, principal⟩ := principal_callIn (site := [102]) (by decide) arg c
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | @f3 H x arg c =>
      exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (bagBody vs), by simp [Pat], live_colorStoreF arg c⟩⟩
  | @f8 H x arg c g n =>
      obtain ⟨θ, principal⟩ := principal_firstInG arg c g n
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | @f9 H x arg c g n =>
      exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (bagBody vs), by simp [Pat], live_secondColorG arg c g n⟩⟩
  | v0 => exact ⟨_, _, .apply _ _ _ _ _ ⟨valueE, by simp [Pat], solvable_of_append (live_callVIn w.scope)⟩⟩
  | v2 k =>
      obtain ⟨θ, principal⟩ := principal_callIn (site := [103]) (by decide) .written k
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | v3 k => exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (bagBody vs), by simp [Pat], live_callVIn k⟩⟩

/-- A finished alternative of the selector answers its prediction, for every bag operand. -/
theorem bpos_answer {vs : List MClosed} {b : Branch mkeys [] () MTy} {G r} (pos : BPos vs b G r)
    (finished : Branch.Finished (D := D) b) : G = {Branch.answer (D := D) b} := by
  obtain ⟨frames, t, focus⟩ := finished
  cases pos with
  | @s14 H x arg k d g n m =>
      have determined : Determines (bStoreG H x k d g n m) (tuple [sym "Pair", aSIn k n, bSIn k m])
          (ctuple [csym "Pair", g, g]) := by
        refine ⟨live_shareFinalG arg k d g n m, fun target σ solved => ?_⟩
        have cell : instantiate σ (cellAt k d) = instantiate σ (incl g) :=
          solved (cellAt k d, incl g) (by simp [bStoreG, aStoreG, cellStoreG])
        have first : instantiate σ (aSIn k n) = instantiate σ (incl g) := solved (aSIn k n, incl g) (by simp [bStoreG, aStoreG])
        have second : instantiate σ (bSIn k m) = instantiate σ (cellAt k d) := solved (bSIn k m, cellAt k d) (by simp [bStoreG])
        rw [incl, Rigid.instantiate_include] at cell first
        show tupleAt [symAt "Pair", instantiate σ (aSIn k n), instantiate σ (bSIn k m)] = _
        rw [first, second, cell]
        rfl
      rw [answer_of_determines rfl determined]
      rfl
  | @f14 H x arg c g n h m =>
      have determined : Determines (lastStoreG H x c g n h m) (tuple [sym "Pair", aFIn c n, bFIn c m])
          (ctuple [csym "Pair", g, h]) := by
        refine ⟨live_freshFinalG arg c g n h m, fun target σ solved => ?_⟩
        have first : instantiate σ (aFIn c n) = instantiate σ (incl g) :=
          solved (aFIn c n, incl g) (by simp [lastStoreG, secondColorG, firstStoreG])
        have second : instantiate σ (bFIn c m) = instantiate σ (incl h) := solved (bFIn c m, incl h) (by simp [lastStoreG])
        rw [incl, Rigid.instantiate_include] at first second
        show tupleAt [symAt "Pair", instantiate σ (aFIn c n), instantiate σ (bFIn c m)] = _
        rw [first, second]
        rfl
      rw [answer_of_determines rfl determined]
      rfl
  | v14 k g n n' m =>
      have determined : Determines (vbStoreG k g n n' m) (tuple [sym "Pair", aVIn k n', bVIn k m])
          (ctuple [csym "Pair", g, g]) := by
        refine ⟨live_valueFinalG k g n n' m, fun target σ solved => ?_⟩
        have bound : instantiate σ (vIn k n) = instantiate σ (incl g) := solved (vIn k n, incl g) (by simp [vbStoreG, vaStoreG, vStoreG])
        have first : instantiate σ (aVIn k n') = instantiate σ (vIn k n) := solved (aVIn k n', vIn k n) (by simp [vbStoreG, vaStoreG])
        have second : instantiate σ (bVIn k m) = instantiate σ (vIn k n) := solved (bVIn k m, vIn k n) (by simp [vbStoreG])
        rw [incl, Rigid.instantiate_include] at bound
        show tupleAt [symAt "Pair", instantiate σ (aVIn k n'), instantiate σ (bVIn k m)] = _
        rw [first, second, bound]
        rfl
      rw [answer_of_determines rfl determined]
      rfl
  | _ => simp_all [memoAt, callBranch]

/-- **The position system of the selector, for every bag operand.** -/
def bagSystem (vs : List MClosed) : PredictionSystem D (Pat (bagBody vs)) supply answers :=
  PredictionSystem.ofAnswers (BPos vs) live_bpos (fun pos moved => bpos_move pos moved) bpos_progress bpos_answer

/-- **By need: the diagonal of the bag** on every run, for every bag of values. -/
theorem share_bag (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Share") = {diagBag vs} :=
  (bagSystem vs).answer_outcomes ((bagSystem vs).predicts_answers (.s0 .written))

/-- **By value: the diagonal of the bag**, as by need. -/
theorem value_bag (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Value") = {diagBag vs} :=
  (bagSystem vs).answer_outcomes ((bagSystem vs).predicts_answers .v0)

/-- **By name: the square of the bag**: each use runs the operand again. -/
theorem fresh_bag (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Fresh") = {prodBag vs vs} :=
  (bagSystem vs).answer_outcomes ((bagSystem vs).predicts_answers (.f0 .written))

/-- **The combined query**: the square and the diagonal. -/
theorem both_bag (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply start6 = {prodBag vs vs + diagBag vs} :=
  (bagSystem vs).answer_outcomes ((bagSystem vs).predicts_answers .both)

/-- **The mode evaluated once**: the diagonal and the square. -/
theorem let_bag (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply startLet = {diagBag vs + prodBag vs vs} :=
  (bagSystem vs).answer_outcomes ((bagSystem vs).predicts_answers .l0)

/-! ### When the two uses are equal -/

/-- **The two uses agree**: every answer pairs one value with itself. -/
def UsesEqual (A : Multiset (Set MClosed)) : Prop := ∀ s ∈ A, ∃ g, s = pairOf g g

theorem mem_diagBag {s : Set MClosed} : ∀ {ws : List MClosed}, s ∈ diagBag ws ↔ ∃ g ∈ ws, s = pairOf g g
  | [] => by simp [diagBag]
  | g :: rest => by
      simp only [diagBag, Multiset.mem_add, Multiset.mem_singleton, mem_diagBag, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h, member, rfl⟩)
        · exact ⟨g, .inl rfl, rfl⟩
        · exact ⟨h, .inr member, rfl⟩
      · rintro ⟨h, rfl | member, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨h, member, rfl⟩

theorem mem_rowBag {g : MClosed} {s : Set MClosed} :
    ∀ {ws : List MClosed}, s ∈ rowBag g ws ↔ ∃ h ∈ ws, s = pairOf g h
  | [] => by simp [rowBag]
  | h :: rest => by
      simp only [rowBag, Multiset.mem_add, Multiset.mem_singleton, mem_rowBag, List.mem_cons]
      constructor
      · rintro (rfl | ⟨u, member, rfl⟩)
        · exact ⟨h, .inl rfl, rfl⟩
        · exact ⟨u, .inr member, rfl⟩
      · rintro ⟨u, rfl | member, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨u, member, rfl⟩

theorem mem_prodBag {vs : List MClosed} {s : Set MClosed} :
    ∀ {ws : List MClosed}, s ∈ prodBag vs ws ↔ ∃ g ∈ ws, ∃ h ∈ vs, s = pairOf g h
  | [] => by simp [prodBag]
  | g :: rest => by
      simp only [prodBag, Multiset.mem_add, mem_rowBag, mem_prodBag, List.mem_cons]
      constructor
      · rintro (⟨h, member, rfl⟩ | ⟨u, member, h, member', rfl⟩)
        · exact ⟨g, .inl rfl, h, member, rfl⟩
        · exact ⟨u, .inr member, h, member', rfl⟩
      · rintro ⟨u, rfl | member, h, member', rfl⟩
        · exact .inl ⟨h, member', rfl⟩
        · exact .inr ⟨u, member, h, member', rfl⟩

theorem pairOf_inj {g h g' h' : MClosed} (same : pairOf g h = pairOf g' h') : g = g' ∧ h = h' := by
  have terms := Set.singleton_eq_singleton_iff.mp same
  simp only [ctuple, csym, ctupleArgs, List.length] at terms
  injection terms with _ _ _ args
  injection args with _ _ _ _ _ rest
  injection rest with _ _ _ _ first rest'
  injection rest' with _ _ _ _ second _
  exact ⟨first, second⟩

theorem diagBag_usesEqual (vs : List MClosed) : UsesEqual (diagBag vs) := by
  intro s member
  obtain ⟨g, _, rfl⟩ := mem_diagBag.mp member
  exact ⟨g, rfl⟩

theorem prodBag_usesEqual_iff (vs : List MClosed) : UsesEqual (prodBag vs vs) ↔ ∀ g ∈ vs, ∀ h ∈ vs, g = h := by
  constructor
  · intro equal g gm h hm
    obtain ⟨a, same⟩ := equal _ (mem_prodBag.mpr ⟨g, gm, h, hm, rfl⟩)
    obtain ⟨first, second⟩ := pairOf_inj same
    exact first.trans second.symm
  · intro all s member
    obtain ⟨g, gm, h, hm, rfl⟩ := mem_prodBag.mp member
    rw [all g gm h hm]
    exact ⟨h, rfl⟩

/-- **Where sharing is needed for the two uses to agree.** For the operand `(superpose v₁ … vₙ)` with any
values and multiplicities: by need and by value every answer of every run pairs a value with itself; by
name this holds exactly when all the values are equal. Substituting the operand at each use, together
with an observable choice, breaks the equality of the uses; sharing or evaluating once keeps it. -/
theorem uses_equal_by_strategy (vs : List MClosed) :
    (∀ A ∈ SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Share"), UsesEqual A) ∧
      (∀ A ∈ SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Value"), UsesEqual A) ∧
      ((∀ A ∈ SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Fresh"), UsesEqual A) ↔
        ∀ g ∈ vs, ∀ h ∈ vs, g = h) := by
  rw [share_bag, value_bag, fresh_bag]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ⟨diagBag_usesEqual vs, diagBag_usesEqual vs, prodBag_usesEqual_iff vs⟩

/-! ### The earlier queries as instances -/

theorem diag12 : diagBag [cnum 1, cnum 2] = shareBag := by
  show {pairOf (cnum 1) (cnum 1)} + ({pairOf (cnum 2) (cnum 2)} + 0) = {pairAnswer 1 1} + {pairAnswer 2 2}
  rw [add_zero]
  rfl

theorem prod12 : prodBag [cnum 1, cnum 2] [cnum 1, cnum 2] = freshBag := by
  show ({pairOf (cnum 1) (cnum 1)} + ({pairOf (cnum 1) (cnum 2)} + 0)) +
      (({pairOf (cnum 2) (cnum 1)} + ({pairOf (cnum 2) (cnum 2)} + 0)) + 0) = freshHalf 1 + freshHalf 2
  simp only [add_zero]
  rfl

/-- **Sharing: every run of the selector ends with the 2 bag**, and some run does. -/
theorem share2_outcomes : SharedWorld.Outcomes D (Pat twoBody) supply (start "Share") =
    {{{ctuple [csym "Pair", cnum 2, cnum 2]}, {ctuple [csym "Pair", cnum 1, cnum 1]}}} := by
  rw [← shareBag_eq, ← diag12]
  exact share_bag [cnum 1, cnum 2]

/-- **Resampling: every run of the selector ends with the 4 bag**, and some run does. -/
theorem fresh4_outcomes : SharedWorld.Outcomes D (Pat twoBody) supply (start "Fresh") =
    {{{ctuple [csym "Pair", cnum 1, cnum 1]}, {ctuple [csym "Pair", cnum 1, cnum 2]},
      {ctuple [csym "Pair", cnum 2, cnum 1]}, {ctuple [csym "Pair", cnum 2, cnum 2]}}} := by
  rw [← freshBag_eq, ← prod12]
  exact fresh_bag [cnum 1, cnum 2]

/-- **The combined query: every run ends with the 6 bag**, the diagonal pairs twice, however the two
calls interleave; and some run does. -/
theorem six_outcomes : SharedWorld.Outcomes D (Pat twoBody) supply start6 =
    {{{ctuple [csym "Pair", cnum 2, cnum 2]}, {ctuple [csym "Pair", cnum 1, cnum 1]},
      {ctuple [csym "Pair", cnum 1, cnum 1]}, {ctuple [csym "Pair", cnum 1, cnum 2]},
      {ctuple [csym "Pair", cnum 2, cnum 1]}, {ctuple [csym "Pair", cnum 2, cnum 2]}}} := by
  rw [← sixBag_eq, ← prod12, ← diag12]
  exact both_bag [cnum 1, cnum 2]

/-- **By value: every run ends with the 2 bag**, as by need. -/
theorem value2_outcomes : SharedWorld.Outcomes D (Pat twoBody) supply (start "Value") =
    {{{ctuple [csym "Pair", cnum 2, cnum 2]}, {ctuple [csym "Pair", cnum 1, cnum 1]}}} := by
  rw [← shareBag_eq, ← diag12]
  exact value_bag [cnum 1, cnum 2]

/-- **By value and by need agree on every run** of the nondeterministic revision, though the live
revision separates them (`what_changes`: `(Pair red red)` against `(Pair blue blue)`). -/
theorem value_share_agree : SharedWorld.Outcomes D (Pat twoBody) supply (start "Value") =
    SharedWorld.Outcomes D (Pat twoBody) supply (start "Share") := by
  rw [value2_outcomes, share2_outcomes]

/-- **Evaluating the mode once is the same as choosing between the two calls**: the query
`(let $m (superpose Share Fresh) (use $m (color)))` has exactly the outcomes of
`(superpose (use Fresh (color)) (use Share (color)))`. The mode is bound to a name before the call, and
the equations of `use` dispatch on its value through the store. -/
theorem let_outcomes : SharedWorld.Outcomes D (Pat twoBody) supply startLet =
    SharedWorld.Outcomes D (Pat twoBody) supply start6 := by
  have once : SharedWorld.Outcomes D (Pat twoBody) supply startLet =
      {diagBag [cnum 1, cnum 2] + prodBag [cnum 1, cnum 2] [cnum 1, cnum 2]} :=
    let_bag [cnum 1, cnum 2]
  have both : SharedWorld.Outcomes D (Pat twoBody) supply start6 =
      {prodBag [cnum 1, cnum 2] [cnum 1, cnum 2] + diagBag [cnum 1, cnum 2]} :=
    both_bag [cnum 1, cnum 2]
  rw [once, both, add_comm]

/-- **Stopped**: under the empty revision every strategy that runs `(color)` stops, and the call
answers nothing; by value it stops before either use, by need and by name at the first. Compare
`absent_outcomes`: a call no equation knows answers itself. -/
theorem stopped_outcomes :
    SharedWorld.Outcomes D (Pat .fail) supply (start "Share") = {0} ∧
      SharedWorld.Outcomes D (Pat .fail) supply (start "Fresh") = {0} ∧
      SharedWorld.Outcomes D (Pat .fail) supply (start "Value") = {0} :=
  ⟨share_bag [], fresh_bag [], value_bag []⟩

/-! ## Sharing and evaluating once keep the uses equal, for every operand -/

/-- **The shapes of the alternatives of `(use Share (color))`, for any revision of `(color)`.** While
the operand runs above the first demand's continuation, nothing is assumed of it; after the cell is
filled, each shape records which equalities its store entails. -/
inductive ShareShape : Branch mkeys [] () MTy → Prop
  | dead {b : Branch mkeys [] () MTy} : ¬ Solvable b.store → ShareShape b
  | refusedB {K : List (Constraint mkeys [] ())} {v : MData} {T : MTy} {ps : List (MData × Comp mkeys [] () MTy)} :
      ShareShape ⟨K, .refused v T, [], ps⟩
  | s0 : ShareShape ⟨[], .eval (.apply (call "Share")), [], []⟩
  | s1 (k : ℕ) : ShareShape (cb k [] (call "Share") [] [] shareE)
  | s2 (k d : ℕ) : ShareShape ⟨callSIn [] (sym "Share") k, .eval (restAt k d), [], pendAt k d⟩
  | s3 (k d : ℕ) :
      ShareShape ⟨callSIn [] (sym "Share") k, .eval (.force (cellAt k d)), [frameAt k d], pendAt k d⟩
  | operand (k d : ℕ) {K : List (Constraint mkeys [] ())} {f : Focus mkeys [] () MTy}
      {fs : List (Frame mkeys [] () MTy)} {ps : List (MData × Comp mkeys [] () MTy)} :
      ShareShape ⟨K, f, fs ++ memoAt k d, ps⟩
  | filled (k d : ℕ) {K : List (Constraint mkeys [] ())} {v : MData} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (cellAt k d) v → ShareShape ⟨K, .value v, [frameAt k d], ps⟩
  | firstBound (k d n : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aSIn k n) (cellAt k d) → ShareShape ⟨K, .eval (.let_ [1, 101, 2] (bS0At k)
        (.force (cellAt k d)) (.ret (tuple [sym "Pair", aSIn k n, bS0At k]))), [], ps⟩
  | secondForce (k d n : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aSIn k n) (cellAt k d) → ShareShape ⟨K, .eval (.force (cellAt k d)), [frameBSAt k n], ps⟩
  | rerun (k n : ℕ) {e : MData} {K : List (Constraint mkeys [] ())} {f : Focus mkeys [] () MTy}
      {fs : List (Frame mkeys [] () MTy)} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aSIn k n) e → ShareShape ⟨K, f, fs ++ [.memo e, frameBSAt k n], ps⟩
  | secondValue (k n : ℕ) {K : List (Constraint mkeys [] ())} {u : MData} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aSIn k n) u → ShareShape ⟨K, .value u, [frameBSAt k n], ps⟩
  | bound (k n m : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aSIn k n) (bSIn k m) →
        ShareShape ⟨K, .eval (.ret (tuple [sym "Pair", aSIn k n, bSIn k m])), [], ps⟩
  | done (k n m : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aSIn k n) (bSIn k m) →
        ShareShape ⟨K, .value (tuple [sym "Pair", aSIn k n, bSIn k m]), [], ps⟩

theorem shape_of_frames {P : Branch mkeys [] () MTy → Prop} {b : Branch mkeys [] () MTy}
    {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () MTy)}
    (store : b.store = K) (frames : b.frames = fs)
    (make : ∀ f ps, P ⟨K, f, fs, ps⟩) : P b := by
  obtain ⟨K', f, fs', ps⟩ := b
  simp only at store frames
  subst store frames
  exact make f ps

/-- **Every move of an alternative of `(use Share (color))` keeps its shape**, for any revision of
`(color)`. -/
theorem shareShape_move {body : Comp mkeys [] () MTy} {b : Branch mkeys [] () MTy} (shape : ShareShape b)
    (live : Solvable b.store) {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () MTy)}
    (moved : Move D (Pat body) supply w b w' bs) : ∀ b' ∈ bs, ShareShape b' := by
  cases shape with
  | dead dead => exact absurd live dead
  | refusedB => exact (refused_inv moved).elim
  | s0 =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨shareE, by simp [Pat], live_callSIn .written w.scope⟩
      intro b' member
      rw [bagAt_shareOf body w.scope [] (call "Share") [] []] at member
      rcases Multiset.mem_cons.mp member with rfl | member
      · exact .s1 w.scope
      · exact .dead (deadShareCallIn (body := body) .written w.scope b' member)
  | s1 k =>
      obtain ⟨-, rfl⟩ := delay_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .s2 k w.scope
  | s2 k d =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .s3 k d
  | s3 k d =>
      obtain ⟨-, rfl⟩ := forceOne_inv rfl moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .operand k d (fs := [])
  | @operand k d K f fs ps =>
      by_cases boundary : ∃ v, f = .value v ∧ fs = []
      · obtain ⟨v, rfl, rfl⟩ := boundary
        obtain ⟨-, rfl⟩ := memo_inv moved
        intro b' member
        rw [Multiset.mem_singleton] at member
        subst member
        exact .filled k d (entails_last _ _)
      · have notReturning : ∀ v, f = .value v → fs ≠ [] := fun v hv hfs => boundary ⟨v, hv, hfs⟩
        intro b' member
        rcases move_keeps_suffix notReturning moved b' member with ⟨L, fs', store, frames⟩ | ⟨v, T, focus, frames⟩
        · exact shape_of_frames store frames fun _ _ => .operand k d
        · obtain ⟨Kb, fb, frb, pb⟩ := b'
          simp only at focus frames
          subst focus frames
          exact .refusedB
  | @filled k d K v ps cell =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .firstBound k d w.scope (EntailsEq.trans (entails_last _ _) (EntailsEq.symm (EntailsEq.append cell)))
  | @firstBound k d n K ps equal =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .secondForce k d n equal
  | @secondForce k d n K ps equal =>
      rcases force_inv moved with ⟨-, rfl⟩ | ⟨e, c, before, after, -, entailed, -, rfl⟩
      · intro b' member
        rw [Multiset.mem_singleton] at member
        subst member
        exact .secondValue k n equal
      · intro b' member
        rw [Multiset.mem_singleton] at member
        subst member
        exact .rerun k n (fs := []) (EntailsEq.trans equal entailed)
  | @rerun k n e K f fs ps equal =>
      by_cases boundary : ∃ v, f = .value v ∧ fs = []
      · obtain ⟨v, rfl, rfl⟩ := boundary
        obtain ⟨-, rfl⟩ := memo_inv moved
        intro b' member
        rw [Multiset.mem_singleton] at member
        subst member
        exact .secondValue k n (EntailsEq.trans (EntailsEq.append equal) (entails_last _ _))
      · have notReturning : ∀ v, f = .value v → fs ≠ [] := fun v hv hfs => boundary ⟨v, hv, hfs⟩
        intro b' member
        rcases move_keeps_suffix notReturning moved b' member with ⟨L, fs', store, frames⟩ | ⟨v, T, focus, frames⟩
        · exact shape_of_frames store frames fun _ _ => .rerun k n (fs := fs') (EntailsEq.append equal)
        · obtain ⟨Kb, fb, frb, pb⟩ := b'
          simp only at focus frames
          subst focus frames
          exact .refusedB
  | @secondValue k n K u ps equal =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .bound k n w.scope (EntailsEq.trans (EntailsEq.append equal) (EntailsEq.symm (entails_last _ _)))
  | @bound k n m K ps equal =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .done k n m equal
  | done k n m equal => exact (finished_inv moved).elim

theorem shareShape_runs (body : Comp mkeys [] () MTy) {C : Config mkeys [] () MTy}
    (run : Runs D (Pat body) supply (start "Share") C) : ∀ b ∈ C.branches, ShareShape b := by
  induction run with
  | refl =>
      intro b member
      rw [Multiset.mem_singleton.mp member]
      exact .s0
  | tail _ step ih =>
      obtain ⟨w, w', b, rest, bs, hC, rfl, live, moved⟩ := step_live_cases step
      intro b' member
      rcases Multiset.mem_add.mp member with h | h
      · exact shareShape_move (ih b (by rw [hC]; exact Multiset.mem_cons_self _ _)) live moved b' h
      · exact ih b' (by rw [hC]; exact Multiset.mem_cons_of_mem h)

/-- **Sharing keeps the two uses equal, for every revision of `(color)`**: whatever the operand does,
every finished live alternative of every run of `(use Share (color))` answers a pair whose two
components are equal in every solution of its store. -/
theorem share_keeps_uses_equal (body : Comp mkeys [] () MTy) {C : Config mkeys [] () MTy}
    (run : Runs D (Pat body) supply (start "Share") C) :
    ∀ b ∈ C.branches, Branch.Finished (D := D) b → Solvable b.store →
      ∃ a a', b.focus = .value (tuple [sym "Pair", a, a']) ∧ EntailsEq b.store a a' := by
  intro b member finished live
  obtain ⟨frames, t, focus⟩ := finished
  cases shareShape_runs body run b member with
  | dead dead => exact absurd live dead
  | done k n m equal => exact ⟨_, _, rfl, equal⟩
  | _ => simp_all [memoAt, callBranch]

/-- **The shapes of the alternatives of `(use Value (color))`, for any revision of `(color)`.** -/
inductive ValueShape : Branch mkeys [] () MTy → Prop
  | dead {b : Branch mkeys [] () MTy} : ¬ Solvable b.store → ValueShape b
  | refusedB {K : List (Constraint mkeys [] ())} {v : MData} {T : MTy} {ps : List (MData × Comp mkeys [] () MTy)} :
      ValueShape ⟨K, .refused v T, [], ps⟩
  | v0 : ValueShape ⟨[], .eval (.apply (call "Value")), [], []⟩
  | v1 (k : ℕ) : ValueShape (cb k [] (call "Value") [] [] valueE)
  | operand (k : ℕ) {K : List (Constraint mkeys [] ())} {f : Focus mkeys [] () MTy}
      {fs : List (Frame mkeys [] () MTy)} {ps : List (MData × Comp mkeys [] () MTy)} :
      ValueShape ⟨K, f, fs ++ [frameVAt k], ps⟩
  | bound (k n : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      ValueShape ⟨K, .eval (restV1 k n), [], ps⟩
  | aStart (k n : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      ValueShape ⟨K, .eval (.ret (vIn k n)), [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], ps⟩
  | aValue (k n : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      ValueShape ⟨K, .value (vIn k n), [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], ps⟩
  | aBound (k n n' : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aVIn k n') (vIn k n) → ValueShape ⟨K, .eval (restV3 k n n'), [], ps⟩
  | bStart (k n n' : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aVIn k n') (vIn k n) → ValueShape ⟨K, .eval (.ret (vIn k n)), [frameVB k n'], ps⟩
  | bValue (k n n' : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aVIn k n') (vIn k n) → ValueShape ⟨K, .value (vIn k n), [frameVB k n'], ps⟩
  | bound2 (k n' m : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aVIn k n') (bVIn k m) →
        ValueShape ⟨K, .eval (.ret (tuple [sym "Pair", aVIn k n', bVIn k m])), [], ps⟩
  | done (k n' m : ℕ) {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)} :
      EntailsEq K (aVIn k n') (bVIn k m) →
        ValueShape ⟨K, .value (tuple [sym "Pair", aVIn k n', bVIn k m]), [], ps⟩

/-- **Every move of an alternative of `(use Value (color))` keeps its shape**, for any revision of
`(color)`. -/
theorem valueShape_move {body : Comp mkeys [] () MTy} {b : Branch mkeys [] () MTy} (shape : ValueShape b)
    (live : Solvable b.store) {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () MTy)}
    (moved : Move D (Pat body) supply w b w' bs) : ∀ b' ∈ bs, ValueShape b' := by
  cases shape with
  | dead dead => exact absurd live dead
  | refusedB => exact (refused_inv moved).elim
  | v0 =>
      obtain ⟨-, rfl⟩ := apply_inv moved ⟨valueE, by simp [Pat], solvable_of_append (live_callVIn w.scope)⟩
      intro b' member
      rw [bagAt_valueOf body w.scope [] (call "Value") [] []] at member
      rcases Multiset.mem_cons.mp member with rfl | member
      · exact .v1 w.scope
      · exact .dead (deadValueCall body w.scope b' member)
  | v1 k =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .operand k (fs := [])
  | @operand k K f fs ps =>
      by_cases boundary : ∃ v, f = .value v ∧ fs = []
      · obtain ⟨v, rfl, rfl⟩ := boundary
        obtain ⟨-, rfl⟩ := letBind_inv moved
        intro b' member
        rw [Multiset.mem_singleton] at member
        subst member
        exact .bound k w.scope
      · have notReturning : ∀ v, f = .value v → fs ≠ [] := fun v hv hfs => boundary ⟨v, hv, hfs⟩
        intro b' member
        rcases move_keeps_suffix notReturning moved b' member with ⟨L, fs', store, frames⟩ | ⟨v, T, focus, frames⟩
        · exact shape_of_frames store frames fun _ _ => .operand k
        · obtain ⟨Kb, fb, frb, pb⟩ := b'
          simp only at focus frames
          subst focus frames
          exact .refusedB
  | bound k n =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .aStart k n
  | aStart k n =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .aValue k n
  | aValue k n =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .aBound k n w.scope (entails_last _ _)
  | aBound k n n' equal =>
      obtain ⟨-, rfl⟩ := letStart_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .bStart k n n' equal
  | bStart k n n' equal =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .bValue k n n' equal
  | bValue k n n' equal =>
      obtain ⟨-, rfl⟩ := letBind_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .bound2 k n' w.scope (EntailsEq.trans (EntailsEq.append equal) (EntailsEq.symm (entails_last _ _)))
  | bound2 k n' m equal =>
      obtain ⟨-, rfl⟩ := ret_inv moved
      intro b' member
      rw [Multiset.mem_singleton] at member
      subst member
      exact .done k n' m equal
  | done k n' m equal => exact (finished_inv moved).elim

theorem valueShape_runs (body : Comp mkeys [] () MTy) {C : Config mkeys [] () MTy}
    (run : Runs D (Pat body) supply (start "Value") C) : ∀ b ∈ C.branches, ValueShape b := by
  induction run with
  | refl =>
      intro b member
      rw [Multiset.mem_singleton.mp member]
      exact .v0
  | tail _ step ih =>
      obtain ⟨w, w', b, rest, bs, hC, rfl, live, moved⟩ := step_live_cases step
      intro b' member
      rcases Multiset.mem_add.mp member with h | h
      · exact valueShape_move (ih b (by rw [hC]; exact Multiset.mem_cons_self _ _)) live moved b' h
      · exact ih b' (by rw [hC]; exact Multiset.mem_cons_of_mem h)

/-- **Evaluating once keeps the two uses equal, for every revision of `(color)`.** -/
theorem value_keeps_uses_equal (body : Comp mkeys [] () MTy) {C : Config mkeys [] () MTy}
    (run : Runs D (Pat body) supply (start "Value") C) :
    ∀ b ∈ C.branches, Branch.Finished (D := D) b → Solvable b.store →
      ∃ a a', b.focus = .value (tuple [sym "Pair", a, a']) ∧ EntailsEq b.store a a' := by
  intro b member finished live
  obtain ⟨frames, t, focus⟩ := finished
  cases valueShape_runs body run b member with
  | dead dead => exact absurd live dead
  | done k n' m equal => exact ⟨_, _, rfl, equal⟩
  | _ => simp_all [callBranch]

/-- **Sharing or evaluating once is needed for the uses to agree.** For every revision of `(color)`,
by need and by value the two components of every answer are equal in every solution of its store
(`share_keeps_uses_equal`, `value_keeps_uses_equal`). By name this fails already for
`(superpose 1 2)`: some run answers `(Pair 1 2)` (`fresh_bag`, `uses_equal_by_strategy`). -/
theorem name_breaks_uses_equal :
    ¬ ∀ A ∈ SharedWorld.Outcomes D (Pat (bagBody [cnum 1, cnum 2])) supply (start "Fresh"), UsesEqual A := by
  rw [(uses_equal_by_strategy [cnum 1, cnum 2]).2.2]
  intro all
  have same := all (cnum 1) (by simp) (cnum 2) (by simp)
  simp only [cnum] at same
  injection same with _ _ op _
  injection op with numbers
  exact absurd numbers (by decide)

/-! ### Across live revisions -/

/-- **Runs with live revisions**: before each step `(color)` may be redefined, any number of times. -/
def RevisedRuns : Config mkeys [] () MTy → Config mkeys [] () MTy → Prop :=
  Relation.ReflTransGen fun C C' => ∃ body : Comp mkeys [] () MTy, Step D (Pat body) supply C C'

theorem RevisedRuns.of_runs {body : Comp mkeys [] () MTy} {C C' : Config mkeys [] () MTy}
    (run : Runs D (Pat body) supply C C') : RevisedRuns C C' := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih ⟨body, step⟩

theorem shareShape_revised {C : Config mkeys [] () MTy} (run : RevisedRuns (start "Share") C) :
    ∀ b ∈ C.branches, ShareShape b := by
  induction run with
  | refl =>
      intro b member
      rw [Multiset.mem_singleton.mp member]
      exact .s0
  | tail _ step ih =>
      obtain ⟨body, step⟩ := step
      obtain ⟨w, w', b, rest, bs, hC, rfl, live, moved⟩ := step_live_cases step
      intro b' member
      rcases Multiset.mem_add.mp member with h | h
      · exact shareShape_move (ih b (by rw [hC]; exact Multiset.mem_cons_self _ _)) live moved b' h
      · exact ih b' (by rw [hC]; exact Multiset.mem_cons_of_mem h)

theorem valueShape_revised {C : Config mkeys [] () MTy} (run : RevisedRuns (start "Value") C) :
    ∀ b ∈ C.branches, ValueShape b := by
  induction run with
  | refl =>
      intro b member
      rw [Multiset.mem_singleton.mp member]
      exact .v0
  | tail _ step ih =>
      obtain ⟨body, step⟩ := step
      obtain ⟨w, w', b, rest, bs, hC, rfl, live, moved⟩ := step_live_cases step
      intro b' member
      rcases Multiset.mem_add.mp member with h | h
      · exact valueShape_move (ih b (by rw [hC]; exact Multiset.mem_cons_self _ _)) live moved b' h
      · exact ih b' (by rw [hC]; exact Multiset.mem_cons_of_mem h)

/-- **Sharing and evaluating once keep the two uses equal across live revisions.** However `(color)` is
redefined, at whichever steps and however often, every finished live alternative of `(use Share
(color))` and of `(use Value (color))` answers a pair whose components its store entails equal. By name
a single revision between the uses separates them (`what_changes`: `(Pair blue col)`). -/
theorem uses_equal_across_revisions {C : Config mkeys [] () MTy} :
    (RevisedRuns (start "Share") C ∨ RevisedRuns (start "Value") C) →
      ∀ b ∈ C.branches, Branch.Finished (D := D) b → Solvable b.store →
        ∃ a a', b.focus = .value (tuple [sym "Pair", a, a']) ∧ EntailsEq b.store a a' := by
  rintro (run | run) b member finished live <;> obtain ⟨frames, t, focus⟩ := finished
  · cases shareShape_revised run b member with
    | dead dead => exact absurd live dead
    | done k n m equal => exact ⟨_, _, rfl, equal⟩
    | _ => simp_all [memoAt, callBranch]
  · cases valueShape_revised run b member with
    | dead dead => exact absurd live dead
    | done k n' m equal => exact ⟨_, _, rfl, equal⟩
    | _ => simp_all [callBranch]

/-! ### Resuming keeps the effects made; restarting repeats them -/

/-! ### The answers themselves -/

/-- **A reading of a pair is a pair of readings.** -/
theorem reading_pair {X : Type} {target : X → MetaArity MSig} {A B : Term (signature MSig target) [] ()}
    {g : MClosed} (read : tupleAt [symAt "Pair", A, B] = Rigid.includeTerm target g) :
    ∃ g₁ g₂, g = ctuple [csym "Pair", g₁, g₂] ∧ Rigid.includeTerm target g₁ = A ∧
      Rigid.includeTerm target g₂ = B := by
  cases g with
  | var position => exact nomatch position
  | op o args =>
      simp only [tupleAt, tupleArgsAt, List.length, Rigid.includeTerm] at read
      injection read with _ _ hop hargs
      injection hop with ho
      subst ho
      rcases args with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | _⟩⟩⟩
      simp only [Rigid.includeArgs] at hargs
      injection hargs with _ _ _ _ h₀ rest
      injection rest with _ _ _ _ h₁ rest'
      injection rest' with _ _ _ _ h₂ _
      refine ⟨g₁, g₂, ?_, h₁.symm, h₂.symm⟩
      have pair : Rigid.includeTerm target g₀ = Rigid.includeTerm target (csym "Pair") := h₀.symm
      rw [Rigid.include_injective _ _ _ pair]
      rfl

/-- **Every reading is a diagonal pair**: each answer of the bag reads as `(Pair g g)`. -/
def AllDiagonal (A : Multiset (Set MClosed)) : Prop := ∀ s ∈ A, ∀ x ∈ s, ∃ g, x = ctuple [csym "Pair", g, g]

/-- An answer whose components its store entails equal reads only as diagonal pairs. -/
theorem answer_diagonal {b : Branch mkeys [] () MTy} {a a' : MData}
    (focus : b.focus = .value (tuple [sym "Pair", a, a'])) (equal : EntailsEq b.store a a') :
    ∀ x ∈ Branch.answer (D := D) b, ∃ g, x = ctuple [csym "Pair", g, g] := by
  rintro x ⟨t, same, X, target, σ, solved, read⟩
  rw [focus] at same
  injection same with ht
  subst ht
  have shape : tupleAt [symAt "Pair", instantiate σ a, instantiate σ a'] = Rigid.includeTerm target x := read
  obtain ⟨g₁, g₂, rfl, h₁, h₂⟩ := reading_pair shape
  have same : g₁ = g₂ := Rigid.include_injective _ _ _ (h₁.trans ((equal target σ solved).trans h₂.symm))
  exact ⟨g₁, by rw [same]⟩

/-- **The outcomes of sharing and of evaluating once are diagonal, for every operand**: every reading of
every answer of every quiescent run of `(use Share (color))` and `(use Value (color))` is a pair of one
value with itself, whatever `(color)` is revised to. -/
theorem outcomes_diagonal (body : Comp mkeys [] () MTy) :
    (∀ A ∈ SharedWorld.Outcomes D (Pat body) supply (start "Share"), AllDiagonal A) ∧
      (∀ A ∈ SharedWorld.Outcomes D (Pat body) supply (start "Value"), AllDiagonal A) := by
  constructor
  · rintro A ⟨C, run, -, rfl⟩ s member x xmem
    obtain ⟨b, bmem, rfl⟩ := Multiset.mem_map.mp member
    obtain ⟨bin, fin, live⟩ := Multiset.mem_filter.mp bmem
    obtain ⟨a, a', focus, equal⟩ := share_keeps_uses_equal body run b bin fin live
    exact answer_diagonal focus equal x xmem
  · rintro A ⟨C, run, -, rfl⟩ s member x xmem
    obtain ⟨b, bmem, rfl⟩ := Multiset.mem_map.mp member
    obtain ⟨bin, fin, live⟩ := Multiset.mem_filter.mp bmem
    obtain ⟨a, a', focus, equal⟩ := value_keeps_uses_equal body run b bin fin live
    exact answer_diagonal focus equal x xmem

/-- **By name the outcomes are not diagonal** for `(superpose 1 2)`. -/
theorem name_outcomes_not_diagonal :
    ¬ ∀ A ∈ SharedWorld.Outcomes D (Pat (bagBody [cnum 1, cnum 2])) supply (start "Fresh"), AllDiagonal A := by
  intro all
  have square := all (prodBag [cnum 1, cnum 2] [cnum 1, cnum 2]) (by rw [fresh_bag]; exact Set.mem_singleton _)
  obtain ⟨g, same⟩ := square (pairOf (cnum 1) (cnum 2)) (mem_prodBag.mpr ⟨cnum 1, by simp, cnum 2, by simp, rfl⟩)
    (ctuple [csym "Pair", cnum 1, cnum 2]) rfl
  have parts := pairOf_inj (show pairOf (cnum 1) (cnum 2) = pairOf g g by rw [pairOf, pairOf, same])
  have numbers : cnum 1 = cnum 2 := parts.1.trans parts.2.symm
  simp only [cnum] at numbers
  injection numbers with _ _ op _
  injection op with values
  exact absurd values (by decide)

/-! ## Writes for every bag of values -/

/-- **The operand that writes `tick` and then chooses among the bag `vs`.** -/
def writeBody (vs : List MClosed) : Comp mkeys [] () MTy := .add spSeen (sym "tick") (bagBody vs)

/-- **The positions of the selector for the writing operand**, with the answers and the writes each
alternative will still make. By name the operand runs once for the first use and once more for each of
its values. -/
inductive WPos (vs : List MClosed) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop
  | s0 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) :
      WPos vs ⟨H, .eval (.apply (useOf x)), [], []⟩ (diagBag vs) 1 (2 * vs.length + 13)
  | s1 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k : ℕ) :
      WPos vs (cb k H (useOf x) [] [] shareE) (diagBag vs) 1 (2 * vs.length + 12)
  | s2 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      WPos vs ⟨callSIn H x k, .eval (restAt k d), [], pendAt k d⟩ (diagBag vs) 1 (2 * vs.length + 11)
  | s3 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      WPos vs ⟨callSIn H x k, .eval (.force (cellAt k d)), [frameAt k d], pendAt k d⟩ (diagBag vs) 1 (2 * vs.length + 10)
  | s4 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      WPos vs ⟨callSIn H x k, .eval (.run (codeSAt k)), memoAt k d, []⟩ (diagBag vs) 1 (2 * vs.length + 9)
  | s5 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      WPos vs ⟨callSIn H x k, .eval (.apply color), memoAt k d, []⟩ (diagBag vs) 1 (2 * vs.length + 8)
  | sW {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) :
      WPos vs ⟨colorStoreS H x k, .eval (writeBody vs), memoAt k d, []⟩ (diagBag vs) 1 (2 * vs.length + 7)
  | sOp {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (ws : List MClosed) :
      WPos vs ⟨colorStoreS H x k, .eval (bagBody ws), memoAt k d, []⟩ (diagBag ws) 0 (2 * ws.length + 6)
  | s7 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) :
      WPos vs ⟨colorStoreS H x k, .eval (.ret (incl g)), memoAt k d, []⟩ {pairOf g g} 0 7
  | s8 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) :
      WPos vs ⟨colorStoreS H x k, .value (incl g), memoAt k d, []⟩ {pairOf g g} 0 6
  | s9 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) :
      WPos vs ⟨cellStoreG H x k d g, .value (incl g), [frameAt k d], []⟩ {pairOf g g} 0 5
  | s10 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨aStoreG H x k d g n, .eval (.let_ [1, 101, 2] (bS0At k) (.force (cellAt k d)) (.ret (tuple [sym "Pair", aSIn k n, bS0At k]))), [], []⟩ {pairOf g g} 0 4
  | s11 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨aStoreG H x k d g n, .eval (.force (cellAt k d)), [frameBSAt k n], []⟩ {pairOf g g} 0 3
  | s12 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨aStoreG H x k d g n, .value (cellAt k d), [frameBSAt k n], []⟩ {pairOf g g} 0 2
  | s13 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n m : ℕ) :
      WPos vs ⟨bStoreG H x k d g n m, .eval (.ret (tuple [sym "Pair", aSIn k n, bSIn k m])), [], []⟩ {pairOf g g} 0 1
  | s14 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Share" H x) (k d : ℕ) (g : MClosed) (n m : ℕ) :
      WPos vs ⟨bStoreG H x k d g n m, .value (tuple [sym "Pair", aSIn k n, bSIn k m]), [], []⟩ {pairOf g g} 0 0
  | f0 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) :
      WPos vs ⟨H, .eval (.apply (useOf x)), [], []⟩ (prodBag vs vs) (1 + vs.length) (4 * vs.length + 13)
  | f1 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) :
      WPos vs (cb c H (useOf x) [] [] freshE) (prodBag vs vs) (1 + vs.length) (4 * vs.length + 12)
  | f2 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) :
      WPos vs ⟨callFIn H x c, .eval (.run (codeFAt c)), [frameAFAt c], []⟩ (prodBag vs vs) (1 + vs.length) (4 * vs.length + 11)
  | f3 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) :
      WPos vs ⟨callFIn H x c, .eval (.apply color), [frameAFAt c], []⟩ (prodBag vs vs) (1 + vs.length) (4 * vs.length + 10)
  | fW {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) :
      WPos vs ⟨colorStoreF H x c, .eval (writeBody vs), [frameAFAt c], []⟩ (prodBag vs vs) (1 + vs.length) (4 * vs.length + 9)
  | fOp {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (ws : List MClosed) :
      WPos vs ⟨colorStoreF H x c, .eval (bagBody ws), [frameAFAt c], []⟩ (prodBag vs ws) ws.length (2 * ws.length + 2 * vs.length + 8)
  | f5 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) :
      WPos vs ⟨colorStoreF H x c, .eval (.ret (incl g)), [frameAFAt c], []⟩ (rowBag g vs) 1 (2 * vs.length + 9)
  | f6 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) :
      WPos vs ⟨colorStoreF H x c, .value (incl g), [frameAFAt c], []⟩ (rowBag g vs) 1 (2 * vs.length + 8)
  | f7 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨firstStoreG H x c g n, .eval (.let_ [1, 102, 2] (bFc c) (.run (codeFAt c)) (.ret (tuple [sym "Pair", aFIn c n, bFc c]))), [], []⟩ (rowBag g vs) 1 (2 * vs.length + 7)
  | f8 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨firstStoreG H x c g n, .eval (.run (codeFAt c)), [frameBFAt c n], []⟩ (rowBag g vs) 1 (2 * vs.length + 6)
  | f9 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨firstStoreG H x c g n, .eval (.apply color), [frameBFAt c n], []⟩ (rowBag g vs) 1 (2 * vs.length + 5)
  | fW2 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨secondColorG H x c g n, .eval (writeBody vs), [frameBFAt c n], []⟩ (rowBag g vs) 1 (2 * vs.length + 4)
  | fOp2 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (ws : List MClosed) :
      WPos vs ⟨secondColorG H x c g n, .eval (bagBody ws), [frameBFAt c n], []⟩ (rowBag g ws) 0 (2 * ws.length + 2)
  | f11 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) :
      WPos vs ⟨secondColorG H x c g n, .eval (.ret (incl h)), [frameBFAt c n], []⟩ {pairOf g h} 0 3
  | f12 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) :
      WPos vs ⟨secondColorG H x c g n, .value (incl h), [frameBFAt c n], []⟩ {pairOf g h} 0 2
  | f13 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) (m : ℕ) :
      WPos vs ⟨lastStoreG H x c g n h m, .eval (.ret (tuple [sym "Pair", aFIn c n, bFIn c m])), [], []⟩ {pairOf g h} 0 1
  | f14 {H : List (Constraint mkeys [] ())} {x : MData} (arg : ModeArg "Fresh" H x) (c : ℕ) (g : MClosed) (n : ℕ) (h : MClosed) (m : ℕ) :
      WPos vs ⟨lastStoreG H x c g n h m, .value (tuple [sym "Pair", aFIn c n, bFIn c m]), [], []⟩ {pairOf g h} 0 0
  | v0  : WPos vs ⟨[], .eval (.apply (call "Value")), [], []⟩ (diagBag vs) 1 (2 * vs.length + 13)
  | v1 (k : ℕ) : WPos vs (cb k [] (call "Value") [] [] valueE) (diagBag vs) 1 (2 * vs.length + 12)
  | v2 (k : ℕ) :
      WPos vs ⟨callVIn k, .eval (.run (codeVAt k)), [frameVAt k], []⟩ (diagBag vs) 1 (2 * vs.length + 11)
  | v3 (k : ℕ) :
      WPos vs ⟨callVIn k, .eval (.apply color), [frameVAt k], []⟩ (diagBag vs) 1 (2 * vs.length + 10)
  | vW (k : ℕ) :
      WPos vs ⟨colorStoreV k, .eval (writeBody vs), [frameVAt k], []⟩ (diagBag vs) 1 (2 * vs.length + 9)
  | vOp (k : ℕ) (ws : List MClosed) :
      WPos vs ⟨colorStoreV k, .eval (bagBody ws), [frameVAt k], []⟩ (diagBag ws) 0 (2 * ws.length + 8)
  | v5 (k : ℕ) (g : MClosed) :
      WPos vs ⟨colorStoreV k, .eval (.ret (incl g)), [frameVAt k], []⟩ {pairOf g g} 0 9
  | v6 (k : ℕ) (g : MClosed) : WPos vs ⟨colorStoreV k, .value (incl g), [frameVAt k], []⟩ {pairOf g g} 0 8
  | v7 (k : ℕ) (g : MClosed) (n : ℕ) : WPos vs ⟨vStoreG k g n, .eval (restV1 k n), [], []⟩ {pairOf g g} 0 7
  | v8 (k : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨vStoreG k g n, .eval (.ret (vIn k n)), [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], []⟩ {pairOf g g} 0 6
  | v9 (k : ℕ) (g : MClosed) (n : ℕ) :
      WPos vs ⟨vStoreG k g n, .value (vIn k n), [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], []⟩ {pairOf g g} 0 5
  | v10 (k : ℕ) (g : MClosed) (n n' : ℕ) :
      WPos vs ⟨vaStoreG k g n n', .eval (restV3 k n n'), [], []⟩ {pairOf g g} 0 4
  | v11 (k : ℕ) (g : MClosed) (n n' : ℕ) :
      WPos vs ⟨vaStoreG k g n n', .eval (.ret (vIn k n)), [frameVB k n'], []⟩ {pairOf g g} 0 3
  | v12 (k : ℕ) (g : MClosed) (n n' : ℕ) :
      WPos vs ⟨vaStoreG k g n n', .value (vIn k n), [frameVB k n'], []⟩ {pairOf g g} 0 2
  | v13 (k : ℕ) (g : MClosed) (n n' m : ℕ) :
      WPos vs ⟨vbStoreG k g n n' m, .eval (.ret (tuple [sym "Pair", aVIn k n', bVIn k m])), [], []⟩ {pairOf g g} 0 1
  | v14 (k : ℕ) (g : MClosed) (n n' m : ℕ) :
      WPos vs ⟨vbStoreG k g n n' m, .value (tuple [sym "Pair", aVIn k n', bVIn k m]), [], []⟩ {pairOf g g} 0 0
  | o0 : WPos vs ⟨[], .eval (.apply (call "Other")), [], []⟩ {otherAnswer} 0 1
  | o1 : WPos vs ⟨[], .value (call "Other"), [], []⟩ {otherAnswer} 0 0

theorem writeBody_inst (σ : Assignment (fam mkeys) (fam mkeys)) (vs : List MClosed) :
    (writeBody vs).inst σ = writeBody vs := by
  show Comp.add (instantiate σ spSeen) (instantiate σ (sym "tick")) ((bagBody vs).inst σ) = _
  rw [bagBody_inst, spSeen, Rigid.instantiate_include]
  rfl

theorem cb_colorAt_write (n : ℕ) (K : List (Constraint mkeys [] ())) (fs : List (Frame mkeys [] () MTy))
    (ps : List (MData × Comp mkeys [] () MTy)) (vs : List MClosed) :
    cb n K color fs ps (colorAt (writeBody vs)) = ⟨K ++ [(color, color)], .eval (writeBody vs), fs, ps⟩ := by
  show (⟨K ++ [(instantiate (copyAt mkeys n) color, color)], .eval ((writeBody vs).inst (copyAt mkeys n)), fs, ps⟩ :
    Branch mkeys [] () MTy) = _
  rw [writeBody_inst]
  rfl

theorem countFutures_single_zero {Pos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop}
    {b : Branch mkeys [] () MTy} {G e r} (pos : Pos b G e r) : CountFutures (D := D) Pos {b} (G + 0) e {r} := by
  simpa using CountFutures.single (D := D) pos

theorem live_wpos {vs : List MClosed} {b : Branch mkeys [] () MTy} {G e r} (pos : WPos vs b G e r) :
    Solvable b.store := by
  cases pos with
  | v0 | o0 | o1 => exact live_nil
  | @s0 H x arg => exact solvable_of_append (live_callSIn arg 0)
  | @s1 H x arg k | @s2 H x arg k _ | @s3 H x arg k _ | @s4 H x arg k _ | @s5 H x arg k _ =>
      exact live_callSIn arg k
  | @sW H x arg k _ | @sOp H x arg k _ _ | @s7 H x arg k _ _ | @s8 H x arg k _ _ => exact live_colorStoreS arg k
  | @s9 H x arg k d g => exact solvable_of_append (solvable_of_append (live_shareFinalG arg k d g 0 0))
  | @s10 H x arg k d g n | @s11 H x arg k d g n | @s12 H x arg k d g n =>
      exact solvable_of_append (live_shareFinalG arg k d g n 0)
  | @s13 H x arg k d g n m | @s14 H x arg k d g n m => exact live_shareFinalG arg k d g n m
  | @f0 H x arg => exact solvable_of_append (live_callFIn arg 0)
  | @f1 H x arg c | @f2 H x arg c | @f3 H x arg c => exact live_callFIn arg c
  | @fW H x arg c | @fOp H x arg c _ | @f5 H x arg c _ | @f6 H x arg c _ => exact live_colorStoreF arg c
  | @f7 H x arg c g n | @f8 H x arg c g n | @f9 H x arg c g n =>
      exact solvable_of_append (solvable_of_append (live_freshFinalG arg c g n g 0))
  | @fW2 H x arg c g n | @fOp2 H x arg c g n _ | @f11 H x arg c g n _ | @f12 H x arg c g n _ =>
      exact live_secondColorG arg c g n
  | @f13 H x arg c g n h m | @f14 H x arg c g n h m => exact live_freshFinalG arg c g n h m
  | v1 k | v2 k | v3 k => exact solvable_of_append (live_callVIn k)
  | vW k | vOp k _ | v5 k _ | v6 k _ => exact live_callVIn k
  | v7 k g n | v8 k g n | v9 k g n => exact solvable_of_append (solvable_of_append (live_valueFinalG k g n 0 0))
  | v10 k g n n' | v11 k g n n' | v12 k g n n' => exact solvable_of_append (live_valueFinalG k g n n' 0)
  | v13 k g n n' m | v14 k g n n' m => exact live_valueFinalG k g n n' m

/-- **Every move of the selector for the writing operand conserves its predictions**: the answers, and
the rows written plus the writes to come. -/
theorem wpos_move {vs : List MClosed} {b : Branch mkeys [] () MTy} {G e r} (pos : WPos vs b G e r)
    {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () MTy)}
    (moved : Move D (Pat (writeBody vs)) supply w b w' bs) :
    ∃ L dead E R, bs = L + dead ∧ CountFutures (D := D) (WPos vs) L G E R ∧ writes w' + E = writes w + e ∧
      (∀ s ∈ R, s < r) ∧ ∀ d ∈ dead, ¬ Solvable d.store := by
  cases pos with
  | @s0 H x arg =>
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨shareE, by simp [Pat], live_callSIn arg w.scope⟩
      refine ⟨{cb w.scope H (useOf x) [] [] shareE}, _, _, _, ?_, CountFutures.single (.s1 arg w.scope), rfl,
        by intro s hs; simp at hs ⊢; omega, deadShareCallIn (body := writeBody vs) arg w.scope⟩
      rw [bagAt_shareOf (writeBody vs) w.scope H (useOf x) [] [], Multiset.singleton_add]
  | @s1 H x arg k =>
      obtain ⟨rfl, rfl⟩ := delay_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s2 arg k w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s2 H x arg k d =>
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s3 arg k d), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s3 H x arg k d =>
      obtain ⟨rfl, rfl⟩ := forceOne_inv rfl moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s4 arg k d), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s4 H x arg k d =>
      obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
      have code : instantiate θ (codeSAt k) = color :=
        code_of_call (mode := "Share") (sc := [k]) (site := [101]) (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
      refine ⟨{⟨callSIn H x k, .eval (.apply color), memoAt k d, []⟩}, 0, _, _, ?_, CountFutures.single (.s5 arg k d),
        rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨callSIn H x k, .eval (.apply (instantiate θ (codeSAt k))), memoAt k d, []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | @s5 H x arg k d =>
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt (writeBody vs), by simp [Pat], live_colorStoreS arg k⟩
      refine ⟨{⟨colorStoreS H x k, .eval (writeBody vs), memoAt k d, []⟩}, deadColorAt w.scope (callSIn H x k) (memoAt k d), _, _, ?_,
        CountFutures.single (.sW arg k d), rfl, by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (writeBody vs) w.scope (callSIn H x k) (memoAt k d) []).trans
        (by rw [cb_colorAt_write, Multiset.singleton_add]; rfl)
  | @sW H x arg k d =>
      obtain ⟨h, addressed, rfl, rfl⟩ := add_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.sOp arg k d vs), ?_, by intro s hs; simp at hs ⊢; omega, by simp⟩
      · exact (add_zero _).symm
      · have more := writes_add (w := w) addressed (sym "tick")
        omega
  | @sOp H x arg k d ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · obtain ⟨rfl, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, 0, rfl, CountFutures.zero, rfl, by simp, by simp⟩
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, _, ?_, countFutures_single_zero (.s8 arg k d g), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨rfl, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, _, ?_, CountFutures.cons (.s7 arg k d g) (CountFutures.single (.sOp arg k d (h :: rest))), rfl,
          by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | @s7 H x arg k d g =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s8 arg k d g), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s8 H x arg k d g =>
      obtain ⟨rfl, rfl⟩ := memo_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s9 arg k d g), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s9 H x arg k d g =>
      obtain ⟨rfl, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s10 arg k d g w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s10 H x arg k d g n =>
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s11 arg k d g n), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s11 H x arg k d g n =>
      obtain ⟨rfl, rfl⟩ := forceDone_inv rfl moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s12 arg k d g n), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s12 H x arg k d g n =>
      obtain ⟨rfl, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s13 arg k d g n w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s13 H x arg k d g n m =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.s14 arg k d g n m), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @s14 H x arg k d g n m => exact (finished_inv moved).elim
  | @f0 H x arg =>
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨freshE, by simp [Pat], live_callFIn arg w.scope⟩
      refine ⟨{cb w.scope H (useOf x) [] [] freshE}, _, _, _, ?_, CountFutures.single (.f1 arg w.scope), rfl,
        by intro s hs; simp at hs ⊢; omega, deadFreshCallIn (body := writeBody vs) arg w.scope⟩
      rw [bagAt_freshOf (writeBody vs) w.scope H (useOf x) [] [], Multiset.singleton_add]
  | @f1 H x arg c =>
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.f2 arg c), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f2 H x arg c =>
      obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
      have code : instantiate θ (codeFAt c) = color :=
        code_of_call (mode := "Fresh") (sc := [c]) (site := [102]) (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
      refine ⟨{⟨callFIn H x c, .eval (.apply color), [frameAFAt c], []⟩}, 0, _, _, ?_, CountFutures.single (.f3 arg c),
        rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨callFIn H x c, .eval (.apply (instantiate θ (codeFAt c))), [frameAFAt c], []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | @f3 H x arg c =>
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt (writeBody vs), by simp [Pat], live_colorStoreF arg c⟩
      refine ⟨{⟨colorStoreF H x c, .eval (writeBody vs), [frameAFAt c], []⟩}, deadColorAt w.scope (callFIn H x c) ([frameAFAt c]), _, _, ?_,
        CountFutures.single (.fW arg c), rfl, by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (writeBody vs) w.scope (callFIn H x c) ([frameAFAt c]) []).trans
        (by rw [cb_colorAt_write, Multiset.singleton_add]; rfl)
  | @fW H x arg c =>
      obtain ⟨h, addressed, rfl, rfl⟩ := add_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.fOp arg c vs), ?_, by intro s hs; simp at hs ⊢; omega, by simp⟩
      · exact (add_zero _).symm
      · have more := writes_add (w := w) addressed (sym "tick")
        omega
  | @fOp H x arg c ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · obtain ⟨rfl, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, 0, rfl, CountFutures.zero, rfl, by simp, by simp⟩
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, _, ?_, countFutures_single_zero (.f6 arg c g), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨rfl, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, _, ?_, CountFutures.cons (.f5 arg c g) (CountFutures.single (.fOp arg c (h :: rest))), by simp; omega,
          by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | @f5 H x arg c g =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.f6 arg c g), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f6 H x arg c g =>
      obtain ⟨rfl, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.f7 arg c g w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f7 H x arg c g n =>
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.f8 arg c g n), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f8 H x arg c g n =>
      obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
      have code : instantiate θ (codeFAt c) = color :=
        code_of_call (mode := "Fresh") (sc := [c]) (site := [102]) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) principal.1
      refine ⟨{⟨firstStoreG H x c g n, .eval (.apply color), [frameBFAt c n], []⟩}, 0, _, _, ?_, CountFutures.single (.f9 arg c g n),
        rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨firstStoreG H x c g n, .eval (.apply (instantiate θ (codeFAt c))), [frameBFAt c n], []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | @f9 H x arg c g n =>
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt (writeBody vs), by simp [Pat], live_secondColorG arg c g n⟩
      refine ⟨{⟨secondColorG H x c g n, .eval (writeBody vs), [frameBFAt c n], []⟩}, deadColorAt w.scope (firstStoreG H x c g n) ([frameBFAt c n]), _, _, ?_,
        CountFutures.single (.fW2 arg c g n), rfl, by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (writeBody vs) w.scope (firstStoreG H x c g n) ([frameBFAt c n]) []).trans
        (by rw [cb_colorAt_write, Multiset.singleton_add]; rfl)
  | @fW2 H x arg c g n =>
      obtain ⟨h, addressed, rfl, rfl⟩ := add_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.fOp2 arg c g n vs), ?_, by intro s hs; simp at hs ⊢; omega, by simp⟩
      · exact (add_zero _).symm
      · have more := writes_add (w := w) addressed (sym "tick")
        omega
  | @fOp2 H x arg c g n ws =>
      rcases ws with _ | ⟨u, _ | ⟨u2, rest⟩⟩
      · obtain ⟨rfl, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, 0, rfl, CountFutures.zero, rfl, by simp, by simp⟩
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, _, ?_, countFutures_single_zero (.f12 arg c g n u), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨rfl, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, _, ?_, CountFutures.cons (.f11 arg c g n u) (CountFutures.single (.fOp2 arg c g n (u2 :: rest))),
          rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | @f11 H x arg c g n h =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.f12 arg c g n h), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f12 H x arg c g n h =>
      obtain ⟨rfl, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.f13 arg c g n h w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f13 H x arg c g n h m =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.f14 arg c g n h m), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | @f14 H x arg c g n h m => exact (finished_inv moved).elim
  | v0 =>
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨valueE, by simp [Pat], solvable_of_append (live_callVIn w.scope)⟩
      refine ⟨{cb w.scope [] (call "Value") [] [] valueE}, _, _, _, ?_, CountFutures.single (.v1 w.scope), rfl,
        by intro s hs; simp at hs ⊢; omega, deadValueCall (writeBody vs) w.scope⟩
      exact (bagAt_valueOf (writeBody vs) w.scope [] (call "Value") [] []).trans (Multiset.singleton_add _ _).symm
  | v1 k =>
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v2 k), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v2 k =>
      obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
      have code : instantiate θ (codeVAt k) = color :=
        code_of_call (mode := "Value") (sc := [k]) (site := [103]) (y := sym "Value") (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
      refine ⟨{⟨callVIn k, .eval (.apply color), [frameVAt k], []⟩}, 0, _, _, ?_, CountFutures.single (.v3 k),
        rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      rw [add_zero]
      change ({⟨callVIn k, .eval (.apply (instantiate θ (codeVAt k))), [frameVAt k], []⟩} :
        Multiset (Branch mkeys [] () MTy)) = _
      rw [code]
  | v3 k =>
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt (writeBody vs), by simp [Pat], live_callVIn k⟩
      refine ⟨{⟨colorStoreV k, .eval (writeBody vs), [frameVAt k], []⟩}, deadColorAt w.scope (callVIn k) ([frameVAt k]), _, _, ?_,
        CountFutures.single (.vW k), rfl, by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
      exact (bagAt_color (writeBody vs) w.scope (callVIn k) ([frameVAt k]) []).trans
        (by rw [cb_colorAt_write, Multiset.singleton_add]; rfl)
  | vW k =>
      obtain ⟨h, addressed, rfl, rfl⟩ := add_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.vOp k vs), ?_, by intro s hs; simp at hs ⊢; omega, by simp⟩
      · exact (add_zero _).symm
      · have more := writes_add (w := w) addressed (sym "tick")
        omega
  | vOp k ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · obtain ⟨rfl, rfl⟩ := fail_inv moved
        exact ⟨0, 0, 0, 0, rfl, CountFutures.zero, rfl, by simp, by simp⟩
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        refine ⟨_, 0, _, _, ?_, countFutures_single_zero (.v6 k g), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
      · obtain ⟨rfl, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, _, ?_, CountFutures.cons (.v5 k g) (CountFutures.single (.vOp k (h :: rest))), rfl,
          by intro s hs; simp at hs ⊢; omega, by simp⟩
        exact (add_zero _).symm
  | v5 k g =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v6 k g), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v6 k g =>
      obtain ⟨rfl, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v7 k g w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v7 k g n =>
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v8 k g n), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v8 k g n =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v9 k g n), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v9 k g n =>
      obtain ⟨rfl, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v10 k g n w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v10 k g n n' =>
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v11 k g n n'), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v11 k g n n' =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v12 k g n n'), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v12 k g n n' =>
      obtain ⟨rfl, rfl⟩ := letBind_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v13 k g n n' w.scope), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v13 k g n n' m =>
      obtain ⟨rfl, rfl⟩ := ret_inv moved
      refine ⟨_, 0, _, _, ?_, CountFutures.single (.v14 k g n n' m), rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | v14 k g n n' m => exact (finished_inv moved).elim
  | o0 =>
      obtain ⟨rfl, rfl⟩ := unmatched_inv moved (other_unmatched (writeBody vs) _)
      refine ⟨_, 0, _, _, ?_, CountFutures.single .o1, rfl, by intro s hs; simp at hs ⊢; omega, by simp⟩
      exact (add_zero _).symm
  | o1 => exact (finished_inv moved).elim

theorem wpos_progress {vs : List MClosed} {b : Branch mkeys [] () MTy} {G e r} (pos : WPos vs b G e r)
    (unfinished : ¬ Branch.Finished (D := D) b) (w : World mkeys [] ()) :
    ∃ w' bs, Move D (Pat (writeBody vs)) supply w b w' bs := by
  cases pos with
  | s2 _ _ _ | s10 _ _ _ _ _ | f1 _ _ | f7 _ _ _ _ | v1 _ | v7 _ _ _ | v10 _ _ _ _ =>
      exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
  | s7 _ _ _ _ | s13 _ _ _ _ _ _ | f5 _ _ _ | f11 _ _ _ _ _ | f13 _ _ _ _ _ _ | v5 _ _
    | v8 _ _ _ | v11 _ _ _ _ | v13 _ _ _ _ _ => exact ⟨_, _, .ret _ _ _ _ _⟩
  | s9 _ _ _ _ | s12 _ _ _ _ _ | f6 _ _ _ | f12 _ _ _ _ _ | v6 _ _ | v9 _ _ _ | v12 _ _ _ _ =>
      exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
  | @s0 H x arg => exact ⟨_, _, .apply _ _ _ _ _ ⟨shareE, by simp [Pat], live_callSIn arg w.scope⟩⟩
  | s1 _ _ => exact ⟨_, _, .delay _ _ _ _ _ _ _ _⟩
  | @s3 H x arg k d => exact ⟨_, _, .forcePending _ _ _ (cellAt k d) _ _ [] [] (fun _ _ _ => rfl)⟩
  | @s4 H x arg k d =>
      obtain ⟨θ, principal⟩ := principal_callIn (site := [101]) (by decide) arg k
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | @s5 H x arg k d =>
      exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (writeBody vs), by simp [Pat], live_colorStoreS arg k⟩⟩
  | @sW H x arg k d => exact ⟨_, _, .add _ _ _ _ _ _ _ _ (seen_determined (live_colorStoreS arg k))⟩
  | @fW H x arg c => exact ⟨_, _, .add _ _ _ _ _ _ _ _ (seen_determined (live_colorStoreF arg c))⟩
  | @fW2 H x arg c g n => exact ⟨_, _, .add _ _ _ _ _ _ _ _ (seen_determined (live_secondColorG arg c g n))⟩
  | vW k => exact ⟨_, _, .add _ _ _ _ _ _ _ _ (seen_determined (live_callVIn k))⟩
  | @sOp H x arg k d ws | @fOp H x arg k ws | @fOp2 H x arg k _ _ ws | vOp k ws =>
      rcases ws with _ | ⟨g, _ | ⟨h, rest⟩⟩
      · exact ⟨_, _, .fail _ _ _ _⟩
      · exact ⟨_, _, .ret _ _ _ _ _⟩
      · exact ⟨_, _, .choice _ _ _ _ _ _⟩
  | s8 _ _ _ _ => exact ⟨_, _, .memo _ _ _ _ _ _⟩
  | s11 _ _ _ _ _ => exact ⟨_, _, .forceDone _ _ _ _ _ (fun _ member => by cases member)⟩
  | s14 _ _ _ _ _ _ | f14 _ _ _ _ _ _ | v14 _ _ _ _ _ => exact (unfinished ⟨rfl, _, rfl⟩).elim
  | @f0 H x arg => exact ⟨_, _, .apply _ _ _ _ _ ⟨freshE, by simp [Pat], live_callFIn arg w.scope⟩⟩
  | @f2 H x arg c =>
      obtain ⟨θ, principal⟩ := principal_callIn (site := [102]) (by decide) arg c
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | @f3 H x arg c =>
      exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (writeBody vs), by simp [Pat], live_colorStoreF arg c⟩⟩
  | @f8 H x arg c g n =>
      obtain ⟨θ, principal⟩ := principal_firstInG arg c g n
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | @f9 H x arg c g n =>
      exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (writeBody vs), by simp [Pat], live_secondColorG arg c g n⟩⟩
  | v0 => exact ⟨_, _, .apply _ _ _ _ _ ⟨valueE, by simp [Pat], solvable_of_append (live_callVIn w.scope)⟩⟩
  | v2 k =>
      obtain ⟨θ, principal⟩ := principal_callIn (site := [103]) (by decide) .written k
      exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
  | v3 k => exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt (writeBody vs), by simp [Pat], live_callVIn k⟩⟩
  | o0 => exact ⟨_, _, .unmatched _ _ _ _ _ (other_unmatched (writeBody vs) w.scope)⟩
  | o1 => exact (unfinished ⟨rfl, _, rfl⟩).elim

theorem wpos_answer {vs : List MClosed} {b : Branch mkeys [] () MTy} {G e r} (pos : WPos vs b G e r)
    (finished : Branch.Finished (D := D) b) : G = {Branch.answer (D := D) b} ∧ e = 0 := by
  obtain ⟨frames, t, focus⟩ := finished
  cases pos with
  | @s14 H x arg k d g n m =>
      refine ⟨?_, rfl⟩
      exact bpos_answer (vs := vs) (.s14 arg k d g n m) ⟨frames, t, focus⟩
  | @f14 H x arg c g n h m =>
      refine ⟨?_, rfl⟩
      exact bpos_answer (vs := vs) (.f14 arg c g n h m) ⟨frames, t, focus⟩
  | v14 k g n n' m =>
      refine ⟨?_, rfl⟩
      exact bpos_answer (vs := vs) (.v14 k g n n' m) ⟨frames, t, focus⟩
  | o1 =>
      have determined : Determines ([] : List (Constraint mkeys [] ())) (call "Other")
          (ctuple [csym "use", csym "Other", ctuple [csym "color"]]) :=
        ⟨live_nil, fun _ _ _ => rfl⟩
      rw [answer_of_determines rfl determined]
      exact ⟨rfl, rfl⟩
  | _ => simp_all [memoAt, callBranch]

/-- **The position system for the writing operand, for every bag.** -/
def writeSystem (vs : List MClosed) : PredictionSystem D (Pat (writeBody vs)) supply (withWorld writes) :=
  PredictionSystem.ofCount writes (WPos vs) live_wpos (fun pos moved => wpos_move pos moved) wpos_progress
    wpos_answer

/-- **By name, effects multiply with the operand's choices.** For the operand that writes once and then
chooses among any bag `vs`: by need and by value every quiescent run answers the diagonal and has
written one row; by name it answers the square and has written `1 + n` rows, one for the first use
and one for the second use of each of the `n` values. -/
theorem writes_by_strategy_bag (vs : List MClosed) :
    EffectOutcomes (Pat (writeBody vs)) (start "Share") = {(diagBag vs, 1)} ∧
      EffectOutcomes (Pat (writeBody vs)) (start "Fresh") = {(prodBag vs vs, 1 + vs.length)} ∧
      EffectOutcomes (Pat (writeBody vs)) (start "Value") = {(diagBag vs, 1)} := by
  refine ⟨?_, ?_, ?_⟩
  · have begun := (writeSystem vs).predicts_count (spaces := sp) (WPos.s0 .written)
    rw [writes_initial, zero_add] at begun
    exact (writeSystem vs).count_outcomes begun
  · have begun := (writeSystem vs).predicts_count (spaces := sp) (WPos.f0 .written)
    rw [writes_initial, zero_add] at begun
    exact (writeSystem vs).count_outcomes begun
  · have begun := (writeSystem vs).predicts_count (spaces := sp) WPos.v0
    rw [writes_initial, zero_add] at begun
    exact (writeSystem vs).count_outcomes begun

/-! ### The writing revision as an instance -/

theorem addBody_eq : addBody = writeBody [cnum 1] := rfl

theorem diag1 : diagBag [cnum 1] = {pairAnswer 1 1} := add_zero _

theorem prod1 : prodBag [cnum 1] [cnum 1] = {pairAnswer 1 1} := by
  show ({pairOf (cnum 1) (cnum 1)} + 0) + 0 = {pairAnswer 1 1}
  simp only [add_zero]
  rfl

/-- **Writes tell need from name where answers cannot**: under the writing revision
`(= (color) (add-atom &seen tick 1))` every strategy answers `(Pair 1 1)`, but by need the row is
written once, at the first demand, by name once per use, and by value once, at the call; a call no
equation knows writes nothing. Each statement is exact: every quiescent run answers and writes so. -/
theorem writes_by_strategy :
    EffectOutcomes (Pat addBody) (start "Share") = {({pairAnswer 1 1}, 1)} ∧
      EffectOutcomes (Pat addBody) (start "Fresh") = {({pairAnswer 1 1}, 2)} ∧
      EffectOutcomes (Pat addBody) (start "Value") = {({pairAnswer 1 1}, 1)} ∧
      EffectOutcomes (Pat addBody) (start "Other") = {({otherAnswer}, 0)} := by
  obtain ⟨share, fresh, value⟩ := writes_by_strategy_bag [cnum 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← diag1]
    exact share
  · rw [← prod1]
    exact fresh
  · rw [← diag1]
    exact value
  · have begun := (writeSystem [cnum 1]).predicts_count (spaces := sp) WPos.o0
    rw [writes_initial, zero_add] at begun
    exact (writeSystem [cnum 1]).count_outcomes begun

/-- The answers of the quiescent runs are the first components of what they answer and write. -/
theorem outcomes_eq_image (Q : Program mkeys [] () MTy) (C : Config mkeys [] () MTy) :
    SharedWorld.Outcomes D Q supply C = Prod.fst '' EffectOutcomes Q C := by
  ext A
  constructor
  · rintro ⟨C', run, quiescent, rfl⟩
    exact ⟨(Config.answers (D := D) C', writes C'.world), ⟨C', run, quiescent, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨A', n⟩, ⟨C', run, quiescent, answered, -⟩, rfl⟩
    exact ⟨C', run, quiescent, answered⟩

/-- **The answers identify the three strategies under the writing revision**: the writes separate by
name from the other two (`writes_by_strategy`), and the live revision of `(color)` separates all three
(`what_changes`). Each observer refines the one before. -/
theorem answers_identify_strategies :
    SharedWorld.Outcomes D (Pat addBody) supply (start "Share") = {{pairAnswer 1 1}} ∧
      SharedWorld.Outcomes D (Pat addBody) supply (start "Fresh") = {{pairAnswer 1 1}} ∧
      SharedWorld.Outcomes D (Pat addBody) supply (start "Value") = {{pairAnswer 1 1}} := by
  obtain ⟨share, fresh, value, -⟩ := writes_by_strategy
  refine ⟨?_, ?_, ?_⟩
  · rw [outcomes_eq_image, share, Set.image_singleton]
  · rw [outcomes_eq_image, fresh, Set.image_singleton]
  · rw [outcomes_eq_image, value, Set.image_singleton]

/-- **Resuming keeps the effects made, restarting repeats them**, at any pause. Under the writing
revision `(= (color) (add-atom &seen tick 1))`, pause a run of `(use m (color))` at any configuration
`C`. Resumed, every quiescent run answers `(Pair 1 1)` and has written in all one row by need, two by
name and one by value, exactly as from the start: no write made before the pause is lost or repeated.
Restarted in the paused world, the query writes the same number again on top of the rows already
written. -/
theorem resume_versus_restart_writes {C : Config mkeys [] () MTy} :
    (Runs D (Pat addBody) supply (start "Share") C →
      EffectOutcomes (Pat addBody) C = {({pairAnswer 1 1}, 1)} ∧
        EffectOutcomes (Pat addBody) ⟨C.world, {⟨[], .eval (query "Share"), [], []⟩}⟩ =
          {({pairAnswer 1 1}, writes C.world + 1)}) ∧
    (Runs D (Pat addBody) supply (start "Fresh") C →
      EffectOutcomes (Pat addBody) C = {({pairAnswer 1 1}, 2)} ∧
        EffectOutcomes (Pat addBody) ⟨C.world, {⟨[], .eval (query "Fresh"), [], []⟩}⟩ =
          {({pairAnswer 1 1}, writes C.world + 2)}) ∧
    (Runs D (Pat addBody) supply (start "Value") C →
      EffectOutcomes (Pat addBody) C = {({pairAnswer 1 1}, 1)} ∧
        EffectOutcomes (Pat addBody) ⟨C.world, {⟨[], .eval (query "Value"), [], []⟩}⟩ =
          {({pairAnswer 1 1}, writes C.world + 1)}) := by
  refine ⟨fun run => ⟨?_, ?_⟩, fun run => ⟨?_, ?_⟩, fun run => ⟨?_, ?_⟩⟩
  · have begun := (writeSystem [cnum 1]).predicts_count (spaces := sp) (WPos.s0 .written)
    rw [writes_initial, zero_add] at begun
    rw [← diag1]
    exact (writeSystem [cnum 1]).count_outcomes (begun.runs run)
  · rw [← diag1]
    exact (writeSystem [cnum 1]).count_outcomes ((writeSystem [cnum 1]).predicts_count_root C.world (WPos.s0 .written))
  · have begun := (writeSystem [cnum 1]).predicts_count (spaces := sp) (WPos.f0 .written)
    rw [writes_initial, zero_add] at begun
    rw [← prod1]
    exact (writeSystem [cnum 1]).count_outcomes (begun.runs run)
  · rw [← prod1]
    exact (writeSystem [cnum 1]).count_outcomes ((writeSystem [cnum 1]).predicts_count_root C.world (WPos.f0 .written))
  · have begun := (writeSystem [cnum 1]).predicts_count (spaces := sp) WPos.v0
    rw [writes_initial, zero_add] at begun
    rw [← diag1]
    exact (writeSystem [cnum 1]).count_outcomes (begun.runs run)
  · rw [← diag1]
    exact (writeSystem [cnum 1]).count_outcomes ((writeSystem [cnum 1]).predicts_count_root C.world WPos.v0)

/-! ### Resuming is not restarting, for every strategy -/

theorem colorBody_eq (col : String) : P col = Pat (bagBody [csym col]) := rfl

theorem diag_single (g : MClosed) : diagBag [g] = {{ctuple [csym "Pair", g, g]}} := add_zero _

theorem prod_single (g : MClosed) : prodBag [g] [g] = {{ctuple [csym "Pair", g, g]}} := by
  show ({pairOf g g} + 0) + 0 = _
  simp only [add_zero]
  rfl

/-- **Restarting under a revision**, exactly: started afresh under `(= (color) col)`, every strategy
answers `(Pair col col)` on every run. -/
theorem restart_outcomes (col : String) :
    SharedWorld.Outcomes D (P col) supply (start "Share") = {{{ctuple [csym "Pair", csym col, csym col]}}} ∧
      SharedWorld.Outcomes D (P col) supply (start "Fresh") = {{{ctuple [csym "Pair", csym col, csym col]}}} ∧
      SharedWorld.Outcomes D (P col) supply (start "Value") = {{{ctuple [csym "Pair", csym col, csym col]}}} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← diag_single]
    exact share_bag [csym col]
  · rw [← prod_single]
    exact fresh_bag [csym col]
  · rw [← diag_single]
    exact value_bag [csym col]

theorem pair_differs {g h g' h' : MClosed} (differ : ¬ (g = g' ∧ h = h')) :
    ({{ctuple [csym "Pair", g, h]}} : Multiset (Set MClosed)) ≠ {{ctuple [csym "Pair", g', h']}} := by
  intro same
  exact differ (pairOf_inj (Multiset.singleton_inj.mp same))

theorem csym_ne {s t : String} (different : s ≠ t) : csym s ≠ csym t := by
  intro same
  simp only [csym] at same
  injection same with _ _ op _
  injection op with names
  exact different names

/-- **Resuming is not restarting, by need, by name and by value.** Revise `(color)` from `red` to `blue`
before the first use and to `green` between the uses. Resumed, the three strategies answer exactly
`(Pair blue blue)`, `(Pair blue green)` and `(Pair red red)` (`what_changes`); restarted under `green`,
each answers exactly `(Pair green green)` (`restart_outcomes`). A paused alternative is entered: its
cell, its bound value and its store persist. -/
theorem resume_not_restart_all :
    SharedWorld.Outcomes D (P "green") supply pause2S ≠ SharedWorld.Outcomes D (P "green") supply (start "Share") ∧
      SharedWorld.Outcomes D (P "green") supply pause2F ≠
        SharedWorld.Outcomes D (P "green") supply (start "Fresh") ∧
      SharedWorld.Outcomes D (P "green") supply pause2V ≠
        SharedWorld.Outcomes D (P "green") supply (start "Value") := by
  obtain ⟨resumedS, resumedV, resumedF⟩ := what_changes "green"
  obtain ⟨restartS, restartF, restartV⟩ := restart_outcomes "green"
  refine ⟨?_, ?_, ?_⟩
  · rw [resumedS, restartS]
    intro same
    exact pair_differs (fun h => csym_ne (by decide) h.1) (Set.singleton_eq_singleton_iff.mp same)
  · rw [resumedF, restartF]
    intro same
    exact pair_differs (fun h => csym_ne (by decide) h.1) (Set.singleton_eq_singleton_iff.mp same)
  · rw [resumedV, restartV]
    intro same
    exact pair_differs (fun h => csym_ne (by decide) h.1) (Set.singleton_eq_singleton_iff.mp same)

/-- **The paused alternative is entered, not fresh**: resumed between the uses under `green`, sharing
answers exactly `(Pair blue blue)` (`share_outcomes`); started afresh under `green` it reaches
`(Pair green green)`. The pause keeps the cell the first demand filled. -/
theorem resume_not_restart :
    SharedWorld.Outcomes D (P "green") supply pause2S =
        {{{ctuple [csym "Pair", csym "blue", csym "blue"]}}} ∧
      {{ctuple [csym "Pair", csym "green", csym "green"]}} ∈
        SharedWorld.Outcomes D (P "green") supply (start "Share") ∧
      ({{ctuple [csym "Pair", csym "green", csym "green"]}} : Multiset (Set MClosed)) ≠
        {{ctuple [csym "Pair", csym "blue", csym "blue"]}} := by
  obtain ⟨restartS, -, -⟩ := restart_outcomes "green"
  refine ⟨share_outcomes "green", by rw [restartS]; exact Set.mem_singleton _, ?_⟩
  exact pair_differs (fun h => csym_ne (by decide) h.1)

end Interleaved

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLiveRevision
