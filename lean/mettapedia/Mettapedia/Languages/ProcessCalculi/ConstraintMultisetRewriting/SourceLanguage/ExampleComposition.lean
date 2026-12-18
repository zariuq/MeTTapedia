module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLiveRevision
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.StoreSupport

/-!
# Exact predictions compose: lets, and the three strategies for every operand

Worked instances of composing prediction systems (`PositionSystems.HandoffSystem.compose`), for every
program, supply and initial spaces.

* **A bag hands each of its values to any continuation** (`bagHandoff`): evaluating a bag of values
  below a continuation whose system takes each value at a position predicting what the continuation
  makes of it is a hand-off system predicting the sum of those predictions over the bag.
* **Lets over bags.** `(let $x (superpose v₁ … vₙ) (let $y (superpose w₁ … wₘ) (Pair $x $y)))` answers
  exactly the product bag (`nested_outcomes`), and `(let $x (superpose v₁ … vₙ) (Pair $x $x))` exactly
  the diagonal (`dup_outcomes`), with no position mentioning either.
* **Exact outcomes bind and add.** If the operand of a let yields its values and the body, once bound to
  each value, is exactly predictable, the let answers exactly the sum over the values
  (`let_outcomes_any`, with `dup_outcomes_by_law` as an instance); a choice between two exactly
  predictable queries answers exactly the sum (`choice_outcomes_any`).
* **Yielding is closed under let, choice and writing** (`yields_let`, `yields_choice`, `yields_add`),
  for open continuations (`YieldsFrom`): an operand yielding its values followed by a body that yields,
  from each bound value, its own values, yields the concatenation, also when the body carries a
  precondition from the let's and its results mention names bound outside it (`yields_let_carrying`);
  a choice yields both; a write before
  an operand yields what the operand yields. With the base cases, a bag (`bag_yieldsFrom`), a returned
  name (`ret_yields`) and failure (`fail_yields`), this derives the yield of `(let $z (superpose vs) $z)`
  (`letOperand_yields`) and of `(let $w (superpose vs) (superpose $w a))` (`mixOperand_yields`,
  `need_mixOperand`) with no position written for them.

**The three strategies of the selector, for every operand.** An operand *yields* a list of values
(`Yields`) when, from any live store whose names lie outside its own sites, below any continuation that
takes each of its results, it is a hand-off system predicting the sum over its values. Each result is a
datum the store determines as a value, after constraints whose names lie at the operand's sites. The
continuations of the selector are written once, generic in the operand's constraints and result. The
liveness of the names they bind is the freshness law (`StoreSupport.solvable_bind_fresh`).

* **By need and by value, every such operand is used through the diagonal of its values**
  (`need_outcomes`, `value_outcomes_any`): every run answers `(Pair g g)` once for each value `g`.
* **By name, every such operand without names is used through the product of its values**
  (`name_outcomes`): every run answers `(Pair g₁ g₂)` once for each pair of values. One client choosing
  between the two at run time answers exactly the product plus the diagonal (`both_outcomes_any`). A principal solution
  of the store after the first use exists because the operand's own equations, having no names, hold
  literally (`StoreSupport.models_nameFree`).
* **Instances.**
  - The bag (`bag_yields`) re-derives the strategy outcomes of `ExampleLiveRevision` by composition
    (`share_bag_composed`, `fresh_bag_composed`).
  - An operand with its own binding and a result that is a name, `(let $z (superpose vs) $z)`
    (`letOperand_yields`), by need and by value (`need_letOperand`, `value_letOperand`).
  - An operand that writes to a space before choosing (`write_yields`), under all three strategies
    (`writeOperand_outcomes`): the answers do not read the world.

**Live revision, for every operand and every revision.** The strategy systems are generic in the
program, so a run paused at one of their positions may resume under any revision of `(color)`
(`PositionSystems.PredictionSystem.outcomes_paused`):

* by need, paused before the first use, a revision is seen in full: the run answers the diagonal of the
  revised operand's values (`need_resume_before`); once the cell is filled with a value, no program changes
  the answer, that value paired with itself (`need_resume_after`);
* by value, once the value is bound, no program changes the answer (`value_resume_after`); that pause is
  reached by an explicit run of `(use Value (color))` (`value_bound_reached`), so the stability is a
  complete step test (`value_revised_reached`);
* by name, once the first use returned a value, a revision reaches the second use: the run answers that
  value paired once with each value of the revised operand (`name_resume_between`), also when the
  operands bind names (`name_resume_between_scoped`), and when the revision binds more names than the
  original (`name_letOperand_revised_two`). That pause is reached by an explicit run of
  `(use Fresh (color))` under the one-name operand (`name_first_returned`), so the revision across name
  counts is a complete step test (`name_revised_two_reached`). In every program carrying the selector the
  revision laws hold as well (`need_resume_before_scoped_in`, `name_resume_between_in`), so a revision may
  add a definition that the revised operand calls with an argument (`name_revised_calling_reached`);
* across a frontier of several live alternatives, by need, one with its cell filled and one about to
  demand its cell, a revision reaches exactly the pending one (`need_mixed_cut`). Such a cut is reached by
  an explicit run of `(superpose (use Share (color)) (use Share (color)))` (`mixed_cut_reached`), and
  resumed under a revision it answers the filled value's pair plus the revised operand's diagonal
  (`mixed_cut_revised`).

**By name, every operand that binds names.** Its second run binds names at the same sites as its first,
at other scopes, so positions independent of the world cannot keep them apart: reusing the first run's
scope, a different second value collides and dies, while at a fresh scope it stays live
(`scope_reuse_control`). Scoped positions carry the needed fact as a floor, a bound on the scopes of the
names made so far (`PositionSystems.ScopedSystem`), and scoped hand-offs compose like plain ones
(`PositionSystems.ScopedHandoff.compose`).

* An operand *yields with scopes* (`ScopedYields`) when, started at any floor above a given one in a live
  store whose names at its sites lie below that floor, below any scoped continuation that takes each of
  its results, it is a scoped hand-off predicting the sum over its values. Each result comes with an
  extension of the store that keeps principal solutions (`StoreSupport.KeepsPrincipal`; fresh bindings,
  trivial equations and bindings under one head symbol are such extensions,
  `StoreSupport.FreshBindings.keepsPrincipal`), whose names, like the result's, lie at the operand's
  sites below a later floor. No global restriction on the names is needed: the bound is relative to the
  floor.
* **By name, every operand whose copies yield with scopes is used through the product of its values**
  (`name_outcomes_scoped`). The second run is copied at a scope above the first use's floor, so its names
  are fresh for everything the first made, and a principal solution before it exists because the first
  use's extension keeps principal solutions (`StoreSupport.KeepsPrincipal`).
* **Yielding with scopes is closed under let, choice and writing** (`scopedYields_let`,
  `scopedYields_choice`, `scopedYields_add`), for
  open continuations (`ScopedYieldsFrom`, over `PositionSystems.ScopedOpenHandoff`), with a returned datum
  (`ret_scopedYields`), failure (`fail_scopedYields`) and a bag (`bag_scopedYieldsFrom`) as base cases. The
  let law keeps no sites apart: every name the operand made lies below its result's floor, and the bound
  name carries the scope at which it is bound, at or above it. Its precondition must survive extending
  the store, and the body's results may mention names bound outside it.
* **Instances, by the closures alone.** `(let $z (superpose vs) $z)`, copied at `c`, yields with scopes
  from the floor `c + 1` (`letOperand_scopedYields`), so by name it answers exactly the product of its
  values (`name_letOperand`) and is exact under all three strategies (`letOperand_outcomes`). An operand
  binding two names, `(let $z (superpose vs) (let $w (superpose ws) (Pair $z $w)))`
  (`twoOperand_scopedYields`), whose inner result mentions the name bound by the outer let, by name
  answers exactly the product of its values (`name_twoOperand`). By the plain closure it also yields
  for the strategies that run it once (`twoOperand_yields`), so it is exact under all three
  (`twoOperand_outcomes`, an instance of `strategies_exact`).

**Yielding is closed under calls** (`yields_call`), for the plain interface, in every program: a call of
a closed datum matched by exactly one equation yields what that equation's body, copied at the scope of
the call, yields from the store with the call's head equation. With the let law, in
`(= (shade) (superpose vs))` every run of `(let $x (shade) (Pair $x $x))` answers exactly the diagonal
of the bag (`call_dup_outcomes`). With scopes, the same holds when the matching equation's head is the
call itself (`scopedYields_call`, `shade_scopedYields`): the call's head equation is then trivial, and
trivial equations keep principal solutions (`StoreSupport.principal_append_trivial`).

**In every program carrying the selector.** The strategy systems need of the program only that `run`
reads code as a call and that the selector's calls and `(color)` are each matched by their own equation
alone (`SelectorProgram`). So the laws hold beside any other definitions (`need_outcomes_in`,
`value_outcomes_in`, `name_outcomes_in`, `strategies_exact_in`), and the selector program is one such
program (`patSelector`). With the call laws, an operand that calls another definition is exact under all
three strategies: with `(color)` defined as `(shade)` and `(= (shade) (superpose ws))`, by need and by
value the diagonal of `ws`, by name their product (`shadeSelector`, `shadeCall_outcomes`). Calls with an
argument close too, with scopes (`scopedYields_callArg`): the head equation `(f $x) = (f a)` binds `$x`
under one head symbol, which keeps principal solutions (`StoreSupport.principal_wrapped_iff`). With
`(= (twice $x) (Pair $x $x))` and `(color)` defined as `(let $z (superpose vs) (twice $z))`, which passes
its bound name on, all three strategies are exact by the scoped interface alone (`twiceSelector`,
`twiceCall_outcomes`).

**Calls in general, and recursion.** A call matched by one equation alone yields with scopes what the
equation's body yields, provided its head equation is solvable, keeps principal solutions beside stores
whose names lie below the call's scope, and has its names below the next floor
(`scopedYields_callGeneral`). A head `(f (S $x))` against a call whose argument the store determines as
`(S v)` binds `$x` to `v` and keeps principal solutions (`models_match_iff`, `keeps_match`), and a closed
head that agrees with a determined call keeps them unchanged (`keeps_closed_det`). So the recursive
definition `(= (down Z) (superpose))`, `(= (down (S $n)) (superpose $n (down $n)))` yields, by induction
on its argument, `S^(k-1) Z`, ..., `Z` from `(down t)` with `t` determined as `S^k Z`
(`down_scopedYields`), and with `(color)` defined as `(down (S^k Z))` all three strategies are exact
(`downSelector`, `down_outcomes`). Calls with two arguments are covered alike: the head `(pair2 $x $y)`
against `(pair2 a b)` is solved exactly when `$x = a` and `$y = b` are (`models_pair_head_iff`), binds two
fresh names keeping principal solutions (`keeps_pair_head`), and with `(color)` defined as
`(let $z (superpose vs) (let $w (superpose ws) (pair2 $z $w)))` all three strategies are exact
(`pair2Selector`, `pair2Operand_scopedYields`, `pair2Call_outcomes`).

**One interface for all three strategies.** By need and by value the selector also composes with the
scoped interface: the sharing and by-value continuations lift to scoped systems with every floor zero,
and the facts of the scoped interface give those of the plain one (`need_outcomes_scoped_in`,
`value_outcomes_scoped_in`). So every operand whose copies yield with scopes, at sites away from the
selector's, is exact under all three strategies, in every program carrying the selector
(`strategies_scoped_in`).

**The boundary: an operand that reads a space.** `(match seen $y $y)` (`readOperand`) satisfies neither
yielding interface, for any list of values (`read_not_yields`, `read_not_scopedYields`). With `seen`
empty a run answers nothing, so an exact prediction yields nothing, while with one row it answers that
row. So both interfaces, and the laws stated through them, exclude this operand. What fails is a
prediction independent of the world, not exactness: from a world whose `seen` holds rows with closed
atoms, every run answers exactly one answer per row (`read_outcomes`, through `outcomes_forced`, as the
first step is forced). The strategy laws for such operands would need predictions indexed by the world.

**Making spaces.** `(new-space $h $h)` (`newOperand`) yields no fixed list of values when the handles
supplied differ (`new_not_yields`); with one handle supplied every time it yields that handle
(`new_yields_constant`). Exactly: at sites including the handle's, it yields some list of values with
some rank if and only if every handle supplied is the same (`new_yields_walk`, `new_yields_iff`). When spaces are made in two alternatives,
`(superpose (new-space $a (new-space $b (Pair $a $b))) (new-space $h $h))`, the answers depend on the
schedule: for distinct handles that are not pairs, two explicit runs end with different answers
(`race_pair_first`, `race_one_first`, `race_outcomes`), so no single bag of answers is exact
(`race_not_exact`).

**Exactness indexed by the world.** Predictions indexed by the world are exact when no move invalidates
the positions beside it (`PositionSystems.WorldSystem`). The read is exact this way from every world
whose `seen` holds rows with closed atoms: its positions (`ReaderPos`) are kept by every move that leaves
`seen` unchanged, and no reader writes, so concurrent readers answer each row once each, on every run
(`readersSystem`, `readers_outcomes`). Its continuations compose with it under the same rely condition:
`(let $x (match seen $y $y) (Pair $x $x))` answers `(Pair g g)` once for each row `g`, from every such
world (`readTwinCont`, `readHandoff`, `readTwin_outcomes`). Two reads named apart,
`(let $x (match seen $y $y) (match seen $z (Pair $x $z)))`, answer `(Pair g h)` once for each pair of rows
(`prodSystem`, `readProd_outcomes`), so with two or more rows the diagonal and the product stay apart, as
for operands independent of the world (`readTwin_ne_readProd`). A write is read later in the same history:
`(add-atom seen g (match seen $y $y))` answers the rows and also `g` (`writeRead_outcomes`), not what the
read alone answers in the same world (`writeRead_ne_read`). Run at each use, as by name, a write-then-read
computation answers by its history: with `(= (wr) (add-atom seen A (match seen $y $y)))`, one call answers
`A` once from the empty world (`oneCall_outcomes`), while `(let $a (wr) (let $b (wr) (Pair $a $b)))` answers
`(Pair A A)` twice, since the second call reads both rows (`twoCalls_outcomes`, through forced steps
`outcomes_single` and the final readers' system `tailSystem`), not once as the product of the marginals
would (`twoCalls_not_marginals`). An edit in mid-run needs revalidation of the
unfinished alternatives only: with one reader finished on the rows `gs` and the world edited so that `seen`
holds `gs'`, every run answers `gs` and `gs'` (`readers_revalidated`), while renewing the whole expression
answers `gs'` twice (`readers_renewed`); the two agree exactly when the edit leaves the answers of `seen`
unchanged (`revalidated_eq_renewed_iff`), so a duplicate row is not benign (`duplicate_row_not_benign`).
Continuing after an already performed write differs from rerunning it, which writes again
(`continued_ne_rerun`). Cuts reached by actual runs: from rows `gs`, the two reads named apart run to one
unfinished second read per row (`prodCut`, `prod_binds`, `readProd_reaches_cut`), and editing `seen` there
to `gs'` gives `gs × gs'` for any lists (`prodCut_edited`, `prodCut_continued_and_renewed`), not the
renewal's `gs' × gs'` when the number of rows changes (`prodCut_ne_renewed`). Between the two calls of the
write-then-read definition (`twoCalls_reaches_cut`), the second call reads exactly the rows in `seen` at the
cut and its own (`wrCut_outcomes`): two answers unedited (`wrCut_unedited`), one with the first write deleted
(`wrCut_deleted`, `wrCut_write_control`). Through the selector itself, the read is exact indexed by the
world by value and by need: the by-value and sharing continuations write no space (`valueCont_keeps`,
`shareCont_keeps`), so they stand under the rely condition that spaces are unchanged (`valueContRely`,
`shareContRely`); the read hands them its values (`readVHandoff`, `readSHandoff`), the selector's first
steps are forced (`outcomes_single_dead`), and every run answers the diagonal of the rows
(`value_read_outcomes`, `need_read_outcomes`). When alternatives interfere, no world-indexed
system exists: neither for the race of making spaces (`race_no_world`), nor for a write beside a read,
`(superpose (add-atom seen g d) (match seen $y $y))`, which answers `g` and `d` when the write comes first
and only `d` when the read does (`writer_first`, `reader_first`, `writeBeside_outcomes`,
`writeBeside_no_world`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleComposition

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit PositionSystems FrameLaws ExampleLiveRevision StoreSupport

variable {Q : Program mkeys [] () MTy} {supply : ℕ → MClosed}

/-! ## A bag hands each of its values to any continuation -/

section Bag

variable {M : Type} [AddCommMonoid M] {obs : Observation D M}

/-- The positions of a bag of values of `vs` evaluated in the store `K` with pending `ps`: evaluating
the bag of any list of values of `vs`, predicting the sum of `f` over it; or holding one value. -/
inductive BagPos (vs : List MClosed) (f : MClosed → M) (K : List (Constraint mkeys [] ()))
    (ps : List (MData × Comp mkeys [] () MTy)) : Branch mkeys [] () MTy → M → ℕ → Prop
  | running (ws : List MClosed) (sub : ∀ g ∈ ws, g ∈ vs) :
      BagPos vs f K ps ⟨K, .eval (bagBody ws), [], ps⟩ (ws.map f).sum (2 * ws.length)
  | holding (g : MClosed) (member : g ∈ vs) : BagPos vs f K ps ⟨K, .value (incl g), [], ps⟩ (f g) 0

/-- **A bag hands each of its values to any open continuation** whose target takes each value at a
position predicting `f` of it. -/
def bagOpen {target : Branch mkeys [] () MTy → M → ℕ → Prop} {sfx : List (Frame mkeys [] () MTy)} {B : ℕ}
    (vs : List MClosed) (f : MClosed → M) (K : List (Constraint mkeys [] ()))
    (ps : List (MData × Comp mkeys [] () MTy)) (live : Solvable K)
    (entry : ∀ g ∈ vs, ∃ rc ≤ B, target (plug sfx ⟨K, .value (incl g), [], ps⟩) (f g) rc) :
    OpenHandoff (Q := Q) (supply := supply) (obs := obs) target sfx B where
  Pos := BagPos vs f K ps
  live := by
    rintro b p r (_ | _) <;> exact live
  move := by
    rintro b p r w w' bs pos moved
    cases pos with
    | running ws sub =>
        match ws, sub, moved with
        | [], _, moved =>
            obtain ⟨rfl, rfl⟩ := fail_inv moved
            exact ⟨0, 0, 0, 0, (add_zero _).symm, Futures.zero, by simp, by simp, by simp⟩
        | [g], sub, moved =>
            obtain ⟨rfl, rfl⟩ := ret_inv moved
            exact ⟨_, 0, f g, {0}, (add_zero _).symm,
              Futures.single (.holding g (sub g (List.mem_singleton_self g))), by simp, by simp, by simp⟩
        | g :: h :: rest, sub, moved =>
            obtain ⟨rfl, rfl⟩ := choice_inv moved
            refine ⟨_, 0, _, _, (add_zero _).symm,
              Futures.pair (.running [g] fun x hx => sub x (by simp_all))
                (.running (h :: rest) fun x hx => sub x (List.mem_cons_of_mem g hx)), ?_, ?_, by simp⟩
            · simp
            · intro s hs
              simp at hs ⊢
              omega
    | holding g member => exact (finished_no_move moved).elim
  progress := by
    rintro b p r pos unfinished w
    cases pos with
    | running ws sub =>
        match ws with
        | [] => exact ⟨_, _, .fail _ _ _ _⟩
        | [g] => exact ⟨_, _, .ret _ _ _ _ _⟩
        | g :: h :: rest => exact ⟨_, _, .choice _ _ _ _ _ _⟩
    | holding g member => exact absurd ⟨rfl, incl g, rfl⟩ unfinished
  handoff := by
    rintro b p r pos finished
    cases pos with
    | running ws sub =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | holding g member => exact entry g member

/-- **A bag hands each of its values to any continuation** whose system takes each value at a
position predicting `f` of it. -/
def bagHandoff {cont : PredictionSystem D Q supply obs} {sfx : List (Frame mkeys [] () MTy)} {B : ℕ}
    (vs : List MClosed) (f : MClosed → M) (K : List (Constraint mkeys [] ()))
    (ps : List (MData × Comp mkeys [] () MTy)) (live : Solvable K)
    (entry : ∀ g ∈ vs, ∃ rc ≤ B, cont.Pos (plug sfx ⟨K, .value (incl g), [], ps⟩) (f g) rc) :
    HandoffSystem cont sfx B :=
  (bagOpen vs f K ps live entry).close

end Bag

/-! ## Nested lets over two bags -/

def xP : MData := foD [] [11] 0
def yP : MData := foD [] [12] 0
def xAt (n : ℕ) : MData := foD [n] [11] 0
def yAt (m : ℕ) : MData := foD [m] [12] 0

/-- The final pair, at the scopes of the two lets. -/
def pairXY (n m : ℕ) : MData := tuple [sym "Pair", xAt n, yAt m]

def innerLet (ws : List MClosed) : Comp mkeys [] () MTy :=
  .let_ [12] yP (bagBody ws) (.ret (tuple [sym "Pair", xP, yP]))

/-- **The query** `(let $x (superpose vs) (let $y (superpose ws) (Pair $x $y)))`. -/
def nested (vs ws : List MClosed) : Comp mkeys [] () MTy := .let_ [11] xP (bagBody vs) (innerLet ws)

def outerFrame (ws : List MClosed) : Frame mkeys [] () MTy := .bindTo [11] xP (innerLet ws)

def innerLetAt (n : ℕ) (ws : List MClosed) : Comp mkeys [] () MTy :=
  .let_ [12] yP (bagBody ws) (.ret (tuple [sym "Pair", xAt n, yP]))

def innerFrame (n : ℕ) : Frame mkeys [] () MTy := .bindTo [12] yP (.ret (tuple [sym "Pair", xAt n, yP]))

theorem innerLet_open (ws : List MClosed) (n : ℕ) :
    (innerLet ws).inst (openAt mkeys [11] n) = innerLetAt n ws := by
  show Comp.let_ [12] (instantiate (openAt mkeys [11] n) yP) ((bagBody ws).inst (openAt mkeys [11] n))
    ((Comp.ret (tuple [sym "Pair", xP, yP])).inst (openAt mkeys [11] n)) = _
  rw [bagBody_inst]
  rfl

/-- The row of pairs with first component `g` is the sum over the second bag. -/
theorem rowBag_eq (g : MClosed) : ∀ ws : List MClosed,
    rowBag g ws = (ws.map fun h => ({pairOf g h} : Multiset (Set MClosed))).sum
  | [] => rfl
  | h :: rest => by
      rw [List.map_cons, List.sum_cons, ← rowBag_eq g rest]
      rfl

/-- The product bag is the sum of the rows over the first bag. -/
theorem prodBag_eq (ws : List MClosed) : ∀ vs : List MClosed,
    prodBag ws vs = (vs.map fun g => rowBag g ws).sum
  | [] => rfl
  | g :: rest => by
      rw [List.map_cons, List.sum_cons, ← prodBag_eq ws rest]
      rfl

/-- A solution binding the names of the two lets to `g` and `h`, at every scope. -/
def closeXY (g h : MClosed) : Assignment (fam mkeys) noNames := fun x =>
  Rigid.includeTerm noNames (match x with
    | ⟨_, ⟨[11], _, ([], ())⟩⟩ => g
    | ⟨_, ⟨[12], _, ([], ())⟩⟩ => h
    | ⟨_, ⟨_, _, ([], ())⟩⟩ => csym "a"
    | ⟨_, ⟨_, _, (_, _)⟩⟩ => rename (Γ := []) (fun _ impossible => nomatch impossible) (csym "a"))

theorem live_x (g : MClosed) (n : ℕ) : Solvable [(xAt n, incl g)] := by
  refine ⟨Empty, noNames, closeXY g g, fun e member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  dsimp only
  rw [incl, Rigid.instantiate_include]
  simp only [xAt, instantiate_foD]
  rfl

theorem live_xy (g h : MClosed) (n m : ℕ) : Solvable [(xAt n, incl g), (yAt m, incl h)] := by
  refine ⟨Empty, noNames, closeXY g h, fun e member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    (dsimp only; rw [incl, Rigid.instantiate_include]; simp only [xAt, yAt, instantiate_foD]; rfl)

/-- The positions of the pair after the first value `g` is bound at scope `n`: a second value `h`
arrives, is bound, and the pair is returned. -/
inductive PairPos (g : MClosed) (n : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | arrived (h : MClosed) : PairPos g n ⟨[(xAt n, incl g)], .value (incl h), [innerFrame n], []⟩ {pairOf g h} 2
  | bound (h : MClosed) (m : ℕ) :
      PairPos g n ⟨[(xAt n, incl g), (yAt m, incl h)], .eval (.ret (pairXY n m)), [], []⟩ {pairOf g h} 1
  | done (h : MClosed) (m : ℕ) :
      PairPos g n ⟨[(xAt n, incl g), (yAt m, incl h)], .value (pairXY n m), [], []⟩ {pairOf g h} 0

/-- **The system of the pair**, for each first value and scope. -/
noncomputable def pairSystem (g : MClosed) (n : ℕ) : PredictionSystem D Q supply (answers (D := D)) where
  Pos := PairPos g n
  live := by
    rintro b p r (_ | _ | _)
    · exact live_x g n
    · exact live_xy g _ n _
    · exact live_xy g _ n _
  move := by
    rintro b p r w w' bs pos moved
    cases pos with
    | arrived h =>
        obtain ⟨rfl, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {1}, (add_zero _).symm, Futures.single (.bound h w.scope), rfl, by simp, by simp⟩
    | bound h m =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single (.done h m), rfl, by simp, by simp⟩
    | done h m => exact (finished_no_move moved).elim
  progress := by
    rintro b p r pos unfinished w
    cases pos with
    | arrived h => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | bound h m => exact ⟨_, _, .ret _ _ _ _ _⟩
    | done h m => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro b p r pos finished
    cases pos with
    | arrived h => exact absurd finished.1 (List.cons_ne_nil _ _)
    | bound h m =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | done h m =>
        have determined : Determines [(xAt n, incl g), (yAt m, incl h)] (pairXY n m)
            (ctuple [csym "Pair", g, h]) := by
          refine ⟨live_xy g h n m, fun target σ solved => ?_⟩
          have first : instantiate σ (xAt n) = instantiate σ (incl g) := solved (xAt n, incl g) (by simp)
          have second : instantiate σ (yAt m) = instantiate σ (incl h) := solved (yAt m, incl h) (by simp)
          rw [incl, Rigid.instantiate_include] at first second
          show tupleAt [symAt "Pair", instantiate σ (xAt n), instantiate σ (yAt m)] = _
          rw [first, second]
          rfl
        show {pairOf g h} = {Branch.answer (D := D) _}
        rw [answer_of_determines rfl determined]
        rfl

/-- The inner bag hands each of its values `h` to the pair. -/
noncomputable def innerHandoff (g : MClosed) (n : ℕ) (ws : List MClosed) :
    HandoffSystem (pairSystem (Q := Q) (supply := supply) g n) [innerFrame n] 2 :=
  bagHandoff ws (fun h => {pairOf g h}) [(xAt n, incl g)] [] (live_x g n)
    fun h _ => ⟨2, le_refl 2, PairPos.arrived h⟩

/-- The positions of the outer let after its bag: a first value `g` arrives, and is bound. -/
inductive LetPos (ws : List MClosed) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | arrived (g : MClosed) :
      LetPos ws ⟨[], .value (incl g), [outerFrame ws], []⟩ (rowBag g ws) (2 * ws.length + 5)
  | bound (g : MClosed) (n : ℕ) :
      LetPos ws ⟨[(xAt n, incl g)], .eval (innerLetAt n ws), [], []⟩ (rowBag g ws) (2 * ws.length + 4)

theorem bag_unfinished {K : List (Constraint mkeys [] ())} {ps : List (MData × Comp mkeys [] () MTy)}
    {ws : List MClosed} : ¬ Branch.Finished (D := D) (⟨K, .eval (bagBody ws), [], ps⟩ : Branch mkeys [] () MTy) := by
  rintro ⟨-, t, focus⟩
  cases focus

/-- **The system of the outer let's continuation**: its two binding steps, then the inner bag composed
with the pair, for every first value and scope. -/
noncomputable def letSystem (ws : List MClosed) : PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.extend (ι := MClosed × ℕ) (fun i => (innerHandoff (Q := Q) (supply := supply) i.1 i.2 ws).compose)
    (LetPos ws)
    (by
      rintro b p r (_ | _)
      · exact live_nil
      · exact live_x _ _)
    (by
      rintro b p r w w' bs pos moved
      cases pos with
      | arrived g =>
          obtain ⟨rfl, rfl⟩ := letBind_inv moved
          refine ⟨_, 0, _, {2 * ws.length + 4}, (add_zero _).symm, ?_, rfl, by simp, by simp⟩
          rw [innerLet_open]
          exact Futures.single (Or.inl (LetPos.bound g w.scope))
      | bound g n =>
          obtain ⟨rfl, rfl⟩ := letStart_inv moved
          refine ⟨_, 0, _, {2 * ws.length + 1 + 2}, (add_zero _).symm,
            Futures.single (Or.inr ⟨(g, n), Or.inl ⟨_, 2 * ws.length, rfl, BagPos.running ws fun _ h => h,
              bag_unfinished, rfl⟩⟩), ?_, by intro s hs; simp at hs ⊢; omega, by simp⟩
          show 0 + _ = 0 + _
          rw [rowBag_eq])
    (by
      rintro b p r pos unfinished w
      cases pos with
      | arrived g => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
      | bound g n => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩)
    (by
      rintro b p r pos finished
      cases pos with
      | arrived g => exact absurd finished.1 (List.cons_ne_nil _ _)
      | bound g n =>
          obtain ⟨-, t, focus⟩ := finished
          cases focus)

/-- The outer bag hands each of its values `g` to the outer let's continuation. -/
noncomputable def outerHandoff (vs ws : List MClosed) :
    HandoffSystem (letSystem (Q := Q) (supply := supply) ws) [outerFrame ws] (2 * ws.length + 5) :=
  bagHandoff vs (fun g => rowBag g ws) [] [] live_nil fun g _ => ⟨_, le_refl _, Or.inl (LetPos.arrived g)⟩

/-- The position of the query. -/
inductive RootPos (vs ws : List MClosed) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | start : RootPos vs ws ⟨[], .eval (nested vs ws), [], []⟩ (prodBag ws vs) (2 * vs.length + 2 * ws.length + 7)

/-- **The system of the nested lets**: the query's first step, then the outer bag composed with the
outer let's continuation. -/
noncomputable def nestedSystem (vs ws : List MClosed) : PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.extend (ι := Unit) (fun _ => (outerHandoff (Q := Q) (supply := supply) vs ws).compose)
    (RootPos vs ws)
    (by
      rintro b p r pos
      cases pos
      exact live_nil)
    (by
      rintro b p r w w' bs pos moved
      cases pos
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, {2 * vs.length + 1 + (2 * ws.length + 5)}, (add_zero _).symm,
        Futures.single (Or.inr ⟨(), Or.inl ⟨_, 2 * vs.length, rfl, BagPos.running vs fun _ h => h,
          bag_unfinished, rfl⟩⟩), ?_, by intro s hs; simp at hs ⊢; omega, by simp⟩
      show 0 + _ = 0 + _
      rw [prodBag_eq])
    (by
      rintro b p r pos unfinished w
      cases pos
      exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩)
    (by
      rintro b p r pos finished
      cases pos
      obtain ⟨-, t, focus⟩ := finished
      cases focus)

/-- **Nested lets over two bags answer exactly the product**, on every run, for every program,
supply and initial spaces: `(Pair g h)` once for each value `g` of the first bag and `h` of the
second. -/
theorem nested_outcomes (vs ws : List MClosed) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D Q supply (Config.initial spaces (nested vs ws)) = {prodBag ws vs} :=
  (nestedSystem vs ws).answer_outcomes ((nestedSystem vs ws).predicts_answers (Or.inl RootPos.start))

/-! ## One let used twice: the diagonal -/

/-- **The query** `(let $x (superpose vs) (Pair $x $x))`. -/
def dupQuery (vs : List MClosed) : Comp mkeys [] () MTy := .let_ [11] xP (bagBody vs) (.ret (tuple [sym "Pair", xP, xP]))

def dupFrame : Frame mkeys [] () MTy := .bindTo [11] xP (.ret (tuple [sym "Pair", xP, xP]))

/-- The pair of one bound name with itself. -/
def dupAt (n : ℕ) : MData := tuple [sym "Pair", xAt n, xAt n]

/-- The positions after the bag returns `g`: it arrives, is bound at scope `n`, and the pair is
returned. -/
inductive DupPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | arrived (g : MClosed) : DupPos ⟨[], .value (incl g), [dupFrame], []⟩ {pairOf g g} 2
  | bound (g : MClosed) (n : ℕ) : DupPos ⟨[(xAt n, incl g)], .eval (.ret (dupAt n)), [], []⟩ {pairOf g g} 1
  | done (g : MClosed) (n : ℕ) : DupPos ⟨[(xAt n, incl g)], .value (dupAt n), [], []⟩ {pairOf g g} 0

/-- **The system of the binding and the pair.** -/
noncomputable def dupSystem : PredictionSystem D Q supply (answers (D := D)) where
  Pos := DupPos
  live := by
    rintro b p r (_ | _ | _)
    · exact live_nil
    · exact live_x _ _
    · exact live_x _ _
  move := by
    rintro b p r w w' bs pos moved
    cases pos with
    | arrived g =>
        obtain ⟨rfl, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {1}, (add_zero _).symm, Futures.single (DupPos.bound g w.scope), rfl, by simp, by simp⟩
    | bound g n =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single (DupPos.done g n), rfl, by simp, by simp⟩
    | done g n => exact (finished_no_move moved).elim
  progress := by
    rintro b p r pos unfinished w
    cases pos with
    | arrived g => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | bound g n => exact ⟨_, _, .ret _ _ _ _ _⟩
    | done g n => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro b p r pos finished
    cases pos with
    | arrived g => exact absurd finished.1 (List.cons_ne_nil _ _)
    | bound g n =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | done g n =>
        have determined : Determines [(xAt n, incl g)] (dupAt n) (ctuple [csym "Pair", g, g]) := by
          refine ⟨live_x g n, fun target σ solved => ?_⟩
          have bound : instantiate σ (xAt n) = instantiate σ (incl g) := solved (xAt n, incl g) (by simp)
          rw [incl, Rigid.instantiate_include] at bound
          show tupleAt [symAt "Pair", instantiate σ (xAt n), instantiate σ (xAt n)] = _
          rw [bound]
          rfl
        show {pairOf g g} = {Branch.answer (D := D) _}
        rw [answer_of_determines rfl determined]
        rfl

/-- The bag hands each of its values to the binding. -/
noncomputable def dupHandoff (vs : List MClosed) :
    HandoffSystem (dupSystem (Q := Q) (supply := supply)) [dupFrame] 2 :=
  bagHandoff vs (fun g => {pairOf g g}) [] [] live_nil fun g _ => ⟨2, le_refl 2, DupPos.arrived g⟩

/-- The position of the query. -/
inductive DupRoot (vs : List MClosed) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | start : DupRoot vs ⟨[], .eval (dupQuery vs), [], []⟩ (diagBag vs) (2 * vs.length + 4)

/-- The diagonal is the sum over the bag. -/
theorem diagBag_eq : ∀ vs : List MClosed, diagBag vs = (vs.map fun g => ({pairOf g g} : Multiset (Set MClosed))).sum
  | [] => rfl
  | g :: rest => by
      rw [List.map_cons, List.sum_cons, ← diagBag_eq rest]
      rfl

noncomputable def dupQuerySystem (vs : List MClosed) : PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.extend (ι := Unit) (fun _ => (dupHandoff (Q := Q) (supply := supply) vs).compose) (DupRoot vs)
    (by
      rintro b p r pos
      cases pos
      exact live_nil)
    (by
      rintro b p r w w' bs pos moved
      cases pos
      obtain ⟨rfl, rfl⟩ := letStart_inv moved
      refine ⟨_, 0, _, {2 * vs.length + 1 + 2}, (add_zero _).symm,
        Futures.single (Or.inr ⟨(), Or.inl ⟨_, 2 * vs.length, rfl, BagPos.running vs fun _ h => h,
          bag_unfinished, rfl⟩⟩), ?_, by intro s hs; simp at hs ⊢; omega, by simp⟩
      show 0 + _ = 0 + _
      rw [diagBag_eq])
    (by
      rintro b p r pos unfinished w
      cases pos
      exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩)
    (by
      rintro b p r pos finished
      cases pos
      obtain ⟨-, t, focus⟩ := finished
      cases focus)

/-- **One let used twice answers exactly the diagonal**, on every run, for every program, supply and
initial spaces: `(Pair g g)` once for each value `g` of the bag. -/
theorem dup_outcomes (vs : List MClosed) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D Q supply (Config.initial spaces (dupQuery vs)) = {diagBag vs} :=
  (dupQuerySystem vs).answer_outcomes ((dupQuerySystem vs).predicts_answers (Or.inl DupRoot.start))

/-! ## By need, for every operand: the diagonal of its values -/

section Need

/-- The data of a store mention only names at the sites `S`. -/
def SitesIn (S : Set (List ℕ)) (K : List (Constraint mkeys [] ())) : Prop :=
  ∀ x ∈ storeSupport K, x.key.site ∈ S

/-- **An operand yields the values `vals`** with its names at the sites `S`, within rank `R`: started
in any live store whose names lie outside `S`, below any continuation whose system for the answers takes
each result determined as a value `g` of `vals`, after any constraints with names at `S`, at a position
predicting `f g`, the operand is a hand-off system predicting the sum of `f` over `vals`. Effects of the
operand on the world are allowed: the answers do not read the world. -/
def Yields (S : Set (List ℕ)) (c : Comp mkeys [] () MTy) (vals : List MClosed) (R : ℕ) : Prop :=
  ∀ (cont : PredictionSystem D Q supply (answers (D := D)))
    (sfx : List (Frame mkeys [] () MTy)) (B : ℕ) (f : MClosed → Multiset (Set MClosed)) (K : List (Constraint mkeys [] ()))
    (ps : List (MData × Comp mkeys [] () MTy)),
    Solvable K → (∀ x ∈ storeSupport K, x.key.site ∉ S) →
    (∀ g ∈ vals, ∀ (L : List (Constraint mkeys [] ())) (t : MData), SitesIn S L →
      (∀ x ∈ StoreSupport.support t, x.key.site ∈ S) → Determines (K ++ L) t g →
      ∃ rc ≤ B, cont.Pos (plug sfx ⟨K ++ L, .value t, [], ps⟩) (f g) rc) →
    ∃ (h : HandoffSystem cont sfx B) (r : ℕ), r ≤ R ∧ h.Pos ⟨K, .eval c, [], ps⟩ (vals.map f).sum r

theorem determines_incl {K : List (Constraint mkeys [] ())} (live : Solvable K) (g : MClosed) :
    Determines K (incl g) g :=
  ⟨live, fun _ σ _ => Rigid.instantiate_include σ g⟩

/-- **A bag yields its values**, at any sites. -/
theorem bag_yields (S : Set (List ℕ)) (vs : List MClosed) :
    Yields (Q := Q) (supply := supply) S (bagBody vs) vs (2 * vs.length) := by
  intro cont sfx B f K ps live _ entry
  refine ⟨bagHandoff vs f K ps live fun g member => ?_, 2 * vs.length, le_refl _,
    BagPos.running vs fun _ h => h⟩
  have reached := entry g member [] (incl g) (by intro x hx; simp [storeSupport] at hx)
    (by
      intro x hx
      change x ∈ StoreSupport.support (Rigid.includeTerm (fam mkeys) g) at hx
      rw [support_incl] at hx
      simp at hx)
    (by rw [List.append_nil]; exact determines_incl live g)
  rw [List.append_nil] at reached
  exact reached

/-- The sites of the sharing selector's names. -/
def shareSites : Set (List ℕ) := {[101], [1, 101, 0], [1, 101, 1], [1, 101, 2]}

/-- The store of the sharing selector called at scope `k`, after it calls `(color)`. -/
abbrev headS (k : ℕ) : List (Constraint mkeys [] ()) := colorStoreS [] (sym "Share") k

theorem storeSupport_singleton (a b : MData) : storeSupport [(a, b)] = StoreSupport.support a ∪ StoreSupport.support b := by
  ext x
  simp [storeSupport]

theorem headS_support (k : ℕ) : ∀ x ∈ storeSupport (headS k), x = fo [k] [101] 0 := by
  intro x hx
  simp [storeSupport, headS, colorStoreS, callSIn, useOf, color, codeSAt, support_tuple, support_sym,
    support_foD] at hx
  exact hx

/-- An operand's result `t`, determined as `g`, with its own constraints `L` after the head at `k`. -/
structure Result (S : Set (List ℕ)) (k : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) (g : MClosed) :
    Prop where
  sites : SitesIn S L
  sitesT : ∀ x ∈ StoreSupport.support t, x.key.site ∈ S
  determined : Determines (headS k ++ L) t g

def cellStoreT (k d : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) : List (Constraint mkeys [] ()) :=
  headS k ++ L ++ [(cellAt k d, t)]
def aStoreT (k d : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) (n : ℕ) : List (Constraint mkeys [] ()) :=
  cellStoreT k d L t ++ [(aSIn k n, t)]
def bStoreT (k d : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) (n m : ℕ) : List (Constraint mkeys [] ()) :=
  aStoreT k d L t n ++ [(bSIn k m, cellAt k d)]

variable {S : Set (List ℕ)}

/-- A name at a sharing site other than the head's is fresh for the head, the operand's constraints
and its result. -/
theorem fresh_share (outside : ∀ s ∈ S, s ∉ shareSites) {k : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : Result S k L t g) {sc site : List ℕ} {i : ℕ} (inShare : site ∈ shareSites)
    (notHead : site ≠ [101]) :
    fo sc site i ∉ storeSupport (headS k ++ L) ∧ fo sc site i ∉ StoreSupport.support t := by
  refine ⟨?_, fun h => outside _ (res.sitesT _ h) inShare⟩
  rw [storeSupport_append]
  rintro (h | h)
  · exact notHead (congrArg (fun x : Name mkeys => x.key.site) (headS_support k _ h))
  · exact outside _ (res.sites _ h) inShare

/-- Names at different sites differ. -/
theorem fo_site_ne {sc sc' site site' : List ℕ} {i i' : ℕ} (different : site ≠ site') :
    fo sc site i ≠ fo sc' site' i' :=
  fun same => different (congrArg (fun x : Name mkeys => x.key.site) same)

theorem live_cellT (outside : ∀ s ∈ S, s ∉ shareSites) {k d : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : Result S k L t g) : Solvable (cellStoreT k d L t) := by
  obtain ⟨freshK, freshT⟩ :=
    fresh_share (sc := [d, k]) (site := [1, 101, 0]) (i := 0) outside res (by simp [shareSites]) (by decide)
  exact solvable_bind_fresh freshK freshT res.determined.1

theorem live_aT (outside : ∀ s ∈ S, s ∉ shareSites) {k d : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : Result S k L t g) (n : ℕ) : Solvable (aStoreT k d L t n) := by
  obtain ⟨freshK, freshT⟩ :=
    fresh_share (sc := [n, k]) (site := [1, 101, 1]) (i := 0) outside res (by simp [shareSites]) (by decide)
  refine solvable_bind_fresh ?_ freshT (live_cellT outside res)
  rw [cellStoreT, storeSupport_append, storeSupport_singleton, cellAt, support_foD]
  rintro (h | h | h)
  · exact freshK h
  · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
  · exact freshT h

theorem live_bT (outside : ∀ s ∈ S, s ∉ shareSites) {k d : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : Result S k L t g) (n m : ℕ) : Solvable (bStoreT k d L t n m) := by
  obtain ⟨freshK, freshT⟩ :=
    fresh_share (sc := [m, k]) (site := [1, 101, 2]) (i := 0) outside res (by simp [shareSites]) (by decide)
  refine solvable_bind_fresh ?_ ?_ (live_aT outside res n)
  · rw [aStoreT, cellStoreT, storeSupport_append, storeSupport_append, storeSupport_singleton,
      storeSupport_singleton, cellAt, aSIn, support_foD, support_foD]
    rintro ((h | h | h) | h | h)
    · exact freshK h
    · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
    · exact freshT h
    · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
    · exact freshT h
  · rw [cellAt, support_foD]
    intro h
    exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)

/-- The positions of the sharing selector after an operand returns a result `t` determined as `g`: the
cell is filled, the first use is bound at scope `n`, the cell is read for the second use and bound at
scope `m`, and the pair is returned. -/
inductive ShareCont (S : Set (List ℕ)) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | returned {k d : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g) :
      ShareCont S ⟨headS k ++ L, .value t, memoAt k d, []⟩ {pairOf g g} 6
  | filled {k d : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g) :
      ShareCont S ⟨cellStoreT k d L t, .value t, [frameAt k d], []⟩ {pairOf g g} 5
  | firstBound {k d : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g)
      (n : ℕ) : ShareCont S ⟨aStoreT k d L t n, .eval (.let_ [1, 101, 2] (bS0At k) (.force (cellAt k d))
        (.ret (tuple [sym "Pair", aSIn k n, bS0At k]))), [], []⟩ {pairOf g g} 4
  | secondForce {k d : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g)
      (n : ℕ) : ShareCont S ⟨aStoreT k d L t n, .eval (.force (cellAt k d)), [frameBSAt k n], []⟩ {pairOf g g} 3
  | secondRead {k d : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g)
      (n : ℕ) : ShareCont S ⟨aStoreT k d L t n, .value (cellAt k d), [frameBSAt k n], []⟩ {pairOf g g} 2
  | secondBound {k d : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g)
      (n m : ℕ) : ShareCont S ⟨bStoreT k d L t n m, .eval (.ret (tuple [sym "Pair", aSIn k n, bSIn k m])), [], []⟩
        {pairOf g g} 1
  | done {k d : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g)
      (n m : ℕ) : ShareCont S ⟨bStoreT k d L t n m, .value (tuple [sym "Pair", aSIn k n, bSIn k m]), [], []⟩
        {pairOf g g} 0

/-- **The system of the sharing continuation**, for any operand's result. -/
noncomputable def shareCont (outside : ∀ s ∈ S, s ∉ shareSites) :
    PredictionSystem D Q supply (answers (D := D)) where
  Pos := ShareCont S
  live := by
    rintro b p r pos
    cases pos with
    | returned res => exact res.determined.1
    | filled res => exact live_cellT outside res
    | firstBound res n => exact live_aT outside res n
    | secondForce res n => exact live_aT outside res n
    | secondRead res n => exact live_aT outside res n
    | secondBound res n m => exact live_bT outside res n m
    | done res n m => exact live_bT outside res n m
  move := by
    rintro b p r w w' bs pos moved
    cases pos with
    | returned res =>
        obtain ⟨-, rfl⟩ := memo_inv moved
        exact ⟨_, 0, _, {5}, (add_zero _).symm, Futures.single (ShareCont.filled res), rfl, by simp, by simp⟩
    | filled res =>
        obtain ⟨-, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {4}, (add_zero _).symm, Futures.single (ShareCont.firstBound res w.scope), rfl, by simp,
          by simp⟩
    | firstBound res n =>
        obtain ⟨-, rfl⟩ := letStart_inv moved
        exact ⟨_, 0, _, {3}, (add_zero _).symm, Futures.single (ShareCont.secondForce res n), rfl, by simp, by simp⟩
    | secondForce res n =>
        obtain ⟨-, rfl⟩ := forceDone_inv rfl moved
        exact ⟨_, 0, _, {2}, (add_zero _).symm, Futures.single (ShareCont.secondRead res n), rfl, by simp, by simp⟩
    | secondRead res n =>
        obtain ⟨-, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {1}, (add_zero _).symm, Futures.single (ShareCont.secondBound res n w.scope), rfl,
          by simp, by simp⟩
    | secondBound res n m =>
        obtain ⟨-, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single (ShareCont.done res n m), rfl, by simp, by simp⟩
    | done res n m => exact (finished_no_move moved).elim
  progress := by
    rintro b p r pos unfinished w
    cases pos with
    | returned res => exact ⟨_, _, .memo _ _ _ _ _ _⟩
    | filled res => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | firstBound res n => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
    | secondForce res n => exact ⟨_, _, .forceDone _ _ _ _ _ fun _ member => by cases member⟩
    | secondRead res n => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | secondBound res n m => exact ⟨_, _, .ret _ _ _ _ _⟩
    | done res n m => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro b p r pos finished
    cases pos with
    | returned res => exact absurd finished.1 (List.cons_ne_nil _ _)
    | filled res => exact absurd finished.1 (List.cons_ne_nil _ _)
    | firstBound res n =>
        obtain ⟨-, t', focus⟩ := finished
        cases focus
    | secondForce res n => exact absurd finished.1 (List.cons_ne_nil _ _)
    | secondRead res n => exact absurd finished.1 (List.cons_ne_nil _ _)
    | secondBound res n m =>
        obtain ⟨-, t', focus⟩ := finished
        cases focus
    | @done k d L t g res n m =>
        have determined : Determines (bStoreT k d L t n m) (tuple [sym "Pair", aSIn k n, bSIn k m])
            (ctuple [csym "Pair", g, g]) := by
          refine ⟨live_bT outside res n m, fun target σ solved => ?_⟩
          have operand : instantiate σ t = Rigid.includeTerm target g :=
            res.determined.2 target σ fun e member => solved e (by
              simp only [bStoreT, aStoreT, cellStoreT, List.mem_append] at member ⊢
              tauto)
          have cell : instantiate σ (cellAt k d) = instantiate σ t :=
            solved (cellAt k d, t) (by simp [bStoreT, aStoreT, cellStoreT])
          have first : instantiate σ (aSIn k n) = instantiate σ t :=
            solved (aSIn k n, t) (by simp [bStoreT, aStoreT])
          have second : instantiate σ (bSIn k m) = instantiate σ (cellAt k d) :=
            solved (bSIn k m, cellAt k d) (by simp [bStoreT])
          show tupleAt [symAt "Pair", instantiate σ (aSIn k n), instantiate σ (bSIn k m)] = _
          rw [first, second, cell, operand]
          rfl
        show {pairOf g g} = {Branch.answer (D := D) _}
        rw [answer_of_determines rfl determined]
        rfl

theorem headS_outside (outside : ∀ s ∈ S, s ∉ shareSites) (k : ℕ) :
    ∀ x ∈ storeSupport (headS k), x.key.site ∉ S := by
  intro x hx inS
  rw [headS_support k x hx] at inS
  exact outside _ inS (by simp [shareSites])

/-- The diagonal of the values, as the sum over them. -/
def diagOf (vals : List MClosed) : Multiset (Set MClosed) :=
  (vals.map fun g => ({pairOf g g} : Multiset (Set MClosed))).sum

/-- **The operand at the sharing cell**: its hand-off system to the sharing continuation, from its
`Yields`. -/
theorem need_handoff_exists {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (k d c : ℕ) :
    ∃ (h : HandoffSystem (shareCont (Q := Q) (supply := supply) outside) (memoAt k d) 6) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨headS k, .eval (body.inst (copyAt mkeys c)), [], []⟩ (diagOf vals) r :=
  yields c (shareCont outside) (memoAt k d) 6 (fun g => {pairOf g g}) (headS k) []
    (live_colorStoreS .written k) (headS_outside outside k)
    fun _ _ _ _ sites sitesT determined => ⟨6, le_refl 6, ShareCont.returned ⟨sites, sitesT, determined⟩⟩

/-- The positions of the sharing selector before its operand runs, at the scopes `k` of the call and
`d` of the cell. -/
inductive SharePrefix (vals : List MClosed) (R : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | called : SharePrefix vals R ⟨[], .eval (.apply (useOf (sym "Share"))), [], []⟩ (diagOf vals) (R + 13)
  | entered (k : ℕ) : SharePrefix vals R (cb k [] (useOf (sym "Share")) [] [] shareE) (diagOf vals) (R + 12)
  | delayed (k d : ℕ) :
      SharePrefix vals R ⟨callSIn [] (sym "Share") k, .eval (restAt k d), [], pendAt k d⟩ (diagOf vals) (R + 11)
  | demanded (k d : ℕ) : SharePrefix vals R ⟨callSIn [] (sym "Share") k, .eval (.force (cellAt k d)),
      [frameAt k d], pendAt k d⟩ (diagOf vals) (R + 10)
  | running (k d : ℕ) : SharePrefix vals R ⟨callSIn [] (sym "Share") k, .eval (.run (codeSAt k)), memoAt k d, []⟩
      (diagOf vals) (R + 9)
  | calling (k d : ℕ) : SharePrefix vals R ⟨callSIn [] (sym "Share") k, .eval (.apply color), memoAt k d, []⟩
      (diagOf vals) (R + 8)

theorem eval_unfinished {K : List (Constraint mkeys [] ())} {c : Comp mkeys [] () MTy}
    {fs : List (Frame mkeys [] () MTy)} {ps : List (MData × Comp mkeys [] () MTy)} :
    ¬ Branch.Finished (D := D) (⟨K, .eval c, fs, ps⟩ : Branch mkeys [] () MTy) := by
  rintro ⟨-, t, focus⟩
  cases focus

/-- The operand's hand-off system at the cell `d` of the call at `k`, copied at scope `c`. -/
noncomputable def needHandoff {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (k d c : ℕ) : HandoffSystem (shareCont (Q := Q) (supply := supply) outside) (memoAt k d) 6 :=
  Classical.choose (need_handoff_exists outside yields k d c)

theorem needHandoff_root {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (k d c : ℕ) : ∃ r, r ≤ R ∧
      (needHandoff outside yields k d c).Pos ⟨headS k, .eval (body.inst (copyAt mkeys c)), [], []⟩ (diagOf vals) r :=
  Classical.choose_spec (need_handoff_exists outside yields k d c)

/-- The alternatives of a call, one equation of the program split out. -/
theorem callBranches_split {n : ℕ} {K : List (Constraint mkeys [] ())} {t : MData} {fs : List (Frame mkeys [] () MTy)}
    {ps : List (MData × Comp mkeys [] () MTy)} {before after : List (Equation mkeys [] () MTy)}
    {e : Equation mkeys [] () MTy} :
    ((((before ++ e :: after).map (callBranch D n K t fs ps)) : List _) : Multiset (Branch mkeys [] () MTy)) =
      callBranch D n K t fs ps e ::ₘ ((((before ++ after).map (callBranch D n K t fs ps)) : List _) :
        Multiset (Branch mkeys [] () MTy)) := by
  have perm := (List.perm_middle (a := e) (l₁ := before) (l₂ := after)).map (callBranch D n K t fs ps)
  rw [List.map_cons] at perm
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.mpr perm

/-- The alternatives of a call that exactly one equation matches: the live one, and the rest, all dead. -/
theorem call_split_dead {Q : Program mkeys [] () MTy} {n : ℕ} {K : List (Constraint mkeys [] ())} {t : MData}
    {fs : List (Frame mkeys [] () MTy)} {ps : List (MData × Comp mkeys [] () MTy)}
    {before after : List (Equation mkeys [] () MTy)} {e : Equation mkeys [] () MTy}
    (split : Q.equations = before ++ e :: after)
    (dead : ∀ e' ∈ before ++ after, ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, t)])) :
    ((Q.equations.map (callBranch D n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)) =
        callBranch D n K t fs ps e ::ₘ (((before ++ after).map (callBranch D n K t fs ps) : List _) :
          Multiset (Branch mkeys [] () MTy)) ∧
      ∀ b ∈ (((before ++ after).map (callBranch D n K t fs ps) : List _) : Multiset (Branch mkeys [] () MTy)),
        ¬ Solvable b.store := by
  refine ⟨by rw [split]; exact callBranches_split, fun b member => ?_⟩
  obtain ⟨e', member', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
  exact dead e' member'

/-- **A program carrying the selector**: `run` reads code as a call; each use of a mode is matched by its
equation alone, from the empty store; and `(color)` is matched by its equation, with body `body`, alone,
from every store. Other equations may be present. -/
structure SelectorProgram (Q : Program mkeys [] () MTy) (body : Comp mkeys [] () MTy) : Prop where
  reflect : ∀ t, Q.reflect t = .apply t
  shareSplit : ∃ before after, Q.equations = before ++ shareE :: after ∧ ∀ e ∈ before ++ after, ∀ n,
    ¬ Solvable ([] ++ [(instantiate (copyAt mkeys n) e.lhs, useOf (sym "Share"))])
  freshSplit : ∃ before after, Q.equations = before ++ freshE :: after ∧ ∀ e ∈ before ++ after, ∀ n,
    ¬ Solvable ([] ++ [(instantiate (copyAt mkeys n) e.lhs, useOf (sym "Fresh"))])
  valueSplit : ∃ before after, Q.equations = before ++ valueE :: after ∧ ∀ e ∈ before ++ after, ∀ n,
    ¬ Solvable ([] ++ [(instantiate (copyAt mkeys n) e.lhs, call "Value")])
  colorSplit : ∃ before after, Q.equations = before ++ colorAt body :: after ∧ ∀ e ∈ before ++ after, ∀ n K,
    ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, color)])

/-- **The selector program carries the selector.** -/
theorem patSelector (body : Comp mkeys [] () MTy) : SelectorProgram (Pat body) body where
  reflect := fun _ => rfl
  shareSplit := ⟨[colorAt body], [freshE, valueE], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] (colorAt body)) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] freshE) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] valueE) (by simp)⟩
  freshSplit := ⟨[colorAt body, shareE], [valueE], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] (colorAt body)) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] shareE) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] valueE) (by simp)⟩
  valueSplit := ⟨[colorAt body, shareE, freshE], [], rfl, fun e member n => by
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact deadValueCall body n (cb n [] (call "Value") [] [] (colorAt body)) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] shareE) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] freshE) (by simp)⟩
  colorSplit := ⟨[], [shareE, freshE, valueE], rfl, fun e member n K => by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact deadColorF_dead n K [] (cb n K color [] [] shareE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] freshE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] valueE) (by simp)⟩

/-- **The system of the sharing selector for an operand**: its prefix, then the operand composed with
the sharing continuation, for every scope of the call, of the cell and of the operand's copy. -/
noncomputable def needSystemIn {body : Comp mkeys [] () MTy} (hQ : SelectorProgram Q body) {vals : List MClosed}
    {R : ℕ} (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.extend (ι := ℕ × ℕ × ℕ) (fun i => (needHandoff outside yields i.1 i.2.1 i.2.2).compose)
    (SharePrefix vals R)
    (by
      rintro b p r pos
      cases pos with
      | called => exact live_nil
      | entered k => exact live_callSIn .written k
      | delayed k d => exact live_callSIn .written k
      | demanded k d => exact live_callSIn .written k
      | running k d => exact live_callSIn .written k
      | calling k d => exact live_callSIn .written k)
    (by
      rintro b p r w w' bs pos moved
      cases pos with
      | called =>
          obtain ⟨bS, aS, split, deadS⟩ := hQ.shareSplit
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨shareE, by rw [split]; simp, live_callSIn .written w.scope⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := []) (ps := []) split (deadS · · w.scope)
          refine ⟨{cb w.scope [] (useOf (sym "Share")) [] [] shareE}, _, _, {R + 12}, ?_,
            Futures.single (Or.inl (SharePrefix.entered w.scope)), rfl, by intro s hs; simp at hs; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
      | entered k =>
          obtain ⟨-, rfl⟩ := delay_inv moved
          exact ⟨_, 0, _, {R + 11}, (add_zero _).symm, Futures.single (Or.inl (SharePrefix.delayed k w.scope)),
            rfl, by intro s hs; simp at hs; omega, by simp⟩
      | delayed k d =>
          obtain ⟨-, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {R + 10}, (add_zero _).symm, Futures.single (Or.inl (SharePrefix.demanded k d)),
            rfl, by intro s hs; simp at hs; omega, by simp⟩
      | demanded k d =>
          obtain ⟨-, rfl⟩ := forceOne_inv rfl moved
          exact ⟨_, 0, _, {R + 9}, (add_zero _).symm, Futures.single (Or.inl (SharePrefix.running k d)),
            rfl, by intro s hs; simp at hs; omega, by simp⟩
      | running k d =>
          obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
          have code : instantiate θ (codeSAt k) = color :=
            code_of_call (mode := "Share") (sc := [k]) (site := [101])
              (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
          refine ⟨{⟨callSIn [] (sym "Share") k, .eval (.apply color), memoAt k d, []⟩}, 0, _, {R + 8}, ?_,
            Futures.single (Or.inl (SharePrefix.calling k d)), rfl, by intro s hs; simp at hs; omega, by simp⟩
          rw [add_zero, hQ.reflect, code]
      | calling k d =>
          obtain ⟨bC, aC, split, deadC⟩ := hQ.colorSplit
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt body, by rw [split]; simp, live_colorStoreS .written k⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := memoAt k d) (ps := []) split
            (deadC · · w.scope (callSIn [] (sym "Share") k))
          obtain ⟨r, bounded, root⟩ := needHandoff_root outside yields k d w.scope
          refine ⟨{plug (memoAt k d) ⟨headS k, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            _, _, {r + 1 + 6}, ?_,
            Futures.single (Or.inr ⟨(k, d, w.scope), Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩), rfl,
            by intro s hs; simp at hs ⊢; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
          rfl)
    (by
      rintro b p r pos unfinished w
      cases pos with
      | called =>
          obtain ⟨_, _, split, _⟩ := hQ.shareSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨shareE, by rw [split]; simp, live_callSIn .written w.scope⟩⟩
      | entered k => exact ⟨_, _, .delay _ _ _ _ _ _ _ _⟩
      | delayed k d => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | demanded k d => exact ⟨_, _, .forcePending _ _ _ (cellAt k d) _ _ [] [] fun _ _ _ => rfl⟩
      | running k d =>
          obtain ⟨θ, principal⟩ := principal_callIn (site := [101]) (by decide) ModeArg.written k
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling k d =>
          obtain ⟨_, _, split, _⟩ := hQ.colorSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by rw [split]; simp, live_colorStoreS .written k⟩⟩)
    (by
      rintro b p r pos finished
      obtain ⟨-, t, focus⟩ := finished
      cases pos <;> cases focus)

/-- The system of the sharing selector in the selector program. -/
noncomputable def needSystem {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    PredictionSystem D (Pat body) supply (answers (D := D)) :=
  needSystemIn (patSelector body) outside yields

/-- **By need, in every program carrying the selector**, every operand whose copies yield `vals` is used
through the diagonal of its values. -/
theorem need_outcomes_in (outside : ∀ s ∈ S, s ∉ shareSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    SharedWorld.Outcomes D Q supply (start "Share") = {diagBag vals} := by
  rw [diagBag_eq]
  exact (needSystemIn hQ outside yields).answer_outcomes
    ((needSystemIn hQ outside yields).predicts_answers (Or.inl SharePrefix.called))

/-- **By need, an operand is used through the diagonal of its values.** Let the operand's code, copied
at every scope, yield the values `vals` with its names at sites outside the selector's. Then every run of
`(use Share (color))` answers exactly `(Pair g g)` once for each value `g` of `vals`: the operand's own
choices, constraints and interleavings are composed with the sharing continuation, with no position
written for the pairs. -/
theorem need_outcomes (outside : ∀ s ∈ S, s ∉ shareSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    SharedWorld.Outcomes D (Pat body) supply (start "Share") = {diagBag vals} := by
  rw [diagBag_eq]
  exact (needSystem outside yields).answer_outcomes
    ((needSystem outside yields).predicts_answers (Or.inl SharePrefix.called))

/-- The bag operand, as an instance: by need it answers the diagonal (as `share_bag`, now by
composition). -/
theorem share_bag_composed (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Share") = {diagBag vs} :=
  need_outcomes (S := ∅) (by simp) fun c => by
    rw [bagBody_inst]
    exact bag_yields ∅ vs

/-! ### An operand with its own binding -/

def zP : MData := foD [] [13] 0
def zAt (c : ℕ) : MData := foD [c] [13] 0
def zIn (c n : ℕ) : MData := foD [n, c] [13] 0

/-- **The operand** `(let $z (superpose vs) $z)`: its result is a name its own store binds. -/
def letOperand (vs : List MClosed) : Comp mkeys [] () MTy := .let_ [13] zP (bagBody vs) (.ret zP)

def letOperandAt (c : ℕ) (vs : List MClosed) : Comp mkeys [] () MTy := .let_ [13] (zAt c) (bagBody vs) (.ret (zAt c))

theorem letOperand_copy (vs : List MClosed) (c : ℕ) : (letOperand vs).inst (copyAt mkeys c) = letOperandAt c vs := by
  show Comp.let_ [13] (instantiate (copyAt mkeys c) zP) ((bagBody vs).inst (copyAt mkeys c))
    ((Comp.ret zP).inst (copyAt mkeys c)) = _
  rw [bagBody_inst]
  rfl

/-! ## By value, for every operand: the diagonal of its values -/

/-- The sites of the by-value selector's names. -/
def valueSites : Set (List ℕ) := {[103], [1, 103, 0], [1, 103, 1], [1, 103, 2]}

theorem headV_support (k : ℕ) : ∀ x ∈ storeSupport (colorStoreV k), x = fo [k] [103] 0 := by
  intro x hx
  simp [storeSupport, colorStoreV, callVIn, call, color, codeVAt, support_tuple, support_sym, support_foD] at hx
  exact hx

/-- An operand's result `t`, determined as `g`, with its own constraints `L` after the by-value head at
`k`. -/
structure ResultV (S : Set (List ℕ)) (k : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) (g : MClosed) :
    Prop where
  sites : SitesIn S L
  sitesT : ∀ x ∈ StoreSupport.support t, x.key.site ∈ S
  determined : Determines (colorStoreV k ++ L) t g

def vStoreT (k : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) (n : ℕ) : List (Constraint mkeys [] ()) :=
  colorStoreV k ++ L ++ [(vIn k n, t)]
def vaStoreT (k : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) (n n' : ℕ) : List (Constraint mkeys [] ()) :=
  vStoreT k L t n ++ [(aVIn k n', vIn k n)]
def vbStoreT (k : ℕ) (L : List (Constraint mkeys [] ())) (t : MData) (n n' m : ℕ) :
    List (Constraint mkeys [] ()) :=
  vaStoreT k L t n n' ++ [(bVIn k m, vIn k n)]

theorem fresh_value (outside : ∀ s ∈ S, s ∉ valueSites) {k : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : ResultV S k L t g) {sc site : List ℕ} {i : ℕ} (inValue : site ∈ valueSites)
    (notHead : site ≠ [103]) :
    fo sc site i ∉ storeSupport (colorStoreV k ++ L) ∧ fo sc site i ∉ StoreSupport.support t := by
  refine ⟨?_, fun h => outside _ (res.sitesT _ h) inValue⟩
  rw [storeSupport_append]
  rintro (h | h)
  · exact notHead (congrArg (fun x : Name mkeys => x.key.site) (headV_support k _ h))
  · exact outside _ (res.sites _ h) inValue

theorem live_vT (outside : ∀ s ∈ S, s ∉ valueSites) {k : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : ResultV S k L t g) (n : ℕ) : Solvable (vStoreT k L t n) := by
  obtain ⟨freshK, freshT⟩ :=
    fresh_value (sc := [n, k]) (site := [1, 103, 0]) (i := 0) outside res (by simp [valueSites]) (by decide)
  exact solvable_bind_fresh freshK freshT res.determined.1

theorem live_vaT (outside : ∀ s ∈ S, s ∉ valueSites) {k : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : ResultV S k L t g) (n n' : ℕ) : Solvable (vaStoreT k L t n n') := by
  obtain ⟨freshK, freshT⟩ :=
    fresh_value (sc := [n', k]) (site := [1, 103, 1]) (i := 0) outside res (by simp [valueSites]) (by decide)
  refine solvable_bind_fresh ?_ ?_ (live_vT outside res n)
  · rw [vStoreT, storeSupport_append, storeSupport_singleton, vIn, support_foD]
    rintro (h | h | h)
    · exact freshK h
    · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
    · exact freshT h
  · rw [vIn, support_foD]
    intro h
    exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)

theorem live_vbT (outside : ∀ s ∈ S, s ∉ valueSites) {k : ℕ} {L : List (Constraint mkeys [] ())}
    {t : MData} {g : MClosed} (res : ResultV S k L t g) (n n' m : ℕ) : Solvable (vbStoreT k L t n n' m) := by
  obtain ⟨freshK, freshT⟩ :=
    fresh_value (sc := [m, k]) (site := [1, 103, 2]) (i := 0) outside res (by simp [valueSites]) (by decide)
  refine solvable_bind_fresh ?_ ?_ (live_vaT outside res n n')
  · rw [vaStoreT, vStoreT, storeSupport_append, storeSupport_append, storeSupport_singleton,
      storeSupport_singleton, vIn, aVIn, support_foD, support_foD]
    rintro ((h | h | h) | h | h)
    · exact freshK h
    · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
    · exact freshT h
    · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
    · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
  · rw [vIn, support_foD]
    intro h
    exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)

/-- The positions of the by-value selector after an operand returns `t` determined as `g`: it is bound
at `n`, read into the first use at `n'` and the second at `m`, and the pair is returned. -/
inductive ValueCont (S : Set (List ℕ)) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | returned {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g) :
      ValueCont S ⟨colorStoreV k ++ L, .value t, [frameVAt k], []⟩ {pairOf g g} 8
  | bound {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g) (n : ℕ) :
      ValueCont S ⟨vStoreT k L t n, .eval (restV1 k n), [], []⟩ {pairOf g g} 7
  | firstRet {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g)
      (n : ℕ) : ValueCont S ⟨vStoreT k L t n, .eval (.ret (vIn k n)),
        [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], []⟩ {pairOf g g} 6
  | firstValue {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g)
      (n : ℕ) : ValueCont S ⟨vStoreT k L t n, .value (vIn k n),
        [.bindTo [1, 103, 1] (aVc k) (restV2 k n)], []⟩ {pairOf g g} 5
  | firstBound {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g)
      (n n' : ℕ) : ValueCont S ⟨vaStoreT k L t n n', .eval (restV3 k n n'), [], []⟩ {pairOf g g} 4
  | secondRet {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g)
      (n n' : ℕ) : ValueCont S ⟨vaStoreT k L t n n', .eval (.ret (vIn k n)), [frameVB k n'], []⟩ {pairOf g g} 3
  | secondValue {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g)
      (n n' : ℕ) : ValueCont S ⟨vaStoreT k L t n n', .value (vIn k n), [frameVB k n'], []⟩ {pairOf g g} 2
  | secondBound {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g)
      (n n' m : ℕ) : ValueCont S ⟨vbStoreT k L t n n' m, .eval (.ret (tuple [sym "Pair", aVIn k n', bVIn k m])),
        [], []⟩ {pairOf g g} 1
  | done {k : ℕ} {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g)
      (n n' m : ℕ) : ValueCont S ⟨vbStoreT k L t n n' m, .value (tuple [sym "Pair", aVIn k n', bVIn k m]),
        [], []⟩ {pairOf g g} 0

/-- **The system of the by-value continuation**, for any operand's result. -/
noncomputable def valueCont (outside : ∀ s ∈ S, s ∉ valueSites) :
    PredictionSystem D Q supply (answers (D := D)) where
  Pos := ValueCont S
  live := by
    rintro b p r pos
    cases pos with
    | returned res => exact res.determined.1
    | bound res n => exact live_vT outside res n
    | firstRet res n => exact live_vT outside res n
    | firstValue res n => exact live_vT outside res n
    | firstBound res n n' => exact live_vaT outside res n n'
    | secondRet res n n' => exact live_vaT outside res n n'
    | secondValue res n n' => exact live_vaT outside res n n'
    | secondBound res n n' m => exact live_vbT outside res n n' m
    | done res n n' m => exact live_vbT outside res n n' m
  move := by
    rintro b p r w w' bs pos moved
    cases pos with
    | returned res =>
        obtain ⟨-, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {7}, (add_zero _).symm, Futures.single (ValueCont.bound res w.scope), rfl, by simp, by simp⟩
    | bound res n =>
        obtain ⟨-, rfl⟩ := letStart_inv moved
        exact ⟨_, 0, _, {6}, (add_zero _).symm, Futures.single (ValueCont.firstRet res n), rfl, by simp, by simp⟩
    | firstRet res n =>
        obtain ⟨-, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {5}, (add_zero _).symm, Futures.single (ValueCont.firstValue res n), rfl, by simp, by simp⟩
    | firstValue res n =>
        obtain ⟨-, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {4}, (add_zero _).symm, Futures.single (ValueCont.firstBound res n w.scope), rfl, by simp,
          by simp⟩
    | firstBound res n n' =>
        obtain ⟨-, rfl⟩ := letStart_inv moved
        exact ⟨_, 0, _, {3}, (add_zero _).symm, Futures.single (ValueCont.secondRet res n n'), rfl, by simp,
          by simp⟩
    | secondRet res n n' =>
        obtain ⟨-, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {2}, (add_zero _).symm, Futures.single (ValueCont.secondValue res n n'), rfl, by simp,
          by simp⟩
    | secondValue res n n' =>
        obtain ⟨-, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {1}, (add_zero _).symm, Futures.single (ValueCont.secondBound res n n' w.scope), rfl,
          by simp, by simp⟩
    | secondBound res n n' m =>
        obtain ⟨-, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single (ValueCont.done res n n' m), rfl, by simp, by simp⟩
    | done res n n' m => exact (finished_no_move moved).elim
  progress := by
    rintro b p r pos unfinished w
    cases pos with
    | returned res => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | bound res n => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
    | firstRet res n => exact ⟨_, _, .ret _ _ _ _ _⟩
    | firstValue res n => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | firstBound res n n' => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
    | secondRet res n n' => exact ⟨_, _, .ret _ _ _ _ _⟩
    | secondValue res n n' => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | secondBound res n n' m => exact ⟨_, _, .ret _ _ _ _ _⟩
    | done res n n' m => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro b p r pos finished
    cases pos with
    | @done k L t g res n n' m =>
        have determined : Determines (vbStoreT k L t n n' m) (tuple [sym "Pair", aVIn k n', bVIn k m])
            (ctuple [csym "Pair", g, g]) := by
          refine ⟨live_vbT outside res n n' m, fun target σ solved => ?_⟩
          have operand : instantiate σ t = Rigid.includeTerm target g :=
            res.determined.2 target σ fun e member => solved e (by
              simp only [vbStoreT, vaStoreT, vStoreT, List.mem_append] at member ⊢
              tauto)
          have bound : instantiate σ (vIn k n) = instantiate σ t :=
            solved (vIn k n, t) (by simp [vbStoreT, vaStoreT, vStoreT])
          have first : instantiate σ (aVIn k n') = instantiate σ (vIn k n) :=
            solved (aVIn k n', vIn k n) (by simp [vbStoreT, vaStoreT])
          have second : instantiate σ (bVIn k m) = instantiate σ (vIn k n) :=
            solved (bVIn k m, vIn k n) (by simp [vbStoreT])
          show tupleAt [symAt "Pair", instantiate σ (aVIn k n'), instantiate σ (bVIn k m)] = _
          rw [first, second, bound, operand]
          rfl
        show {pairOf g g} = {Branch.answer (D := D) _}
        rw [answer_of_determines rfl determined]
        rfl
    | _ =>
        first
          | exact absurd finished.1 (List.cons_ne_nil _ _)
          | (obtain ⟨-, t', focus⟩ := finished; cases focus)

theorem headV_outside (outside : ∀ s ∈ S, s ∉ valueSites) (k : ℕ) :
    ∀ x ∈ storeSupport (colorStoreV k), x.key.site ∉ S := by
  intro x hx inS
  rw [headV_support k x hx] at inS
  exact outside _ inS (by simp [valueSites])

theorem value_handoff_exists {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) (k c : ℕ) :
    ∃ (h : HandoffSystem (valueCont (Q := Q) (supply := supply) outside) [frameVAt k] 8) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨colorStoreV k, .eval (body.inst (copyAt mkeys c)), [], []⟩ (diagOf vals) r :=
  yields c (valueCont outside) [frameVAt k] 8 (fun g => {pairOf g g}) (colorStoreV k) []
    (live_callVIn k) (headV_outside outside k)
    fun _ _ _ _ sites sitesT determined => ⟨8, le_refl 8, ValueCont.returned ⟨sites, sitesT, determined⟩⟩

noncomputable def valueHandoff {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (k c : ℕ) : HandoffSystem (valueCont (Q := Q) (supply := supply) outside) [frameVAt k] 8 :=
  Classical.choose (value_handoff_exists outside yields k c)

theorem valueHandoff_root {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (k c : ℕ) : ∃ r, r ≤ R ∧
      (valueHandoff outside yields k c).Pos ⟨colorStoreV k, .eval (body.inst (copyAt mkeys c)), [], []⟩
        (diagOf vals) r :=
  Classical.choose_spec (value_handoff_exists outside yields k c)

/-- The positions of the by-value selector before its operand runs, called at scope `k`. -/
inductive ValuePrefix (vals : List MClosed) (R : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | called : ValuePrefix vals R ⟨[], .eval (.apply (call "Value")), [], []⟩ (diagOf vals) (R + 13)
  | entered (k : ℕ) : ValuePrefix vals R (cb k [] (call "Value") [] [] valueE) (diagOf vals) (R + 12)
  | running (k : ℕ) : ValuePrefix vals R ⟨callVIn k, .eval (.run (codeVAt k)), [frameVAt k], []⟩ (diagOf vals) (R + 11)
  | calling (k : ℕ) : ValuePrefix vals R ⟨callVIn k, .eval (.apply color), [frameVAt k], []⟩ (diagOf vals) (R + 10)

/-- **The system of the by-value selector for an operand.** -/
noncomputable def valueSystemIn {body : Comp mkeys [] () MTy} (hQ : SelectorProgram Q body) {vals : List MClosed}
    {R : ℕ} (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.extend (ι := ℕ × ℕ) (fun i => (valueHandoff outside yields i.1 i.2).compose)
    (ValuePrefix vals R)
    (by
      rintro b p r pos
      cases pos with
      | called => exact live_nil
      | entered k => exact solvable_of_append (live_callVIn k)
      | running k => exact solvable_of_append (live_callVIn k)
      | calling k => exact solvable_of_append (live_callVIn k))
    (by
      rintro b p r w w' bs pos moved
      cases pos with
      | called =>
          obtain ⟨bV, aV, split, deadV⟩ := hQ.valueSplit
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨valueE, by rw [split]; simp, solvable_of_append (live_callVIn w.scope)⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := []) (ps := []) split (deadV · · w.scope)
          refine ⟨{cb w.scope [] (call "Value") [] [] valueE}, _, _, {R + 12}, ?_,
            Futures.single (Or.inl (ValuePrefix.entered w.scope)), rfl, by intro s hs; simp at hs; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
      | entered k =>
          obtain ⟨-, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {R + 11}, (add_zero _).symm, Futures.single (Or.inl (ValuePrefix.running k)), rfl,
            by intro s hs; simp at hs; omega, by simp⟩
      | running k =>
          obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
          have code : instantiate θ (codeVAt k) = color :=
            code_of_call (mode := "Value") (sc := [k]) (site := [103]) (y := sym "Value")
              (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
          refine ⟨{⟨callVIn k, .eval (.apply color), [frameVAt k], []⟩}, 0, _, {R + 10}, ?_,
            Futures.single (Or.inl (ValuePrefix.calling k)), rfl, by intro s hs; simp at hs; omega, by simp⟩
          rw [add_zero, hQ.reflect, code]
      | calling k =>
          obtain ⟨bC, aC, split, deadC⟩ := hQ.colorSplit
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt body, by rw [split]; simp, live_callVIn k⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := [frameVAt k]) (ps := []) split
            (deadC · · w.scope (callVIn k))
          obtain ⟨r, bounded, root⟩ := valueHandoff_root outside yields k w.scope
          refine ⟨{plug [frameVAt k] ⟨colorStoreV k, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            _, _, {r + 1 + 8}, ?_,
            Futures.single (Or.inr ⟨(k, w.scope), Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩), rfl,
            by intro s hs; simp at hs ⊢; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
          rfl)
    (by
      rintro b p r pos unfinished w
      cases pos with
      | called =>
          obtain ⟨_, _, split, _⟩ := hQ.valueSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨valueE, by rw [split]; simp, solvable_of_append (live_callVIn w.scope)⟩⟩
      | entered k => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | running k =>
          obtain ⟨θ, principal⟩ := principal_callIn (site := [103]) (by decide) .written k
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling k =>
          obtain ⟨_, _, split, _⟩ := hQ.colorSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by rw [split]; simp, live_callVIn k⟩⟩)
    (by
      rintro b p r pos finished
      obtain ⟨-, t, focus⟩ := finished
      cases pos <;> cases focus)

/-- The system of the by-value selector in the selector program. -/
noncomputable def valueSystem {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    PredictionSystem D (Pat body) supply (answers (D := D)) :=
  valueSystemIn (patSelector body) outside yields

/-- **By value, in every program carrying the selector**, every operand whose copies yield `vals` is used
through the diagonal of its values. -/
theorem value_outcomes_in (outside : ∀ s ∈ S, s ∉ valueSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    SharedWorld.Outcomes D Q supply (start "Value") = {diagBag vals} := by
  rw [diagBag_eq]
  exact (valueSystemIn hQ outside yields).answer_outcomes
    ((valueSystemIn hQ outside yields).predicts_answers (Or.inl ValuePrefix.called))

/-- **By value, an operand is used through the diagonal of its values**, under the same hypotheses as
`need_outcomes`: every run of `(use Value (color))` answers exactly `(Pair g g)` once for each value. -/
theorem value_outcomes_any (outside : ∀ s ∈ S, s ∉ valueSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    SharedWorld.Outcomes D (Pat body) supply (start "Value") = {diagBag vals} := by
  rw [diagBag_eq]
  exact (valueSystem outside yields).answer_outcomes
    ((valueSystem outside yields).predicts_answers (Or.inl ValuePrefix.called))

/-! ## The let law: exact outcomes bind -/

section LetLaw

variable {S : Set (List ℕ)}

/-- **A body yields, per bound value**: one prediction system for the answers in which, once its
pattern is bound at any scope to a result determined as a value `g` of `vals` (after constraints with
names at `S`), the body stands at a position predicting `P g`, within rank `R`. -/
def BodyYields (S : Set (List ℕ)) (s : List ℕ) (p : MData) (k : Comp mkeys [] () MTy) (vals : List MClosed)
    (P : MClosed → Multiset (Set MClosed)) (R : ℕ) : Prop :=
  ∃ sys : PredictionSystem D Q supply (answers (D := D)), ∀ g ∈ vals, ∀ (L : List (Constraint mkeys [] ()))
    (t : MData) (n : ℕ), SitesIn S L → (∀ x ∈ StoreSupport.support t, x.key.site ∈ S) → Determines L t g →
      ∃ r ≤ R, sys.Pos ⟨L ++ [(instantiate (openAt mkeys s n) p, t)], .eval (k.inst (openAt mkeys s n)), [], []⟩
        (P g) r

/-- The let's returned results, before their binding. -/
inductive LetReturned (S : Set (List ℕ)) (s : List ℕ) (p : MData) (k : Comp mkeys [] () MTy) (vals : List MClosed)
    (P : MClosed → Multiset (Set MClosed)) (R : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | returned {g : MClosed} (member : g ∈ vals) {L : List (Constraint mkeys [] ())} {t : MData} (sites : SitesIn S L)
      (sitesT : ∀ x ∈ StoreSupport.support t, x.key.site ∈ S) (determined : Determines L t g) :
      LetReturned S s p k vals P R ⟨L, .value t, [.bindTo s p k], []⟩ (P g) (R + 1)

/-- The let's continuation: the binding, then the body. -/
noncomputable def letCont {s : List ℕ} {p : MData} {k : Comp mkeys [] () MTy} {vals : List MClosed}
    {P : MClosed → Multiset (Set MClosed)} {R : ℕ} (body : BodyYields (Q := Q) (supply := supply) S s p k vals P R) :
    PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.extend (ι := Unit) (fun _ => Classical.choose body) (LetReturned S s p k vals P R)
    (by
      rintro b q r pos
      cases pos with
      | returned member sites sitesT determined => exact determined.1)
    (by
      rintro b q r w w' bs pos moved
      cases pos with
      | @returned g member L t sites sitesT determined =>
          obtain ⟨-, rfl⟩ := letBind_inv moved
          obtain ⟨r', bounded, pos'⟩ := Classical.choose_spec body g member L t w.scope sites sitesT determined
          exact ⟨_, 0, _, {r'}, (add_zero _).symm, Futures.single (Or.inr ⟨(), pos'⟩), rfl,
            by intro s' hs; simp at hs; omega, by simp⟩)
    (by
      rintro b q r pos unfinished w
      cases pos with
      | returned member sites sitesT determined => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩)
    (by
      rintro b q r pos finished
      cases pos with
      | returned member sites sitesT determined => exact absurd finished.1 (List.cons_ne_nil _ _))

/-- The position of the let itself. -/
inductive LetRoot (s : List ℕ) (p : MData) (c k : Comp mkeys [] () MTy) (G : Multiset (Set MClosed)) (rank : ℕ) :
    Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | start : LetRoot s p c k G rank ⟨[], .eval (.let_ s p c k), [], []⟩ G rank

theorem let_handoff_exists {s : List ℕ} {p : MData} {c k : Comp mkeys [] () MTy} {vals : List MClosed}
    {P : MClosed → Multiset (Set MClosed)} {Rc R : ℕ} (yields : Yields (Q := Q) (supply := supply) S c vals Rc)
    (body : BodyYields (Q := Q) (supply := supply) S s p k vals P R) :
    ∃ (h : HandoffSystem (letCont body) [.bindTo s p k] (R + 1)) (r : ℕ),
      r ≤ Rc ∧ h.Pos ⟨[], .eval c, [], []⟩ (vals.map P).sum r :=
  yields (letCont body) [.bindTo s p k] (R + 1) P [] [] live_nil (by intro x hx; simp [storeSupport] at hx)
    fun _ member L t sites sitesT determined =>
      ⟨R + 1, le_refl _, Or.inl (LetReturned.returned member sites sitesT determined)⟩

/-- **The let law**: if the operand yields the values `vals` and the body, once bound to each value
`g`, is exactly predictable as `P g`, then every run of `(let p c k)` answers exactly the sum of `P g`
over the values, for every program, supply and initial spaces. Exact outcomes bind. -/
theorem let_outcomes_any {s : List ℕ} {p : MData} {c k : Comp mkeys [] () MTy} {vals : List MClosed}
    {P : MClosed → Multiset (Set MClosed)} {Rc R : ℕ} (yields : Yields (Q := Q) (supply := supply) S c vals Rc)
    (body : BodyYields (Q := Q) (supply := supply) S s p k vals P R)
    (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D Q supply (Config.initial spaces (.let_ s p c k)) = {(vals.map P).sum} := by
  obtain ⟨r, bounded, root⟩ := Classical.choose_spec (let_handoff_exists yields body)
  let h := Classical.choose (let_handoff_exists yields body)
  let sys : PredictionSystem D Q supply (answers (D := D)) :=
    PredictionSystem.extend (ι := Unit) (fun _ => h.compose) (LetRoot s p c k (vals.map P).sum (Rc + R + 3))
      (by
        rintro b q r' pos
        cases pos
        exact live_nil)
      (by
        rintro b q r' w w' bs pos moved
        cases pos
        obtain ⟨-, rfl⟩ := letStart_inv moved
        exact ⟨_, 0, _, {r + 1 + (R + 1)}, (add_zero _).symm,
          Futures.single (Or.inr ⟨(), Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩), rfl,
          by intro s' hs; simp at hs; omega, by simp⟩)
      (by
        rintro b q r' pos unfinished w
        cases pos
        exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩)
      (by
        rintro b q r' pos finished
        cases pos
        obtain ⟨-, t, focus⟩ := finished
        cases focus)
  exact sys.answer_outcomes (sys.predicts_answers (Or.inl LetRoot.start))

/-! ### The let law at work: one name used twice -/

/-- The positions of `(Pair $x $x)` after `$x` is bound at `n` to a result determined as `g`. -/
inductive DupBody (S : Set (List ℕ)) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | bound {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (sites : SitesIn S L)
      (sitesT : ∀ x ∈ StoreSupport.support t, x.key.site ∈ S) (determined : Determines L t g) (n : ℕ) :
      DupBody S ⟨L ++ [(xAt n, t)], .eval (.ret (dupAt n)), [], []⟩ {pairOf g g} 1
  | done {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (sites : SitesIn S L)
      (sitesT : ∀ x ∈ StoreSupport.support t, x.key.site ∈ S) (determined : Determines L t g) (n : ℕ) :
      DupBody S ⟨L ++ [(xAt n, t)], .value (dupAt n), [], []⟩ {pairOf g g} 0

theorem live_dupBody {S : Set (List ℕ)} (outside : [11] ∉ S) {L : List (Constraint mkeys [] ())} {t : MData}
    {g : MClosed} (sites : SitesIn S L) (sitesT : ∀ x ∈ StoreSupport.support t, x.key.site ∈ S)
    (determined : Determines L t g) (n : ℕ) : Solvable (L ++ [(xAt n, t)]) :=
  solvable_bind_fresh (fun h => outside (sites _ h)) (fun h => outside (sitesT _ h)) determined.1

noncomputable def dupBodySystem {S : Set (List ℕ)} (outside : [11] ∉ S) :
    PredictionSystem D Q supply (answers (D := D)) where
  Pos := DupBody S
  live := by
    rintro b p r pos
    cases pos with
    | bound sites sitesT determined n => exact live_dupBody outside sites sitesT determined n
    | done sites sitesT determined n => exact live_dupBody outside sites sitesT determined n
  move := by
    rintro b p r w w' bs pos moved
    cases pos with
    | bound sites sitesT determined n =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single (DupBody.done sites sitesT determined n), rfl,
          by simp, by simp⟩
    | done sites sitesT determined n => exact (finished_no_move moved).elim
  progress := by
    rintro b p r pos unfinished w
    cases pos with
    | bound sites sitesT determined n => exact ⟨_, _, .ret _ _ _ _ _⟩
    | done sites sitesT determined n => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro b p r pos finished
    cases pos with
    | bound sites sitesT determined n =>
        obtain ⟨-, t', focus⟩ := finished
        cases focus
    | @done L t g sites sitesT determined n =>
        have pair : Determines (L ++ [(xAt n, t)]) (dupAt n) (ctuple [csym "Pair", g, g]) := by
          refine ⟨live_dupBody outside sites sitesT determined n, fun target σ solved => ?_⟩
          have result : instantiate σ t = Rigid.includeTerm target g :=
            determined.2 target σ ((models_append σ L _).mp solved).1
          have bound : instantiate σ (xAt n) = instantiate σ t := solved (xAt n, t) (by simp)
          show tupleAt [symAt "Pair", instantiate σ (xAt n), instantiate σ (xAt n)] = _
          rw [bound, result]
          rfl
        show {pairOf g g} = {Branch.answer (D := D) _}
        rw [answer_of_determines rfl pair]
        rfl

/-- **`(Pair $x $x)` yields the diagonal of whatever `$x` is bound to.** -/
theorem dupBody_yields {S : Set (List ℕ)} (outside : [11] ∉ S) (vals : List MClosed) :
    BodyYields (Q := Q) (supply := supply) S [11] xP (.ret (tuple [sym "Pair", xP, xP])) vals
      (fun g => {pairOf g g}) 1 :=
  ⟨dupBodySystem outside, fun _ _ _ _ n sites sitesT determined =>
    ⟨1, le_refl 1, DupBody.bound sites sitesT determined n⟩⟩

/-- `dup_outcomes` again, now from the let law. -/
theorem dup_outcomes_by_law (vs : List MClosed) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D Q supply (Config.initial spaces (dupQuery vs)) = {diagBag vs} := by
  rw [diagBag_eq]
  exact let_outcomes_any (bag_yields ∅ vs) (dupBody_yields (by simp) vs) spaces

/-! ## The choice law: exact outcomes add -/

/-- The position of a choice between two queries. -/
inductive ChoiceRoot (c d : Comp mkeys [] () MTy) (G : Multiset (Set MClosed)) (rank : ℕ) :
    Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | start : ChoiceRoot c d G rank ⟨[], .eval (.choice c d), [], []⟩ G rank

/-- **The choice law**: if two queries are exactly predictable as `A` and `B` by prediction systems for
the answers, within rank `R`, then every run of `(superpose c d)` answers exactly `A + B`, for every
program, supply and initial spaces. -/
theorem choice_outcomes_any {c d : Comp mkeys [] () MTy} {A B : Multiset (Set MClosed)} {R : ℕ}
    (left : ∃ (sys : PredictionSystem D Q supply (answers (D := D))) (r : ℕ), r ≤ R ∧ sys.Pos ⟨[], .eval c, [], []⟩ A r)
    (right : ∃ (sys : PredictionSystem D Q supply (answers (D := D))) (r : ℕ), r ≤ R ∧ sys.Pos ⟨[], .eval d, [], []⟩ B r)
    (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D Q supply (Config.initial spaces (.choice c d)) = {A + B} := by
  obtain ⟨sysL, rL, boundL, posL⟩ := left
  obtain ⟨sysR, rR, boundR, posR⟩ := right
  let sys : PredictionSystem D Q supply (answers (D := D)) :=
    PredictionSystem.extend (ι := Bool) (fun i => if i then sysL else sysR) (ChoiceRoot c d (A + B) (R + 1))
      (by
        rintro b q r pos
        cases pos
        exact live_nil)
      (by
        rintro b q r w w' bs pos moved
        cases pos
        obtain ⟨-, rfl⟩ := choice_inv moved
        refine ⟨_, 0, _, {rL, rR}, (add_zero _).symm,
          Futures.pair (Or.inr ⟨true, posL⟩) (Or.inr ⟨false, posR⟩), rfl, ?_, by simp⟩
        intro s hs
        simp at hs
        omega)
      (by
        rintro b q r pos unfinished w
        cases pos
        exact ⟨_, _, .choice _ _ _ _ _ _⟩)
      (by
        rintro b q r pos finished
        cases pos
        obtain ⟨-, t, focus⟩ := finished
        cases focus)
  exact sys.answer_outcomes (sys.predicts_answers (Or.inl ChoiceRoot.start))

end LetLaw

/-! ## Live revision, for every operand and every revision -/

/-- **By need, a revision before the first use is seen in full**: paused when the first use is about to
demand the cell, under any revision of `(color)` whose copies yield `vals` with its names away from the
selector's, every run answers exactly the diagonal of `vals`. -/
theorem need_resume_before {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ shareSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) (k d : ℕ)
    (w : World mkeys [] ()) {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D (Pat body) supply
      ⟨w, ⟨callSIn [] (sym "Share") k, .eval (.force (cellAt k d)), [frameAt k d], pendAt k d⟩ ::ₘ dead⟩ =
        {diagBag vals} := by
  rw [diagBag_eq]
  exact (needSystem outside yields).outcomes_paused (Or.inl (SharePrefix.demanded k d)) w deadAll

/-- **By need, a revision after the cell is filled is not seen**: paused once the cell holds a result
determined as `g`, under any program at all, every run answers exactly `(Pair g g)`. -/
theorem need_resume_after {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ shareSites) {k d : ℕ}
    {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g) (w : World mkeys [] ())
    {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D Q supply ⟨w, ⟨cellStoreT k d L t, .value t, [frameAt k d], []⟩ ::ₘ dead⟩ =
      {{pairOf g g}} :=
  (shareCont outside).outcomes_paused (ShareCont.filled res) w deadAll

/-- **By value, a revision after the value is bound is not seen**: paused once the value is bound to a
result determined as `g`, under any program at all, every run answers exactly `(Pair g g)`. -/
theorem value_resume_after {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ valueSites) {k : ℕ}
    {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : ResultV S k L t g) (n : ℕ)
    (w : World mkeys [] ()) {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D Q supply ⟨w, ⟨vStoreT k L t n, .eval (restV1 k n), [], []⟩ ::ₘ dead⟩ = {{pairOf g g}} :=
  (valueCont outside).outcomes_paused (ValueCont.bound res n) w deadAll

/-! ## A cut across a frontier of several live alternatives -/

/-- **By need, a frontier with one cell filled and another pending**: under any revision of `(color)`
whose copies yield `vals`, a configuration with one alternative whose cell holds a result determined as
`g` and another about to demand its cell answers exactly `(Pair g g)` plus the diagonal of `vals`, on
every run, in whatever world. The revision reaches exactly the alternative whose cell is pending. -/
theorem need_mixed_cut {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ shareSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) {k d : ℕ}
    {L : List (Constraint mkeys [] ())} {t : MData} {g : MClosed} (res : Result S k L t g) (k' d' : ℕ)
    (w : World mkeys [] ()) {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D (Pat body) supply
      ⟨w, ⟨cellStoreT k d L t, .value t, [frameAt k d], []⟩ ::ₘ
        ⟨callSIn [] (sym "Share") k', .eval (.force (cellAt k' d')), [frameAt k' d'], pendAt k' d'⟩ ::ₘ dead⟩ =
        {{pairOf g g} + diagBag vals} := by
  rw [diagBag_eq]
  exact (needSystem outside yields).answer_outcomes ⟨{5, R + 10}, {_, _}, dead, _,
    by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel,
    Futures.pair (Or.inr ⟨(k, d, 0), Or.inr ⟨ShareCont.filled res, by norm_num⟩⟩)
      (Or.inl (SharePrefix.demanded k' d')), zero_add _, deadAll⟩

/-! ### Reaching such a cut -/

/-- The query `(superpose (use Share (color)) (use Share (color)))`: two uses by need. -/
def twoShare : Comp mkeys [] () MTy := .choice (.apply (call "Share")) (.apply (call "Share"))
def startTwo : Config mkeys [] () MTy := Config.initial sp twoShare
def useShareB : Branch mkeys [] () MTy := ⟨[], .eval (.apply (call "Share")), [], []⟩

/-- The first alternative with its cell filled with `g₁`. -/
def filledA (g₁ : MClosed) : Branch mkeys [] () MTy :=
  ⟨cellStoreT 0 1 [] (incl g₁), .value (incl g₁), [frameAt 0 1], []⟩
/-- The second alternative about to demand its cell. -/
def pendingB : Branch mkeys [] () MTy :=
  ⟨callSIn [] (sym "Share") 3, .eval (.force (cellAt 3 4)), [frameAt 3 4], pendAt 3 4⟩

/-- The alternatives a call `(use Share (color))` at scope `k` kills. -/
def deadShareAt (body : Comp mkeys [] () MTy) (k : ℕ) : Multiset (Branch mkeys [] () MTy) :=
  cb k [] (useOf (sym "Share")) [] [] (colorAt body) ::ₘ cb k [] (useOf (sym "Share")) [] [] freshE ::ₘ
    cb k [] (useOf (sym "Share")) [] [] valueE ::ₘ 0

theorem stepOne {Q : Program mkeys [] () MTy} {w w' : World mkeys [] ()} {b b' : Branch mkeys [] () MTy}
    {rest : Multiset (Branch mkeys [] () MTy)} (live : Solvable b.store) (moved : Move D Q supply w b w' {b'}) :
    Step D Q supply ⟨w, b ::ₘ rest⟩ ⟨w', b' ::ₘ rest⟩ :=
  Step.of_eq rfl (by rw [Multiset.singleton_add]) live moved

theorem stepMany {Q : Program mkeys [] () MTy} {w w' : World mkeys [] ()} {b b' : Branch mkeys [] () MTy}
    {dead' rest : Multiset (Branch mkeys [] () MTy)} (live : Solvable b.store)
    (moved : Move D Q supply w b w' (b' ::ₘ dead')) : Step D Q supply ⟨w, b ::ₘ rest⟩ ⟨w', b' ::ₘ (dead' + rest)⟩ :=
  Step.of_eq rfl (by rw [Multiset.cons_add]) live moved

/-- A use by need called at scope `k` enters the sharing selector. -/
theorem enter_share (body : Comp mkeys [] () MTy) (k h : ℕ) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    Move D (Pat body) supply ⟨k, h, spaces⟩ useShareB ⟨k + 1, h, spaces⟩
      (cb k [] (useOf (sym "Share")) [] [] shareE ::ₘ deadShareAt body k) := by
  have moved := Move.apply (D := D) (P := Pat body) (supply := supply) ⟨k, h, spaces⟩ [] (call "Share") [] []
    ⟨shareE, by simp [Pat], live_callSIn .written k⟩
  rw [bagAt_shareOf] at moved
  exact moved

/-- **The first use, alone, fills its cell with `g₁`**, beside any other alternatives. -/
theorem first_use_fills (g₁ : MClosed) (rest : Multiset (Branch mkeys [] () MTy)) :
    Runs D (Pat (bagBody [g₁])) supply ⟨⟨0, 0, sp⟩, useShareB ::ₘ rest⟩
      ⟨⟨3, 0, sp⟩, filledA g₁ ::ₘ (deadColorAt 2 (callSIn [] (sym "Share") 0) (memoAt 0 1) +
        (deadShareAt (bagBody [g₁]) 0 + rest))⟩ := by
  obtain ⟨θ, principal⟩ := principal_callIn (site := [101]) (by decide) ModeArg.written 0
  have code : instantiate θ (codeSAt 0) = color :=
    code_of_call (mode := "Share") (sc := [0]) (site := [101])
      (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
  have ran := Move.run (D := D) (P := Pat (bagBody [g₁])) (supply := supply) ⟨2, 0, sp⟩ (callSIn [] (sym "Share") 0)
    (codeSAt 0) (memoAt 0 1) [] θ principal
  rw [code] at ran
  have called := Move.apply (D := D) (P := Pat (bagBody [g₁])) (supply := supply) ⟨2, 0, sp⟩
    (callSIn [] (sym "Share") 0) color (memoAt 0 1) [] ⟨colorAt (bagBody [g₁]), by simp [Pat], live_colorStoreS .written 0⟩
  rw [bagAt_color, cb_colorAt_bag] at called
  refine .head (stepMany live_nil (enter_share (bagBody [g₁]) 0 0 sp)) ?_
  refine .head (stepOne (live_callSIn .written 0) (.delay _ _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_callSIn .written 0) (.letStart _ _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_callSIn .written 0) (.forcePending _ _ _ (cellAt 0 1) _ _ [] [] fun _ _ _ => rfl)) ?_
  refine .head (stepOne (live_callSIn .written 0) ran) ?_
  refine .head (stepMany (live_callSIn .written 0) called) ?_
  refine .head (stepOne (live_colorStoreS .written 0) (.ret _ _ _ _ _)) ?_
  exact .single (stepOne (live_colorStoreS .written 0) (.memo _ _ _ _ _ _))

/-- **The second use, alone, comes to demand its cell**, beside any other alternatives. -/
theorem second_use_pends (body : Comp mkeys [] () MTy) (rest : Multiset (Branch mkeys [] () MTy)) :
    Runs D (Pat body) supply ⟨⟨3, 0, sp⟩, useShareB ::ₘ rest⟩ ⟨⟨5, 0, sp⟩, pendingB ::ₘ (deadShareAt body 3 + rest)⟩ := by
  refine .head (stepMany live_nil (enter_share body 3 0 sp)) ?_
  refine .head (stepOne (live_callSIn .written 3) (.delay _ _ _ _ _ _ _ _)) ?_
  exact .single (stepOne (live_callSIn .written 3) (.letStart _ _ _ _ _ _ _ _))

/-- The dead alternatives at the cut. -/
def deadCut (g₁ : MClosed) : Multiset (Branch mkeys [] () MTy) :=
  deadShareAt (bagBody [g₁]) 3 + deadColorAt 2 (callSIn [] (sym "Share") 0) (memoAt 0 1) +
    deadShareAt (bagBody [g₁]) 0

theorem deadShareAt_dead (body : Comp mkeys [] () MTy) (k : ℕ) : ∀ b ∈ deadShareAt body k, ¬ Solvable b.store :=
  deadShareCallIn (body := body) .written k

theorem deadCut_dead (g₁ : MClosed) : ∀ b ∈ deadCut g₁, ¬ Solvable b.store := by
  intro b member
  simp only [deadCut, Multiset.mem_add] at member
  rcases member with (h | h) | h
  · exact deadShareAt_dead _ _ b h
  · exact deadColorF_dead _ _ _ b h
  · exact deadShareAt_dead _ _ b h

/-- **The cut is reached**: under `(color)` defined as `g₁`, a run of the two uses by need fills the
first use's cell with `g₁` while the second is about to demand its cell. -/
theorem mixed_cut_reached (g₁ : MClosed) :
    Runs D (Pat (bagBody [g₁])) supply startTwo ⟨⟨5, 0, sp⟩, filledA g₁ ::ₘ pendingB ::ₘ deadCut g₁⟩ := by
  have split : Step D (Pat (bagBody [g₁])) supply startTwo ⟨⟨0, 0, sp⟩, useShareB ::ₘ ({useShareB} + 0)⟩ :=
    stepMany live_nil (.choice _ _ _ _ _ _)
  have first := first_use_fills (supply := supply) g₁ ({useShareB} + 0)
  have second := second_use_pends (supply := supply) (bagBody [g₁])
    (filledA g₁ ::ₘ (deadColorAt 2 (callSIn [] (sym "Share") 0) (memoAt 0 1) + deadShareAt (bagBody [g₁]) 0))
  have reorder : (⟨⟨3, 0, sp⟩, filledA g₁ ::ₘ (deadColorAt 2 (callSIn [] (sym "Share") 0) (memoAt 0 1) +
      (deadShareAt (bagBody [g₁]) 0 + ({useShareB} + 0)))⟩ : Config mkeys [] () MTy) =
      ⟨⟨3, 0, sp⟩, useShareB ::ₘ (filledA g₁ ::ₘ (deadColorAt 2 (callSIn [] (sym "Share") 0) (memoAt 0 1) +
        deadShareAt (bagBody [g₁]) 0))⟩ := by
    congr 1
    simp only [← Multiset.singleton_add, add_zero]
    abel
  have final : (⟨⟨5, 0, sp⟩, pendingB ::ₘ (deadShareAt (bagBody [g₁]) 3 +
      filledA g₁ ::ₘ (deadColorAt 2 (callSIn [] (sym "Share") 0) (memoAt 0 1) + deadShareAt (bagBody [g₁]) 0))⟩ :
      Config mkeys [] () MTy) = ⟨⟨5, 0, sp⟩, filledA g₁ ::ₘ pendingB ::ₘ deadCut g₁⟩ := by
    congr 1
    simp only [deadCut, ← Multiset.singleton_add]
    abel
  rw [← final]
  refine Relation.ReflTransGen.head split (first.trans ?_)
  rw [reorder]
  exact second

/-- **Pausing at the reached cut and revising `(color)`**: from the cut reached under `(color)` defined
as `g₁`, revised to any operand whose copies yield `vals` with names away from the selector's, every
run answers exactly `(Pair g₁ g₁)` plus the diagonal of `vals`: the filled use keeps `g₁`, the pending
one sees the revision. -/
theorem mixed_cut_revised (g₁ : MClosed) {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ shareSites)
    {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R) :
    Runs D (Pat (bagBody [g₁])) supply startTwo ⟨⟨5, 0, sp⟩, filledA g₁ ::ₘ pendingB ::ₘ deadCut g₁⟩ ∧
      SharedWorld.Outcomes D (Pat body) supply ⟨⟨5, 0, sp⟩, filledA g₁ ::ₘ pendingB ::ₘ deadCut g₁⟩ =
        {{pairOf g₁ g₁} + diagBag vals} := by
  refine ⟨mixed_cut_reached g₁, need_mixed_cut outside yields (k := 0) (d := 1) (L := []) (t := incl g₁) ?_ 3 4 _
    (deadCut_dead g₁)⟩
  refine ⟨by intro x hx; simp [storeSupport] at hx, ?_, ?_⟩
  · intro x hx
    change x ∈ StoreSupport.support (Rigid.includeTerm (fam mkeys) g₁) at hx
    rw [support_incl] at hx
    simp at hx
  · rw [List.append_nil]
    exact determines_incl (live_colorStoreS .written 0) g₁

/-! ## Yielding is closed under let -/

section Closure

/-- **An operand yields `vals` from stores satisfying `Pre`**, for open continuations: started in any
live store satisfying `Pre` whose names lie outside `Sin`, below any continuation `sfx` whose target
takes each result determined as a value `g` of `vals` (after constraints, and with a result, whose
names lie at `Sout`) at a position predicting `f g`, the operand is an open hand-off predicting the sum
of `f` over `vals`, within rank `R`. -/
def YieldsFrom (Pre : List (Constraint mkeys [] ()) → Prop) (Sin Sout : Set (List ℕ)) (c : Comp mkeys [] () MTy)
    (vals : List MClosed) (R : ℕ) : Prop :=
  ∀ (target : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop) (sfx : List (Frame mkeys [] () MTy))
    (B : ℕ) (f : MClosed → Multiset (Set MClosed)) (K : List (Constraint mkeys [] ()))
    (ps : List (MData × Comp mkeys [] () MTy)),
    Pre K → Solvable K → (∀ x ∈ storeSupport K, x.key.site ∉ Sin) →
    (∀ g ∈ vals, ∀ (L : List (Constraint mkeys [] ())) (t : MData), SitesIn Sout L →
      (∀ x ∈ StoreSupport.support t, x.key.site ∈ Sout) → Determines (K ++ L) t g →
      ∃ rc ≤ B, target (plug sfx ⟨K ++ L, .value t, [], ps⟩) (f g) rc) →
    ∃ (h : OpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨K, .eval c, [], ps⟩ (vals.map f).sum r

/-- Yielding for open continuations gives yielding. -/
theorem YieldsFrom.yields {S : Set (List ℕ)} {c : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : YieldsFrom (Q := Q) (supply := supply) (fun _ => True) S S c vals R) :
    Yields (Q := Q) (supply := supply) S c vals R :=
  fun cont sfx B f K ps live outside entry =>
    let ⟨h, r, bounded, pos⟩ := yields cont.Pos sfx B f K ps trivial live outside entry
    ⟨h.close, r, bounded, pos⟩

/-- A stronger precondition keeps yielding. -/
theorem YieldsFrom.weaken {Pre Pre' : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)}
    {c : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ} (stronger : ∀ K, Pre' K → Pre K)
    (yields : YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals R) :
    YieldsFrom (Q := Q) (supply := supply) Pre' Sin Sout c vals R :=
  fun target sfx B f K ps pre live outside entry => yields target sfx B f K ps (stronger K pre) live outside entry

/-- **A returned name yields its value**: `(ret t)`, from a store determining `t` as `g`. -/
theorem ret_yields (Sin : Set (List ℕ)) {Sout : Set (List ℕ)} {t : MData} (sitesT : ∀ x ∈ StoreSupport.support t, x.key.site ∈ Sout)
    (g : MClosed) :
    YieldsFrom (Q := Q) (supply := supply) (fun K => Determines K t g) Sin Sout (.ret t) [g] 1 := by
  intro target sfx B f K ps determined live _ entry
  obtain ⟨rc, le, reached⟩ := entry g (List.mem_singleton_self g) [] t (by intro x hx; simp [storeSupport] at hx)
    sitesT (by rw [List.append_nil]; exact determined)
  rw [List.append_nil] at reached
  refine ⟨{
    Pos := fun b p r => (b = ⟨K, .eval (.ret t), [], ps⟩ ∧ p = f g ∧ r = 1) ∨ (b = ⟨K, .value t, [], ps⟩ ∧ p = f g ∧ r = 0)
    live := by
      rintro b p r (⟨rfl, -, -⟩ | ⟨rfl, -, -⟩) <;> exact live
    move := by
      rintro b p r w w' bs (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) moved
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single (Or.inr ⟨rfl, rfl, rfl⟩), rfl, by simp, by simp⟩
      · exact (finished_no_move moved).elim
    progress := by
      rintro b p r (⟨rfl, -, -⟩ | ⟨rfl, -, -⟩) unfinished w
      · exact ⟨_, _, .ret _ _ _ _ _⟩
      · exact absurd ⟨rfl, _, rfl⟩ unfinished
    handoff := by
      rintro b p r (⟨rfl, -, -⟩ | ⟨rfl, rfl, -⟩) finished
      · obtain ⟨-, t', focus⟩ := finished
        cases focus
      · exact ⟨rc, le, reached⟩ }, 1, le_refl 1, Or.inl ⟨rfl, by simp, rfl⟩⟩

/-- Opening a site prefixes the scope to its first-order names. -/
theorem open_self (s sc : List ℕ) (n : ℕ) : instantiate (openAt mkeys s n) (foD sc s 0) = foD (n :: sc) s 0 := by
  rw [instantiate_foD]
  show generator (fam mkeys) ⟨if s = s then n :: sc else sc, _⟩ = _
  rw [ite_eq_left (rfl : s = s)]
  rfl

theorem sum_flatMap (vals₁ : List MClosed) (vals₂ : MClosed → List MClosed) (f : MClosed → Multiset (Set MClosed)) :
    ((vals₁.flatMap vals₂).map f).sum = (vals₁.map fun g₁ => ((vals₂ g₁).map f).sum).sum := by
  induction vals₁ with
  | nil => rfl
  | cons g rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **Yielding is closed under let, carrying a precondition into the body.** If the operand yields
`vals₁` at its sites `Sc`, and the body, started from any store satisfying `Post` that binds the pattern
(a name at the site `s`, opened at any scope) to a result determined as `g₁`, yields `vals₂ g₁` with its
own names at the sites `Sk` and its results' names at `So` (they may mention the bound name, or names
bound outside the let), then the let yields the concatenation. `Post` must follow from `Pre` on every
extension of the store. -/
theorem yields_let_carrying {Pre Post : List (Constraint mkeys [] ()) → Prop} {Sc Sk So : Set (List ℕ)}
    {s sc : List ℕ} {c k : Comp mkeys [] () MTy} {vals₁ : List MClosed} {vals₂ : MClosed → List MClosed}
    {Rc Rk : ℕ} (disjoint : ∀ x ∈ Sc, x ∉ Sk) (notC : s ∉ Sc) (notK : s ∉ Sk)
    (carry : ∀ K L, Pre K → Solvable (K ++ L) → Post (K ++ L))
    (operand : YieldsFrom (Q := Q) (supply := supply) Pre Sc Sc c vals₁ Rc)
    (body : ∀ g₁ ∈ vals₁, ∀ n, YieldsFrom (Q := Q) (supply := supply)
      (fun K => Post K ∧ Determines K (foD (n :: sc) s 0) g₁) Sk So (k.inst (openAt mkeys s n)) (vals₂ g₁) Rk) :
    YieldsFrom (Q := Q) (supply := supply) Pre (Sc ∪ {s} ∪ Sk) (Sc ∪ {s} ∪ So)
      (.let_ s (foD sc s 0) c k) (vals₁.flatMap vals₂) (Rc + Rk + 3) := by
  intro target sfx B f K ps pre live outside entry
  let frame : Frame mkeys [] () MTy := .bindTo s (foD sc s 0) k
  let f₁ : MClosed → Multiset (Set MClosed) := fun g₁ => ((vals₂ g₁).map f).sum
  -- an operand result, and the store after binding it at scope `n`
  let Idx := {x : MClosed × List (Constraint mkeys [] ()) × MData × ℕ //
    x.1 ∈ vals₁ ∧ SitesIn Sc x.2.1 ∧ (∀ y ∈ StoreSupport.support x.2.2.1, y.key.site ∈ Sc) ∧
      Determines (K ++ x.2.1) x.2.2.1 x.1}
  have fresh : ∀ (L₁ : List (Constraint mkeys [] ())) (t₁ : MData), SitesIn Sc L₁ →
      (∀ y ∈ StoreSupport.support t₁, y.key.site ∈ Sc) → ∀ n : ℕ,
      fo (n :: sc) s 0 ∉ storeSupport (K ++ L₁) ∧ fo (n :: sc) s 0 ∉ StoreSupport.support t₁ := by
    intro L₁ t₁ sitesL sitesT n
    refine ⟨?_, fun h => notC (sitesT _ h)⟩
    rw [storeSupport_append]
    rintro (h | h)
    · exact outside _ h (Or.inl (Or.inr rfl))
    · exact notC (sitesL _ h)
  have bodyExists : ∀ i : Idx, ∃ (h : OpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B)
      (r : ℕ), r ≤ Rk ∧ h.Pos ⟨(K ++ i.1.2.1) ++ [(foD (i.1.2.2.2 :: sc) s 0, i.1.2.2.1)],
        .eval (k.inst (openAt mkeys s i.1.2.2.2)), [], ps⟩ (f₁ i.1.1) r := by
    rintro ⟨⟨g₁, L₁, t₁, n⟩, member, sitesL, sitesT, determined⟩
    obtain ⟨freshK, freshT⟩ := fresh L₁ t₁ sitesL sitesT n
    have live' := solvable_bind_fresh freshK freshT determined.1
    refine body g₁ member n target sfx B f _ ps
      ⟨by rw [List.append_assoc]; exact carry K _ pre (by rw [← List.append_assoc]; exact live'),
        live', fun target' σ solved => ?_⟩ live' ?_ ?_
    · have bound : instantiate σ (foD (n :: sc) s 0) = instantiate σ t₁ :=
        solved (foD (n :: sc) s 0, t₁) (by simp)
      rw [bound]
      exact determined.2 target' σ ((models_append σ _ _).mp solved).1
    · intro y hy
      rw [storeSupport_append, storeSupport_append, storeSupport_singleton, support_foD] at hy
      rcases hy with (hy | hy) | hy | hy
      · exact fun inK => outside _ hy (Or.inr inK)
      · exact disjoint _ (sitesL _ hy)
      · rw [Set.mem_singleton_iff.mp hy]
        exact notK
      · exact disjoint _ (sitesT _ hy)
    · intro g₂ member₂ L₂ t₂ sitesL₂ sitesT₂ determined₂
      have whole : K ++ (L₁ ++ [(foD (n :: sc) s 0, t₁)] ++ L₂) = (K ++ L₁ ++ [(foD (n :: sc) s 0, t₁)]) ++ L₂ := by
        simp [List.append_assoc]
      have sitesL' : SitesIn (Sc ∪ {s} ∪ So) (L₁ ++ [(foD (n :: sc) s 0, t₁)] ++ L₂) := by
        intro y hy
        rw [storeSupport_append, storeSupport_append, storeSupport_singleton, support_foD] at hy
        rcases hy with (hy | hy | hy) | hy
        · exact Or.inl (Or.inl (sitesL _ hy))
        · rw [Set.mem_singleton_iff.mp hy]
          exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl (sitesT _ hy))
        · exact Or.inr (sitesL₂ _ hy)
      have sitesT' : ∀ y ∈ StoreSupport.support t₂, y.key.site ∈ Sc ∪ {s} ∪ So :=
        fun y hy => Or.inr (sitesT₂ _ hy)
      obtain ⟨rc, le, reached⟩ := entry g₂ (List.mem_flatMap.mpr ⟨g₁, member, member₂⟩)
        (L₁ ++ [(foD (n :: sc) s 0, t₁)] ++ L₂) t₂ sitesL' sitesT' (by rw [whole]; exact determined₂)
      rw [whole] at reached
      exact ⟨rc, le, reached⟩
  choose bodySys bodyRank bodyBound bodyRoot using bodyExists
  -- the binding of an operand result
  let MidPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop := fun b p r =>
    ∃ i : Idx, b = ⟨K ++ i.1.2.1, .value i.1.2.2.1, [frame], ps⟩ ∧ p = f₁ i.1.1 ∧ r = Rk + 1
  let mid : OpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B :=
    OpenHandoff.extend (ι := Idx) bodySys MidPos
      (by
        rintro b p r ⟨i, rfl, -, -⟩
        exact i.2.2.2.2.1)
      (by
        rintro b p r w w' bs ⟨⟨⟨g₁, L₁, t₁, n⟩, facts⟩, rfl, rfl, rfl⟩ moved
        obtain ⟨-, rfl⟩ := letBind_inv moved
        have opened := open_self s sc w.scope
        refine ⟨_, 0, _, {bodyRank ⟨⟨g₁, L₁, t₁, w.scope⟩, facts⟩}, (add_zero _).symm, ?_, rfl, ?_, by simp⟩
        · rw [opened]
          exact Futures.single (Or.inr ⟨⟨⟨g₁, L₁, t₁, w.scope⟩, facts⟩, bodyRoot _⟩)
        · intro r' hr
          simp at hr
          have := bodyBound ⟨⟨g₁, L₁, t₁, w.scope⟩, facts⟩
          omega)
      (by
        rintro b p r ⟨i, rfl, -, -⟩ w
        exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩)
      (by
        rintro b p r ⟨i, rfl, -, -⟩ finished
        exact List.cons_ne_nil _ _ finished.1)
  -- the operand, handing its results to the binding
  obtain ⟨hc, rc, boundC, rootC⟩ := operand mid.Pos [frame] (Rk + 1) f₁ K ps pre live
    (fun x hx inS => outside x hx (Or.inl (Or.inl inS)))
    fun g₁ member L₁ t₁ sitesL sitesT determined =>
      ⟨Rk + 1, le_refl _, Or.inl ⟨⟨⟨g₁, L₁, t₁, 0⟩, member, sitesL, sitesT, determined⟩, rfl, rfl, rfl⟩⟩
  let composite := mid.then hc
  -- the let itself
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop := fun b p r =>
    b = ⟨K, .eval (.let_ s (foD sc s 0) c k), [], ps⟩ ∧ p = ((vals₁.flatMap vals₂).map f).sum ∧ r = Rc + Rk + 3
  let root : OpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B :=
    OpenHandoff.extend (ι := Unit) (fun _ => composite) RootPos
      (by
        rintro b p r ⟨rfl, -, -⟩
        exact live)
      (by
        rintro b p r w w' bs ⟨rfl, rfl, rfl⟩ moved
        obtain ⟨-, rfl⟩ := letStart_inv moved
        refine ⟨_, 0, _, {rc + 1 + (Rk + 1)}, (add_zero _).symm,
          Futures.single (Or.inr ⟨(), Or.inl ⟨_, rc, rfl, rootC, eval_unfinished, rfl⟩⟩), ?_, ?_, by simp⟩
        · show 0 + _ = 0 + _
          rw [sum_flatMap]
        · intro r' hr
          simp at hr
          omega)
      (by
        rintro b p r ⟨rfl, -, -⟩ w
        exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩)
      (by
        rintro b p r ⟨rfl, -, -⟩ finished
        obtain ⟨-, t, focus⟩ := finished
        cases focus)
  exact ⟨root, Rc + Rk + 3, le_refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- **Yielding is closed under let.** If the operand yields `vals₁` at its sites `Sc`, and the body,
started from any store binding its pattern (a name at the site `s`, opened at any scope) to a result
determined as `g₁`, yields `vals₂ g₁` at its sites `Sk` (its results may mention the bound name), then
the let yields the concatenation at the sites `Sc ∪ {s} ∪ Sk`. -/
theorem yields_let {Pre : List (Constraint mkeys [] ()) → Prop} {Sc Sk : Set (List ℕ)} {s sc : List ℕ}
    {c k : Comp mkeys [] () MTy} {vals₁ : List MClosed} {vals₂ : MClosed → List MClosed} {Rc Rk : ℕ}
    (disjoint : ∀ x ∈ Sc, x ∉ Sk) (notC : s ∉ Sc) (notK : s ∉ Sk)
    (operand : YieldsFrom (Q := Q) (supply := supply) Pre Sc Sc c vals₁ Rc)
    (body : ∀ g₁ ∈ vals₁, ∀ n, YieldsFrom (Q := Q) (supply := supply)
      (fun K => Determines K (foD (n :: sc) s 0) g₁) Sk (Sk ∪ {s}) (k.inst (openAt mkeys s n)) (vals₂ g₁) Rk) :
    YieldsFrom (Q := Q) (supply := supply) Pre (Sc ∪ {s} ∪ Sk) (Sc ∪ {s} ∪ Sk)
      (.let_ s (foD sc s 0) c k) (vals₁.flatMap vals₂) (Rc + Rk + 3) := by
  have general := yields_let_carrying (Q := Q) (supply := supply) (Post := fun _ => True) (So := Sk ∪ {s})
    disjoint notC notK (fun _ _ _ _ => trivial) operand
    fun g₁ member n => (body g₁ member n).weaken fun _ pre => pre.2
  have sites : (Sc ∪ {s} ∪ (Sk ∪ {s}) : Set (List ℕ)) = Sc ∪ {s} ∪ Sk := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
  rw [sites] at general
  exact general

/-- **Yielding is closed under choice**: a choice between two operands yielding `vals₁` and `vals₂`
yields their concatenation. -/
theorem yields_choice {Pre : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)}
    {c d : Comp mkeys [] () MTy} {vals₁ vals₂ : List MClosed} {R₁ R₂ : ℕ}
    (left : YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals₁ R₁)
    (right : YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout d vals₂ R₂) :
    YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout (.choice c d) (vals₁ ++ vals₂) (R₁ + R₂ + 1) := by
  intro target sfx B f K ps pre live outside entry
  obtain ⟨h₁, r₁, bound₁, root₁⟩ := left target sfx B f K ps pre live outside
    fun g member => entry g (List.mem_append_left _ member)
  obtain ⟨h₂, r₂, bound₂, root₂⟩ := right target sfx B f K ps pre live outside
    fun g member => entry g (List.mem_append_right _ member)
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop := fun b p r =>
    b = ⟨K, .eval (.choice c d), [], ps⟩ ∧ p = ((vals₁ ++ vals₂).map f).sum ∧ r = R₁ + R₂ + 1
  refine ⟨OpenHandoff.extend (ι := Bool) (fun i => if i then h₁ else h₂) RootPos
    (by
      rintro b p r ⟨rfl, -, -⟩
      exact live)
    (by
      rintro b p r w w' bs ⟨rfl, rfl, rfl⟩ moved
      obtain ⟨-, rfl⟩ := choice_inv moved
      refine ⟨_, 0, _, {r₁, r₂}, (add_zero _).symm,
        Futures.pair (Or.inr ⟨true, root₁⟩) (Or.inr ⟨false, root₂⟩), ?_, ?_, by simp⟩
      · show 0 + _ = 0 + _
        rw [List.map_append, List.sum_append]
      · intro s hs
        simp at hs
        omega)
    (by
      rintro b p r ⟨rfl, -, -⟩ w
      exact ⟨_, _, .choice _ _ _ _ _ _⟩)
    (by
      rintro b p r ⟨rfl, -, -⟩ finished
      obtain ⟨-, t, focus⟩ := finished
      cases focus), R₁ + R₂ + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- **Failure yields nothing.** -/
theorem fail_yields (Pre : List (Constraint mkeys [] ()) → Prop) (Sin Sout : Set (List ℕ)) :
    YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout .fail [] 0 := by
  intro target sfx B f K ps _ live _ _
  refine ⟨{
    Pos := fun b p r => b = ⟨K, .eval .fail, [], ps⟩ ∧ p = 0 ∧ r = 0
    live := by
      rintro b p r ⟨rfl, -, -⟩
      exact live
    move := by
      rintro b p r w w' bs ⟨rfl, rfl, rfl⟩ moved
      obtain ⟨rfl, rfl⟩ := fail_inv moved
      exact ⟨0, 0, 0, 0, (add_zero _).symm, Futures.zero, rfl, by simp, by simp⟩
    progress := by
      rintro b p r ⟨rfl, -, -⟩ unfinished w
      exact ⟨_, _, .fail _ _ _ _⟩
    handoff := by
      rintro b p r ⟨rfl, -, -⟩ finished
      obtain ⟨-, t, focus⟩ := finished
      cases focus }, 0, le_refl 0, ⟨rfl, by simp, rfl⟩⟩

/-- **Yielding is closed under writing**: writing a row into a space at a closed address before an
operand yields what the operand yields. -/
theorem yields_add {Pre : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)} {a : MClosed} {t : MData}
    {c : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (operand : YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals R) :
    YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout (.add (Rigid.includeTerm (fam mkeys) a) t c) vals (R + 1) := by
  intro target sfx B f K ps pre live outside entry
  obtain ⟨h, r, bounded, root⟩ := operand target sfx B f K ps pre live outside entry
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop := fun b p r =>
    b = ⟨K, .eval (.add (Rigid.includeTerm (fam mkeys) a) t c), [], ps⟩ ∧ p = (vals.map f).sum ∧ r = R + 1
  refine ⟨OpenHandoff.extend (ι := Unit) (fun _ => h) RootPos
    (by
      rintro b p r ⟨rfl, -, -⟩
      exact live)
    (by
      rintro b p r w w' bs ⟨rfl, rfl, rfl⟩ moved
      obtain ⟨_, -, rfl, rfl⟩ := add_inv moved
      exact ⟨_, 0, _, {r}, (add_zero _).symm, Futures.single (Or.inr ⟨(), root⟩), rfl,
        by intro s hs; simp at hs; omega, by simp⟩)
    (by
      rintro b p r ⟨rfl, -, -⟩ w
      exact ⟨_, _, .add _ _ _ _ _ _ _ _ ⟨live, fun _ σ _ => Rigid.instantiate_include σ a⟩⟩)
    (by
      rintro b p r ⟨rfl, -, -⟩ finished
      obtain ⟨-, t', focus⟩ := finished
      cases focus), R + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- **A bag yields its values** for open continuations, from any store. -/
theorem bag_yieldsFrom (Pre : List (Constraint mkeys [] ()) → Prop) (Sin Sout : Set (List ℕ)) (vs : List MClosed) :
    YieldsFrom (Q := Q) (supply := supply) Pre Sin Sout (bagBody vs) vs (2 * vs.length) := by
  intro target sfx B f K ps _ live _ entry
  refine ⟨bagOpen vs f K ps live fun g member => ?_, 2 * vs.length, le_refl _, BagPos.running vs fun _ h => h⟩
  have reached := entry g member [] (incl g) (by intro x hx; simp [storeSupport] at hx)
    (by
      intro x hx
      change x ∈ StoreSupport.support (Rigid.includeTerm (fam mkeys) g) at hx
      rw [support_incl] at hx
      simp at hx)
    (by rw [List.append_nil]; exact determines_incl live g)
  rw [List.append_nil] at reached
  exact reached

/-- **The operand with its own binding yields the bag's values**, by the closure under let: a bag, then
the bound name returned. -/
theorem letOperand_yields (vs : List MClosed) (c : ℕ) :
    Yields (Q := Q) (supply := supply) {[13]} ((letOperand vs).inst (copyAt mkeys c)) vs (2 * vs.length + 4) := by
  rw [letOperand_copy]
  have closed := yields_let (Q := Q) (supply := supply) (Sc := ∅) (Sk := ∅) (s := [13]) (sc := [c])
    (c := bagBody vs) (k := .ret (zAt c)) (vals₁ := vs) (vals₂ := fun g => [g])
    (by simp) (by simp) (by simp) (bag_yieldsFrom (fun _ => True) ∅ ∅ vs)
    fun g _ n => ret_yields (Q := Q) (supply := supply) ∅ (t := foD [n, c] [13] 0)
      (by
        intro x hx
        rw [support_foD] at hx
        rw [Set.mem_singleton_iff.mp hx]
        exact Or.inr rfl) g
  rw [List.flatMap_singleton', show (∅ ∪ {[13]} ∪ ∅ : Set (List ℕ)) = {[13]} by simp] at closed
  exact closed.yields

/-- **An operand with its own binding, used by need, answers exactly the diagonal**: every run of
`(use Share (color))` with `(color)` defined as `(let $z (superpose vs) $z)` answers `(Pair g g)` once
for each value of the bag. -/
theorem need_letOperand (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (letOperand vs)) supply (start "Share") = {diagBag vs} :=
  need_outcomes (S := {[13]}) (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; simp [shareSites])
    fun c => letOperand_yields vs c

/-- The operand with its own binding, used by value, answers exactly the diagonal. -/
theorem value_letOperand (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (letOperand vs)) supply (start "Value") = {diagBag vs} :=
  value_outcomes_any (S := {[13]}) (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; simp [valueSites])
    fun c => letOperand_yields vs c

/-! ### An operand assembled by the closures alone -/

def wP : MData := foD [] [14] 0
def wAt (c : ℕ) : MData := foD [c] [14] 0

/-- **The operand** `(let $w (superpose vs) (superpose $w a))`: each value of the bag, then `a`. -/
def mixOperand (vs : List MClosed) (a : MClosed) : Comp mkeys [] () MTy :=
  .let_ [14] wP (bagBody vs) (.choice (.ret wP) (bagBody [a]))

theorem mixOperand_copy (vs : List MClosed) (a : MClosed) (c : ℕ) :
    (mixOperand vs a).inst (copyAt mkeys c) = .let_ [14] (wAt c) (bagBody vs) (.choice (.ret (wAt c)) (bagBody [a])) := by
  show Comp.let_ [14] (instantiate (copyAt mkeys c) wP) ((bagBody vs).inst (copyAt mkeys c))
    (Comp.choice ((Comp.ret wP).inst (copyAt mkeys c)) ((bagBody [a]).inst (copyAt mkeys c))) = _
  rw [bagBody_inst, bagBody_inst]
  rfl

theorem mixBody_open (a : MClosed) (c n : ℕ) :
    (Comp.choice (.ret (wAt c)) (bagBody [a])).inst (openAt mkeys [14] n) =
      .choice (.ret (foD (n :: [c]) [14] 0)) (bagBody [a]) := by
  show Comp.choice ((Comp.ret (wAt c)).inst (openAt mkeys [14] n)) ((bagBody [a]).inst (openAt mkeys [14] n)) = _
  rw [bagBody_inst]
  rfl

/-- **The operand yields each value of the bag followed by `a`**, by the closures under let and
choice. -/
theorem mixOperand_yields (vs : List MClosed) (a : MClosed) (c : ℕ) :
    Yields (Q := Q) (supply := supply) {[14]} ((mixOperand vs a).inst (copyAt mkeys c))
      (vs.flatMap fun g => [g, a]) (2 * vs.length + (1 + 2 + 1) + 3) := by
  rw [mixOperand_copy]
  have closed := yields_let (Q := Q) (supply := supply) (Sc := ∅) (Sk := ∅) (s := [14]) (sc := [c])
    (c := bagBody vs) (k := .choice (.ret (wAt c)) (bagBody [a])) (vals₁ := vs) (vals₂ := fun g => [g, a])
    (Rk := 1 + 2 + 1) (by simp) (by simp) (by simp) (bag_yieldsFrom (fun _ => True) ∅ ∅ vs)
    fun g _ n => by
      rw [mixBody_open]
      exact yields_choice (vals₁ := [g]) (vals₂ := [a])
        (ret_yields (Q := Q) (supply := supply) ∅ (t := foD [n, c] [14] 0)
          (by
            intro x hx
            rw [support_foD] at hx
            rw [Set.mem_singleton_iff.mp hx]
            exact Or.inr rfl) g)
        (bag_yieldsFrom _ ∅ (∅ ∪ {[14]}) [a])
  rw [show (∅ ∪ {[14]} ∪ ∅ : Set (List ℕ)) = {[14]} by simp] at closed
  exact closed.yields

/-- **By need, the assembled operand answers exactly the diagonal of its values**: `(Pair g g)` and
`(Pair a a)` once for each value `g` of the bag. -/
theorem need_mixOperand (vs : List MClosed) (a : MClosed) :
    SharedWorld.Outcomes D (Pat (mixOperand vs a)) supply (start "Share") = {diagBag (vs.flatMap fun g => [g, a])} :=
  need_outcomes (S := {[14]}) (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; simp [shareSites])
    fun c => mixOperand_yields vs a c

end Closure

end Need

/-! ## By name, for every operand without names: the product of its values -/

section Name

/-- The store of the resampling selector called at scope `c`, after it first calls `(color)`. -/
abbrev headF (c : ℕ) : List (Constraint mkeys [] ()) := colorStoreF [] (sym "Fresh") c

theorem headF_support (c : ℕ) : ∀ x ∈ storeSupport (headF c), x = fo [c] [102] 0 := by
  intro x hx
  simp [storeSupport, headF, colorStoreF, callFIn, useOf, color, codeFAt, support_tuple, support_sym,
    support_foD] at hx
  exact hx

/-- The first use's result `t₁`, without names, determined as `g₁`, after its constraints `L₁`. -/
structure First (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (g₁ : MClosed) : Prop where
  noNamesL : storeSupport L₁ = ∅
  noNamesT : StoreSupport.support t₁ = ∅
  determined : Determines (headF c ++ L₁) t₁ g₁

def store1 (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (n : ℕ) : List (Constraint mkeys [] ()) :=
  (headF c ++ L₁) ++ [(aFIn c n, t₁)]
def head2 (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (n : ℕ) : List (Constraint mkeys [] ()) :=
  store1 c L₁ t₁ n ++ [(color, color)]

/-- The second use's result `t₂`, without names, determined as `g₂`, after its constraints `L₂`. -/
structure Second (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (n : ℕ)
    (L₂ : List (Constraint mkeys [] ())) (t₂ : MData) (g₂ : MClosed) : Prop where
  noNamesL : storeSupport L₂ = ∅
  noNamesT : StoreSupport.support t₂ = ∅
  determined : Determines (head2 c L₁ t₁ n ++ L₂) t₂ g₂

def store2 (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (n : ℕ) (L₂ : List (Constraint mkeys [] ()))
    (t₂ : MData) (m : ℕ) : List (Constraint mkeys [] ()) :=
  (head2 c L₁ t₁ n ++ L₂) ++ [(bFIn c m, t₂)]

theorem storeSupport_color : storeSupport [(color, color)] = ∅ := by
  rw [storeSupport_singleton, color, support_tuple]
  ext x
  simp [support_sym]

theorem live_store1 {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed}
    (first : First c L₁ t₁ g₁) (n : ℕ) : Solvable (store1 c L₁ t₁ n) := by
  refine solvable_bind_fresh ?_ (by rw [first.noNamesT]; exact Set.notMem_empty _) first.determined.1
  rw [storeSupport_append, first.noNamesL, Set.union_empty]
  intro h
  exact fo_site_ne (by decide) (headF_support c _ h)

theorem live_head2 {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed}
    (first : First c L₁ t₁ g₁) (n : ℕ) : Solvable (head2 c L₁ t₁ n) := by
  obtain ⟨X, target, σ, solved⟩ := live_store1 first n
  refine ⟨X, target, σ, (models_append σ _ _).mpr ⟨solved, ?_⟩⟩
  intro e member
  rw [List.mem_singleton] at member
  subst member
  rfl

theorem support_store1 {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed}
    (first : First c L₁ t₁ g₁) (n : ℕ) :
    ∀ x ∈ storeSupport (head2 c L₁ t₁ n), x = fo [c] [102] 0 ∨ x = fo [n, c] [1, 102, 1] 0 := by
  intro x hx
  rw [head2, store1, storeSupport_append, storeSupport_append, storeSupport_append, storeSupport_singleton,
    storeSupport_color, first.noNamesL, first.noNamesT, aFIn, support_foD] at hx
  rcases hx with ((hx | hx) | hx | hx) | hx
  · exact Or.inl (headF_support c x hx)
  · exact absurd hx (Set.notMem_empty x)
  · exact Or.inr (Set.mem_singleton_iff.mp hx)
  · exact absurd hx (Set.notMem_empty x)
  · exact absurd hx (Set.notMem_empty x)

theorem live_store2 {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {n : ℕ}
    {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} (first : First c L₁ t₁ g₁)
    (second : Second c L₁ t₁ n L₂ t₂ g₂) (m : ℕ) : Solvable (store2 c L₁ t₁ n L₂ t₂ m) := by
  refine solvable_bind_fresh ?_ (by rw [second.noNamesT]; exact Set.notMem_empty _) second.determined.1
  rw [storeSupport_append, second.noNamesL, Set.union_empty]
  intro h
  rcases support_store1 first n _ h with same | same
  · exact fo_site_ne (by decide) same
  · exact fo_site_ne (by decide) same

/-- **A principal solution after the first use**: the held code is `(color)`, the first use is its
result, and the operand's own constraints, having no names, hold literally. -/
theorem principal_store1 {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed}
    (first : First c L₁ t₁ g₁) (n : ℕ) : ∃ θ, Principal (store1 c L₁ t₁ n) θ := by
  have different : (([c], [102], 0) : List ℕ × List ℕ × ℕ) ≠ ([n, c], [1, 102, 1], 0) := by
    intro same
    simp only [Prod.mk.injEq] at same
    exact absurd same.2.1 (by decide)
  obtain ⟨t₁', rfl⟩ := exists_include t₁ first.noNamesT
  have code : bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), Rigid.includeTerm (fam mkeys) t₁')]
      (fo [c] [102] 0) = color := by
    simp [bindNames, List.lookup]
  have bound : bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), Rigid.includeTerm (fam mkeys) t₁')]
      (fo [n, c] [1, 102, 1] 0) = Rigid.includeTerm (fam mkeys) t₁' := by
    simp [bindNames, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm different)]
  refine ⟨bindNames [(([c], [102], 0), color), (([n, c], [1, 102, 1], 0), Rigid.includeTerm (fam mkeys) t₁')],
    principal_bindNames ?_ ?_⟩
  · intro e member
    simp only [store1, headF, colorStoreF, callFIn, List.nil_append, List.mem_append, List.mem_singleton]
      at member
    rcases member with ((rfl | rfl) | member) | rfl
    · exact call_solvedAt code rfl
    · rfl
    · exact models_nameFree first.noNamesL (solvable_of_append_right first.determined.1) _ e member
    · show instantiate _ (aFIn c n) = instantiate _ (Rigid.includeTerm (fam mkeys) t₁')
      rw [aFIn, instantiate_foD, bound, Rigid.instantiate_include]
  · intro entry member X target σ models
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact held_entails (mode := "Fresh") (y := sym "Fresh") σ
        (by simp [store1, headF, colorStoreF, callFIn, codeFAt]) models
    · have solved := models (aFIn c n, Rigid.includeTerm (fam mkeys) t₁') (by simp [store1])
      rw [aFIn, instantiate_foD] at solved
      exact solved

/-- The value-free row and product, as sums. -/
def rowOf (vals : List MClosed) (g₁ : MClosed) : Multiset (Set MClosed) :=
  (vals.map fun g₂ => ({pairOf g₁ g₂} : Multiset (Set MClosed))).sum
def prodOf (vals : List MClosed) : Multiset (Set MClosed) := (vals.map (rowOf vals)).sum

/-- The positions after the second use returns: bound at `m`, and the pair returned. -/
inductive PairCont : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | returned {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {n : ℕ}
      {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} (first : First c L₁ t₁ g₁)
      (second : Second c L₁ t₁ n L₂ t₂ g₂) :
      PairCont ⟨head2 c L₁ t₁ n ++ L₂, .value t₂, [frameBFAt c n], []⟩ {pairOf g₁ g₂} 2
  | bound {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {n : ℕ}
      {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} (first : First c L₁ t₁ g₁)
      (second : Second c L₁ t₁ n L₂ t₂ g₂) (m : ℕ) :
      PairCont ⟨store2 c L₁ t₁ n L₂ t₂ m, .eval (.ret (tuple [sym "Pair", aFIn c n, bFIn c m])), [], []⟩
        {pairOf g₁ g₂} 1
  | done {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {n : ℕ}
      {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} (first : First c L₁ t₁ g₁)
      (second : Second c L₁ t₁ n L₂ t₂ g₂) (m : ℕ) :
      PairCont ⟨store2 c L₁ t₁ n L₂ t₂ m, .value (tuple [sym "Pair", aFIn c n, bFIn c m]), [], []⟩
        {pairOf g₁ g₂} 0

noncomputable def pairCont : PredictionSystem D Q supply (answers (D := D)) where
  Pos := PairCont
  live := by
    rintro b p r pos
    cases pos with
    | returned first second => exact second.determined.1
    | bound first second m => exact live_store2 first second m
    | done first second m => exact live_store2 first second m
  move := by
    rintro b p r w w' bs pos moved
    cases pos with
    | returned first second =>
        obtain ⟨-, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {1}, (add_zero _).symm, Futures.single (PairCont.bound first second w.scope), rfl,
          by simp, by simp⟩
    | bound first second m =>
        obtain ⟨-, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single (PairCont.done first second m), rfl, by simp,
          by simp⟩
    | done first second m => exact (finished_no_move moved).elim
  progress := by
    rintro b p r pos unfinished w
    cases pos with
    | returned first second => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | bound first second m => exact ⟨_, _, .ret _ _ _ _ _⟩
    | done first second m => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro b p r pos finished
    cases pos with
    | returned first second => exact absurd finished.1 (List.cons_ne_nil _ _)
    | bound first second m =>
        obtain ⟨-, t', focus⟩ := finished
        cases focus
    | @done c L₁ t₁ g₁ n L₂ t₂ g₂ first second m =>
        have determined : Determines (store2 c L₁ t₁ n L₂ t₂ m) (tuple [sym "Pair", aFIn c n, bFIn c m])
            (ctuple [csym "Pair", g₁, g₂]) := by
          refine ⟨live_store2 first second m, fun target σ solved => ?_⟩
          have one : instantiate σ t₁ = Rigid.includeTerm target g₁ :=
            first.determined.2 target σ fun e member => solved e (by
              simp only [store2, head2, store1, List.mem_append] at member ⊢
              tauto)
          have two : instantiate σ t₂ = Rigid.includeTerm target g₂ :=
            second.determined.2 target σ fun e member => solved e (by
              simp only [store2, List.mem_append] at member ⊢
              tauto)
          have bindA : instantiate σ (aFIn c n) = instantiate σ t₁ :=
            solved (aFIn c n, t₁) (by simp [store2, head2, store1])
          have bindB : instantiate σ (bFIn c m) = instantiate σ t₂ := solved (bFIn c m, t₂) (by simp [store2])
          show tupleAt [symAt "Pair", instantiate σ (aFIn c n), instantiate σ (bFIn c m)] = _
          rw [bindA, bindB, one, two]
          rfl
        show {pairOf g₁ g₂} = {Branch.answer (D := D) _}
        rw [answer_of_determines rfl determined]
        rfl

theorem storeSupport_empty_of_sites {L : List (Constraint mkeys [] ())} (sites : SitesIn ∅ L) :
    storeSupport L = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => sites x hx

theorem support_empty_of_sites {t : MData} (sites : ∀ x ∈ StoreSupport.support t, x.key.site ∈ (∅ : Set (List ℕ))) :
    StoreSupport.support t = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => sites x hx

/-- The first use's datum and the scope of its binding. -/
structure Mid where
  c : ℕ
  L : List (Constraint mkeys [] ())
  t : MData
  g : MClosed
  n : ℕ

theorem second_handoff_exists {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R)
    (i : Mid) (first : First i.c i.L i.t i.g) (c₂ : ℕ) :
    ∃ (h : HandoffSystem (pairCont (Q := Pat body) (supply := supply)) [frameBFAt i.c i.n] 2) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨head2 i.c i.L i.t i.n, .eval (body.inst (copyAt mkeys c₂)), [], []⟩ (rowOf vals i.g) r :=
  yields c₂ pairCont [frameBFAt i.c i.n] 2 (fun g₂ => {pairOf i.g g₂}) (head2 i.c i.L i.t i.n) []
    (live_head2 first i.n) (fun _ _ inS => inS)
    fun _ _ _ _ sites sitesT determined =>
      ⟨2, le_refl 2, PairCont.returned first
        ⟨storeSupport_empty_of_sites sites, support_empty_of_sites sitesT, determined⟩⟩

noncomputable def secondHandoff {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R)
    (i : {i : Mid // First i.c i.L i.t i.g}) (c₂ : ℕ) :
    HandoffSystem (pairCont (Q := Pat body) (supply := supply)) [frameBFAt i.1.c i.1.n] 2 :=
  Classical.choose (second_handoff_exists yields i.1 i.2 c₂)

theorem secondHandoff_root {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R)
    (i : {i : Mid // First i.c i.L i.t i.g}) (c₂ : ℕ) : ∃ r, r ≤ R ∧
      (secondHandoff yields i c₂).Pos ⟨head2 i.1.c i.1.L i.1.t i.1.n, .eval (body.inst (copyAt mkeys c₂)), [], []⟩
        (rowOf vals i.1.g) r :=
  Classical.choose_spec (second_handoff_exists yields i.1 i.2 c₂)

/-- The positions between the two uses: the first is bound at `n`, the code is run again, and
`(color)` is called. -/
inductive MidPos (vals : List MClosed) (R : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | returned {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} (first : First c L₁ t₁ g₁) :
      MidPos vals R ⟨headF c ++ L₁, .value t₁, [frameAFAt c], []⟩ (rowOf vals g₁) (R + 13)
  | bound {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} (first : First c L₁ t₁ g₁)
      (n : ℕ) : MidPos vals R ⟨store1 c L₁ t₁ n, .eval (.let_ [1, 102, 2] (bFc c) (.run (codeFAt c))
        (.ret (tuple [sym "Pair", aFIn c n, bFc c]))), [], []⟩ (rowOf vals g₁) (R + 12)
  | running {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} (first : First c L₁ t₁ g₁)
      (n : ℕ) : MidPos vals R ⟨store1 c L₁ t₁ n, .eval (.run (codeFAt c)), [frameBFAt c n], []⟩ (rowOf vals g₁)
        (R + 11)
  | calling {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} (first : First c L₁ t₁ g₁)
      (n : ℕ) : MidPos vals R ⟨store1 c L₁ t₁ n, .eval (.apply color), [frameBFAt c n], []⟩ (rowOf vals g₁)
        (R + 10)

/-- **The system between the two uses**, leading into the second use composed with the pair. -/
noncomputable def midSystem {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) :
    PredictionSystem D (Pat body) supply (answers (D := D)) :=
  PredictionSystem.extend (ι := {i : Mid // First i.c i.L i.t i.g} × ℕ)
    (fun i => (secondHandoff yields i.1 i.2).compose) (MidPos vals R)
    (by
      rintro b p r pos
      cases pos with
      | returned first => exact first.determined.1
      | bound first n => exact live_store1 first n
      | running first n => exact live_store1 first n
      | calling first n => exact live_store1 first n)
    (by
      rintro b p r w w' bs pos moved
      cases pos with
      | returned first =>
          obtain ⟨-, rfl⟩ := letBind_inv moved
          exact ⟨_, 0, _, {R + 12}, (add_zero _).symm, Futures.single (Or.inl (MidPos.bound first w.scope)), rfl,
            by intro s hs; simp at hs; omega, by simp⟩
      | bound first n =>
          obtain ⟨-, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {R + 11}, (add_zero _).symm, Futures.single (Or.inl (MidPos.running first n)), rfl,
            by intro s hs; simp at hs; omega, by simp⟩
      | @running c L₁ t₁ g₁ first n =>
          obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
          have code : instantiate θ (codeFAt c) = color :=
            code_of_call (mode := "Fresh") (sc := [c]) (site := [102]) (y := sym "Fresh")
              (by simp [store1, headF, colorStoreF, callFIn, codeFAt]) principal.1
          refine ⟨{⟨store1 c L₁ t₁ n, .eval (.apply color), [frameBFAt c n], []⟩}, 0, _, {R + 10}, ?_,
            Futures.single (Or.inl (MidPos.calling first n)), rfl, by intro s hs; simp at hs; omega, by simp⟩
          rw [add_zero]
          change ({⟨store1 c L₁ t₁ n, .eval (.apply (instantiate θ (codeFAt c))), [frameBFAt c n], []⟩} :
            Multiset (Branch mkeys [] () MTy)) = _
          rw [code]
      | @calling c L₁ t₁ g₁ first n =>
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt body, by simp [Pat], live_head2 first n⟩
          obtain ⟨r, bounded, root⟩ := secondHandoff_root yields ⟨⟨c, L₁, t₁, g₁, n⟩, first⟩ w.scope
          refine ⟨{plug [frameBFAt c n] ⟨head2 c L₁ t₁ n, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            deadColorAt w.scope (store1 c L₁ t₁ n) [frameBFAt c n], _, {r + 1 + 2}, ?_,
            Futures.single (Or.inr ⟨(⟨⟨c, L₁, t₁, g₁, n⟩, first⟩, w.scope),
              Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩), rfl,
            by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
          exact (bagAt_color body w.scope (store1 c L₁ t₁ n) [frameBFAt c n] []).trans
            (by rw [Multiset.singleton_add]; rfl))
    (by
      rintro b p r pos unfinished w
      cases pos with
      | returned first => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
      | bound first n => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | running first n =>
          obtain ⟨θ, principal⟩ := principal_store1 first n
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling first n => exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by simp [Pat], live_head2 first n⟩⟩)
    (by
      rintro b p r pos finished
      cases pos with
      | returned first => exact absurd finished.1 (List.cons_ne_nil _ _)
      | bound first n =>
          obtain ⟨-, t', focus⟩ := finished
          cases focus
      | running first n => exact absurd finished.1 (List.cons_ne_nil _ _)
      | calling first n => exact absurd finished.1 (List.cons_ne_nil _ _))

theorem first_handoff_exists {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) (c c₁ : ℕ) :
    ∃ (h : HandoffSystem (midSystem yields) [frameAFAt c] (R + 13)) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨headF c, .eval (body.inst (copyAt mkeys c₁)), [], []⟩ (prodOf vals) r :=
  yields c₁ (midSystem yields) [frameAFAt c] (R + 13) (rowOf vals) (headF c) []
    (live_colorStoreF .written c) (fun _ _ inS => inS)
    fun _ _ _ _ sites sitesT determined =>
      ⟨R + 13, le_refl _, Or.inl (MidPos.returned
        ⟨storeSupport_empty_of_sites sites, support_empty_of_sites sitesT, determined⟩)⟩

noncomputable def firstHandoff {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) (c c₁ : ℕ) :
    HandoffSystem (midSystem yields) [frameAFAt c] (R + 13) :=
  Classical.choose (first_handoff_exists yields c c₁)

theorem firstHandoff_root {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) (c c₁ : ℕ) :
    ∃ r, r ≤ R ∧ (firstHandoff yields c c₁).Pos ⟨headF c, .eval (body.inst (copyAt mkeys c₁)), [], []⟩
      (prodOf vals) r :=
  Classical.choose_spec (first_handoff_exists yields c c₁)

/-- The positions of the resampling selector before its first use, called at scope `c`. -/
inductive FreshPrefix (vals : List MClosed) (R : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop
  | called : FreshPrefix vals R ⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩ (prodOf vals) (2 * R + 18)
  | entered (c : ℕ) : FreshPrefix vals R (cb c [] (useOf (sym "Fresh")) [] [] freshE) (prodOf vals) (2 * R + 17)
  | running (c : ℕ) :
      FreshPrefix vals R ⟨callFIn [] (sym "Fresh") c, .eval (.run (codeFAt c)), [frameAFAt c], []⟩ (prodOf vals)
        (2 * R + 16)
  | calling (c : ℕ) :
      FreshPrefix vals R ⟨callFIn [] (sym "Fresh") c, .eval (.apply color), [frameAFAt c], []⟩ (prodOf vals)
        (2 * R + 15)

/-- **The system of the resampling selector for an operand without names.** -/
noncomputable def freshSystem {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) :
    PredictionSystem D (Pat body) supply (answers (D := D)) :=
  PredictionSystem.extend (ι := ℕ × ℕ) (fun i => (firstHandoff yields i.1 i.2).compose) (FreshPrefix vals R)
    (by
      rintro b p r pos
      cases pos with
      | called => exact live_nil
      | entered c => exact live_callFIn .written c
      | running c => exact live_callFIn .written c
      | calling c => exact live_callFIn .written c)
    (by
      rintro b p r w w' bs pos moved
      cases pos with
      | called =>
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨freshE, by simp [Pat], live_callFIn .written w.scope⟩
          refine ⟨{cb w.scope [] (useOf (sym "Fresh")) [] [] freshE}, _, _, {2 * R + 17}, ?_,
            Futures.single (Or.inl (FreshPrefix.entered w.scope)), rfl, by intro s hs; simp at hs; omega,
            deadFreshCallIn (body := body) .written w.scope⟩
          rw [bagAt_freshOf body w.scope [] (useOf (sym "Fresh")) [] [], Multiset.singleton_add]
      | entered c =>
          obtain ⟨-, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {2 * R + 16}, (add_zero _).symm, Futures.single (Or.inl (FreshPrefix.running c)), rfl,
            by intro s hs; simp at hs; omega, by simp⟩
      | running c =>
          obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
          have code : instantiate θ (codeFAt c) = color :=
            code_of_call (mode := "Fresh") (sc := [c]) (site := [102])
              (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
          refine ⟨{⟨callFIn [] (sym "Fresh") c, .eval (.apply color), [frameAFAt c], []⟩}, 0, _, {2 * R + 15}, ?_,
            Futures.single (Or.inl (FreshPrefix.calling c)), rfl, by intro s hs; simp at hs; omega, by simp⟩
          rw [add_zero]
          change ({⟨callFIn [] (sym "Fresh") c, .eval (.apply (instantiate θ (codeFAt c))), [frameAFAt c], []⟩} :
            Multiset (Branch mkeys [] () MTy)) = _
          rw [code]
      | calling c =>
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨colorAt body, by simp [Pat], live_colorStoreF .written c⟩
          obtain ⟨r, bounded, root⟩ := firstHandoff_root yields c w.scope
          refine ⟨{plug [frameAFAt c] ⟨headF c, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            deadColorAt w.scope (callFIn [] (sym "Fresh") c) [frameAFAt c], _, {r + 1 + (R + 13)}, ?_,
            Futures.single (Or.inr ⟨(c, w.scope), Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩), rfl,
            by intro s hs; simp at hs ⊢; omega, deadColorF_dead _ _ _⟩
          exact (bagAt_color body w.scope (callFIn [] (sym "Fresh") c) [frameAFAt c] []).trans
            (by rw [Multiset.singleton_add]; rfl))
    (by
      rintro b p r pos unfinished w
      cases pos with
      | called => exact ⟨_, _, .apply _ _ _ _ _ ⟨freshE, by simp [Pat], live_callFIn .written w.scope⟩⟩
      | entered c => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | running c =>
          obtain ⟨θ, principal⟩ := principal_callIn (site := [102]) (by decide) .written c
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling c => exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by simp [Pat], live_colorStoreF .written c⟩⟩)
    (by
      rintro b p r pos finished
      obtain ⟨-, t, focus⟩ := finished
      cases pos <;> cases focus)

theorem prodOf_eq (vals : List MClosed) : prodOf vals = prodBag vals vals := by
  rw [prodBag_eq, prodOf]
  congr 1
  apply List.map_congr_left
  intro g _
  rw [rowOf, rowBag_eq]

/-- **By name, an operand without names is used through the product of its values**: if the operand's
code, copied at every scope, yields the values `vals` with no names, then every run of
`(use Fresh (color))` answers exactly `(Pair g₁ g₂)` once for each pair of values. -/
theorem name_outcomes {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) :
    SharedWorld.Outcomes D (Pat body) supply (start "Fresh") = {prodBag vals vals} := by
  rw [← prodOf_eq]
  exact (freshSystem yields).answer_outcomes ((freshSystem yields).predicts_answers (Or.inl FreshPrefix.called))

/-- The bag operand, as an instance: by name it answers the product (as `fresh_bag`, now by
composition). -/
theorem fresh_bag_composed (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start "Fresh") = {prodBag vs vs} :=
  name_outcomes fun c => by
    rw [bagBody_inst]
    exact bag_yields ∅ vs

/-! ### An operand with an effect on the world -/

/-- **The writing operand yields the bag's values**: it adds a row to a space and then chooses; the
answers do not read the world. -/
theorem write_yields (S : Set (List ℕ)) (vs : List MClosed) :
    Yields (Q := Q) (supply := supply) S (writeBody vs) vs (2 * vs.length + 1) := by
  intro cont sfx B f K ps live _ entry
  have handed : ∀ g ∈ vs, ∃ rc ≤ B, cont.Pos (plug sfx ⟨K, .value (incl g), [], ps⟩) (f g) rc := by
    intro g member
    have reached := entry g member [] (incl g) (by intro x hx; simp [storeSupport] at hx)
      (by
        intro x hx
        change x ∈ StoreSupport.support (Rigid.includeTerm (fam mkeys) g) at hx
        rw [support_incl] at hx
        simp at hx)
      (by rw [List.append_nil]; exact determines_incl live g)
    rw [List.append_nil] at reached
    exact reached
  let bag := bagHandoff vs f K ps live handed
  refine ⟨{
    Pos := fun b p r =>
      (b = ⟨K, .eval (writeBody vs), [], ps⟩ ∧ p = (vs.map f).sum ∧ r = 2 * vs.length + 1) ∨ bag.Pos b p r
    live := by
      rintro b p r (⟨rfl, -, -⟩ | pos)
      · exact live
      · exact bag.live pos
    move := by
      rintro b p r w w' bs (⟨rfl, rfl, rfl⟩ | pos) moved
      · obtain ⟨h, -, rfl, rfl⟩ := add_inv moved
        exact ⟨_, 0, _, {2 * vs.length}, (add_zero _).symm,
          Futures.single (Or.inr (BagPos.running vs fun _ h => h)), rfl, by simp, by simp⟩
      · obtain ⟨L, dead, P, R, rfl, futures, count, ranks, deadAll⟩ := bag.move pos moved
        obtain ⟨R', futures', ranks'⟩ := futures.transport
          (Pos' := fun b p r =>
            (b = ⟨K, .eval (writeBody vs), [], ps⟩ ∧ p = (vs.map f).sum ∧ r = 2 * vs.length + 1) ∨ bag.Pos b p r)
          (g := id) (bound := r) fun {b' p' s} pos' member => ⟨s, Or.inr pos', ranks s member⟩
        rw [Multiset.map_id] at futures'
        exact ⟨L, dead, P, R', rfl, futures', count, ranks', deadAll⟩
    progress := by
      rintro b p r (⟨rfl, -, -⟩ | pos) unfinished w
      · exact ⟨_, _, .add _ _ _ _ _ _ _ _ (seen_determined live)⟩
      · exact bag.progress pos unfinished w
    handoff := by
      rintro b p r (⟨rfl, -, -⟩ | pos) finished
      · obtain ⟨-, t, focus⟩ := finished
        cases focus
      · exact bag.handoff pos finished }, 2 * vs.length + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- **The writing operand by need, by value and by name**: the answers are the diagonal, the diagonal
and the product, whatever the writes do to the world. -/
theorem writeOperand_outcomes (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (writeBody vs)) supply (start "Share") = {diagBag vs} ∧
      SharedWorld.Outcomes D (Pat (writeBody vs)) supply (start "Value") = {diagBag vs} ∧
      SharedWorld.Outcomes D (Pat (writeBody vs)) supply (start "Fresh") = {prodBag vs vs} := by
  have copies : ∀ c, Yields (Q := Pat (writeBody vs)) (supply := supply) ∅ ((writeBody vs).inst (copyAt mkeys c)) vs
      (2 * vs.length + 1) := fun c => by
    rw [writeBody_inst]
    exact write_yields ∅ vs
  exact ⟨need_outcomes (by simp) copies, value_outcomes_any (by simp) copies, name_outcomes copies⟩

/-! ### One client answering both ways, as chosen at run time -/

/-- **One client answers by name and by need, as chosen at run time, for every operand without names**:
every run of `(superpose (use Fresh (color)) (use Share (color)))` answers exactly the product plus the
diagonal of the operand's values. The client is ordinary code: the equations of `use` dispatch on the
mode as data. -/
theorem both_outcomes_any {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) :
    SharedWorld.Outcomes D (Pat body) supply start6 = {prodBag vals vals + diagBag vals} := by
  rw [← prodOf_eq, diagBag_eq]
  exact choice_outcomes_any (R := 2 * R + 18)
    ⟨freshSystem yields, 2 * R + 18, le_refl _, Or.inl FreshPrefix.called⟩
    ⟨needSystem (S := ∅) (by simp) yields, R + 13, by omega, Or.inl SharePrefix.called⟩ sp

/-- The writing operand, chosen both ways at run time. -/
theorem both_writeOperand (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (writeBody vs)) supply start6 = {prodBag vs vs + diagBag vs} :=
  both_outcomes_any fun c => by
    rw [writeBody_inst]
    exact write_yields ∅ vs

/-- **By name, a revision between the uses reaches the second use**: paused once the first use returned a
result determined as `g₁`, under any revision of `(color)` whose copies yield `vals` without names, every
run answers exactly `(Pair g₁ g₂)` once for each value `g₂` of the revision. -/
theorem name_resume_between {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, Yields (Q := Pat body) (supply := supply) ∅ (body.inst (copyAt mkeys c)) vals R) {c : ℕ}
    {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} (first : First c L₁ t₁ g₁)
    (w : World mkeys [] ()) {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D (Pat body) supply ⟨w, ⟨headF c ++ L₁, .value t₁, [frameAFAt c], []⟩ ::ₘ dead⟩ =
      {rowBag g₁ vals} := by
  rw [rowBag_eq]
  exact (midSystem yields).outcomes_paused (Or.inl (MidPos.returned first)) w deadAll

end Name


/-! ## Scoped yielding: operands that bind names -/

section ScopedYielding

/-- The names of a store or datum lie at the sites `S`, every scope below `f`. -/
def AtBelow (S : Set (List ℕ)) (f : ℕ) (names : Set (Name mkeys)) : Prop :=
  ∀ x ∈ names, x.key.site ∈ S ∧ ∀ s ∈ x.scopes, s < f

/-- **An operand yields `vals` with scopes**, with its names at the sites `S`, within rank `R`, from the
floor `lo`: started at a floor `f₀ ≥ lo` in a live store whose names at `S` lie below `f₀`, below any
scoped continuation that takes each result determined as a value `g` of `vals` (after fresh bindings,
the result and the bindings with names at `S` below a floor `f₁ ≥ f₀`) at a position of floor at most
`f₁` predicting `f g`, the operand is a scoped hand-off predicting the sum of `f` over `vals`. -/
def ScopedYields (S : Set (List ℕ)) (c : Comp mkeys [] () MTy) (vals : List MClosed) (R lo : ℕ) : Prop :=
  ∀ (cont : ScopedSystem D Q supply (answers (D := D))) (sfx : List (Frame mkeys [] () MTy)) (B : ℕ)
    (f : MClosed → Multiset (Set MClosed)) (K : List (Constraint mkeys [] ())) (ps : List (MData × Comp mkeys [] () MTy))
    (f₀ : ℕ), lo ≤ f₀ → Solvable K → (∀ x ∈ storeSupport K, x.key.site ∈ S → ∀ s ∈ x.scopes, s < f₀) →
    (∀ g ∈ vals, ∀ (L : List (Constraint mkeys [] ())) (t : MData) (f₁ : ℕ), f₀ ≤ f₁ → KeepsPrincipal K L →
      AtBelow S f₁ (storeSupport L) → AtBelow S f₁ (StoreSupport.support t) → Determines (K ++ L) t g →
      ∃ rc ≤ B, ∃ fc ≤ f₁, cont.Pos (plug sfx ⟨K ++ L, .value t, [], ps⟩) (f g) rc fc) →
    ∃ (h : ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) cont sfx B) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨K, .eval c, [], ps⟩ (vals.map f).sum r f₀

/-- `AtBelow` is monotone in the floor. -/
theorem AtBelow.mono {S : Set (List ℕ)} {f f' : ℕ} {names : Set (Name mkeys)} (below : AtBelow S f names)
    (le : f ≤ f') : AtBelow S f' names :=
  fun x hx => ⟨(below x hx).1, fun s hs => lt_of_lt_of_le ((below x hx).2 s hs) le⟩

/-- **An operand yields `vals` with scopes from stores satisfying `Pre`**, for open continuations:
started at any floor `f₀ ≥ lo` in a live store satisfying `Pre` whose names at the sites `Sin` lie below
`f₀`, below any continuation `sfx` whose scoped target takes each result determined as a value `g` of
`vals` (after fresh bindings, the bindings and the result with names at the sites `Sout` below a floor
`f₁ ≥ f₀`) at a position of floor at most `f₁` predicting `f g`, the operand is a scoped open hand-off
predicting the sum of `f` over `vals`, within rank `R`. -/
def ScopedYieldsFrom (Pre : List (Constraint mkeys [] ()) → Prop) (Sin Sout : Set (List ℕ))
    (c : Comp mkeys [] () MTy) (vals : List MClosed) (R lo : ℕ) : Prop :=
  ∀ (target : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop)
    (sfx : List (Frame mkeys [] () MTy)) (B : ℕ) (f : MClosed → Multiset (Set MClosed))
    (K : List (Constraint mkeys [] ())) (ps : List (MData × Comp mkeys [] () MTy)) (f₀ : ℕ), lo ≤ f₀ → Pre K →
    Solvable K → (∀ x ∈ storeSupport K, x.key.site ∈ Sin → ∀ s ∈ x.scopes, s < f₀) →
    (∀ g ∈ vals, ∀ (L : List (Constraint mkeys [] ())) (t : MData) (f₁ : ℕ), f₀ ≤ f₁ → KeepsPrincipal K L →
      AtBelow Sout f₁ (storeSupport L) → AtBelow Sout f₁ (StoreSupport.support t) → Determines (K ++ L) t g →
      ∃ rc ≤ B, ∃ fc ≤ f₁, target (plug sfx ⟨K ++ L, .value t, [], ps⟩) (f g) rc fc) →
    ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨K, .eval c, [], ps⟩ (vals.map f).sum r f₀

/-- Yielding with scopes for open continuations gives yielding with scopes. -/
theorem ScopedYieldsFrom.yields {S : Set (List ℕ)} {c : Comp mkeys [] () MTy} {vals : List MClosed} {R lo : ℕ}
    (yields : ScopedYieldsFrom (Q := Q) (supply := supply) (fun _ => True) S S c vals R lo) :
    ScopedYields (Q := Q) (supply := supply) S c vals R lo :=
  fun cont sfx B f K ps f₀ above live below entry =>
    let ⟨h, r, bounded, pos⟩ := yields cont.Pos sfx B f K ps f₀ above trivial live below entry
    ⟨h.close, r, bounded, pos⟩

/-- A stronger precondition keeps yielding. -/
theorem ScopedYieldsFrom.weaken {Pre Pre' : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)}
    {c : Comp mkeys [] () MTy} {vals : List MClosed} {R lo : ℕ} (stronger : ∀ K, Pre' K → Pre K)
    (yields : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals R lo) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre' Sin Sout c vals R lo :=
  fun target sfx B f K ps f₀ above pre live below entry =>
    yields target sfx B f K ps f₀ above (stronger K pre) live below entry

/-- The positions of a bag in a store `K` with pending `ps`, at the floor `f₀`. -/
inductive ScopedBagPos (vs : List MClosed) (f : MClosed → Multiset (Set MClosed)) (K : List (Constraint mkeys [] ()))
    (ps : List (MData × Comp mkeys [] () MTy)) (f₀ : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop
  | running (ws : List MClosed) (sub : ∀ g ∈ ws, g ∈ vs) :
      ScopedBagPos vs f K ps f₀ ⟨K, .eval (bagBody ws), [], ps⟩ (ws.map f).sum (2 * ws.length) f₀
  | holding (g : MClosed) (member : g ∈ vs) : ScopedBagPos vs f K ps f₀ ⟨K, .value (incl g), [], ps⟩ (f g) 0 f₀

/-- **A bag yields its values with scopes**, for open continuations, at any sites and from any floor. -/
theorem bag_scopedYieldsFrom (Pre : List (Constraint mkeys [] ()) → Prop) (Sin Sout : Set (List ℕ)) (vs : List MClosed)
    (lo : ℕ) : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout (bagBody vs) vs (2 * vs.length) lo := by
  intro target sfx B f K ps f₀ _ _ live _ entry
  have handed : ∀ g ∈ vs, ∃ rc ≤ B, ∃ fc ≤ f₀, target (plug sfx ⟨K, .value (incl g), [], ps⟩) (f g) rc fc := by
    intro g member
    have reached := entry g member [] (incl g) f₀ (le_refl _) .nil (by intro x hx; simp [storeSupport] at hx)
      (by
        intro x hx
        change x ∈ StoreSupport.support (Rigid.includeTerm (fam mkeys) g) at hx
        rw [support_incl] at hx
        simp at hx)
      (by rw [List.append_nil]; exact determines_incl live g)
    rw [List.append_nil] at reached
    exact reached
  refine ⟨{
    Pos := ScopedBagPos vs f K ps f₀
    live := by
      rintro b p r g (_ | _) <;> exact live
    move := by
      rintro b p r g w w' bs pos reached moved
      cases pos with
      | running ws sub =>
          match ws, sub, moved with
          | [], _, moved =>
              obtain ⟨rfl, rfl⟩ := fail_inv moved
              exact ⟨0, 0, 0, 0, (add_zero _).symm, Futures.zero, by simp, by simp, by simp⟩
          | [g], sub, moved =>
              obtain ⟨rfl, rfl⟩ := ret_inv moved
              exact ⟨_, 0, f g, {0}, (add_zero _).symm,
                Futures.single ⟨f₀, reached, .holding g (sub g (List.mem_singleton_self g))⟩, by simp, by simp,
                by simp⟩
          | g :: h :: rest, sub, moved =>
              obtain ⟨rfl, rfl⟩ := choice_inv moved
              refine ⟨_, 0, _, _, (add_zero _).symm,
                Futures.pair ⟨f₀, reached, .running [g] fun x hx => sub x (by simp_all)⟩
                  ⟨f₀, reached, .running (h :: rest) fun x hx => sub x (List.mem_cons_of_mem g hx)⟩, ?_, ?_, by simp⟩
              · simp
              · intro s hs
                simp at hs ⊢
                omega
      | holding g member => exact (finished_no_move moved).elim
    progress := by
      rintro b p r g pos unfinished w _
      cases pos with
      | running ws sub =>
          match ws with
          | [] => exact ⟨_, _, .fail _ _ _ _⟩
          | [g] => exact ⟨_, _, .ret _ _ _ _ _⟩
          | g :: h :: rest => exact ⟨_, _, .choice _ _ _ _ _ _⟩
      | holding g member => exact absurd ⟨rfl, incl g, rfl⟩ unfinished
    handoff := by
      rintro b p r g pos finished
      cases pos with
      | running ws sub =>
          obtain ⟨-, t, focus⟩ := finished
          cases focus
      | holding g member => exact handed g member }, 2 * vs.length, le_refl _, .running vs fun _ h => h⟩

/-- **A bag yields its values with scopes**, at any sites and from any floor. -/
theorem bag_scopedYields (S : Set (List ℕ)) (vs : List MClosed) (lo : ℕ) :
    ScopedYields (Q := Q) (supply := supply) S (bagBody vs) vs (2 * vs.length) lo :=
  (bag_scopedYieldsFrom (fun _ => True) S S vs lo).yields

/-- **A returned datum yields its value**: `(ret t)`, from a store determining `t` as `g`, when the
datum's names lie at `Sout` below the floor. -/
theorem ret_scopedYields (Sin : Set (List ℕ)) {Sout : Set (List ℕ)} {t : MData} {lo : ℕ}
    (below : AtBelow Sout lo (StoreSupport.support t)) (g : MClosed) :
    ScopedYieldsFrom (Q := Q) (supply := supply) (fun K => Determines K t g) Sin Sout (.ret t) [g] 1 lo := by
  intro target sfx B f K ps f₀ lo' determined live _ entry
  obtain ⟨rc, le, fc, leF, reached⟩ := entry g (List.mem_singleton_self g) [] t f₀ (le_refl _) .nil
    (by intro x hx; simp [storeSupport] at hx) (below.mono lo') (by rw [List.append_nil]; exact determined)
  rw [List.append_nil] at reached
  refine ⟨{
    Pos := fun b p r fl => ((b = ⟨K, .eval (.ret t), [], ps⟩ ∧ r = 1) ∨ (b = ⟨K, .value t, [], ps⟩ ∧ r = 0)) ∧
      p = f g ∧ fl = f₀
    live := by
      rintro b p r fl ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -, -⟩ <;> exact live
    move := by
      rintro b p r fl w w' bs ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, rfl⟩ atFloor moved
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single ⟨_, atFloor, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩, rfl,
          by simp, by simp⟩
      · exact (finished_no_move moved).elim
    progress := by
      rintro b p r fl ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -, -⟩ unfinished w _
      · exact ⟨_, _, .ret _ _ _ _ _⟩
      · exact absurd ⟨rfl, _, rfl⟩ unfinished
    handoff := by
      rintro b p r fl ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, rfl, rfl⟩ finished
      · obtain ⟨-, t', focus⟩ := finished
        cases focus
      · exact ⟨rc, le, fc, leF, reached⟩ }, 1, le_refl 1, ⟨Or.inl ⟨rfl, rfl⟩, by simp, rfl⟩⟩

/-- **Failure yields nothing**, with scopes. -/
theorem fail_scopedYields (Pre : List (Constraint mkeys [] ()) → Prop) (Sin Sout : Set (List ℕ)) (lo : ℕ) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout .fail [] 0 lo := by
  intro target sfx B f K ps f₀ _ _ live _ _
  refine ⟨{
    Pos := fun b p r fl => b = ⟨K, .eval .fail, [], ps⟩ ∧ p = 0 ∧ r = 0 ∧ fl = f₀
    live := by
      rintro b p r fl ⟨rfl, -, -, -⟩
      exact live
    move := by
      rintro b p r fl w w' bs ⟨rfl, rfl, rfl, -⟩ _ moved
      obtain ⟨rfl, rfl⟩ := fail_inv moved
      exact ⟨0, 0, 0, 0, (add_zero _).symm, Futures.zero, rfl, by simp, by simp⟩
    progress := by
      rintro b p r fl ⟨rfl, -, -, -⟩ unfinished w _
      exact ⟨_, _, .fail _ _ _ _⟩
    handoff := by
      rintro b p r fl ⟨rfl, -, -, -⟩ finished
      obtain ⟨-, t, focus⟩ := finished
      cases focus }, 0, le_refl 0, ⟨rfl, by simp, rfl, rfl⟩⟩

/-- **Yielding with scopes is closed under choice.** -/
theorem scopedYields_choice {Pre : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)}
    {c d : Comp mkeys [] () MTy} {vals₁ vals₂ : List MClosed} {R₁ R₂ lo : ℕ}
    (left : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals₁ R₁ lo)
    (right : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout d vals₂ R₂ lo) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout (.choice c d) (vals₁ ++ vals₂) (R₁ + R₂ + 1) lo := by
  intro target sfx B f K ps f₀ lo' pre live below entry
  obtain ⟨h₁, r₁, bound₁, root₁⟩ := left target sfx B f K ps f₀ lo' pre live below
    fun g member => entry g (List.mem_append_left _ member)
  obtain ⟨h₂, r₂, bound₂, root₂⟩ := right target sfx B f K ps f₀ lo' pre live below
    fun g member => entry g (List.mem_append_right _ member)
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop := fun b p r fl =>
    b = ⟨K, .eval (.choice c d), [], ps⟩ ∧ p = ((vals₁ ++ vals₂).map f).sum ∧ r = R₁ + R₂ + 1 ∧ fl = f₀
  refine ⟨ScopedOpenHandoff.extend (ι := Bool) (fun i => if i then h₁ else h₂) RootPos
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩
      exact live)
    (by
      rintro b p r fl w w' bs ⟨rfl, rfl, rfl, rfl⟩ atFloor moved
      obtain ⟨rfl, rfl⟩ := choice_inv moved
      refine ⟨_, 0, _, {r₁, r₂}, (add_zero _).symm,
        Futures.pair ⟨_, atFloor, Or.inr ⟨true, root₁⟩⟩ ⟨_, atFloor, Or.inr ⟨false, root₂⟩⟩, ?_, ?_, by simp⟩
      · show 0 + _ = 0 + _
        rw [List.map_append, List.sum_append]
      · intro s hs
        simp at hs
        omega)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ w _
      exact ⟨_, _, .choice _ _ _ _ _ _⟩)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ finished
      obtain ⟨-, t, focus⟩ := finished
      cases focus), R₁ + R₂ + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Yielding with scopes is closed under writing**: writing a row into a space at a closed address
before an operand yields what the operand yields. A write keeps the scope counter. -/
theorem scopedYields_add {Pre : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)} {a : MClosed}
    {t : MData} {c : Comp mkeys [] () MTy} {vals : List MClosed} {R lo : ℕ}
    (operand : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals R lo) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout (.add (Rigid.includeTerm (fam mkeys) a) t c) vals
      (R + 1) lo := by
  intro target sfx B f K ps f₀ lo' pre live below entry
  obtain ⟨h, r, bounded, root⟩ := operand target sfx B f K ps f₀ lo' pre live below entry
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop := fun b p r fl =>
    b = ⟨K, .eval (.add (Rigid.includeTerm (fam mkeys) a) t c), [], ps⟩ ∧ p = (vals.map f).sum ∧ r = R + 1 ∧
      fl = f₀
  refine ⟨ScopedOpenHandoff.extend (ι := Unit) (fun _ => h) RootPos
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩
      exact live)
    (by
      rintro b p r fl w w' bs ⟨rfl, rfl, rfl, rfl⟩ atFloor moved
      obtain ⟨_, -, rfl, rfl⟩ := add_inv moved
      exact ⟨_, 0, _, {r}, (add_zero _).symm, Futures.single ⟨_, atFloor, Or.inr ⟨(), root⟩⟩, rfl,
        by intro s hs; simp at hs; omega, by simp⟩)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ w _
      exact ⟨_, _, .add _ _ _ _ _ _ _ _ ⟨live, fun _ σ _ => Rigid.instantiate_include σ a⟩⟩)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ finished
      obtain ⟨-, t', focus⟩ := finished
      cases focus), R + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Yielding with scopes is closed under let.** If the operand yields `vals₁` with scopes, and the
body, started at the floor `n + 1` from any store satisfying `Pre` that binds the pattern (a name at the
site `s`, opened at a scope `n` at or above the floor) to a result determined as `g₁`, yields `vals₂ g₁`
with scopes, then the let yields the concatenation. No sites need be kept apart: every name the operand
made lies below its result's floor, and the bound name carries the scope at which it is bound, which is
at or above it. The precondition must survive extending the store. -/
theorem scopedYields_let {Pre : List (Constraint mkeys [] ()) → Prop} {Sci Sco Sk So : Set (List ℕ)}
    {s sc : List ℕ} {c k : Comp mkeys [] () MTy} {vals₁ : List MClosed} {vals₂ : MClosed → List MClosed}
    {Rc Rk lo : ℕ} (mono : ∀ K L, Pre K → Solvable (K ++ L) → Pre (K ++ L)) (scBelow : ∀ i ∈ sc, i < lo)
    (operand : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sci Sco c vals₁ Rc lo)
    (body : ∀ g₁ ∈ vals₁, ∀ n, lo ≤ n → ScopedYieldsFrom (Q := Q) (supply := supply)
      (fun K => Pre K ∧ Determines K (foD (n :: sc) s 0) g₁) Sk So (k.inst (openAt mkeys s n)) (vals₂ g₁) Rk
      (n + 1)) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre (Sci ∪ {s} ∪ Sk) (Sco ∪ {s} ∪ So)
      (.let_ s (foD sc s 0) c k) (vals₁.flatMap vals₂) (Rc + Rk + 3) lo := by
  intro target sfx B f K ps f₀ lo' pre live below entry
  let frame : Frame mkeys [] () MTy := .bindTo s (foD sc s 0) k
  let fb : MClosed → Multiset (Set MClosed) := fun g₁ => ((vals₂ g₁).map f).sum
  -- an operand result at its floor, with the scope at which it is bound
  let Idx := {x : MClosed × List (Constraint mkeys [] ()) × MData × ℕ × ℕ //
    x.1 ∈ vals₁ ∧ f₀ ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.2.2.2.2 ∧ KeepsPrincipal K x.2.1 ∧
      AtBelow Sco x.2.2.2.1 (storeSupport x.2.1) ∧ AtBelow Sco x.2.2.2.1 (StoreSupport.support x.2.2.1) ∧
      Determines (K ++ x.2.1) x.2.2.1 x.1}
  have fresh : ∀ (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (fl n : ℕ), f₀ ≤ fl → fl ≤ n →
      AtBelow Sco fl (storeSupport L₁) → AtBelow Sco fl (StoreSupport.support t₁) →
      fo (n :: sc) s 0 ∉ storeSupport (K ++ L₁) ∧ fo (n :: sc) s 0 ∉ StoreSupport.support t₁ := by
    intro L₁ t₁ fl n above le belowL belowT
    have scopeN : n ∈ (fo (n :: sc) s 0 : Name mkeys).scopes := by simp
    refine ⟨?_, fun h => ?_⟩
    · rw [storeSupport_append]
      rintro (h | h)
      · have := below _ h (Or.inl (Or.inr rfl)) n scopeN
        omega
      · have := (belowL _ h).2 n scopeN
        omega
    · have := (belowT _ h).2 n scopeN
      omega
  have bodyExists : ∀ i : Idx, ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      target sfx B) (r : ℕ), r ≤ Rk ∧ h.Pos ⟨(K ++ i.1.2.1) ++ [(foD (i.1.2.2.2.2 :: sc) s 0, i.1.2.2.1)],
        .eval (k.inst (openAt mkeys s i.1.2.2.2.2)), [], ps⟩ (fb i.1.1) r (i.1.2.2.2.2 + 1) := by
    rintro ⟨⟨g₁, L₁, t₁, fl, n⟩, member, above, le, freshL, belowL, belowT, determined⟩
    dsimp only at member above le freshL belowL belowT determined ⊢
    obtain ⟨freshK, freshT⟩ := fresh L₁ t₁ fl n above le belowL belowT
    have live' := solvable_bind_fresh freshK freshT determined.1
    refine body g₁ member n (by omega) target sfx B f _ ps (n + 1) (le_refl _)
      ⟨by rw [List.append_assoc]; exact mono K _ pre (by rw [← List.append_assoc]; exact live'),
        live', fun target' σ solved => ?_⟩ live' ?_ ?_
    · have bound : instantiate σ (foD (n :: sc) s 0) = instantiate σ t₁ :=
        solved (foD (n :: sc) s 0, t₁) (by simp)
      rw [bound]
      exact determined.2 target' σ ((models_append σ _ _).mp solved).1
    · intro y hy _ i hi
      rw [storeSupport_append, storeSupport_append, storeSupport_singleton, support_foD] at hy
      rcases hy with (hy | hy) | hy | hy
      · have := below _ hy (Or.inr (by assumption)) i hi
        omega
      · have := (belowL _ hy).2 i hi
        omega
      · rw [Set.mem_singleton_iff.mp hy] at hi
        change i ∈ n :: sc at hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := scBelow i hi
          omega
      · have := (belowT _ hy).2 i hi
        omega
    · intro g₂ member₂ L₂ t₂ fl₂ le₂ freshL₂ belowL₂ belowT₂ determined₂
      have whole : K ++ (L₁ ++ [(foD (n :: sc) s 0, t₁)] ++ L₂) = (K ++ L₁ ++ [(foD (n :: sc) s 0, t₁)]) ++ L₂ := by
        simp [List.append_assoc]
      have freshAll : KeepsPrincipal K (L₁ ++ [(foD (n :: sc) s 0, t₁)] ++ L₂) :=
        (freshL.append (FreshBindings.snoc .nil (by rw [List.append_nil]; exact freshK) freshT).keepsPrincipal).append
          (by rw [← List.append_assoc]; exact freshL₂)
      have belowAll : AtBelow (Sco ∪ {s} ∪ So) fl₂ (storeSupport (L₁ ++ [(foD (n :: sc) s 0, t₁)] ++ L₂)) := by
        intro y hy
        rw [storeSupport_append, storeSupport_append, storeSupport_singleton, support_foD] at hy
        rcases hy with (hy | hy | hy) | hy
        · exact ⟨Or.inl (Or.inl (belowL _ hy).1), fun i hi => by have := (belowL _ hy).2 i hi; omega⟩
        · rw [Set.mem_singleton_iff.mp hy]
          refine ⟨Or.inl (Or.inr rfl), fun i hi => ?_⟩
          change i ∈ n :: sc at hi
          rcases List.mem_cons.mp hi with rfl | hi
          · omega
          · have := scBelow i hi
            omega
        · exact ⟨Or.inl (Or.inl (belowT _ hy).1), fun i hi => by have := (belowT _ hy).2 i hi; omega⟩
        · exact ⟨Or.inr (belowL₂ _ hy).1, (belowL₂ _ hy).2⟩
      have belowT' : AtBelow (Sco ∪ {s} ∪ So) fl₂ (StoreSupport.support t₂) :=
        fun y hy => ⟨Or.inr (belowT₂ _ hy).1, (belowT₂ _ hy).2⟩
      obtain ⟨rc, leB, fc, leF, reached⟩ := entry g₂ (List.mem_flatMap.mpr ⟨g₁, member, member₂⟩)
        (L₁ ++ [(foD (n :: sc) s 0, t₁)] ++ L₂) t₂ fl₂ (by omega) freshAll belowAll belowT'
        (by rw [whole]; exact determined₂)
      rw [whole] at reached
      exact ⟨rc, leB, fc, leF, reached⟩
  choose bodySys bodyRank bodyBound bodyRoot using bodyExists
  -- the binding of an operand result
  let MidPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop := fun b p r fl =>
    ∃ i : Idx, b = ⟨K ++ i.1.2.1, .value i.1.2.2.1, [frame], ps⟩ ∧ p = fb i.1.1 ∧ r = Rk + 1 ∧ fl = i.1.2.2.2.1
  let mid : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B :=
    ScopedOpenHandoff.extend (ι := Idx) bodySys MidPos
      (by
        rintro b p r fl ⟨i, rfl, -, -, -⟩
        exact i.2.2.2.2.2.2.2.1)
      (by
        rintro b p r fl w w' bs ⟨i, rfl, rfl, rfl, rfl⟩ atFloor moved
        obtain ⟨rfl, rfl⟩ := letBind_inv moved
        have opened := open_self s sc w.scope
        let j : Idx := ⟨⟨i.1.1, i.1.2.1, i.1.2.2.1, i.1.2.2.2.1, w.scope⟩, i.2.1, i.2.2.1, atFloor, i.2.2.2.2.1,
          i.2.2.2.2.2.1, i.2.2.2.2.2.2.1, i.2.2.2.2.2.2.2⟩
        refine ⟨_, 0, _, {bodyRank j}, (add_zero _).symm, ?_, rfl, ?_, by simp⟩
        · rw [opened]
          exact Futures.single ⟨w.scope + 1, by simp [World.fresh], Or.inr ⟨j, bodyRoot j⟩⟩
        · intro r' hr
          simp at hr
          have := bodyBound j
          omega)
      (by
        rintro b p r fl ⟨i, rfl, -, -, -⟩ w _
        exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩)
      (by
        rintro b p r fl ⟨i, rfl, -, -, -⟩ finished
        exact List.cons_ne_nil _ _ finished.1)
  -- the operand, handing its results to the binding
  obtain ⟨hc, rc, boundC, rootC⟩ := operand mid.Pos [frame] (Rk + 1) fb K ps f₀ lo' pre live
    (fun x hx inS => below x hx (Or.inl (Or.inl inS)))
    fun g₁ member L₁ t₁ fl le freshL belowL belowT determined =>
      ⟨Rk + 1, le_refl _, fl, le_refl _,
        Or.inl ⟨⟨⟨g₁, L₁, t₁, fl, fl⟩, member, le, le_refl _, freshL, belowL, belowT, determined⟩, rfl, rfl, rfl, rfl⟩⟩
  let composite := mid.then hc
  -- the let itself
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop := fun b p r fl =>
    b = ⟨K, .eval (.let_ s (foD sc s 0) c k), [], ps⟩ ∧ p = ((vals₁.flatMap vals₂).map f).sum ∧
      r = Rc + Rk + 3 ∧ fl = f₀
  let root : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B :=
    ScopedOpenHandoff.extend (ι := Unit) (fun _ => composite) RootPos
      (by
        rintro b p r fl ⟨rfl, -, -, -⟩
        exact live)
      (by
        rintro b p r fl w w' bs ⟨rfl, rfl, rfl, rfl⟩ atFloor moved
        obtain ⟨rfl, rfl⟩ := letStart_inv moved
        refine ⟨_, 0, _, {rc + 1 + (Rk + 1)}, (add_zero _).symm,
          Futures.single ⟨_, atFloor, Or.inr ⟨(), Or.inl ⟨_, rc, rfl, rootC, eval_unfinished, rfl⟩⟩⟩, ?_, ?_,
          by simp⟩
        · show 0 + _ = 0 + _
          rw [sum_flatMap]
        · intro r' hr
          simp at hr
          omega)
      (by
        rintro b p r fl ⟨rfl, -, -, -⟩ w _
        exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩)
      (by
        rintro b p r fl ⟨rfl, -, -, -⟩ finished
        obtain ⟨-, t, focus⟩ := finished
        cases focus)
  exact ⟨root, Rc + Rk + 3, le_refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

end ScopedYielding

/-! ## Scope reuse collides: the control for by name with an operand that binds a name -/

/-- **Rebinding a bound name to another value kills the alternative.** -/
theorem rebind_dead {K : List (Constraint mkeys [] ())} {x : MData} {g₁ g₂ : MClosed}
    (bound : (x, incl g₁) ∈ K) (different : g₁ ≠ g₂) : ¬ Solvable (K ++ [(x, incl g₂)]) := by
  rintro ⟨X, target, σ, solved⟩
  have first := solved (x, incl g₁) (List.mem_append_left _ bound)
  have second := solved (x, incl g₂) (by simp)
  rw [incl, Rigid.instantiate_include] at first second
  exact different (Rigid.include_injective _ _ _ (first.symm.trans second))

/-- Names at different scopes differ. -/
theorem fo_scopes_ne {sc sc' site site' : List ℕ} {i i' : ℕ} (different : sc ≠ sc') : fo sc site i ≠ fo sc' site' i' :=
  fun same => different (congrArg (fun x : Name mkeys => x.scopes) same)

/-- **The control.** By name, the operand `(let $z (superpose vs) $z)` runs twice, and each run binds
`$z` at its own scopes. Should the second run reuse the scopes of the first, a second value different
from the first would bind the same name again and die (`rebind_dead`); at fresh scopes it stays live
(`StoreSupport.solvable_bind_fresh`). So the second use depends on the scope counter's freshness, which
positions independent of the world cannot see. -/
theorem scope_reuse_control {K : List (Constraint mkeys [] ())} {c₁ n₁ : ℕ} {g₁ g₂ : MClosed}
    (bound : (zIn c₁ n₁, incl g₁) ∈ K) (different : g₁ ≠ g₂) (live : Solvable K)
    {c₂ n₂ : ℕ} (freshName : fo [n₂, c₂] [13] 0 ∉ storeSupport K) :
    ¬ Solvable (K ++ [(zIn c₁ n₁, incl g₂)]) ∧ Solvable (K ++ [(zIn c₂ n₂, incl g₂)]) := by
  refine ⟨rebind_dead bound different, solvable_bind_fresh freshName ?_ live⟩
  change fo [n₂, c₂] [13] 0 ∉ StoreSupport.support (Rigid.includeTerm (fam mkeys) g₂)
  rw [support_incl]
  exact Set.notMem_empty _

/-! ## By name, for every operand that binds names: scoped composition -/

section ScopedName

/-- The let frame of the operand that binds a name, copied at `c`: bind `$z`, then return it. -/
def zFrame (c : ℕ) : Frame mkeys [] () MTy := .bindTo [13] (zAt c) (.ret (zAt c))

theorem mem_storeSupport_snoc {K : List (Constraint mkeys [] ())} {a b : MData} {x : Name mkeys} :
    x ∈ storeSupport (K ++ [(a, b)]) ↔ x ∈ storeSupport K ∨ x ∈ StoreSupport.support a ∨ x ∈ StoreSupport.support b := by
  rw [storeSupport_append, storeSupport_singleton]
  simp only [Set.mem_union]

theorem support_color : StoreSupport.support color = (∅ : Set (Name mkeys)) := by
  rw [color, support_tuple]
  ext x
  simp [support_sym]

theorem support_inclM (g : MClosed) : StoreSupport.support (incl g) = (∅ : Set (Name mkeys)) := support_incl g

theorem mem_headF {c : ℕ} {x : Name mkeys} (member : x ∈ storeSupport (headF c)) : x = fo [c] [102] 0 :=
  headF_support c x member

/-- **The operand that binds a name yields its values with scopes**, by the closure under let: a bag,
then the bound name returned. Its binding is made at a scope at or above the floor. -/
theorem letOperand_scopedYields (vs : List MClosed) (c : ℕ) :
    ScopedYields (Q := Q) (supply := supply) {[13]} ((letOperand vs).inst (copyAt mkeys c)) vs
      (2 * vs.length + 4) (c + 1) := by
  rw [letOperand_copy]
  have closed := scopedYields_let (Q := Q) (supply := supply) (Pre := fun _ => True) (Sci := ∅) (Sco := ∅)
    (Sk := ∅) (So := {[13]}) (s := [13]) (sc := [c]) (c := bagBody vs) (k := .ret (zAt c)) (vals₁ := vs)
    (vals₂ := fun g => [g]) (lo := c + 1) (fun _ _ _ _ => trivial) (by intro i hi; simp at hi; omega)
    (bag_scopedYieldsFrom _ ∅ ∅ vs (c + 1))
    fun g _ n hn => (ret_scopedYields (Q := Q) (supply := supply) ∅ (t := foD [n, c] [13] 0)
      (by
        intro x hx
        rw [support_foD, Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨rfl, fun i hi => ?_⟩
        simp at hi
        omega) g).weaken fun _ pre => pre.2
  have sitesIn : (∅ ∪ {[13]} ∪ ∅ : Set (List ℕ)) = {[13]} := by simp
  have sitesOut : (∅ ∪ {[13]} ∪ {[13]} : Set (List ℕ)) = {[13]} := by simp
  rw [List.flatMap_singleton', sitesIn, sitesOut] at closed
  exact closed.yields

/-! ### An operand binding two names -/

/-- **An operand binding two names**: `(let $z (superpose vs) (let $w (superpose ws) (Pair $z $w)))`. -/
def twoOperand (vs ws : List MClosed) : Comp mkeys [] () MTy :=
  .let_ [13] zP (bagBody vs) (.let_ [14] wP (bagBody ws) (.ret (tuple [sym "Pair", zP, wP])))

/-- Its values: `(Pair g₁ g₂)` for each value `g₁` of the first bag and each `g₂` of the second. -/
def twoValues (vs ws : List MClosed) : List MClosed :=
  vs.flatMap fun g₁ => ws.flatMap fun g₂ => [ctuple [csym "Pair", g₁, g₂]]

theorem twoOperand_copy (vs ws : List MClosed) (c : ℕ) :
    (twoOperand vs ws).inst (copyAt mkeys c) =
      .let_ [13] (zAt c) (bagBody vs) (.let_ [14] (wAt c) (bagBody ws) (.ret (tuple [sym "Pair", zAt c, wAt c]))) := by
  show Comp.let_ [13] (instantiate (copyAt mkeys c) zP) ((bagBody vs).inst (copyAt mkeys c))
    (Comp.let_ [14] (instantiate (copyAt mkeys c) wP) ((bagBody ws).inst (copyAt mkeys c))
      ((Comp.ret (tuple [sym "Pair", zP, wP])).inst (copyAt mkeys c))) = _
  rw [bagBody_inst, bagBody_inst]
  rfl

theorem twoBody_open (ws : List MClosed) (c n : ℕ) :
    (Comp.let_ [14] (wAt c) (bagBody ws) (.ret (tuple [sym "Pair", zAt c, wAt c]))).inst (openAt mkeys [13] n) =
      .let_ [14] (wAt c) (bagBody ws) (.ret (tuple [sym "Pair", foD [n, c] [13] 0, wAt c])) := by
  show Comp.let_ [14] (instantiate (openAt mkeys [13] n) (wAt c)) ((bagBody ws).inst (openAt mkeys [13] n))
    ((Comp.ret (tuple [sym "Pair", zAt c, wAt c])).inst (openAt mkeys [13] n)) = _
  rw [bagBody_inst]
  rfl

theorem twoRet_open (c n m : ℕ) :
    (Comp.ret (tuple [sym "Pair", foD [n, c] [13] 0, wAt c]) : Comp mkeys [] () MTy).inst (openAt mkeys [14] m) =
      .ret (tuple [sym "Pair", foD [n, c] [13] 0, foD [m, c] [14] 0]) := rfl

/-- A store determining two data determines their pair. -/
theorem determines_pair {K : List (Constraint mkeys [] ())} {a b : MData} {g₁ g₂ : MClosed}
    (first : Determines K a g₁) (second : Determines K b g₂) :
    Determines K (tuple [sym "Pair", a, b]) (ctuple [csym "Pair", g₁, g₂]) := by
  refine ⟨first.1, fun target σ solved => ?_⟩
  show tupleAt [symAt "Pair", instantiate σ a, instantiate σ b] = _
  rw [first.2 target σ solved, second.2 target σ solved]
  rfl

/-- **The operand binding two names yields its pairs with scopes**, by the closure under let twice: the
inner body returns a datum mentioning both bound names, the outer one from outside its own let. -/
theorem twoOperand_scopedYields (vs ws : List MClosed) (c : ℕ) :
    ScopedYields (Q := Q) (supply := supply) {[13], [14]} ((twoOperand vs ws).inst (copyAt mkeys c))
      (twoValues vs ws) (2 * vs.length + (2 * ws.length + 1 + 3) + 3) (c + 1) := by
  rw [twoOperand_copy]
  have closed := scopedYields_let (Q := Q) (supply := supply) (Pre := fun _ => True) (Sci := ∅) (Sco := ∅)
    (Sk := ∅ ∪ {[14]} ∪ ∅) (So := ∅ ∪ {[14]} ∪ {[13], [14]}) (s := [13]) (sc := [c]) (c := bagBody vs)
    (k := .let_ [14] (wAt c) (bagBody ws) (.ret (tuple [sym "Pair", zAt c, wAt c]))) (vals₁ := vs)
    (vals₂ := fun g₁ => ws.flatMap fun g₂ => [ctuple [csym "Pair", g₁, g₂]]) (Rc := 2 * vs.length)
    (Rk := 2 * ws.length + 1 + 3) (lo := c + 1) (fun _ _ _ _ => trivial) (by intro i hi; simp at hi; omega)
    (bag_scopedYieldsFrom _ ∅ ∅ vs (c + 1))
    fun g₁ _ n hn => by
      rw [twoBody_open]
      exact scopedYields_let (Q := Q) (supply := supply)
        (Pre := fun K => True ∧ Determines K (foD (n :: [c]) [13] 0) g₁) (Sci := ∅) (Sco := ∅) (Sk := ∅)
        (So := {[13], [14]}) (s := [14]) (sc := [c]) (lo := n + 1)
        (fun _ _ pre live => ⟨trivial, Determines.extend pre.2 live⟩) (by intro i hi; simp at hi; omega)
        (bag_scopedYieldsFrom _ ∅ ∅ ws (n + 1))
        fun g₂ _ m hm => by
          rw [twoRet_open]
          exact (ret_scopedYields (Q := Q) (supply := supply) ∅
            (t := tuple [sym "Pair", foD [n, c] [13] 0, foD [m, c] [14] 0])
            (by
              intro x hx
              rw [support_tuple] at hx
              obtain ⟨t, member, hx⟩ := hx
              simp only [List.mem_cons] at member
              rcases member with rfl | rfl | rfl | member
              · rw [support_sym] at hx
                exact absurd hx (Set.notMem_empty _)
              · rw [support_foD, Set.mem_singleton_iff] at hx
                subst hx
                refine ⟨Or.inl rfl, fun i hi => ?_⟩
                simp at hi
                omega
              · rw [support_foD, Set.mem_singleton_iff] at hx
                subst hx
                refine ⟨Or.inr rfl, fun i hi => ?_⟩
                simp at hi
                omega
              · simp at member)
            (ctuple [csym "Pair", g₁, g₂])).weaken fun _ pre => determines_pair pre.1.2 pre.2
  have sitesIn : (∅ ∪ {[13]} ∪ (∅ ∪ {[14]} ∪ ∅) : Set (List ℕ)) = {[13], [14]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or, or_false]
  have sitesOut : (∅ ∪ {[13]} ∪ (∅ ∪ {[14]} ∪ {[13], [14]}) : Set (List ℕ)) = {[13], [14]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or]
    tauto
  rw [sitesIn, sitesOut] at closed
  exact closed.yields

/-- **The operand binding two names yields its pairs**, for the strategies that run it once, by the
closure under let twice. -/
theorem twoOperand_yields (vs ws : List MClosed) (c : ℕ) :
    Yields (Q := Q) (supply := supply) {[13], [14]} ((twoOperand vs ws).inst (copyAt mkeys c)) (twoValues vs ws)
      (2 * vs.length + (2 * ws.length + 1 + 3) + 3) := by
  rw [twoOperand_copy]
  have closed := yields_let_carrying (Q := Q) (supply := supply) (Pre := fun _ => True) (Post := fun _ => True)
    (Sc := ∅) (Sk := ∅ ∪ {[14]} ∪ ∅) (So := ∅ ∪ {[14]} ∪ {[13], [14]}) (s := [13]) (sc := [c]) (c := bagBody vs)
    (k := .let_ [14] (wAt c) (bagBody ws) (.ret (tuple [sym "Pair", zAt c, wAt c]))) (vals₁ := vs)
    (vals₂ := fun g₁ => ws.flatMap fun g₂ => [ctuple [csym "Pair", g₁, g₂]]) (Rc := 2 * vs.length)
    (Rk := 2 * ws.length + 1 + 3) (by simp) (by simp) (by simp) (fun _ _ _ _ => trivial)
    (bag_yieldsFrom _ ∅ ∅ vs)
    fun g₁ _ n => by
      rw [twoBody_open]
      exact yields_let_carrying (Q := Q) (supply := supply)
        (Pre := fun K => True ∧ Determines K (foD (n :: [c]) [13] 0) g₁)
        (Post := fun K => True ∧ Determines K (foD (n :: [c]) [13] 0) g₁) (Sc := ∅) (Sk := ∅)
        (So := {[13], [14]}) (s := [14]) (sc := [c]) (by simp) (by simp) (by simp)
        (fun _ _ pre live => ⟨trivial, Determines.extend pre.2 live⟩) (bag_yieldsFrom _ ∅ ∅ ws)
        fun g₂ _ m => by
          rw [twoRet_open]
          exact (ret_yields (Q := Q) (supply := supply) ∅
            (t := tuple [sym "Pair", foD [n, c] [13] 0, foD [m, c] [14] 0])
            (by
              intro x hx
              rw [support_tuple] at hx
              obtain ⟨t, member, hx⟩ := hx
              simp only [List.mem_cons] at member
              rcases member with rfl | rfl | rfl | member
              · rw [support_sym] at hx
                exact absurd hx (Set.notMem_empty _)
              · rw [support_foD, Set.mem_singleton_iff] at hx
                subst hx
                exact Or.inl rfl
              · rw [support_foD, Set.mem_singleton_iff] at hx
                subst hx
                exact Or.inr rfl
              · simp at member)
            (ctuple [csym "Pair", g₁, g₂])).weaken fun _ pre => determines_pair pre.1.2 pre.2
  have sitesIn : (∅ ∪ {[13]} ∪ (∅ ∪ {[14]} ∪ ∅) : Set (List ℕ)) = {[13], [14]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or, or_false]
  have sitesOut : (∅ ∪ {[13]} ∪ (∅ ∪ {[14]} ∪ {[13], [14]}) : Set (List ℕ)) = {[13], [14]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or]
    tauto
  rw [sitesIn, sitesOut] at closed
  exact closed.yields

/-- The sites of the resampling selector's names. -/
def freshSites : Set (List ℕ) := {[102], [1, 102, 1], [1, 102, 2]}

/-- The first use's result: fresh bindings `L₁` after the head and the result `t₁` determined as `g₁`,
their names at `S` below the floor `f₁`. -/
structure FirstS (S : Set (List ℕ)) (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (g₁ : MClosed)
    (f₁ : ℕ) : Prop where
  fresh : KeepsPrincipal (headF c) L₁
  belowL : AtBelow S f₁ (storeSupport L₁)
  belowT : AtBelow S f₁ (StoreSupport.support t₁)
  determined : Determines (headF c ++ L₁) t₁ g₁

/-- The second use's result, after the store before the second run. -/
structure SecondS (S : Set (List ℕ)) (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (n : ℕ)
    (L₂ : List (Constraint mkeys [] ())) (t₂ : MData) (g₂ : MClosed) (f₂ : ℕ) : Prop where
  fresh : KeepsPrincipal (head2 c L₁ t₁ n) L₂
  belowL : AtBelow S f₂ (storeSupport L₂)
  belowT : AtBelow S f₂ (StoreSupport.support t₂)
  determined : Determines (head2 c L₁ t₁ n ++ L₂) t₂ g₂

variable {S : Set (List ℕ)}

theorem fresh_aF (outside : ∀ s ∈ S, s ∉ freshSites) {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData}
    {g₁ : MClosed} {f₁ : ℕ} (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) :
    fo [n, c] [1, 102, 1] 0 ∉ storeSupport (headF c ++ L₁) ∧ fo [n, c] [1, 102, 1] 0 ∉ StoreSupport.support t₁ := by
  refine ⟨?_, fun h => outside _ (first.belowT _ h).1 (by simp [freshSites])⟩
  rw [storeSupport_append]
  rintro (h | h)
  · exact fo_site_ne (by decide) (mem_headF h)
  · exact outside _ (first.belowL _ h).1 (by simp [freshSites])

theorem live_store1S (outside : ∀ s ∈ S, s ∉ freshSites) {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData}
    {g₁ : MClosed} {f₁ : ℕ} (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) : Solvable (store1 c L₁ t₁ n) :=
  solvable_bind_fresh (fresh_aF outside first n).1 (fresh_aF outside first n).2 first.determined.1

theorem live_head2S (outside : ∀ s ∈ S, s ∉ freshSites) {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData}
    {g₁ : MClosed} {f₁ : ℕ} (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) : Solvable (head2 c L₁ t₁ n) := by
  obtain ⟨X, target, σ, solved⟩ := live_store1S outside first n
  refine ⟨X, target, σ, (models_append σ _ _).mpr ⟨solved, ?_⟩⟩
  intro e member
  rw [List.mem_singleton] at member
  subst member
  rfl

/-- The names of the store before the second run that lie at the operand's sites lie below its floor. -/
theorem head2_names {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData}
    {g₁ : MClosed} {f₁ : ℕ} (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) {x : Name mkeys}
    (member : x ∈ storeSupport (head2 c L₁ t₁ n)) :
    (x.key.site ∈ S ∧ ∀ s ∈ x.scopes, s < f₁) ∨ x.key.site ∈ freshSites := by
  rw [head2, store1, mem_storeSupport_snoc, mem_storeSupport_snoc, storeSupport_append, support_color, aFIn,
    support_foD] at member
  rcases member with ((h | h) | h | h) | h | h
  · rw [mem_headF h]
    exact Or.inr (by simp [freshSites])
  · exact Or.inl (first.belowL _ h)
  · rw [Set.mem_singleton_iff.mp h]
    exact Or.inr (by simp [freshSites])
  · exact Or.inl (first.belowT _ h)
  · exact absurd h (Set.notMem_empty _)
  · exact absurd h (Set.notMem_empty _)

theorem fresh_bF (outside : ∀ s ∈ S, s ∉ freshSites) {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData}
    {g₁ : MClosed} {f₁ n : ℕ} {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} {f₂ : ℕ}
    (first : FirstS S c L₁ t₁ g₁ f₁) (second : SecondS S c L₁ t₁ n L₂ t₂ g₂ f₂) (m : ℕ) :
    fo [m, c] [1, 102, 2] 0 ∉ storeSupport (head2 c L₁ t₁ n ++ L₂) ∧
      fo [m, c] [1, 102, 2] 0 ∉ StoreSupport.support t₂ := by
  refine ⟨?_, fun h => outside _ (second.belowT _ h).1 (by simp [freshSites])⟩
  rw [storeSupport_append]
  rintro (h | h)
  · rw [head2, store1, mem_storeSupport_snoc, mem_storeSupport_snoc, storeSupport_append, support_color, aFIn,
      support_foD] at h
    rcases h with ((h | h) | h | h) | h | h
    · exact fo_site_ne (by decide) (mem_headF h)
    · exact outside _ (first.belowL _ h).1 (by simp [freshSites])
    · exact fo_site_ne (by decide) (Set.mem_singleton_iff.mp h)
    · exact outside _ (first.belowT _ h).1 (by simp [freshSites])
    · exact absurd h (Set.notMem_empty _)
    · exact absurd h (Set.notMem_empty _)
  · exact outside _ (second.belowL _ h).1 (by simp [freshSites])

theorem live_store2S (outside : ∀ s ∈ S, s ∉ freshSites) {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData}
    {g₁ : MClosed} {f₁ n : ℕ} {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} {f₂ : ℕ}
    (first : FirstS S c L₁ t₁ g₁ f₁) (second : SecondS S c L₁ t₁ n L₂ t₂ g₂ f₂) (m : ℕ) :
    Solvable (store2 c L₁ t₁ n L₂ t₂ m) :=
  solvable_bind_fresh (fresh_bF outside first second m).1 (fresh_bF outside first second m).2 second.determined.1

/-- Appending an equation of a datum with itself keeps a principal solution. -/
theorem principal_append_same {K : List (Constraint mkeys [] ())} {θ : Assignment (fam mkeys) (fam mkeys)}
    (principal : Principal K θ) (a : MData) : Principal (K ++ [(a, a)]) θ := by
  refine ⟨(models_append θ K _).mpr ⟨principal.1, fun e member => ?_⟩, fun target σ solved =>
    principal.2 target σ ((models_append σ K _).mp solved).1⟩
  rw [List.mem_singleton] at member
  subst member
  rfl

/-- **A principal solution before the second run**, for every result of fresh bindings. -/
theorem principal_store1S (outside : ∀ s ∈ S, s ∉ freshSites) {c : ℕ} {L₁ : List (Constraint mkeys [] ())}
    {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ} (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) :
    ∃ θ, Principal (store1 c L₁ t₁ n) θ := by
  obtain ⟨θ₀, principal₀⟩ := principal_callIn (site := [102]) (by decide) ModeArg.written c
  obtain ⟨θ₁, principal₁⟩ := first.fresh _ (principal_append_same principal₀ color)
  exact ⟨_, principal_bind_fresh principal₁ (fresh_aF outside first n).1 (fresh_aF outside first n).2⟩

/-- The positions after the second use returns: bound at `m`, and the pair returned. -/
inductive PairContS (S : Set (List ℕ)) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop
  | returned {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ n : ℕ}
      {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} {f₂ : ℕ}
      (first : FirstS S c L₁ t₁ g₁ f₁) (second : SecondS S c L₁ t₁ n L₂ t₂ g₂ f₂) :
      PairContS S ⟨head2 c L₁ t₁ n ++ L₂, .value t₂, [frameBFAt c n], []⟩ {pairOf g₁ g₂} 2 0
  | bound {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ n : ℕ}
      {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} {f₂ : ℕ}
      (first : FirstS S c L₁ t₁ g₁ f₁) (second : SecondS S c L₁ t₁ n L₂ t₂ g₂ f₂) (m : ℕ) :
      PairContS S ⟨store2 c L₁ t₁ n L₂ t₂ m, .eval (.ret (tuple [sym "Pair", aFIn c n, bFIn c m])), [], []⟩
        {pairOf g₁ g₂} 1 0
  | done {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ n : ℕ}
      {L₂ : List (Constraint mkeys [] ())} {t₂ : MData} {g₂ : MClosed} {f₂ : ℕ}
      (first : FirstS S c L₁ t₁ g₁ f₁) (second : SecondS S c L₁ t₁ n L₂ t₂ g₂ f₂) (m : ℕ) :
      PairContS S ⟨store2 c L₁ t₁ n L₂ t₂ m, .value (tuple [sym "Pair", aFIn c n, bFIn c m]), [], []⟩
        {pairOf g₁ g₂} 0 0

noncomputable def pairContS (outside : ∀ s ∈ S, s ∉ freshSites) :
    ScopedSystem D Q supply (answers (D := D)) where
  Pos := PairContS S
  live := by
    rintro b p r f pos
    cases pos with
    | returned first second => exact second.determined.1
    | bound first second m => exact live_store2S outside first second m
    | done first second m => exact live_store2S outside first second m
  move := by
    rintro b p r f w w' bs pos reached moved
    cases pos with
    | returned first second =>
        obtain ⟨rfl, rfl⟩ := letBind_inv moved
        exact ⟨_, 0, _, {1}, (add_zero _).symm,
          Futures.single ⟨0, Nat.zero_le _, PairContS.bound first second w.scope⟩, rfl, by simp, by simp⟩
    | bound first second m =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single ⟨0, Nat.zero_le _, PairContS.done first second m⟩,
          rfl, by simp, by simp⟩
    | done first second m => exact (finished_no_move moved).elim
  progress := by
    rintro b p r f pos unfinished w _
    cases pos with
    | returned first second => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | bound first second m => exact ⟨_, _, .ret _ _ _ _ _⟩
    | done first second m => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro b p r f pos finished
    cases pos with
    | returned first second => exact absurd finished.1 (List.cons_ne_nil _ _)
    | bound first second m =>
        obtain ⟨-, t', focus⟩ := finished
        cases focus
    | @done c L₁ t₁ g₁ f₁ n L₂ t₂ g₂ f₂ first second m =>
        have pair : Determines (store2 c L₁ t₁ n L₂ t₂ m) (tuple [sym "Pair", aFIn c n, bFIn c m])
            (ctuple [csym "Pair", g₁, g₂]) := by
          refine ⟨live_store2S outside first second m, fun target σ solved => ?_⟩
          have one : instantiate σ t₁ = Rigid.includeTerm target g₁ :=
            first.determined.2 target σ fun e member => solved e (by
              simp only [store2, head2, store1, List.mem_append] at member ⊢
              tauto)
          have two : instantiate σ t₂ = Rigid.includeTerm target g₂ :=
            second.determined.2 target σ fun e member => solved e (by
              simp only [store2, List.mem_append] at member ⊢
              tauto)
          have bindA : instantiate σ (aFIn c n) = instantiate σ t₁ :=
            solved (aFIn c n, t₁) (by simp [store2, head2, store1])
          have bindB : instantiate σ (bFIn c m) = instantiate σ t₂ := solved (bFIn c m, t₂) (by simp [store2])
          show tupleAt [symAt "Pair", instantiate σ (aFIn c n), instantiate σ (bFIn c m)] = _
          rw [bindA, bindB, one, two]
          rfl
        show {pairOf g₁ g₂} = {Branch.answer (D := D) _}
        rw [answer_of_determines rfl pair]
        rfl

/-- The first use's result, the scope of its binding, and the scope of the second copy. -/
structure MidS where
  c : ℕ
  L : List (Constraint mkeys [] ())
  t : MData
  g : MClosed
  f : ℕ
  n : ℕ
  c₂ : ℕ

theorem second_scoped_exists (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy} {vals : List MClosed}
    {R : ℕ} (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (i : {i : MidS // FirstS S i.c i.L i.t i.g i.f ∧ i.f ≤ i.c₂}) :
    ∃ (h : ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) (pairContS outside)
        [frameBFAt i.1.c i.1.n] 2) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨head2 i.1.c i.1.L i.1.t i.1.n, .eval (body.inst (copyAt mkeys i.1.c₂)), [], []⟩
        (rowOf vals i.1.g) r (i.1.c₂ + 1) := by
  obtain ⟨⟨c, L₁, t₁, g₁, f₁, n, c₂⟩, first, later⟩ := i
  refine yields c₂ (pairContS outside) [frameBFAt c n] 2 (fun g₂ => {pairOf g₁ g₂}) (head2 c L₁ t₁ n) [] (c₂ + 1)
    (le_refl _) (live_head2S outside first n) ?_
    fun g₂ _ L₂ t₂ f₂ _ fresh belowL belowT determined =>
      ⟨2, le_refl 2, 0, Nat.zero_le _, PairContS.returned first ⟨fresh, belowL, belowT, determined⟩⟩
  intro x member inS s inScopes
  rcases head2_names first n member with ⟨-, below⟩ | atFresh
  · have lower : s < f₁ := below s inScopes
    have later' : f₁ ≤ c₂ := later
    show s < c₂ + 1
    omega
  · exact absurd atFresh (outside _ inS)

noncomputable def secondScoped (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (i : {i : MidS // FirstS S i.c i.L i.t i.g i.f ∧ i.f ≤ i.c₂}) :
    ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) (pairContS outside)
      [frameBFAt i.1.c i.1.n] 2 :=
  Classical.choose (second_scoped_exists outside yields i)

/-- The positions between the two uses, at the floor of the first use's result. -/
inductive MidPosS (S : Set (List ℕ)) (vals : List MClosed) (R : ℕ) :
    Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop
  | returned {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
      (first : FirstS S c L₁ t₁ g₁ f₁) :
      MidPosS S vals R ⟨headF c ++ L₁, .value t₁, [frameAFAt c], []⟩ (rowOf vals g₁) (R + 13) f₁
  | bound {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
      (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) :
      MidPosS S vals R ⟨store1 c L₁ t₁ n, .eval (.let_ [1, 102, 2] (bFc c) (.run (codeFAt c))
        (.ret (tuple [sym "Pair", aFIn c n, bFc c]))), [], []⟩ (rowOf vals g₁) (R + 12) f₁
  | running {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
      (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) :
      MidPosS S vals R ⟨store1 c L₁ t₁ n, .eval (.run (codeFAt c)), [frameBFAt c n], []⟩ (rowOf vals g₁) (R + 11) f₁
  | calling {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
      (first : FirstS S c L₁ t₁ g₁ f₁) (n : ℕ) :
      MidPosS S vals R ⟨store1 c L₁ t₁ n, .eval (.apply color), [frameBFAt c n], []⟩ (rowOf vals g₁) (R + 10) f₁

noncomputable def midSystemSIn (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    ScopedSystem D Q supply (answers (D := D)) :=
  ScopedSystem.extend (ι := {i : MidS // FirstS S i.c i.L i.t i.g i.f ∧ i.f ≤ i.c₂})
    (fun i => (secondScoped outside yields i).compose) (MidPosS S vals R)
    (by
      rintro b p r f pos
      cases pos with
      | returned first => exact first.determined.1
      | bound first n => exact live_store1S outside first n
      | running first n => exact live_store1S outside first n
      | calling first n => exact live_store1S outside first n)
    (by
      rintro b p r f w w' bs pos reached moved
      cases pos with
      | returned first =>
          obtain ⟨rfl, rfl⟩ := letBind_inv moved
          exact ⟨_, 0, _, {R + 12}, (add_zero _).symm,
            Futures.single ⟨_, by simp [World.fresh]; omega, Or.inl (MidPosS.bound first w.scope)⟩, rfl,
            by intro s hs; simp at hs; omega, by simp⟩
      | bound first n =>
          obtain ⟨rfl, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {R + 11}, (add_zero _).symm, Futures.single ⟨_, reached, Or.inl (MidPosS.running first n)⟩,
            rfl, by intro s hs; simp at hs; omega, by simp⟩
      | @running c L₁ t₁ g₁ f₁ first n =>
          obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
          have code : instantiate θ (codeFAt c) = color :=
            code_of_call (mode := "Fresh") (sc := [c]) (site := [102]) (y := sym "Fresh")
              (by simp [store1, headF, colorStoreF, callFIn, codeFAt]) principal.1
          refine ⟨{⟨store1 c L₁ t₁ n, .eval (.apply color), [frameBFAt c n], []⟩}, 0, _, {R + 10}, ?_,
            Futures.single ⟨_, reached, Or.inl (MidPosS.calling first n)⟩, rfl, by intro s hs; simp at hs; omega,
            by simp⟩
          rw [add_zero, hQ.reflect, code]
      | @calling c L₁ t₁ g₁ _ first n =>
          obtain ⟨bC, aC, split, deadC⟩ := hQ.colorSplit
          obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt body, by rw [split]; simp, live_head2S outside first n⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := [frameBFAt c n]) (ps := []) split
            (deadC · · w.scope (store1 c L₁ t₁ n))
          obtain ⟨r, bounded, root⟩ := Classical.choose_spec
            (second_scoped_exists outside yields ⟨⟨c, L₁, t₁, g₁, f, n, w.scope⟩, first, reached⟩)
          refine ⟨{plug [frameBFAt c n] ⟨head2 c L₁ t₁ n, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            _, _, {r + 1 + 2}, ?_,
            Futures.single ⟨w.scope + 1, by simp [World.fresh],
              Or.inr ⟨⟨⟨c, L₁, t₁, g₁, f, n, w.scope⟩, first, reached⟩,
                Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩⟩, rfl,
            by intro s hs; simp at hs ⊢; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
          rfl)
    (by
      rintro b p r f pos unfinished w _
      cases pos with
      | returned first => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
      | bound first n => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | running first n =>
          obtain ⟨θ, principal⟩ := principal_store1S outside first n
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling first n =>
          obtain ⟨_, _, split, _⟩ := hQ.colorSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by rw [split]; simp, live_head2S outside first n⟩⟩)
    (by
      rintro b p r f pos finished
      cases pos with
      | returned first => exact absurd finished.1 (List.cons_ne_nil _ _)
      | bound first n =>
          obtain ⟨-, t', focus⟩ := finished
          cases focus
      | running first n => exact absurd finished.1 (List.cons_ne_nil _ _)
      | calling first n => exact absurd finished.1 (List.cons_ne_nil _ _))

theorem first_scoped_existsIn (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (c c₁ : ℕ) :
    ∃ (h : ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) (midSystemSIn outside hQ yields)
        [frameAFAt c] (R + 13)) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨headF c, .eval (body.inst (copyAt mkeys c₁)), [], []⟩ (prodOf vals) r (c₁ + 1) :=
  yields c₁ (midSystemSIn outside hQ yields) [frameAFAt c] (R + 13) (rowOf vals) (headF c) [] (c₁ + 1) (le_refl _)
    (live_colorStoreF .written c)
    (fun x member inS => absurd (show x.key.site ∈ freshSites by rw [mem_headF member]; simp [freshSites])
      (outside _ inS))
    fun _ _ L₁ t₁ f₁ _ fresh belowL belowT determined =>
      ⟨R + 13, le_refl _, f₁, le_refl _, Or.inl (MidPosS.returned ⟨fresh, belowL, belowT, determined⟩)⟩

noncomputable def firstScopedIn (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (c c₁ : ℕ) :
    ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) (midSystemSIn outside hQ yields)
      [frameAFAt c] (R + 13) :=
  Classical.choose (first_scoped_existsIn outside hQ yields c c₁)

/-- The positions of the resampling selector before its first use, at floor zero. -/
inductive FreshPrefixS (vals : List MClosed) (R : ℕ) : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop
  | called : FreshPrefixS vals R ⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩ (prodOf vals) (2 * R + 18) 0
  | entered (c : ℕ) : FreshPrefixS vals R (cb c [] (useOf (sym "Fresh")) [] [] freshE) (prodOf vals) (2 * R + 17) 0
  | running (c : ℕ) :
      FreshPrefixS vals R ⟨callFIn [] (sym "Fresh") c, .eval (.run (codeFAt c)), [frameAFAt c], []⟩ (prodOf vals)
        (2 * R + 16) 0
  | calling (c : ℕ) :
      FreshPrefixS vals R ⟨callFIn [] (sym "Fresh") c, .eval (.apply color), [frameAFAt c], []⟩ (prodOf vals)
        (2 * R + 15) 0

/-- **The scoped system of the resampling selector, for every operand that yields with scopes.** -/
noncomputable def freshSystemSIn (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    ScopedSystem D Q supply (answers (D := D)) :=
  ScopedSystem.extend (ι := ℕ × ℕ) (fun i => (firstScopedIn outside hQ yields i.1 i.2).compose) (FreshPrefixS vals R)
    (by
      rintro b p r f pos
      cases pos with
      | called => exact live_nil
      | entered c => exact live_callFIn .written c
      | running c => exact live_callFIn .written c
      | calling c => exact live_callFIn .written c)
    (by
      rintro b p r f w w' bs pos reached moved
      cases pos with
      | called =>
          obtain ⟨bF, aF, split, deadF⟩ := hQ.freshSplit
          obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨freshE, by rw [split]; simp, live_callFIn .written w.scope⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := []) (ps := []) split (deadF · · w.scope)
          refine ⟨{cb w.scope [] (useOf (sym "Fresh")) [] [] freshE}, _, _, {2 * R + 17}, ?_,
            Futures.single ⟨0, Nat.zero_le _, Or.inl (FreshPrefixS.entered w.scope)⟩, rfl,
            by intro s hs; simp at hs; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
      | entered c =>
          obtain ⟨rfl, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {2 * R + 16}, (add_zero _).symm,
            Futures.single ⟨0, Nat.zero_le _, Or.inl (FreshPrefixS.running c)⟩, rfl, by intro s hs; simp at hs; omega,
            by simp⟩
      | running c =>
          obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
          have code : instantiate θ (codeFAt c) = color :=
            code_of_call (mode := "Fresh") (sc := [c]) (site := [102])
              (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
          refine ⟨{⟨callFIn [] (sym "Fresh") c, .eval (.apply color), [frameAFAt c], []⟩}, 0, _, {2 * R + 15}, ?_,
            Futures.single ⟨0, Nat.zero_le _, Or.inl (FreshPrefixS.calling c)⟩, rfl, by intro s hs; simp at hs; omega,
            by simp⟩
          rw [add_zero, hQ.reflect, code]
      | calling c =>
          obtain ⟨bC, aC, split, deadC⟩ := hQ.colorSplit
          obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt body, by rw [split]; simp, live_colorStoreF .written c⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := [frameAFAt c]) (ps := []) split
            (deadC · · w.scope (callFIn [] (sym "Fresh") c))
          obtain ⟨r, bounded, root⟩ := Classical.choose_spec (first_scoped_existsIn outside hQ yields c w.scope)
          refine ⟨{plug [frameAFAt c] ⟨headF c, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            _, _, {r + 1 + (R + 13)}, ?_,
            Futures.single ⟨w.scope + 1, by simp [World.fresh],
              Or.inr ⟨(c, w.scope), Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩⟩, rfl,
            by intro s hs; simp at hs ⊢; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
          rfl)
    (by
      rintro b p r f pos unfinished w _
      cases pos with
      | called =>
          obtain ⟨_, _, split, _⟩ := hQ.freshSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨freshE, by rw [split]; simp, live_callFIn .written w.scope⟩⟩
      | entered c => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | running c =>
          obtain ⟨θ, principal⟩ := principal_callIn (site := [102]) (by decide) .written c
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling c =>
          obtain ⟨_, _, split, _⟩ := hQ.colorSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by rw [split]; simp, live_colorStoreF .written c⟩⟩)
    (by
      rintro b p r f pos finished
      obtain ⟨-, t, focus⟩ := finished
      cases pos <;> cases focus)

/-- **By name, in every program carrying the selector, every operand that yields with scopes is used
through the product of its values**: if the operand's code, copied at every scope `c`, yields `vals` with scopes from the floor `c + 1`, its names at
sites away from the selector's, then every run of `(use Fresh (color))` answers exactly `(Pair g₁ g₂)`
once for each pair of values. Its second run binds its names at scopes above every scope of the first. -/
theorem name_outcomes_in (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    SharedWorld.Outcomes D Q supply (start "Fresh") = {prodBag vals vals} := by
  rw [← prodOf_eq]
  exact (freshSystemSIn outside hQ yields).outcomes_paused (b := ⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩)
    (Or.inl FreshPrefixS.called) ⟨0, 0, sp⟩ (Nat.zero_le _) (dead := 0) (by simp)

/-- The scoped system between the two uses, in the selector program. -/
noncomputable def midSystemS (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy} {vals : List MClosed}
    {R : ℕ} (yields : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    ScopedSystem D (Pat body) supply (answers (D := D)) :=
  midSystemSIn outside (patSelector body) yields

theorem first_scoped_exists (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy} {vals : List MClosed}
    {R : ℕ} (yields : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (c c₁ : ℕ) :
    ∃ (h : ScopedHandoff (Q := Pat body) (supply := supply) (obs := answers (D := D)) (midSystemS outside yields)
        [frameAFAt c] (R + 13)) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨headF c, .eval (body.inst (copyAt mkeys c₁)), [], []⟩ (prodOf vals) r (c₁ + 1) :=
  first_scoped_existsIn outside (patSelector body) yields c c₁

noncomputable def firstScoped (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy} {vals : List MClosed}
    {R : ℕ} (yields : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (c c₁ : ℕ) :
    ScopedHandoff (Q := Pat body) (supply := supply) (obs := answers (D := D)) (midSystemS outside yields)
      [frameAFAt c] (R + 13) :=
  firstScopedIn outside (patSelector body) yields c c₁

/-- **The scoped system of the resampling selector, for every operand that yields with scopes**, in the
selector program. -/
noncomputable def freshSystemS (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    ScopedSystem D (Pat body) supply (answers (D := D)) :=
  freshSystemSIn outside (patSelector body) yields

/-- **By name, every operand that yields with scopes is used through the product of its values**: if the
operand's code, copied at every scope `c`, yields `vals` with scopes from the floor `c + 1`, its names at
sites away from the selector's, then every run of `(use Fresh (color))` answers exactly `(Pair g₁ g₂)`
once for each pair of values. Its second run binds its names at scopes above every scope of the first. -/
theorem name_outcomes_scoped (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy} {vals : List MClosed}
    {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    SharedWorld.Outcomes D (Pat body) supply (start "Fresh") = {prodBag vals vals} :=
  name_outcomes_in outside (patSelector body) yields

/-- **All three strategies, in every program carrying the selector**: as `strategies_exact`, for every
program whose equations include the selector's and `(color)`'s, matched alone, beside any others. -/
theorem strategies_exact_in {S : Set (List ℕ)} (outsideS : ∀ s ∈ S, s ∉ shareSites)
    (outsideV : ∀ s ∈ S, s ∉ valueSites) (outsideF : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R R' : ℕ}
    (once : ∀ c, Yields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (twice : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R' (c + 1)) :
    SharedWorld.Outcomes D Q supply (start "Share") = {diagBag vals} ∧
      SharedWorld.Outcomes D Q supply (start "Value") = {diagBag vals} ∧
      SharedWorld.Outcomes D Q supply (start "Fresh") = {prodBag vals vals} :=
  ⟨need_outcomes_in outsideS hQ once, value_outcomes_in outsideV hQ once, name_outcomes_in outsideF hQ twice⟩

/-- **All three strategies are exact for every operand that yields under both interfaces**: if every copy
of `(color)` yields `vals` (for the strategies that run it once) and yields `vals` with scopes (for the
one that runs it twice), at sites away from the selector's, then by need and by value every run answers
exactly the diagonal of `vals`, and by name exactly their product. Every operand built from bags,
returned data, failure, let, choice and writes by the closure laws satisfies both. -/
theorem strategies_exact {S : Set (List ℕ)} (outsideS : ∀ s ∈ S, s ∉ shareSites)
    (outsideV : ∀ s ∈ S, s ∉ valueSites) (outsideF : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R R' : ℕ}
    (once : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (twice : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R' (c + 1)) :
    SharedWorld.Outcomes D (Pat body) supply (start "Share") = {diagBag vals} ∧
      SharedWorld.Outcomes D (Pat body) supply (start "Value") = {diagBag vals} ∧
      SharedWorld.Outcomes D (Pat body) supply (start "Fresh") = {prodBag vals vals} :=
  ⟨need_outcomes outsideS once, value_outcomes_any outsideV once, name_outcomes_scoped outsideF twice⟩

/-- The operand that binds a name, by name, from the general theorem. -/
theorem name_letOperand_scoped (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (letOperand vs)) supply (start "Fresh") = {prodBag vs vs} :=
  name_outcomes_scoped (S := {[13]}) (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; simp [freshSites])
    fun c => letOperand_scopedYields vs c

/-- **By name, the operand that binds a name answers exactly the product**: every run of
`(use Fresh (color))` with `(color)` defined as `(let $z (superpose vs) $z)` answers `(Pair g₁ g₂)` once
for each pair of values of the bag. Each run binds `$z` at a scope at or above its floor, and the second
run's floor lies above every scope of the first. -/
theorem name_letOperand (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (letOperand vs)) supply (start "Fresh") = {prodBag vs vs} :=
  name_letOperand_scoped vs

/-- **The operand that binds a name, under all three strategies**: by need and by value the diagonal
of its values, by name their product, each exactly, on every run. -/
theorem letOperand_outcomes (vs : List MClosed) :
    SharedWorld.Outcomes D (Pat (letOperand vs)) supply (start "Share") = {diagBag vs} ∧
      SharedWorld.Outcomes D (Pat (letOperand vs)) supply (start "Value") = {diagBag vs} ∧
      SharedWorld.Outcomes D (Pat (letOperand vs)) supply (start "Fresh") = {prodBag vs vs} :=
  ⟨need_letOperand vs, value_letOperand vs, name_letOperand vs⟩

/-- **By name, the operand binding two names answers exactly the product of its values**: every run of
`(use Fresh (color))` with `(color)` defined as `(let $z (superpose vs) (let $w (superpose ws) (Pair $z $w)))`
answers `(Pair p₁ p₂)` once for each pair of its values `p₁`, `p₂`. Each run binds two names, at scopes at
or above its floor. -/
theorem name_twoOperand (vs ws : List MClosed) :
    SharedWorld.Outcomes D (Pat (twoOperand vs ws)) supply (start "Fresh") =
      {prodBag (twoValues vs ws) (twoValues vs ws)} :=
  name_outcomes_scoped (S := {[13], [14]})
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [freshSites])
    fun c => twoOperand_scopedYields vs ws c

/-- By need, the operand binding two names answers exactly the diagonal of its values. -/
theorem need_twoOperand (vs ws : List MClosed) :
    SharedWorld.Outcomes D (Pat (twoOperand vs ws)) supply (start "Share") = {diagBag (twoValues vs ws)} :=
  need_outcomes (S := {[13], [14]})
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [shareSites])
    fun c => twoOperand_yields vs ws c

/-- By value, the operand binding two names answers exactly the diagonal of its values. -/
theorem value_twoOperand (vs ws : List MClosed) :
    SharedWorld.Outcomes D (Pat (twoOperand vs ws)) supply (start "Value") = {diagBag (twoValues vs ws)} :=
  value_outcomes_any (S := {[13], [14]})
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [valueSites])
    fun c => twoOperand_yields vs ws c

/-- **The operand binding two names, under all three strategies**: by need and by value the diagonal of
its values, by name their product, each exactly, on every run. -/
theorem twoOperand_outcomes (vs ws : List MClosed) :
    SharedWorld.Outcomes D (Pat (twoOperand vs ws)) supply (start "Share") = {diagBag (twoValues vs ws)} ∧
      SharedWorld.Outcomes D (Pat (twoOperand vs ws)) supply (start "Value") = {diagBag (twoValues vs ws)} ∧
      SharedWorld.Outcomes D (Pat (twoOperand vs ws)) supply (start "Fresh") =
        {prodBag (twoValues vs ws) (twoValues vs ws)} :=
  strategies_exact
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [shareSites])
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [valueSites])
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [freshSites])
    (fun c => twoOperand_yields vs ws c) (fun c => twoOperand_scopedYields vs ws c)

/-- **By name, a revision between the uses reaches the second use, for operands that bind names**: paused
once the first use returned a result determined as `g₁` (after fresh bindings below the floor `f₁`), in a
world whose scope has reached that floor, under any revision of `(color)` whose copies yield `vals` with
scopes, every run answers exactly `(Pair g₁ g₂)` once for each value `g₂` of the revision. -/
theorem name_resume_between_scoped (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
    (first : FirstS S c L₁ t₁ g₁ f₁) (w : World mkeys [] ()) (reached : f₁ ≤ w.scope)
    {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D (Pat body) supply ⟨w, ⟨headF c ++ L₁, .value t₁, [frameAFAt c], []⟩ ::ₘ dead⟩ =
      {rowBag g₁ vals} := by
  rw [rowBag_eq]
  exact (midSystemS outside yields).outcomes_paused (Or.inl (MidPosS.returned first)) w reached deadAll

/-- **A revision that binds more names**: paused once the first use of `(let $z (superpose vs) $z)`,
copied at `c₁`, returned `g₁` with `$z` bound at the scope `n`, revising `(color)` to
`(let $z (superpose vs') (let $w (superpose ws') (Pair $z $w)))` answers exactly `(Pair g₁ p)` once for
each value `p` of the revision. The revision binds `$z` again, at a later scope. -/
theorem name_letOperand_revised_two (vs' ws' : List MClosed) {c c₁ n : ℕ} {g₁ : MClosed} (later : c₁ < n)
    (w : World mkeys [] ()) (reached : n + 1 ≤ w.scope) {dead : Multiset (Branch mkeys [] () MTy)}
    (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D (Pat (twoOperand vs' ws')) supply
      ⟨w, ⟨headF c ++ [(zIn c₁ n, incl g₁)], .value (zIn c₁ n), [frameAFAt c], []⟩ ::ₘ dead⟩ =
      {rowBag g₁ (twoValues vs' ws')} := by
  have names : AtBelow {[13], [14]} (n + 1) (StoreSupport.support (zIn c₁ n)) := by
    intro x hx
    rw [zIn, support_foD, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨Or.inl rfl, fun i hi => ?_⟩
    simp at hi
    omega
  have fresh : fo [n, c₁] [13] 0 ∉ storeSupport (headF c) := fun h => fo_site_ne (by decide) (mem_headF h)
  have freshD : fo [n, c₁] [13] 0 ∉ StoreSupport.support (incl g₁) := by
    rw [support_inclM]
    exact Set.notMem_empty _
  have live : Solvable (headF c ++ [(zIn c₁ n, incl g₁)]) :=
    solvable_bind_fresh fresh freshD (live_colorStoreF .written c)
  refine name_resume_between_scoped (S := {[13], [14]}) (L₁ := [(zIn c₁ n, incl g₁)])
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [freshSites])
    (fun c' => twoOperand_scopedYields vs' ws' c')
    ⟨(FreshBindings.snoc .nil (by rw [List.append_nil]; exact fresh) freshD).keepsPrincipal, ?_, names, live,
      fun target σ solved => ?_⟩
    w reached deadAll
  · intro x hx
    rw [storeSupport_singleton] at hx
    rcases hx with hx | hx
    · exact names x hx
    · rw [support_inclM] at hx
      exact absurd hx (Set.notMem_empty _)
  · have bound : instantiate σ (zIn c₁ n) = instantiate σ (incl g₁) := solved (zIn c₁ n, incl g₁) (by simp)
    rw [bound, incl, Rigid.instantiate_include]

/-! ### The pause reached: a step test with a live revision -/

theorem cb_colorAt_letOperand (vs : List MClosed) (n : ℕ) (K : List (Constraint mkeys [] ()))
    (fs : List (Frame mkeys [] () MTy)) (ps : List (MData × Comp mkeys [] () MTy)) :
    cb n K color fs ps (colorAt (letOperand vs)) = ⟨K ++ [(color, color)], .eval (letOperandAt n vs), fs, ps⟩ := by
  show (⟨K ++ [(instantiate (copyAt mkeys n) color, color)], .eval ((letOperand vs).inst (copyAt mkeys n)), fs, ps⟩ :
    Branch mkeys [] () MTy) = _
  rw [letOperand_copy]
  rfl

/-- A use by name called at scope `k` enters the resampling selector. -/
theorem enter_fresh (body : Comp mkeys [] () MTy) (k h : ℕ) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    Move D (Pat body) supply ⟨k, h, spaces⟩ ⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩ ⟨k + 1, h, spaces⟩
      (cb k [] (useOf (sym "Fresh")) [] [] freshE ::ₘ (cb k [] (useOf (sym "Fresh")) [] [] (colorAt body) ::ₘ
        cb k [] (useOf (sym "Fresh")) [] [] shareE ::ₘ cb k [] (useOf (sym "Fresh")) [] [] valueE ::ₘ 0)) := by
  have moved := Move.apply (D := D) (P := Pat body) (supply := supply) ⟨k, h, spaces⟩ [] (useOf (sym "Fresh")) [] []
    ⟨freshE, by simp [Pat], live_callFIn .written k⟩
  rw [bagAt_freshOf] at moved
  exact moved

/-- The first use returned: `$z`, copied at scope 1 and bound at scope 2, holds `g₁`. -/
def pausedFirst (g₁ : MClosed) : Branch mkeys [] () MTy :=
  ⟨headF 0 ++ [(zIn 1 2, incl g₁)], .value (zIn 1 2), [frameAFAt 0], []⟩

/-- The dead alternatives at that pause: the other equations at both calls. -/
def deadPause (body : Comp mkeys [] () MTy) : Multiset (Branch mkeys [] () MTy) :=
  deadColorAt 1 (callFIn [] (sym "Fresh") 0) [frameAFAt 0] +
    (cb 0 [] (useOf (sym "Fresh")) [] [] (colorAt body) ::ₘ cb 0 [] (useOf (sym "Fresh")) [] [] shareE ::ₘ
      cb 0 [] (useOf (sym "Fresh")) [] [] valueE ::ₘ 0)

theorem deadPause_dead (body : Comp mkeys [] () MTy) : ∀ b ∈ deadPause body, ¬ Solvable b.store := by
  intro b member
  rcases Multiset.mem_add.mp member with h | h
  · exact deadColorF_dead _ _ _ b h
  · exact deadFreshCallIn (body := body) .written 0 b h

/-- **The pause is reached**: under `(color)` defined as `(let $z (superpose (g₁)) $z)`, a run of
`(use Fresh (color))` returns its first use. -/
theorem name_first_returned (g₁ : MClosed) :
    Runs D (Pat (letOperand [g₁])) supply (start "Fresh")
      ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ := by
  obtain ⟨θ, principal⟩ := principal_callIn (site := [102]) (by decide) ModeArg.written 0
  have code : instantiate θ (codeFAt 0) = color :=
    code_of_call (mode := "Fresh") (sc := [0]) (site := [102])
      (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
  have ran := Move.run (D := D) (P := Pat (letOperand [g₁])) (supply := supply) ⟨1, 0, sp⟩
    (callFIn [] (sym "Fresh") 0) (codeFAt 0) [frameAFAt 0] [] θ principal
  rw [code] at ran
  have called := Move.apply (D := D) (P := Pat (letOperand [g₁])) (supply := supply) ⟨1, 0, sp⟩
    (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []
    ⟨colorAt (letOperand [g₁]), by simp [Pat], live_colorStoreF .written 0⟩
  rw [bagAt_color, cb_colorAt_letOperand] at called
  have fresh : fo [2, 1] [13] 0 ∉ storeSupport (headF 0) := fun h => fo_site_ne (by decide) (mem_headF h)
  have live : Solvable (headF 0 ++ [(zIn 1 2, incl g₁)]) :=
    solvable_bind_fresh fresh (by rw [support_inclM]; exact Set.notMem_empty _) (live_colorStoreF .written 0)
  have final : (⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ (deadColorAt 1 (callFIn [] (sym "Fresh") 0) [frameAFAt 0] +
      ((cb 0 [] (useOf (sym "Fresh")) [] [] (colorAt (letOperand [g₁])) ::ₘ
        cb 0 [] (useOf (sym "Fresh")) [] [] shareE ::ₘ cb 0 [] (useOf (sym "Fresh")) [] [] valueE ::ₘ 0) + 0))⟩ :
      Config mkeys [] () MTy) = ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ := by
    rw [add_zero]
    rfl
  rw [← final]
  refine .head (stepMany live_nil (enter_fresh (letOperand [g₁]) 0 0 sp)) ?_
  refine .head (stepOne (live_callFIn .written 0) (.letStart _ _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_callFIn .written 0) ran) ?_
  refine .head (stepMany (live_callFIn .written 0) called) ?_
  refine .head (stepOne (live_colorStoreF .written 0) (.letStart _ _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_colorStoreF .written 0) (.ret _ _ _ _ _)) ?_
  refine .head (stepOne (live_colorStoreF .written 0) (.letBind _ _ _ _ _ _ _ _)) ?_
  exact .single (stepOne live (.ret _ _ _ _ _))

/-- **A step test with a live revision, across name counts**: under `(color)` defined as
`(let $z (superpose (g₁)) $z)`, a run of `(use Fresh (color))` returns its first use; revised there to
`(let $z (superpose vs') (let $w (superpose ws') (Pair $z $w)))`, every run answers exactly `g₁` paired
once with each value of the revision. -/
theorem name_revised_two_reached (g₁ : MClosed) (vs' ws' : List MClosed) :
    Runs D (Pat (letOperand [g₁])) supply (start "Fresh")
        ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ ∧
      SharedWorld.Outcomes D (Pat (twoOperand vs' ws')) supply
        ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ = {rowBag g₁ (twoValues vs' ws')} :=
  ⟨name_first_returned g₁, name_letOperand_revised_two vs' ws' (c := 0) (c₁ := 1) (n := 2) (by decide) _ le_rfl
    (deadPause_dead _)⟩

/-- A use by value called at scope `k` enters the by-value selector. -/
theorem enter_value (body : Comp mkeys [] () MTy) (k h : ℕ) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    Move D (Pat body) supply ⟨k, h, spaces⟩ ⟨[], .eval (.apply (call "Value")), [], []⟩ ⟨k + 1, h, spaces⟩
      (cb k [] (call "Value") [] [] valueE ::ₘ (cb k [] (call "Value") [] [] (colorAt body) ::ₘ
        cb k [] (call "Value") [] [] shareE ::ₘ cb k [] (call "Value") [] [] freshE ::ₘ 0)) := by
  have moved := Move.apply (D := D) (P := Pat body) (supply := supply) ⟨k, h, spaces⟩ [] (call "Value") [] []
    ⟨valueE, by simp [Pat], solvable_of_append (live_callVIn k)⟩
  rw [bagAt_valueOf] at moved
  exact moved

/-- The by-value pause: the bag's value `g₁` bound at scope 2. -/
def pausedValue (g₁ : MClosed) : Branch mkeys [] () MTy := ⟨vStoreT 0 [] (incl g₁) 2, .eval (restV1 0 2), [], []⟩

/-- The dead alternatives at that pause: the other equations at both calls. -/
def deadValuePause (body : Comp mkeys [] () MTy) : Multiset (Branch mkeys [] () MTy) :=
  deadColorAt 1 (callVIn 0) [frameVAt 0] +
    (cb 0 [] (call "Value") [] [] (colorAt body) ::ₘ cb 0 [] (call "Value") [] [] shareE ::ₘ
      cb 0 [] (call "Value") [] [] freshE ::ₘ 0)

theorem deadValuePause_dead (body : Comp mkeys [] () MTy) : ∀ b ∈ deadValuePause body, ¬ Solvable b.store := by
  intro b member
  rcases Multiset.mem_add.mp member with h | h
  · exact deadColorF_dead _ _ _ b h
  · exact deadValueCall body 0 b h

/-- **The by-value pause is reached**: under `(color)` defined as `(superpose (g₁))`, a run of
`(use Value (color))` binds the value `g₁`. -/
theorem value_bound_reached (g₁ : MClosed) :
    Runs D (Pat (bagBody [g₁])) supply (start "Value")
      ⟨⟨3, 0, sp⟩, pausedValue g₁ ::ₘ deadValuePause (bagBody [g₁])⟩ := by
  obtain ⟨θ, principal⟩ := principal_callIn (site := [103]) (by decide) ModeArg.written 0
  have code : instantiate θ (codeVAt 0) = color :=
    code_of_call (mode := "Value") (sc := [0]) (site := [103]) (y := sym "Value")
      (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
  have ran := Move.run (D := D) (P := Pat (bagBody [g₁])) (supply := supply) ⟨1, 0, sp⟩ (callVIn 0) (codeVAt 0)
    [frameVAt 0] [] θ principal
  rw [code] at ran
  have called := Move.apply (D := D) (P := Pat (bagBody [g₁])) (supply := supply) ⟨1, 0, sp⟩ (callVIn 0) color
    [frameVAt 0] [] ⟨colorAt (bagBody [g₁]), by simp [Pat], live_callVIn 0⟩
  rw [bagAt_color, cb_colorAt_bag] at called
  have final : (⟨⟨3, 0, sp⟩, pausedValue g₁ ::ₘ (deadColorAt 1 (callVIn 0) [frameVAt 0] +
      ((cb 0 [] (call "Value") [] [] (colorAt (bagBody [g₁])) ::ₘ cb 0 [] (call "Value") [] [] shareE ::ₘ
        cb 0 [] (call "Value") [] [] freshE ::ₘ 0) + 0))⟩ : Config mkeys [] () MTy) =
      ⟨⟨3, 0, sp⟩, pausedValue g₁ ::ₘ deadValuePause (bagBody [g₁])⟩ := by
    rw [add_zero]
    rfl
  rw [← final]
  refine .head (stepMany live_nil (enter_value (bagBody [g₁]) 0 0 sp)) ?_
  refine .head (stepOne (solvable_of_append (live_callVIn 0)) (.letStart _ _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (solvable_of_append (live_callVIn 0)) ran) ?_
  refine .head (stepMany (solvable_of_append (live_callVIn 0)) called) ?_
  refine .head (stepOne (live_callVIn 0) (.ret _ _ _ _ _)) ?_
  exact .single (stepOne (live_callVIn 0) (.letBind _ _ _ _ _ _ _ _))

/-- **A step test with a live revision, by value**: under `(color)` defined as `(superpose (g₁))`, a run of
`(use Value (color))` binds `g₁`; revised there to any operand at all, every run answers exactly
`(Pair g₁ g₁)`. -/
theorem value_revised_reached (g₁ : MClosed) (body : Comp mkeys [] () MTy) :
    Runs D (Pat (bagBody [g₁])) supply (start "Value")
        ⟨⟨3, 0, sp⟩, pausedValue g₁ ::ₘ deadValuePause (bagBody [g₁])⟩ ∧
      SharedWorld.Outcomes D (Pat body) supply ⟨⟨3, 0, sp⟩, pausedValue g₁ ::ₘ deadValuePause (bagBody [g₁])⟩ =
        {{pairOf g₁ g₁}} := by
  refine ⟨value_bound_reached g₁, value_resume_after (S := ∅) (by simp)
    ⟨by intro x hx; simp [storeSupport] at hx, ?_, ?_⟩ 2 _ (deadValuePause_dead _)⟩
  · intro x hx
    change x ∈ StoreSupport.support (Rigid.includeTerm (fam mkeys) g₁) at hx
    rw [support_incl] at hx
    simp at hx
  · rw [List.append_nil]
    exact determines_incl (live_callVIn 0) g₁

end ScopedName

/-! ## By need and by value, for every operand that yields with scopes -/

section ScopedNeedValue

variable {S : Set (List ℕ)}

theorem need_scoped_exists {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (k d c : ℕ) :
    ∃ (h : ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
        (shareCont (Q := Q) (supply := supply) outside).toScoped (memoAt k d) 6) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨headS k, .eval (body.inst (copyAt mkeys c)), [], []⟩ (diagOf vals) r (c + 1) :=
  yields c (shareCont outside).toScoped (memoAt k d) 6 (fun g => {pairOf g g}) (headS k) [] (c + 1) (le_refl _)
    (live_colorStoreS .written k) (fun x hx inS => absurd inS (headS_outside outside k x hx))
    fun _ _ _ _ _ _ _ belowL belowT determined =>
      ⟨6, le_refl 6, 0, Nat.zero_le _,
        ShareCont.returned ⟨fun x hx => (belowL x hx).1, fun x hx => (belowT x hx).1, determined⟩, rfl⟩

/-- The operand's scoped hand-off at the cell `d` of the call at `k`, copied at scope `c`. -/
noncomputable def needScoped {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (k d c : ℕ) : ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      (shareCont (Q := Q) (supply := supply) outside).toScoped (memoAt k d) 6 :=
  Classical.choose (need_scoped_exists outside yields k d c)

theorem needScoped_root {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    (k d c : ℕ) : ∃ r, r ≤ R ∧
      (needScoped outside yields k d c).Pos ⟨headS k, .eval (body.inst (copyAt mkeys c)), [], []⟩ (diagOf vals) r
        (c + 1) :=
  Classical.choose_spec (need_scoped_exists outside yields k d c)

/-- **The scoped system of the sharing selector**, for every operand that yields with scopes, in every
program carrying the selector. -/
noncomputable def needSystemScopedIn {body : Comp mkeys [] () MTy} (hQ : SelectorProgram Q body)
    {vals : List MClosed} {R : ℕ} (outside : ∀ s ∈ S, s ∉ shareSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    ScopedSystem D Q supply (answers (D := D)) :=
  ScopedSystem.extend (ι := ℕ × ℕ × ℕ) (fun i => (needScoped outside yields i.1 i.2.1 i.2.2).compose)
    (fun b p r f => SharePrefix vals R b p r ∧ f = 0)
    (by
      rintro b p r f ⟨pos, -⟩
      cases pos with
      | called => exact live_nil
      | entered k => exact live_callSIn .written k
      | delayed k d => exact live_callSIn .written k
      | demanded k d => exact live_callSIn .written k
      | running k d => exact live_callSIn .written k
      | calling k d => exact live_callSIn .written k)
    (by
      rintro b p r f w w' bs ⟨pos, rfl⟩ reached moved
      cases pos with
      | called =>
          obtain ⟨bS, aS, split, deadS⟩ := hQ.shareSplit
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨shareE, by rw [split]; simp, live_callSIn .written w.scope⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := []) (ps := []) split (deadS · · w.scope)
          refine ⟨{cb w.scope [] (useOf (sym "Share")) [] [] shareE}, _, _, {R + 12}, ?_,
            Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨SharePrefix.entered w.scope, rfl⟩⟩, rfl, by intro s hs; simp at hs; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
      | entered k =>
          obtain ⟨-, rfl⟩ := delay_inv moved
          exact ⟨_, 0, _, {R + 11}, (add_zero _).symm, Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨SharePrefix.delayed k w.scope, rfl⟩⟩,
            rfl, by intro s hs; simp at hs; omega, by simp⟩
      | delayed k d =>
          obtain ⟨-, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {R + 10}, (add_zero _).symm, Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨SharePrefix.demanded k d, rfl⟩⟩,
            rfl, by intro s hs; simp at hs; omega, by simp⟩
      | demanded k d =>
          obtain ⟨-, rfl⟩ := forceOne_inv rfl moved
          exact ⟨_, 0, _, {R + 9}, (add_zero _).symm, Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨SharePrefix.running k d, rfl⟩⟩,
            rfl, by intro s hs; simp at hs; omega, by simp⟩
      | running k d =>
          obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
          have code : instantiate θ (codeSAt k) = color :=
            code_of_call (mode := "Share") (sc := [k]) (site := [101])
              (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
          refine ⟨{⟨callSIn [] (sym "Share") k, .eval (.apply color), memoAt k d, []⟩}, 0, _, {R + 8}, ?_,
            Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨SharePrefix.calling k d, rfl⟩⟩, rfl, by intro s hs; simp at hs; omega, by simp⟩
          rw [add_zero, hQ.reflect, code]
      | calling k d =>
          obtain ⟨bC, aC, split, deadC⟩ := hQ.colorSplit
          obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt body, by rw [split]; simp, live_colorStoreS .written k⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := memoAt k d) (ps := []) split
            (deadC · · w.scope (callSIn [] (sym "Share") k))
          obtain ⟨r, bounded, root⟩ := needScoped_root outside yields k d w.scope
          refine ⟨{plug (memoAt k d) ⟨headS k, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            _, _, {r + 1 + 6}, ?_,
            Futures.single ⟨w.scope + 1, by simp [World.fresh],
              Or.inr ⟨(k, d, w.scope), Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩⟩, rfl,
            by intro s hs; simp at hs ⊢; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
          rfl)
    (by
      rintro b p r f ⟨pos, -⟩ unfinished w _
      cases pos with
      | called =>
          obtain ⟨_, _, split, _⟩ := hQ.shareSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨shareE, by rw [split]; simp, live_callSIn .written w.scope⟩⟩
      | entered k => exact ⟨_, _, .delay _ _ _ _ _ _ _ _⟩
      | delayed k d => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | demanded k d => exact ⟨_, _, .forcePending _ _ _ (cellAt k d) _ _ [] [] fun _ _ _ => rfl⟩
      | running k d =>
          obtain ⟨θ, principal⟩ := principal_callIn (site := [101]) (by decide) ModeArg.written k
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling k d =>
          obtain ⟨_, _, split, _⟩ := hQ.colorSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by rw [split]; simp, live_colorStoreS .written k⟩⟩)
    (by
      rintro b p r f ⟨pos, -⟩ finished
      obtain ⟨-, t, focus⟩ := finished
      cases pos <;> cases focus)


/-- **By need, every operand that yields with scopes is used through the diagonal of its values**, in
every program carrying the selector. -/
theorem need_outcomes_scoped_in (outside : ∀ s ∈ S, s ∉ shareSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    SharedWorld.Outcomes D Q supply (start "Share") = {diagBag vals} := by
  rw [diagBag_eq]
  exact (needSystemScopedIn hQ outside yields).outcomes_paused
    (b := ⟨[], .eval (.apply (useOf (sym "Share"))), [], []⟩) (Or.inl ⟨SharePrefix.called, rfl⟩) ⟨0, 0, sp⟩
    (Nat.zero_le _) (dead := 0) (by simp)

theorem value_scoped_exists {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) (k c : ℕ) :
    ∃ (h : ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
        (valueCont (Q := Q) (supply := supply) outside).toScoped [frameVAt k] 8) (r : ℕ),
      r ≤ R ∧ h.Pos ⟨colorStoreV k, .eval (body.inst (copyAt mkeys c)), [], []⟩ (diagOf vals) r (c + 1) :=
  yields c (valueCont outside).toScoped [frameVAt k] 8 (fun g => {pairOf g g}) (colorStoreV k) [] (c + 1) (le_refl _)
    (live_callVIn k) (fun x hx inS => absurd inS (headV_outside outside k x hx))
    fun _ _ _ _ _ _ _ belowL belowT determined =>
      ⟨8, le_refl 8, 0, Nat.zero_le _,
        ValueCont.returned ⟨fun x hx => (belowL x hx).1, fun x hx => (belowT x hx).1, determined⟩, rfl⟩

noncomputable def valueScoped {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) (k c : ℕ) :
    ScopedHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      (valueCont (Q := Q) (supply := supply) outside).toScoped [frameVAt k] 8 :=
  Classical.choose (value_scoped_exists outside yields k c)

theorem valueScoped_root {body : Comp mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) (k c : ℕ) :
    ∃ r, r ≤ R ∧ (valueScoped outside yields k c).Pos ⟨colorStoreV k, .eval (body.inst (copyAt mkeys c)), [], []⟩
      (diagOf vals) r (c + 1) :=
  Classical.choose_spec (value_scoped_exists outside yields k c)

/-- **The scoped system of the by-value selector**, for every operand that yields with scopes, in every
program carrying the selector. -/
noncomputable def valueSystemScopedIn {body : Comp mkeys [] () MTy} (hQ : SelectorProgram Q body)
    {vals : List MClosed} {R : ℕ} (outside : ∀ s ∈ S, s ∉ valueSites)
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    ScopedSystem D Q supply (answers (D := D)) :=
  ScopedSystem.extend (ι := ℕ × ℕ) (fun i => (valueScoped outside yields i.1 i.2).compose)
    (fun b p r f => ValuePrefix vals R b p r ∧ f = 0)
    (by
      rintro b p r f ⟨pos, -⟩
      cases pos with
      | called => exact live_nil
      | entered k => exact solvable_of_append (live_callVIn k)
      | running k => exact solvable_of_append (live_callVIn k)
      | calling k => exact solvable_of_append (live_callVIn k))
    (by
      rintro b p r f w w' bs ⟨pos, rfl⟩ reached moved
      cases pos with
      | called =>
          obtain ⟨bV, aV, split, deadV⟩ := hQ.valueSplit
          obtain ⟨-, rfl⟩ := apply_inv moved ⟨valueE, by rw [split]; simp, solvable_of_append (live_callVIn w.scope)⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := []) (ps := []) split (deadV · · w.scope)
          refine ⟨{cb w.scope [] (call "Value") [] [] valueE}, _, _, {R + 12}, ?_,
            Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨ValuePrefix.entered w.scope, rfl⟩⟩, rfl, by intro s hs; simp at hs; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
      | entered k =>
          obtain ⟨-, rfl⟩ := letStart_inv moved
          exact ⟨_, 0, _, {R + 11}, (add_zero _).symm, Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨ValuePrefix.running k, rfl⟩⟩, rfl,
            by intro s hs; simp at hs; omega, by simp⟩
      | running k =>
          obtain ⟨θ, principal, -, rfl⟩ := run_inv moved
          have code : instantiate θ (codeVAt k) = color :=
            code_of_call (mode := "Value") (sc := [k]) (site := [103]) (y := sym "Value")
              (List.mem_append_right _ (List.mem_singleton_self _)) principal.1
          refine ⟨{⟨callVIn k, .eval (.apply color), [frameVAt k], []⟩}, 0, _, {R + 10}, ?_,
            Futures.single ⟨0, Nat.zero_le _, Or.inl ⟨ValuePrefix.calling k, rfl⟩⟩, rfl, by intro s hs; simp at hs; omega, by simp⟩
          rw [add_zero, hQ.reflect, code]
      | calling k =>
          obtain ⟨bC, aC, split, deadC⟩ := hQ.colorSplit
          obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt body, by rw [split]; simp, live_callVIn k⟩
          obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := [frameVAt k]) (ps := []) split
            (deadC · · w.scope (callVIn k))
          obtain ⟨r, bounded, root⟩ := valueScoped_root outside yields k w.scope
          refine ⟨{plug [frameVAt k] ⟨colorStoreV k, .eval (body.inst (copyAt mkeys w.scope)), [], []⟩},
            _, _, {r + 1 + 8}, ?_,
            Futures.single ⟨w.scope + 1, by simp [World.fresh],
              Or.inr ⟨(k, w.scope), Or.inl ⟨_, r, rfl, root, eval_unfinished, rfl⟩⟩⟩, rfl,
            by intro s hs; simp at hs ⊢; omega, deadAll⟩
          rw [eqn, Multiset.singleton_add]
          rfl)
    (by
      rintro b p r f ⟨pos, -⟩ unfinished w _
      cases pos with
      | called =>
          obtain ⟨_, _, split, _⟩ := hQ.valueSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨valueE, by rw [split]; simp, solvable_of_append (live_callVIn w.scope)⟩⟩
      | entered k => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
      | running k =>
          obtain ⟨θ, principal⟩ := principal_callIn (site := [103]) (by decide) .written k
          exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
      | calling k =>
          obtain ⟨_, _, split, _⟩ := hQ.colorSplit
          exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt body, by rw [split]; simp, live_callVIn k⟩⟩)
    (by
      rintro b p r f ⟨pos, -⟩ finished
      obtain ⟨-, t, focus⟩ := finished
      cases pos <;> cases focus)


/-- **By value, every operand that yields with scopes is used through the diagonal of its values**, in
every program carrying the selector. -/
theorem value_outcomes_scoped_in (outside : ∀ s ∈ S, s ∉ valueSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    SharedWorld.Outcomes D Q supply (start "Value") = {diagBag vals} := by
  rw [diagBag_eq]
  exact (valueSystemScopedIn hQ outside yields).outcomes_paused
    (b := ⟨[], .eval (.apply (call "Value")), [], []⟩) (Or.inl ⟨ValuePrefix.called, rfl⟩) ⟨0, 0, sp⟩
    (Nat.zero_le _) (dead := 0) (by simp)

/-- **One interface for all three strategies**: in every program carrying the selector, every operand
whose copies yield `vals` with scopes, at sites away from the selector's, is used through the diagonal
of its values by need and by value, and through their product by name. -/
theorem strategies_scoped_in {S : Set (List ℕ)} (outsideS : ∀ s ∈ S, s ∉ shareSites)
    (outsideV : ∀ s ∈ S, s ∉ valueSites) (outsideF : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    SharedWorld.Outcomes D Q supply (start "Share") = {diagBag vals} ∧
      SharedWorld.Outcomes D Q supply (start "Value") = {diagBag vals} ∧
      SharedWorld.Outcomes D Q supply (start "Fresh") = {prodBag vals vals} :=
  ⟨need_outcomes_scoped_in outsideS hQ yields, value_outcomes_scoped_in outsideV hQ yields,
    name_outcomes_in outsideF hQ yields⟩

end ScopedNeedValue

/-! ## The boundary: an operand that reads a space -/

section ReadBoundary

/-- The pattern of the rows read. -/
def rowP : MData := foD [] [15] 0

/-- **An operand that reads a space**: `(match seen $y $y)`, which returns every row of `seen`. -/
def readOperand : Comp mkeys [] () MTy := .query spSeen rowP (.ret rowP)

/-- The continuation that answers each finished alternative itself. -/
noncomputable def answerSystem : PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.ofAnswers
    (fun b G r => Branch.Finished (D := D) b ∧ Solvable b.store ∧ G = {Branch.answer (D := D) b} ∧ r = 0)
    (fun pos => pos.2.1)
    (by
      rintro ⟨K, focus, frames, ps⟩ G r w w' bs ⟨⟨rfl, t, rfl⟩, -, -, -⟩ moved
      exact (finished_no_move moved).elim)
    (fun pos unfinished _ => absurd pos.1 unfinished)
    (fun pos _ => pos.2.2.1)

/-- The continuation with no positions. -/
def noSystem : PredictionSystem D Q supply (answers (D := D)) where
  Pos _ _ _ := False
  live := fun h => h.elim
  move := fun h => h.elim
  progress := fun h => h.elim
  answer := fun h => h.elim

/-- The world at scope `n` whose space `seen` holds the rows `rows`, and nothing else. -/
noncomputable def seenWorld (n : ℕ) (rows : Multiset (Row mkeys [] ())) : World mkeys [] () :=
  ⟨n, 0, setSpace (fun _ => 0) seenAddr rows⟩

/-- A row holding the closed atom `g`. -/
def rowOfClosed (g : MClosed) : Row mkeys [] () := ⟨incl g, []⟩

theorem live_read (n : ℕ) (g : MClosed) : Solvable ([] ++ rowUse n (rowOfClosed g) rowP) := by
  have row : rowUse n (rowOfClosed g) rowP = [(rowP, incl g)] := by
    simp [rowUse, rowOfClosed, copyStore, incl, Rigid.instantiate_include]
  rw [row]
  exact solvable_bind_fresh (K := []) (by simp [storeSupport]) (by rw [support_inclM]; exact Set.notMem_empty _)
    live_nil

/-- **An operand that reads a space yields no fixed list of values**: `(match seen $y $y)` satisfies the
yielding interface, on which the laws of the strategies rest, for no list of values and no rank. With
`seen` empty, a run answers nothing, so an exact prediction yields nothing; with one row in `seen`, the
run reaches a finished alternative, which yielding nothing cannot hand on. -/
theorem read_not_yields (S : Set (List ℕ)) (vals : List MClosed) (R : ℕ) :
    ¬ Yields (Q := Q) (supply := supply) S readOperand vals R := by
  intro yields
  have addressed : Determines [] spSeen seenAddr := determines_incl live_nil seenAddr
  rcases vals with _ | ⟨g, rest⟩
  · -- yielding nothing: with one row the run finishes, with nowhere to hand its result
    obtain ⟨h, r, -, root⟩ := yields noSystem [] 0 (fun _ => 0) [] [] live_nil
      (by intro x hx; simp [storeSupport] at hx) (fun g member => by simp at member)
    have moved : Move D Q supply (seenWorld 0 {rowOfClosed seenAddr}) ⟨[], .eval readOperand, [], []⟩
        (seenWorld 0 {rowOfClosed seenAddr}).fresh
        {⟨[] ++ rowUse 0 (rowOfClosed seenAddr) rowP, .eval (.ret rowP), [], []⟩} := by
      have := Move.query (D := D) (P := Q) (supply := supply) (seenWorld 0 {rowOfClosed seenAddr}) [] spSeen rowP
        (.ret rowP) [] [] seenAddr addressed
      simpa [seenWorld, setSpace_same, readOperand] using this
    obtain ⟨L, dead, P, R', split, futures, -, -, deadAll⟩ := h.move root moved
    have memberL : (⟨[] ++ rowUse 0 (rowOfClosed seenAddr) rowP, .eval (.ret rowP), [], []⟩ :
        Branch mkeys [] () MTy) ∈ L := by
      have mem : (⟨[] ++ rowUse 0 (rowOfClosed seenAddr) rowP, .eval (.ret rowP), [], []⟩ :
          Branch mkeys [] () MTy) ∈ L + dead := by
        rw [← split]
        exact Multiset.mem_singleton_self _
      rcases Multiset.mem_add.mp mem with inL | inDead
      · exact inL
      · exact absurd (live_read 0 seenAddr) (deadAll _ inDead)
    obtain ⟨p₁, -, r₁, -, pos₁, -⟩ := futures.extract memberL
    obtain ⟨L', dead', P', R'', split', futures', -, -, deadAll'⟩ := h.move pos₁ (.ret (seenWorld 0 0) _ _ _ _)
    have memberL' : (⟨[] ++ rowUse 0 (rowOfClosed seenAddr) rowP, .value rowP, [], []⟩ : Branch mkeys [] () MTy) ∈ L' := by
      have mem : (⟨[] ++ rowUse 0 (rowOfClosed seenAddr) rowP, .value rowP, [], []⟩ : Branch mkeys [] () MTy) ∈
          L' + dead' := by
        rw [← split']
        exact Multiset.mem_singleton_self _
      rcases Multiset.mem_add.mp mem with inL | inDead
      · exact inL
      · exact absurd (live_read 0 seenAddr) (deadAll' _ inDead)
    obtain ⟨p₂, -, r₂, -, pos₂, -⟩ := futures'.extract memberL'
    obtain ⟨rc, -, posc⟩ := h.handoff pos₂ ⟨rfl, rowP, rfl⟩
    exact posc
  · -- yielding a value: with `seen` empty the run answers nothing, so the prediction is empty
    obtain ⟨h, r, -, root⟩ := yields answerSystem [] 0 (fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed)))
      [] [] live_nil (by intro x hx; simp [storeSupport] at hx)
      (fun g' _ L t _ _ determined => by
        refine ⟨0, le_refl 0, ?_⟩
        show Branch.Finished (D := D) _ ∧ Solvable _ ∧ _ = _ ∧ _ = _
        exact ⟨⟨rfl, t, rfl⟩, determined.1,
          by rw [answer_of_determines (b := plug [] ⟨[] ++ L, .value t, [], []⟩) rfl determined], rfl⟩)
    have moved : Move D Q supply (seenWorld 0 0) ⟨[], .eval readOperand, [], []⟩ (seenWorld 0 0).fresh 0 := by
      have := Move.query (D := D) (P := Q) (supply := supply) (seenWorld 0 0) [] spSeen rowP (.ret rowP) [] []
        seenAddr addressed
      simpa [seenWorld, setSpace_same, readOperand] using this
    obtain ⟨L, dead, P, R', split, futures, count, -, -⟩ := h.move root moved
    have emptyL : L = 0 := (by simpa using split.symm : L = 0 ∧ dead = 0).1
    subst emptyL
    rw [futures.eq_zero rfl] at count
    simp [answers] at count

/-- **Nor with scopes**: `(match seen $y $y)` satisfies the scoped yielding interface, on which the law
of resampling rests, for no list of values, rank or floor; the same two worlds decide it. -/
theorem read_not_scopedYields (S : Set (List ℕ)) (vals : List MClosed) (R lo : ℕ) :
    ¬ ScopedYields (Q := Q) (supply := supply) S readOperand vals R lo := by
  intro yields
  have addressed : Determines [] spSeen seenAddr := determines_incl live_nil seenAddr
  rcases vals with _ | ⟨g, rest⟩
  · obtain ⟨h, r, -, root⟩ := yields noSystem.toScoped [] 0 (fun _ => 0) [] [] lo (le_refl _) live_nil
      (by intro x hx; simp [storeSupport] at hx) (fun g member => by simp at member)
    have moved : Move D Q supply (seenWorld lo {rowOfClosed seenAddr}) ⟨[], .eval readOperand, [], []⟩
        (seenWorld lo {rowOfClosed seenAddr}).fresh
        {⟨[] ++ rowUse lo (rowOfClosed seenAddr) rowP, .eval (.ret rowP), [], []⟩} := by
      have := Move.query (D := D) (P := Q) (supply := supply) (seenWorld lo {rowOfClosed seenAddr}) [] spSeen rowP
        (.ret rowP) [] [] seenAddr addressed
      simpa [seenWorld, setSpace_same, readOperand] using this
    obtain ⟨L, dead, P, R', split, futures, -, -, deadAll⟩ := h.move root (le_refl _) moved
    have memberL : (⟨[] ++ rowUse lo (rowOfClosed seenAddr) rowP, .eval (.ret rowP), [], []⟩ :
        Branch mkeys [] () MTy) ∈ L := by
      have mem : (⟨[] ++ rowUse lo (rowOfClosed seenAddr) rowP, .eval (.ret rowP), [], []⟩ :
          Branch mkeys [] () MTy) ∈ L + dead := by
        rw [← split]
        exact Multiset.mem_singleton_self _
      rcases Multiset.mem_add.mp mem with inL | inDead
      · exact inL
      · exact absurd (live_read lo seenAddr) (deadAll _ inDead)
    obtain ⟨p₁, -, r₁, -, ⟨f₁, le₁, pos₁⟩, -⟩ := futures.extract memberL
    obtain ⟨L', dead', P', R'', split', futures', -, -, deadAll'⟩ :=
      h.move pos₁ le₁ (.ret (seenWorld lo {rowOfClosed seenAddr}).fresh _ _ _ _)
    have memberL' : (⟨[] ++ rowUse lo (rowOfClosed seenAddr) rowP, .value rowP, [], []⟩ :
        Branch mkeys [] () MTy) ∈ L' := by
      have mem : (⟨[] ++ rowUse lo (rowOfClosed seenAddr) rowP, .value rowP, [], []⟩ : Branch mkeys [] () MTy) ∈
          L' + dead' := by
        rw [← split']
        exact Multiset.mem_singleton_self _
      rcases Multiset.mem_add.mp mem with inL | inDead
      · exact inL
      · exact absurd (live_read lo seenAddr) (deadAll' _ inDead)
    obtain ⟨p₂, -, r₂, -, ⟨f₂, -, pos₂⟩, -⟩ := futures'.extract memberL'
    obtain ⟨rc, -, fc, -, posc, -⟩ := h.handoff pos₂ ⟨rfl, rowP, rfl⟩
    exact posc
  · obtain ⟨h, r, -, root⟩ := yields answerSystem.toScoped [] 0
      (fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))) [] [] lo (le_refl _) live_nil
      (by intro x hx; simp [storeSupport] at hx)
      (fun g' _ L t f₁ _ _ _ _ determined => by
        refine ⟨0, le_refl 0, 0, Nat.zero_le _, ?_, rfl⟩
        show Branch.Finished (D := D) _ ∧ Solvable _ ∧ _ = _ ∧ _ = _
        exact ⟨⟨rfl, t, rfl⟩, determined.1,
          by rw [answer_of_determines (b := plug [] ⟨[] ++ L, .value t, [], []⟩) rfl determined], rfl⟩)
    have moved : Move D Q supply (seenWorld lo 0) ⟨[], .eval readOperand, [], []⟩ (seenWorld lo 0).fresh 0 := by
      have := Move.query (D := D) (P := Q) (supply := supply) (seenWorld lo 0) [] spSeen rowP (.ret rowP) [] []
        seenAddr addressed
      simpa [seenWorld, setSpace_same, readOperand] using this
    obtain ⟨L, dead, P, R', split, futures, count, -, -⟩ := h.move root (le_refl _) moved
    have emptyL : L = 0 := (by simpa using split.symm : L = 0 ∧ dead = 0).1
    subst emptyL
    rw [futures.eq_zero rfl] at count
    simp [answers] at count

/-! ### Reading a space, indexed by the world -/

/-- **A forced first step keeps the outcomes**: from a configuration that is not quiescent and has only
one successor, the outcomes are those of the successor. -/
theorem outcomes_forced {C₀ C₁ : Config mkeys [] () MTy} (step : Step D Q supply C₀ C₁)
    (only : ∀ C', Step D Q supply C₀ C' → C' = C₁) (moving : ¬ Config.Quiescent (D := D) Q supply C₀) :
    SharedWorld.Outcomes D Q supply C₀ = SharedWorld.Outcomes D Q supply C₁ := by
  ext A
  constructor
  · rintro ⟨C, run, quiet, rfl⟩
    rcases Relation.ReflTransGen.cases_head run with rfl | ⟨C', first, rest⟩
    · exact absurd quiet moving
    · rw [only C' first] at rest
      exact ⟨C, rest, quiet, rfl⟩
  · rintro ⟨C, run, quiet, rfl⟩
    exact ⟨C, .head step run, quiet, rfl⟩

/-- The alternative that read the row holding `g` at scope `n`, about to return it, and having returned it. -/
def readRet (n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨[] ++ rowUse n (rowOfClosed g) rowP, .eval (.ret rowP), [], []⟩
def readValue (n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨[] ++ rowUse n (rowOfClosed g) rowP, .value rowP, [], []⟩

theorem answer_readValue (n : ℕ) (g : MClosed) : Branch.answer (D := D) (readValue n g) = {g} := by
  refine answer_of_determines rfl ⟨live_read n g, fun target σ solved => ?_⟩
  have bound : instantiate σ rowP = instantiate σ (instantiate (copyAt mkeys n) (incl g)) :=
    solved (rowP, instantiate (copyAt mkeys n) (incl g))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  rw [bound, incl, Rigid.instantiate_include, Rigid.instantiate_include]

/-- The readers of the rows holding `gs`, each answering its row. -/
noncomputable def readSystem (gs : List MClosed) (n : ℕ) : PredictionSystem D Q supply (answers (D := D)) :=
  PredictionSystem.ofAnswers
    (fun b G r => ∃ g ∈ gs, ((b = readRet n g ∧ r = 1) ∨ (b = readValue n g ∧ r = 0)) ∧
      G = {({g} : Set MClosed)})
    (by
      rintro b G r ⟨g, -, (⟨rfl, -⟩ | ⟨rfl, -⟩), -⟩ <;> exact live_read n g)
    (by
      rintro b G r w w' bs ⟨g, member, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩ moved
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, {0}, (add_zero _).symm, Futures.single ⟨g, member, Or.inr ⟨rfl, rfl⟩, rfl⟩, by simp, by simp⟩
      · exact (finished_no_move moved).elim)
    (by
      rintro b G r ⟨g, -, (⟨rfl, -⟩ | ⟨rfl, -⟩), -⟩ unfinished w
      · exact ⟨_, _, .ret _ _ _ _ _⟩
      · exact absurd ⟨rfl, _, rfl⟩ unfinished)
    (by
      rintro b G r ⟨g, -, (⟨rfl, -⟩ | ⟨rfl, -⟩), rfl⟩ finished
      · obtain ⟨-, t, focus⟩ := finished
        cases focus
      · rw [answer_readValue])

theorem read_futures (gs : List MClosed) (n : ℕ) : ∀ hs : List MClosed, (∀ g ∈ hs, g ∈ gs) →
    Futures (readSystem (Q := Q) (supply := supply) gs n).Pos ((hs.map (readRet n) : List _) : Multiset _)
      (hs.map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum ((hs.map fun _ => 1 : List ℕ) : Multiset ℕ)
  | [], _ => by simpa using Futures.zero
  | h :: rest, sub => by
      have tail := read_futures gs n rest fun g member => sub g (List.mem_cons_of_mem h member)
      have head : (readSystem (Q := Q) (supply := supply) gs n).Pos (readRet n h) {({h} : Set MClosed)} 1 :=
        ⟨h, sub h (List.mem_cons_self ..), Or.inl ⟨rfl, rfl⟩, rfl⟩
      simpa using Futures.cons head tail

/-- **Reading a space is exact once indexed by the world**: from a world whose space `seen` holds rows
with the closed atoms `gs`, and nothing else, every run of `(match seen $y $y)` answers exactly one answer
`g` for each row. What fails at the boundary is a prediction independent of the world, not exactness. -/
theorem read_outcomes (gs : List MClosed) :
    SharedWorld.Outcomes D Q supply
        ⟨seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _), {⟨[], .eval readOperand, [], []⟩}⟩ =
      {(gs.map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum} := by
  have addressed : Determines [] spSeen seenAddr := determines_incl live_nil seenAddr
  let C₁ : Config mkeys [] () MTy :=
    ⟨(seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _)).fresh, ((gs.map (readRet 0) : List _) : Multiset _)⟩
  have branches : ((((gs.map rowOfClosed : List _) : Multiset (Row mkeys [] ())).map fun r =>
      (⟨[] ++ rowUse 0 r rowP, .eval (.ret rowP), [], []⟩ : Branch mkeys [] () MTy)) + 0) =
      ((gs.map (readRet 0) : List _) : Multiset _) := by
    rw [add_zero, Multiset.map_coe, List.map_map]
    rfl
  have queried := Move.query (D := D) (P := Q) (supply := supply) (seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _))
    [] spSeen rowP (.ret rowP) [] [] seenAddr addressed
  rw [show (seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _)).spaces seenAddr =
    ((gs.map rowOfClosed : List _) : Multiset _) from by simp [seenWorld, setSpace_same]] at queried
  have step : Step D Q supply ⟨seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _), {⟨[], .eval readOperand, [], []⟩}⟩ C₁ :=
    Step.of_eq rfl branches.symm live_nil queried
  rw [outcomes_forced step ?_ ?_]
  · exact (readSystem (Q := Q) (supply := supply) gs 0).answer_outcomes
      ⟨_, _, 0, _, (add_zero _).symm, read_futures gs 0 gs fun _ h => h, by simp [answers], by simp⟩
  · intro C' st
    obtain ⟨w', bs, moved, rfl⟩ := step_of_live (dead := 0) (by simp) st
    cases moved with
    | query _ _ _ _ _ _ h determined =>
        have same : seenAddr = h := by
          obtain ⟨X, tg, σ, -⟩ := (live_nil : Solvable ([] : List (Constraint mkeys [] ())))
          have read := determined.2 tg σ (fun _ member => by cases member)
          rw [spSeen, Rigid.instantiate_include] at read
          exact Rigid.include_injective _ _ _ read
        subst same
        rw [show (seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _)).spaces seenAddr =
          ((gs.map rowOfClosed : List _) : Multiset _) from by simp [seenWorld, setSpace_same]]
        exact congrArg (Config.mk _) branches
  · intro quiet
    exact quiet _ (Multiset.mem_singleton_self _) live_nil _ _ queried

/-- **A single successor keeps the prediction**: an alternative of a hand-off system that moves to one
live alternative leaves that alternative at a position with the same prediction, for the answers. -/
theorem handoff_single_step {cont : PredictionSystem D Q supply (answers (D := D))}
    {sfx : List (Frame mkeys [] () MTy)} {B : ℕ} (h : HandoffSystem cont sfx B) {b b' : Branch mkeys [] () MTy}
    {p : Multiset (Set MClosed)} {r : ℕ} {w w' : World mkeys [] ()} (pos : h.Pos b p r)
    (moved : Move D Q supply w b w' {b'}) (live : Solvable b'.store) : ∃ r', h.Pos b' p r' := by
  obtain ⟨L, dead, P, R, split, futures, count, -, deadAll⟩ := h.move pos moved
  have mem : b' ∈ L + dead := by
    rw [← split]
    exact Multiset.mem_singleton_self _
  have inL : b' ∈ L := (Multiset.mem_add.mp mem).resolve_right fun d => deadAll _ d live
  obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem inL
  have counted := congrArg Multiset.card split
  simp only [Multiset.card_singleton, Multiset.card_add, Multiset.card_cons] at counted
  have empty : L' = 0 := Multiset.card_eq_zero.mp (by omega)
  subst empty
  obtain ⟨r', pos'⟩ := futures.singleton_inv
  simp only [answers, zero_add] at count
  exact ⟨r', count ▸ pos'⟩

/-- The pattern of the handle made. -/
def handleP : MData := foD [] [17] 0

/-- **An operand that makes a space**: `(new-space $h $h)`, which binds a fresh space handle and returns it. -/
def newOperand : Comp mkeys [] () MTy := .new [17] handleP (.ret handleP)

/-- **An operand that makes a space yields no fixed list of values**, when the handles supplied are
distinct: `(new-space $h $h)` satisfies the yielding interface for no list of values and no rank. Run
from the handle counter `0` it answers the first handle, and from `1` the second; a prediction that does
not consult the counter cannot be exact for both. -/
theorem new_not_yields (distinct : supply 0 ≠ supply 1) (S : Set (List ℕ)) (vals : List MClosed) (R : ℕ) :
    ¬ Yields (Q := Q) (supply := supply) S newOperand vals R := by
  intro yields
  obtain ⟨h, r, -, root⟩ := yields answerSystem [] 0 (fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed)))
    [] [] live_nil (by intro x hx; simp [storeSupport] at hx)
    (fun g' _ L t _ _ determined => by
      refine ⟨0, le_refl 0, ?_⟩
      show Branch.Finished (D := D) _ ∧ Solvable _ ∧ _ = _ ∧ _ = _
      exact ⟨⟨rfl, t, rfl⟩, determined.1,
        by rw [answer_of_determines (b := plug [] ⟨[] ++ L, .value t, [], []⟩) rfl determined], rfl⟩)
  have walk : ∀ i : ℕ, (vals.map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum =
      {({supply i} : Set MClosed)} := by
    intro i
    have fresh : fo [0] [17] 0 ∉ storeSupport ([] : List (Constraint mkeys [] ())) := by simp [storeSupport]
    have freshD : fo [0] [17] 0 ∉ StoreSupport.support (incl (supply i)) := by
      rw [support_inclM]
      exact Set.notMem_empty _
    have live : Solvable ([] ++ [(foD [0] [17] 0, incl (supply i))]) := solvable_bind_fresh fresh freshD live_nil
    have made : Move D Q supply ⟨0, i, sp⟩ ⟨[], .eval newOperand, [], []⟩ ⟨1, i + 1, sp⟩
        {⟨[] ++ [(foD [0] [17] 0, incl (supply i))], .eval (.ret (foD [0] [17] 0)), [], []⟩} :=
      Move.new ⟨0, i, sp⟩ [] [17] handleP (.ret handleP) [] []
    obtain ⟨r₁, pos₁⟩ := handoff_single_step h root made live
    obtain ⟨r₂, pos₂⟩ := handoff_single_step h pos₁ (Move.ret ⟨1, i + 1, sp⟩ _ _ _ _) live
    obtain ⟨rc, -, posc⟩ := h.handoff pos₂ ⟨rfl, _, rfl⟩
    have answered := posc.2.2.1
    rw [answered]
    congr 1
    refine answer_of_determines (b := plug [] ⟨[] ++ [(foD [0] [17] 0, incl (supply i))], .value (foD [0] [17] 0), [], []⟩)
      rfl ⟨live, fun target σ solved => ?_⟩
    have bound : instantiate σ (foD [0] [17] 0) = instantiate σ (incl (supply i)) :=
      solved (foD [0] [17] 0, incl (supply i)) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [bound, incl, Rigid.instantiate_include]
  have same := (walk 0).symm.trans (walk 1)
  rw [Multiset.singleton_inj, Set.singleton_eq_singleton_iff] at same
  exact distinct same

/-- **With one handle supplied every time, the operand that makes a space does yield it**: the control
for `new_not_yields`, at any sites including the handle's. -/
theorem new_yields_constant {c : MClosed} (constant : ∀ i, supply i = c) {S : Set (List ℕ)} (inS : [17] ∈ S) :
    Yields (Q := Q) (supply := supply) S newOperand [c] 2 := by
  intro cont sfx B f K ps live outside entry
  have freshK : ∀ n, fo [n] [17] 0 ∉ storeSupport K := fun n h => outside _ h inS
  have freshD : ∀ n, fo [n] [17] 0 ∉ StoreSupport.support (incl c) := fun n h => by
    rw [support_inclM] at h
    exact h
  have liveB : ∀ n, Solvable (K ++ [(foD [n] [17] 0, incl c)]) := fun n =>
    solvable_bind_fresh (freshK n) (freshD n) live
  have handed : ∀ n, ∃ rc ≤ B, cont.Pos (plug sfx ⟨K ++ [(foD [n] [17] 0, incl c)], .value (foD [n] [17] 0), [], ps⟩)
      (f c) rc := by
    intro n
    have sites : SitesIn S [(foD [n] [17] 0, incl c)] := by
      intro x hx
      rw [storeSupport_singleton, support_foD, support_inclM, Set.union_empty, Set.mem_singleton_iff] at hx
      rw [hx]
      exact inS
    refine entry c (List.mem_singleton_self c) _ _ sites ?_ ⟨liveB n, fun target σ solved => ?_⟩
    · intro x hx
      rw [support_foD, Set.mem_singleton_iff] at hx
      rw [hx]
      exact inS
    · have bound : instantiate σ (foD [n] [17] 0) = instantiate σ (incl c) :=
        solved (foD [n] [17] 0, incl c) (by simp)
      rw [bound, incl, Rigid.instantiate_include]
  refine ⟨{
    Pos := fun b p r => p = f c ∧ ((b = ⟨K, .eval newOperand, [], ps⟩ ∧ r = 2) ∨
      (∃ n, b = ⟨K ++ [(foD [n] [17] 0, incl c)], .eval (.ret (foD [n] [17] 0)), [], ps⟩ ∧ r = 1) ∨
      (∃ n, b = ⟨K ++ [(foD [n] [17] 0, incl c)], .value (foD [n] [17] 0), [], ps⟩ ∧ r = 0))
    live := by
      rintro b p r ⟨-, ⟨rfl, -⟩ | ⟨n, rfl, -⟩ | ⟨n, rfl, -⟩⟩
      · exact live
      · exact liveB n
      · exact liveB n
    move := by
      rintro b p r w w' bs ⟨rfl, ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩⟩ moved
      · cases moved
        refine ⟨_, 0, _, {1}, (add_zero _).symm, Futures.single ⟨rfl, Or.inr (Or.inl ⟨w.scope, ?_, rfl⟩)⟩, rfl,
          by simp, by simp⟩
        rw [constant]
        rfl
      · obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨_, 0, _, {0}, (add_zero _).symm, Futures.single ⟨rfl, Or.inr (Or.inr ⟨n, rfl, rfl⟩)⟩, rfl, by simp,
          by simp⟩
      · exact (finished_no_move moved).elim
    progress := by
      rintro b p r ⟨-, ⟨rfl, -⟩ | ⟨n, rfl, -⟩ | ⟨n, rfl, -⟩⟩ unfinished w
      · exact ⟨_, _, .new _ _ _ _ _ _ _⟩
      · exact ⟨_, _, .ret _ _ _ _ _⟩
      · exact absurd ⟨rfl, _, rfl⟩ unfinished
    handoff := by
      rintro b p r ⟨rfl, ⟨rfl, -⟩ | ⟨n, rfl, -⟩ | ⟨n, rfl, -⟩⟩ finished
      · obtain ⟨-, t, focus⟩ := finished
        cases focus
      · obtain ⟨-, t, focus⟩ := finished
        cases focus
      · exact handed n }, 2, le_refl 2, by simp, Or.inl ⟨rfl, rfl⟩⟩

/-- **What yielding forces on the operand that makes a space**: if `(new-space $h $h)` yields `vals`, then
for every handle counter `i` its values sum to the single answer `supply i`. -/
theorem new_yields_walk {S : Set (List ℕ)} {vals : List MClosed} {R : ℕ}
    (yields : Yields (Q := Q) (supply := supply) S newOperand vals R) (i : ℕ) :
    (vals.map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum = {({supply i} : Set MClosed)} := by
  obtain ⟨h, r, -, root⟩ := yields answerSystem [] 0 (fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed)))
    [] [] live_nil (by intro x hx; simp [storeSupport] at hx)
    (fun g' _ L t _ _ determined => by
      refine ⟨0, le_refl 0, ?_⟩
      show Branch.Finished (D := D) _ ∧ Solvable _ ∧ _ = _ ∧ _ = _
      exact ⟨⟨rfl, t, rfl⟩, determined.1,
        by rw [answer_of_determines (b := plug [] ⟨[] ++ L, .value t, [], []⟩) rfl determined], rfl⟩)
  have fresh : fo [0] [17] 0 ∉ storeSupport ([] : List (Constraint mkeys [] ())) := by simp [storeSupport]
  have freshD : fo [0] [17] 0 ∉ StoreSupport.support (incl (supply i)) := by
    rw [support_inclM]
    exact Set.notMem_empty _
  have live : Solvable ([] ++ [(foD [0] [17] 0, incl (supply i))]) := solvable_bind_fresh fresh freshD live_nil
  have made : Move D Q supply ⟨0, i, sp⟩ ⟨[], .eval newOperand, [], []⟩ ⟨1, i + 1, sp⟩
      {⟨[] ++ [(foD [0] [17] 0, incl (supply i))], .eval (.ret (foD [0] [17] 0)), [], []⟩} :=
    Move.new ⟨0, i, sp⟩ [] [17] handleP (.ret handleP) [] []
  obtain ⟨r₁, pos₁⟩ := handoff_single_step h root made live
  obtain ⟨r₂, pos₂⟩ := handoff_single_step h pos₁ (Move.ret ⟨1, i + 1, sp⟩ _ _ _ _) live
  obtain ⟨rc, -, posc⟩ := h.handoff pos₂ ⟨rfl, _, rfl⟩
  have answered := posc.2.2.1
  rw [answered]
  congr 1
  refine answer_of_determines (b := plug [] ⟨[] ++ [(foD [0] [17] 0, incl (supply i))], .value (foD [0] [17] 0), [], []⟩)
    rfl ⟨live, fun target σ solved => ?_⟩
  have bound : instantiate σ (foD [0] [17] 0) = instantiate σ (incl (supply i)) :=
    solved (foD [0] [17] 0, incl (supply i)) (List.mem_append_right _ (List.mem_singleton_self _))
  rw [bound, incl, Rigid.instantiate_include]

/-- **The operand that makes a space yields exactly when the supply is constant**: at sites including the
handle's, `(new-space $h $h)` satisfies the yielding interface for some list of values and some rank if and
only if every handle supplied is the same. -/
theorem new_yields_iff {S : Set (List ℕ)} (inS : [17] ∈ S) :
    (∃ vals R, Yields (Q := Q) (supply := supply) S newOperand vals R) ↔ ∀ i j, supply i = supply j := by
  constructor
  · rintro ⟨vals, R, yields⟩ i j
    have same := (new_yields_walk yields i).symm.trans (new_yields_walk yields j)
    rw [Multiset.singleton_inj, Set.singleton_eq_singleton_iff] at same
    exact same
  · intro constant
    exact ⟨_, _, new_yields_constant (c := supply 0) (fun i => constant i 0) inS⟩

/-! ### Making spaces in two alternatives: the answers depend on the schedule -/

/-- `(new-space $a (new-space $b (Pair $a $b)))`. -/
def raceA : Comp mkeys [] () MTy :=
  .new [17] (foD [] [17] 0) (.new [18] (foD [] [18] 0) (.ret (tuple [sym "Pair", foD [] [17] 0, foD [] [18] 0])))

/-- `(new-space $h $h)`. -/
def raceB : Comp mkeys [] () MTy := .new [19] (foD [] [19] 0) (.ret (foD [] [19] 0))

/-- The pair alternative finished, its spaces made at scopes `n` and `m` from the handles `i` and `j`. -/
def pairMade (n m i j : ℕ) : Branch mkeys [] () MTy :=
  ⟨[] ++ [(foD [n] [17] 0, incl (supply i))] ++ [(foD [m] [18] 0, incl (supply j))],
    .value (tuple [sym "Pair", foD [n] [17] 0, foD [m] [18] 0]), [], []⟩

/-- The single alternative finished, its space made at scope `n` from the handle `i`. -/
def oneMade (n i : ℕ) : Branch mkeys [] () MTy :=
  ⟨[] ++ [(foD [n] [19] 0, incl (supply i))], .value (foD [n] [19] 0), [], []⟩

theorem live_one (n i : ℕ) : Solvable ([] ++ [(foD [n] [19] 0, incl (supply i))]) :=
  solvable_bind_fresh (by simp [storeSupport]) (by rw [support_inclM]; exact Set.notMem_empty _) live_nil

theorem live_first (n i : ℕ) : Solvable ([] ++ [(foD [n] [17] 0, incl (supply i))]) :=
  solvable_bind_fresh (by simp [storeSupport]) (by rw [support_inclM]; exact Set.notMem_empty _) live_nil

theorem live_pair (n m i j : ℕ) :
    Solvable ([] ++ [(foD [n] [17] 0, incl (supply i))] ++ [(foD [m] [18] 0, incl (supply j))]) := by
  refine solvable_bind_fresh ?_ (by rw [support_inclM]; exact Set.notMem_empty _) (live_first n i)
  intro h
  rw [List.nil_append, storeSupport_singleton, support_foD, support_inclM, Set.union_empty,
    Set.mem_singleton_iff] at h
  exact fo_site_ne (by decide) h

theorem answer_pairMade (n m i j : ℕ) :
    Branch.answer (D := D) (pairMade (supply := supply) n m i j) = {ctuple [csym "Pair", supply i, supply j]} := by
  refine answer_of_determines rfl (determines_pair ⟨live_pair n m i j, fun target σ solved => ?_⟩
    ⟨live_pair n m i j, fun target σ solved => ?_⟩)
  · have bound : instantiate σ (foD [n] [17] 0) = instantiate σ (incl (supply i)) :=
      solved (foD [n] [17] 0, incl (supply i)) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [bound, incl, Rigid.instantiate_include]
  · have bound : instantiate σ (foD [m] [18] 0) = instantiate σ (incl (supply j)) :=
      solved (foD [m] [18] 0, incl (supply j)) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [bound, incl, Rigid.instantiate_include]

theorem answer_oneMade (n i : ℕ) : Branch.answer (D := D) (oneMade (supply := supply) n i) = {supply i} := by
  refine answer_of_determines rfl ⟨live_one n i, fun target σ solved => ?_⟩
  have bound : instantiate σ (foD [n] [19] 0) = instantiate σ (incl (supply i)) :=
    solved (foD [n] [19] 0, incl (supply i)) (List.mem_append_right _ (List.mem_singleton_self _))
  rw [bound, incl, Rigid.instantiate_include]

/-- A configuration of finished alternatives with solvable stores is quiescent, and answers their answers. -/
theorem finished_two {b c : Branch mkeys [] () MTy} {w : World mkeys [] ()} {K L : List (Constraint mkeys [] ())}
    {t u : MData} (hb : b = ⟨K, .value t, [], []⟩) (hc : c = ⟨L, .value u, [], []⟩) (liveB : Solvable K)
    (liveC : Solvable L) :
    Config.Quiescent (D := D) Q supply ⟨w, b ::ₘ c ::ₘ 0⟩ ∧
      Config.answers (D := D) (⟨w, b ::ₘ c ::ₘ 0⟩ : Config mkeys [] () MTy) =
        Branch.answer (D := D) b ::ₘ Branch.answer (D := D) c ::ₘ 0 := by
  subst hb hc
  refine ⟨fun d member _ w' bs moved => ?_, ?_⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
    rcases member with rfl | rfl <;> exact finished_no_move moved
  · rw [Config.answers_cons_of_finished ⟨rfl, _, rfl⟩ liveB, Config.answers_cons_of_finished ⟨rfl, _, rfl⟩ liveC,
      Config.answers_of_zero]

/-- The pair alternative first: its spaces get the handles `0` and `1`, the single one the handle `2`. -/
theorem race_pair_first :
    Runs D Q supply (Config.initial sp (.choice raceA raceB))
      ⟨⟨3, 3, sp⟩, oneMade (supply := supply) 2 2 ::ₘ pairMade (supply := supply) 0 1 0 1 ::ₘ 0⟩ := by
  refine .head (stepMany live_nil (.choice _ _ _ _ _ _)) ?_
  refine .head (stepOne live_nil (.new _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_first 0 0) (.new _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_pair 0 1 0 1) (.ret _ _ _ _ _)) ?_
  rw [add_zero]
  show Runs D Q supply ⟨⟨2, 2, sp⟩, _ ::ₘ ⟨[], .eval raceB, [], []⟩ ::ₘ 0⟩ _
  rw [Multiset.cons_swap]
  refine .head (stepOne live_nil (.new _ _ _ _ _ _ _)) ?_
  exact .single (stepOne (live_one 2 2) (.ret _ _ _ _ _))

/-- The single alternative first: its space gets the handle `0`, the pair's the handles `1` and `2`. -/
theorem race_one_first :
    Runs D Q supply (Config.initial sp (.choice raceA raceB))
      ⟨⟨3, 3, sp⟩, pairMade (supply := supply) 1 2 1 2 ::ₘ oneMade (supply := supply) 0 0 ::ₘ 0⟩ := by
  refine .head (stepMany live_nil (.choice _ _ _ _ _ _)) ?_
  rw [add_zero]
  show Runs D Q supply ⟨⟨0, 0, sp⟩, ⟨[], .eval raceA, [], []⟩ ::ₘ ⟨[], .eval raceB, [], []⟩ ::ₘ 0⟩ _
  rw [Multiset.cons_swap]
  refine .head (stepOne live_nil (.new _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_one 0 0) (.ret _ _ _ _ _)) ?_
  rw [Multiset.cons_swap]
  refine .head (stepOne live_nil (.new _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (live_first 1 1) (.new _ _ _ _ _ _ _)) ?_
  exact .single (stepOne (live_pair 1 2 1 2) (.ret _ _ _ _ _))

/-- **Making spaces in two alternatives, the answers depend on the schedule**: for distinct handles that
are not pairs, `(superpose (new-space $a (new-space $b (Pair $a $b))) (new-space $h $h))` has two
different outcomes, `(Pair h₀ h₁)` with `h₂` and `(Pair h₁ h₂)` with `h₀`: whichever alternative makes
its spaces first takes the first handles. -/
theorem race_outcomes (distinct : supply 0 ≠ supply 2)
    (notPair : ∀ i (x y : MClosed), supply i ≠ ctuple [csym "Pair", x, y]) :
    {ctuple [csym "Pair", supply 0, supply 1]} ::ₘ {supply 2} ::ₘ 0 ∈
        SharedWorld.Outcomes D Q supply (Config.initial sp (.choice raceA raceB)) ∧
      {ctuple [csym "Pair", supply 1, supply 2]} ::ₘ {supply 0} ::ₘ 0 ∈
        SharedWorld.Outcomes D Q supply (Config.initial sp (.choice raceA raceB)) ∧
      ({ctuple [csym "Pair", supply 0, supply 1]} ::ₘ {supply 2} ::ₘ 0 : Multiset (Set MClosed)) ≠
        {ctuple [csym "Pair", supply 1, supply 2]} ::ₘ {supply 0} ::ₘ 0 := by
  refine ⟨?_, ?_, fun same => ?_⟩
  · obtain ⟨quiet, answered⟩ := finished_two (Q := Q) (supply := supply) (w := ⟨3, 3, sp⟩)
      (b := oneMade (supply := supply) 2 2) (c := pairMade (supply := supply) 0 1 0 1) rfl rfl (live_one 2 2)
      (live_pair 0 1 0 1)
    refine ⟨_, race_pair_first, quiet, ?_⟩
    rw [answered, answer_oneMade, answer_pairMade, Multiset.cons_swap]
  · obtain ⟨quiet, answered⟩ := finished_two (Q := Q) (supply := supply) (w := ⟨3, 3, sp⟩)
      (b := pairMade (supply := supply) 1 2 1 2) (c := oneMade (supply := supply) 0 0) rfl rfl (live_pair 1 2 1 2)
      (live_one 0 0)
    refine ⟨_, race_one_first, quiet, ?_⟩
    rw [answered, answer_oneMade, answer_pairMade]
  · have member : ({supply 2} : Set MClosed) ∈
        ({ctuple [csym "Pair", supply 1, supply 2]} ::ₘ {supply 0} ::ₘ 0 : Multiset (Set MClosed)) := by
      rw [← same]
      simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, Set.singleton_eq_singleton_iff] at member
    rcases member with h | h
    · exact notPair 2 _ _ h
    · exact distinct h.symm

/-- **No single bag of answers is exact for making spaces in two alternatives.** -/
theorem race_not_exact (distinct : supply 0 ≠ supply 2)
    (notPair : ∀ i (x y : MClosed), supply i ≠ ctuple [csym "Pair", x, y]) (X : Multiset (Set MClosed)) :
    SharedWorld.Outcomes D Q supply (Config.initial sp (.choice raceA raceB)) ≠ {X} := by
  intro exact
  obtain ⟨first, second, different⟩ := race_outcomes (Q := Q) (supply := supply) distinct notPair
  rw [exact, Set.mem_singleton_iff] at first second
  exact different (first.trans second.symm)

/-! ### Exactness indexed by the world: interference, and a write read later -/

/-- **No world-indexed system predicts the race**: whatever it predicts, no world-indexed system has
positions for making spaces in two alternatives. Each alternative takes handles from the counter that the
other's answers read, so no positions survive the other's moves. -/
theorem race_no_world (distinct : supply 0 ≠ supply 2)
    (notPair : ∀ i (x y : MClosed), supply i ≠ ctuple [csym "Pair", x, y])
    (sys : WorldSystem D Q supply (answers (D := D))) (X : Multiset (Set MClosed)) :
    ¬ sys.Predicts X (Config.initial sp (.choice raceA raceB)) := fun inv =>
  race_not_exact distinct notPair X (sys.answer_outcomes inv)

/-- `(add-atom seen g (match seen $y $y))`: write `g` into `seen`, then read `seen`. -/
def writeRead (g : MClosed) : Comp mkeys [] () MTy := .add spSeen (incl g) readOperand

theorem seenWorld_written (gs : List MClosed) (g : MClosed) :
    (⟨(seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _)).scope,
      (seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _)).handles,
      setSpace (seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _)).spaces seenAddr
        ((seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _)).spaces seenAddr + {⟨incl g, []⟩})⟩ :
        World mkeys [] ()) = seenWorld 0 (((gs ++ [g]).map rowOfClosed : List _) : Multiset _) := by
  simp only [seenWorld]
  congr 1
  funext h
  simp only [setSpace]
  split_ifs <;> simp_all [rowOfClosed]
  rw [← Multiset.coe_add, Multiset.coe_singleton]

/-- **A write is read later in the same history**: from a world whose space `seen` holds rows with the
closed atoms `gs`, and nothing else, every run of `(add-atom seen g (match seen $y $y))` answers each of
`gs` and also `g`. -/
theorem writeRead_outcomes (gs : List MClosed) (g : MClosed) :
    SharedWorld.Outcomes D Q supply
        ⟨seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _), {⟨[], .eval (writeRead g), [], []⟩}⟩ =
      {((gs ++ [g]).map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum} := by
  have addressed : Determines [] spSeen seenAddr := determines_incl live_nil seenAddr
  have added := Move.add (D := D) (P := Q) (supply := supply) (seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _))
    [] spSeen (incl g) readOperand [] [] seenAddr addressed
  rw [seenWorld_written] at added
  have step : Step D Q supply ⟨seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _), {⟨[], .eval (writeRead g), [], []⟩}⟩
      ⟨seenWorld 0 (((gs ++ [g]).map rowOfClosed : List _) : Multiset _), {⟨[], .eval readOperand, [], []⟩}⟩ :=
    Step.of_eq rfl (add_zero _).symm live_nil added
  rw [outcomes_forced step ?_ ?_, read_outcomes]
  · intro C' st
    obtain ⟨w', bs, moved, rfl⟩ := step_of_live (dead := 0) (by simp) st
    cases moved with
    | add _ _ _ _ _ _ h determined =>
        have same : seenAddr = h := by
          obtain ⟨X, tg, σ, -⟩ := (live_nil : Solvable ([] : List (Constraint mkeys [] ())))
          have read := determined.2 tg σ (fun _ member => by cases member)
          rw [spSeen, Rigid.instantiate_include] at read
          exact Rigid.include_injective _ _ _ read
        subst same
        rw [seenWorld_written]
        rfl
  · intro quiet
    exact quiet _ (Multiset.mem_singleton_self _) live_nil _ _ added

/-- **The read's answers are indexed by the world when it reads**: in the same world, the read run after
the write answers differently from the read run alone. A prediction for the read taken from the world
before the write misses the written atom. -/
theorem writeRead_ne_read (gs : List MClosed) (g : MClosed) :
    SharedWorld.Outcomes D Q supply
        ⟨seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _), {⟨[], .eval (writeRead g), [], []⟩}⟩ ≠
      SharedWorld.Outcomes D Q supply
        ⟨seenWorld 0 ((gs.map rowOfClosed : List _) : Multiset _), {⟨[], .eval readOperand, [], []⟩}⟩ := by
  rw [writeRead_outcomes, read_outcomes, Ne, Set.singleton_eq_singleton_iff, List.map_append, List.sum_append]
  simp

/-- The positions of readers of `seen`, for a prediction `f` of what becomes of each value read: an unread
operand, in a world whose space `seen` holds rows with the closed atoms `gs`, predicts `f g` for each row;
a reader that has read a row holding `g` predicts `f g`. -/
def ReaderPos (f : MClosed → Multiset (Set MClosed)) (w : World mkeys [] ()) (b : Branch mkeys [] () D.Ty)
    (G : Multiset (Set MClosed)) (r : ℕ) : Prop :=
  (∃ gs : List MClosed, w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) ∧
      b = ⟨[], .eval readOperand, [], []⟩ ∧ G = (gs.map f).sum ∧ r = 2) ∨
    ∃ n g, ((b = readRet n g ∧ r = 1) ∨ (b = readValue n g ∧ r = 0)) ∧ G = f g

theorem reader_futures (f : MClosed → Multiset (Set MClosed)) (n : ℕ) (w : World mkeys [] ()) :
    ∀ gs : List MClosed, Futures (D := D) (ReaderPos f w) ((gs.map (readRet n) : List _) : Multiset _)
      (gs.map f).sum ((gs.map fun _ => 1 : List ℕ) : Multiset ℕ)
  | [] => by simpa using Futures.zero
  | g :: rest => by
      simpa using Futures.cons (Or.inr ⟨n, g, Or.inl ⟨rfl, rfl⟩, rfl⟩ : ReaderPos f w (readRet n g) (f g) 1)
        (reader_futures f n w rest)

theorem reader_live {f : MClosed → Multiset (Set MClosed)} {w : World mkeys [] ()} {b : Branch mkeys [] () D.Ty}
    {G : Multiset (Set MClosed)} {r : ℕ} (pos : ReaderPos f w b G r) : Solvable b.store := by
  rcases pos with ⟨gs, -, rfl, -, -⟩ | ⟨n, g, (⟨rfl, -⟩ | ⟨rfl, -⟩), -⟩
  · exact live_nil
  · exact live_read n g
  · exact live_read n g

/-- Reader positions are kept by every change of world that leaves `seen` unchanged. -/
theorem reader_stable {f : MClosed → Multiset (Set MClosed)} {w w' : World mkeys [] ()} {b : Branch mkeys [] () D.Ty}
    {G : Multiset (Set MClosed)} {r : ℕ} (same : w'.spaces seenAddr = w.spaces seenAddr)
    (pos : ReaderPos f w b G r) : ReaderPos f w' b G r := by
  rcases pos with ⟨gs, held, rfl, rfl, rfl⟩ | other
  · exact .inl ⟨gs, same.trans held, rfl, rfl, rfl⟩
  · exact .inr other

/-- The moves of readers leave `seen` unchanged and keep the predictions. -/
theorem reader_move {f : MClosed → Multiset (Set MClosed)} {w w' : World mkeys [] ()} {b : Branch mkeys [] () D.Ty}
    {G : Multiset (Set MClosed)} {r : ℕ} {bs : Multiset (Branch mkeys [] () D.Ty)} (pos : ReaderPos f w b G r)
    (moved : Move D Q supply w b w' bs) : w'.spaces seenAddr = w.spaces seenAddr ∧
      ∃ L dead P R, bs = L + dead ∧ Futures (ReaderPos f w') L P R ∧
        (answers (D := D)).world w' + P = (answers (D := D)).world w + G ∧ (∀ s ∈ R, s < r) ∧
          ∀ d ∈ dead, ¬ Solvable d.store := by
  rcases pos with ⟨gs, held, rfl, rfl, rfl⟩ | ⟨n, g, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩
  · cases moved with
    | query _ _ _ _ _ _ h determined =>
        have same : seenAddr = h := by
          obtain ⟨X, tg, σ, -⟩ := (live_nil : Solvable ([] : List (Constraint mkeys [] ())))
          have read := determined.2 tg σ (fun _ member => by cases member)
          rw [spSeen, Rigid.instantiate_include] at read
          exact Rigid.include_injective _ _ _ read
        subst same
        refine ⟨rfl, _, 0, _, _, ?_, reader_futures f w.scope w.fresh gs, by simp [answers], ?_, by simp⟩
        · rw [held, add_zero, Multiset.map_coe, List.map_map]
          rfl
        · intro s member
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
          decide
  · obtain ⟨rfl, rfl⟩ := ret_inv moved
    exact ⟨rfl, _, 0, _, _, (add_zero _).symm, Futures.single (Or.inr ⟨n, g, Or.inr ⟨rfl, rfl⟩, rfl⟩),
      by simp [answers], by simp, by simp⟩
  · exact (finished_no_move moved).elim

theorem reader_progress {f : MClosed → Multiset (Set MClosed)} {w : World mkeys [] ()} {b : Branch mkeys [] () D.Ty}
    {G : Multiset (Set MClosed)} {r : ℕ} (pos : ReaderPos f w b G r) (unfinished : ¬ Branch.Finished (D := D) b) :
    ∃ w' bs, Move D Q supply w b w' bs := by
  rcases pos with ⟨gs, held, rfl, -, -⟩ | ⟨n, g, (⟨rfl, -⟩ | ⟨rfl, -⟩), -⟩
  · exact ⟨_, _, Move.query (D := D) (P := Q) (supply := supply) w [] spSeen rowP (.ret rowP) [] [] seenAddr
      (determines_incl live_nil seenAddr)⟩
  · exact ⟨_, _, .ret _ _ _ _ _⟩
  · exact absurd ⟨rfl, _, rfl⟩ unfinished

/-- **Readers of `seen`, indexed by the world**: the reader positions answering each value read, kept by
every change of world that leaves `seen` unchanged. No reader writes, so every move guarantees that. -/
noncomputable def readersSystem : WorldSystem D Q supply (answers (D := D)) :=
  WorldSystem.ofRely (fun w w' => w'.spaces seenAddr = w.spaces seenAddr)
    (ReaderPos fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))) reader_live reader_stable reader_move
    reader_progress
    (by
      rintro w b G r (⟨gs, -, rfl, -, -⟩ | ⟨n, g, (⟨rfl, -⟩ | ⟨rfl, -⟩), rfl⟩) finished
      · obtain ⟨-, t, focus⟩ := finished
        cases focus
      · obtain ⟨-, t, focus⟩ := finished
        cases focus
      · show _ = {Branch.answer (D := D) (readValue n g)}
        rw [answer_readValue])

/-- **Concurrent readers are exact, indexed by the world**: from any world whose space `seen` holds rows
with the closed atoms `gs`, two alternatives each running `(match seen $y $y)` answer each of `gs` twice,
on every run and in every interleaving. -/
theorem readers_outcomes (gs : List MClosed) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨w, {⟨[], .eval readOperand, [], []⟩, ⟨[], .eval readOperand, [], []⟩}⟩ =
      {(gs.map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum +
        (gs.map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum} :=
  (readersSystem (Q := Q) (supply := supply)).answer_outcomes
    ⟨{2, 2}, _, 0, _, (add_zero _).symm,
      Futures.pair (.inl ⟨gs, held, rfl, rfl, rfl⟩) (.inl ⟨gs, held, rfl, rfl, rfl⟩), by simp [answers], by simp⟩

/-! ### A continuation of a read, indexed by the world -/

/-- The bound name of `(let $x (match seen $y $y) (Pair $x $x))`. -/
def xR : MData := foD [] [23] 0

/-- The continuation of the read: bind `$x`, then return `(Pair $x $x)`. -/
def pairFrame : Frame mkeys [] () MTy := .bindTo [23] xR (.ret (tuple [sym "Pair", xR, xR]))

/-- `(let $x (match seen $y $y) (Pair $x $x))`. -/
def readTwin : Comp mkeys [] () MTy := .let_ [23] xR readOperand (.ret (tuple [sym "Pair", xR, xR]))

/-- What becomes of a value `g` read: the answer `(Pair g g)`. -/
def twinAnswer (g : MClosed) : Multiset (Set MClosed) := {({ctuple [csym "Pair", g, g]} : Set MClosed)}

/-- The store after reading the row holding `g` at scope `n` and binding `$x` at scope `m`. -/
def boundStore (n m : ℕ) (g : MClosed) : List (Constraint mkeys [] ()) :=
  [] ++ rowUse n (rowOfClosed g) rowP ++ [(foD [m] [23] 0, rowP)]

def boundRet (n m : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨boundStore n m g, .eval (.ret (tuple [sym "Pair", foD [m] [23] 0, foD [m] [23] 0])), [], []⟩
def boundValue (n m : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨boundStore n m g, .value (tuple [sym "Pair", foD [m] [23] 0, foD [m] [23] 0]), [], []⟩

theorem rowUse_closed (n : ℕ) (g : MClosed) : rowUse n (rowOfClosed g) rowP = [(rowP, incl g)] := by
  simp [rowUse, rowOfClosed, copyStore, incl, Rigid.instantiate_include]

theorem live_bound (n m : ℕ) (g : MClosed) : Solvable (boundStore n m g) := by
  refine solvable_bind_fresh ?_ ?_ (live_read n g)
  · intro h
    rw [rowUse_closed, List.nil_append, storeSupport_singleton, support_inclM, Set.union_empty, rowP, support_foD,
      Set.mem_singleton_iff] at h
    exact fo_site_ne (by decide) h
  · intro h
    rw [rowP, support_foD, Set.mem_singleton_iff] at h
    exact fo_site_ne (by decide) h

theorem bound_determines (n m : ℕ) (g : MClosed) : Determines (boundStore n m g) (foD [m] [23] 0) g := by
  refine ⟨live_bound n m g, fun target σ solved => ?_⟩
  have bound : instantiate σ (foD [m] [23] 0) = instantiate σ rowP :=
    solved (foD [m] [23] 0, rowP) (List.mem_append_right _ (List.mem_singleton_self _))
  have read : instantiate σ rowP = instantiate σ (incl g) := by
    have member : (rowP, incl g) ∈ boundStore n m g := by
      rw [boundStore, rowUse_closed]
      simp
    exact solved _ member
  rw [bound, read, incl, Rigid.instantiate_include]

theorem answer_boundValue (n m : ℕ) (g : MClosed) :
    Branch.answer (D := D) (boundValue n m g) = {ctuple [csym "Pair", g, g]} :=
  answer_of_determines rfl (determines_pair (bound_determines n m g) (bound_determines n m g))

/-- The positions of the continuation: the read value at the frame, the bound pair about to be returned,
and the returned pair. None depends on the world. -/
def ReadTwinPos (_ : World mkeys [] ()) (b : Branch mkeys [] () D.Ty) (G : Multiset (Set MClosed)) (r : ℕ) : Prop :=
  ∃ n g, ((b = plug [pairFrame] (readValue n g) ∧ r = 2) ∨ (∃ m, b = boundRet n m g ∧ r = 1) ∨
    (∃ m, b = boundValue n m g ∧ r = 0)) ∧ G = twinAnswer g

/-- **The continuation of the read, under the rely condition that `seen` is unchanged.** -/
noncomputable def readTwinCont :
    RelySystem D Q supply (answers (D := D)) (fun w w' => w'.spaces seenAddr = w.spaces seenAddr) where
  Pos := ReadTwinPos
  live := by
    rintro w b G r ⟨n, g, (⟨rfl, -⟩ | ⟨m, rfl, -⟩ | ⟨m, rfl, -⟩), -⟩
    · exact live_read n g
    · exact live_bound n m g
    · exact live_bound n m g
  stable := fun _ pos => pos
  move := by
    rintro w b G r w' bs ⟨n, g, (⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩), rfl⟩ moved
    · obtain ⟨rfl, rfl⟩ := letBind_inv moved
      exact ⟨rfl, _, 0, _, _, (add_zero _).symm,
        Futures.single (⟨n, g, .inr (.inl ⟨w.scope, rfl, rfl⟩), rfl⟩ : ReadTwinPos w.fresh (boundRet n w.scope g) (twinAnswer g) 1),
        by simp [answers], by simp, by simp⟩
    · obtain ⟨rfl, rfl⟩ := ret_inv moved
      exact ⟨rfl, _, 0, _, _, (add_zero _).symm,
        Futures.single (⟨n, g, .inr (.inr ⟨m, rfl, rfl⟩), rfl⟩ : ReadTwinPos _ (boundValue n m g) (twinAnswer g) 0),
        by simp [answers], by simp, by simp⟩
    · exact (finished_no_move moved).elim
  progress := by
    rintro w b G r ⟨n, g, (⟨rfl, -⟩ | ⟨m, rfl, -⟩ | ⟨m, rfl, -⟩), -⟩ unfinished
    · exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    · exact ⟨_, _, .ret _ _ _ _ _⟩
    · exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    rintro w b G r ⟨n, g, (⟨rfl, -⟩ | ⟨m, rfl, -⟩ | ⟨m, rfl, -⟩), rfl⟩ finished
    · obtain ⟨frames, -⟩ := finished
      cases frames
    · obtain ⟨-, t, focus⟩ := finished
      cases focus
    · show twinAnswer g = {Branch.answer (D := D) (boundValue n m g)}
      rw [answer_boundValue]
      rfl

/-- **The read hands its values to the continuation**: reader positions predicting `(Pair g g)` for each
value `g`, under the same rely condition. -/
noncomputable def readHandoff : RelyHandoff (readTwinCont (Q := Q) (supply := supply)) [pairFrame] 2 where
  Pos := ReaderPos twinAnswer
  live := reader_live
  stable := reader_stable
  move := reader_move
  progress := reader_progress
  handoff := by
    rintro w b G r (⟨gs, -, rfl, -, -⟩ | ⟨n, g, (⟨rfl, -⟩ | ⟨rfl, -⟩), rfl⟩) finished
    · obtain ⟨-, t, focus⟩ := finished
      cases focus
    · obtain ⟨-, t, focus⟩ := finished
      cases focus
    · exact ⟨2, le_refl _, n, g, .inl ⟨rfl, rfl⟩, rfl⟩

/-- **A read and its continuation are exact, indexed by the world**: from any world whose space `seen`
holds rows with the closed atoms `gs`, every run of `(let $x (match seen $y $y) (Pair $x $x))` answers
`(Pair g g)` once for each `g` of `gs`. The world-indexed read composes with its continuation
(`RelyHandoff.compose`). -/
theorem readTwin_outcomes (gs : List MClosed) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨w, {⟨[], .eval readTwin, [], []⟩}⟩ = {(gs.map twinAnswer).sum} := by
  have started : Move D Q supply w ⟨[], .eval readTwin, [], []⟩ w {plug [pairFrame] ⟨[], .eval readOperand, [], []⟩} :=
    Move.letStart (D := D) (P := Q) (supply := supply) w [] [23] xR readOperand (.ret (tuple [sym "Pair", xR, xR]))
      [] []
  have step : Step D Q supply ⟨w, {⟨[], .eval readTwin, [], []⟩}⟩ ⟨w, {plug [pairFrame] ⟨[], .eval readOperand, [], []⟩}⟩ :=
    Step.of_eq rfl (add_zero _).symm live_nil started
  rw [outcomes_forced step ?_ ?_]
  · exact (readHandoff (Q := Q) (supply := supply)).compose.toWorld.answer_outcomes
      ⟨{2 + 1 + 2}, {plug [pairFrame] ⟨[], .eval readOperand, [], []⟩}, 0, _, (add_zero _).symm,
        Futures.single (.inl ⟨_, 2, rfl, .inl ⟨gs, held, rfl, rfl, rfl⟩, (fun ⟨_, _, focus⟩ => by cases focus), rfl⟩),
        by simp [answers], by simp⟩
  · intro C' st
    obtain ⟨w', bs, moved, rfl⟩ := step_of_live (dead := 0) (by simp) st
    cases moved
    rfl
  · intro quiet
    exact quiet _ (Multiset.mem_singleton_self _) live_nil _ _ started

/-! ### Two reads named apart: the product, indexed by the world -/

/-- A read moves to one alternative per row of the space its store addresses. -/
theorem query_inv {D' : Discipline MSig [] ()} {Q' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
    {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {sp p : MData} {k : Comp mkeys [] () D'.Ty}
    {fs : List (Frame mkeys [] () D'.Ty)} {ps : List (MData × Comp mkeys [] () D'.Ty)}
    {bs : Multiset (Branch mkeys [] () D'.Ty)} (moved : Move D' Q' supply' w ⟨K, .eval (.query sp p k), fs, ps⟩ w' bs) :
    ∃ h, Determines K sp h ∧ w' = w.fresh ∧
      bs = (w.spaces h).map fun r => ⟨K ++ rowUse w.scope r p, .eval k, fs, ps⟩ := by
  cases moved with
  | query _ _ _ _ _ _ h determined => exact ⟨h, determined, rfl, rfl⟩

/-- The pattern of the second read. -/
def rowQ : MData := foD [] [25] 0

/-- Read `seen` again and pair the two values read. -/
def prodBody : Comp mkeys [] () MTy := .query spSeen rowQ (.ret (tuple [sym "Pair", xR, rowQ]))

/-- `(let $x (match seen $y $y) (match seen $z (Pair $x $z)))`. -/
def readProd : Comp mkeys [] () MTy := .let_ [23] xR readOperand prodBody

def prodFrame : Frame mkeys [] () MTy := .bindTo [23] xR prodBody

/-- What becomes of a first value `g`, in a world whose `seen` holds `gs`: `(Pair g h)` for each `h`. -/
def prodAnswer (gs : List MClosed) (g : MClosed) : Multiset (Set MClosed) :=
  (gs.map fun h => ({({ctuple [csym "Pair", g, h]} : Set MClosed)} : Multiset (Set MClosed))).sum

def firstRet (n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨[] ++ rowUse n (rowOfClosed g) rowP, .eval (.ret rowP), [prodFrame], []⟩
def firstValue (n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨[] ++ rowUse n (rowOfClosed g) rowP, .value rowP, [prodFrame], []⟩
def secondQuery (n m : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨boundStore n m g, .eval (.query spSeen rowQ (.ret (tuple [sym "Pair", foD [m] [23] 0, rowQ]))), [], []⟩
def secondStore (n m q : ℕ) (g h : MClosed) : List (Constraint mkeys [] ()) :=
  boundStore n m g ++ rowUse q (rowOfClosed h) rowQ
def secondRet (n m q : ℕ) (g h : MClosed) : Branch mkeys [] () MTy :=
  ⟨secondStore n m q g h, .eval (.ret (tuple [sym "Pair", foD [m] [23] 0, rowQ])), [], []⟩
def secondValue (n m q : ℕ) (g h : MClosed) : Branch mkeys [] () MTy :=
  ⟨secondStore n m q g h, .value (tuple [sym "Pair", foD [m] [23] 0, rowQ]), [], []⟩

theorem rowUse_closedQ (q : ℕ) (h : MClosed) : rowUse q (rowOfClosed h) rowQ = [(rowQ, incl h)] := by
  simp [rowUse, rowOfClosed, copyStore, incl, Rigid.instantiate_include]

theorem rowQ_fresh (n m : ℕ) (g : MClosed) : fo [] [25] 0 ∉ storeSupport (boundStore n m g) := by
  intro mem
  rw [boundStore, rowUse_closed, List.nil_append, storeSupport_append, storeSupport_singleton,
    storeSupport_singleton, support_inclM, rowP, support_foD, support_foD] at mem
  simp at mem

theorem live_second (n m q : ℕ) (g h : MClosed) : Solvable (secondStore n m q g h) := by
  rw [secondStore, rowUse_closedQ]
  exact solvable_bind_fresh (rowQ_fresh n m g) (by rw [support_inclM]; exact Set.notMem_empty _) (live_bound n m g)

theorem answer_secondValue (n m q : ℕ) (g h : MClosed) :
    Branch.answer (D := D) (secondValue n m q g h) = {ctuple [csym "Pair", g, h]} := by
  refine answer_of_determines rfl (determines_pair (Determines.extend (bound_determines n m g) (live_second n m q g h))
    ⟨live_second n m q g h, fun target σ solved => ?_⟩)
  have bound : instantiate σ rowQ = instantiate σ (incl h) := by
    have member : (rowQ, incl h) ∈ secondStore n m q g h := by
      rw [secondStore, rowUse_closedQ]
      simp
    exact solved _ member
  rw [bound, incl, Rigid.instantiate_include]

/-- The positions of `(let $x (match seen $y $y) (match seen $z (Pair $x $z)))`, in worlds whose `seen`
holds rows with the closed atoms `gs`: until the second read, a position predicts the pairs of its first
value with every row; after it, the one pair it reads. -/
inductive ProdPos (gs : List MClosed) : World mkeys [] () → Branch mkeys [] () D.Ty → Multiset (Set MClosed) →
    ℕ → Prop
  | start {w : World mkeys [] ()} : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) →
      ProdPos gs w ⟨[], .eval readProd, [], []⟩ (gs.map (prodAnswer gs)).sum 6
  | first {w : World mkeys [] ()} : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) →
      ProdPos gs w ⟨[], .eval readOperand, [prodFrame], []⟩ (gs.map (prodAnswer gs)).sum 5
  | firstRet {w : World mkeys [] ()} (n : ℕ) (g : MClosed) :
      w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) → ProdPos gs w (firstRet n g) (prodAnswer gs g) 4
  | firstValue {w : World mkeys [] ()} (n : ℕ) (g : MClosed) :
      w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) →
        ProdPos gs w (firstValue n g) (prodAnswer gs g) 3
  | secondQuery {w : World mkeys [] ()} (n m : ℕ) (g : MClosed) :
      w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) →
        ProdPos gs w (secondQuery n m g) (prodAnswer gs g) 2
  | secondRet {w : World mkeys [] ()} (n m q : ℕ) (g h : MClosed) :
      ProdPos gs w (secondRet n m q g h) {({ctuple [csym "Pair", g, h]} : Set MClosed)} 1
  | secondValue {w : World mkeys [] ()} (n m q : ℕ) (g h : MClosed) :
      ProdPos gs w (secondValue n m q g h) {({ctuple [csym "Pair", g, h]} : Set MClosed)} 0

theorem prod_first_futures (gs : List MClosed) (n : ℕ) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) : ∀ hs : List MClosed,
    Futures (D := D) (ProdPos gs w) ((hs.map (firstRet n) : List _) : Multiset _) (hs.map (prodAnswer gs)).sum
      ((hs.map fun _ => 4 : List ℕ) : Multiset ℕ)
  | [] => by simpa using Futures.zero
  | g :: rest => by
      simpa using Futures.cons (ProdPos.firstRet n g held) (prod_first_futures gs n w held rest)

theorem prod_second_futures (gs : List MClosed) (n m q : ℕ) (g : MClosed) (w : World mkeys [] ()) :
    ∀ hs : List MClosed, Futures (D := D) (ProdPos gs w) ((hs.map (secondRet n m q g) : List _) : Multiset _)
      (hs.map fun h => ({({ctuple [csym "Pair", g, h]} : Set MClosed)} : Multiset (Set MClosed))).sum
      ((hs.map fun _ => 1 : List ℕ) : Multiset ℕ)
  | [] => by simpa using Futures.zero
  | h :: rest => by
      simpa using Futures.cons (ProdPos.secondRet n m q g h) (prod_second_futures gs n m q g w rest)

theorem addressed_seen {K : List (Constraint mkeys [] ())} {h : MClosed} (live : Solvable K)
    (determined : Determines K spSeen h) : seenAddr = h := by
  obtain ⟨X, tg, σ, solved⟩ := live
  have read := determined.2 tg σ solved
  rw [spSeen, Rigid.instantiate_include] at read
  exact Rigid.include_injective _ _ _ read

/-- **The two reads named apart, under the rely condition that `seen` is unchanged.** -/
noncomputable def prodSystem (gs : List MClosed) :
    RelySystem D Q supply (answers (D := D)) (fun w w' => w'.spaces seenAddr = w.spaces seenAddr) where
  Pos := ProdPos gs
  live := by
    intro w b G r pos
    cases pos with
    | start => exact live_nil
    | first => exact live_nil
    | firstRet n g => exact live_read n g
    | firstValue n g => exact live_read n g
    | secondQuery n m g => exact live_bound n m g
    | secondRet n m q g h => exact live_second n m q g h
    | secondValue n m q g h => exact live_second n m q g h
  stable := by
    intro w w' b G r same pos
    cases pos with
    | start held => exact .start (same.trans held)
    | first held => exact .first (same.trans held)
    | firstRet n g held => exact .firstRet n g (same.trans held)
    | firstValue n g held => exact .firstValue n g (same.trans held)
    | secondQuery n m g held => exact .secondQuery n m g (same.trans held)
    | secondRet n m q g h => exact .secondRet n m q g h
    | secondValue n m q g h => exact .secondValue n m q g h
  move := by
    intro w b G r w' bs pos moved
    cases pos with
    | start held =>
        obtain ⟨rfl, rfl⟩ := letStart_inv moved
        exact ⟨rfl, _, 0, _, _, (add_zero _).symm, Futures.single (ProdPos.first held), by simp [answers],
          by simp, by simp⟩
    | first held =>
        obtain ⟨h, determined, rfl, rfl⟩ := query_inv moved
        have same := addressed_seen live_nil determined
        subst same
        refine ⟨rfl, _, 0, _, _, ?_, prod_first_futures gs w.scope w.fresh held gs, by simp [answers], ?_, by simp⟩
        · rw [held, add_zero, Multiset.map_coe, List.map_map]
          rfl
        · intro s member
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
          decide
    | firstRet n g held =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨rfl, _, 0, _, _, (add_zero _).symm, Futures.single (ProdPos.firstValue n g held), by simp [answers],
          by simp, by simp⟩
    | firstValue n g held =>
        obtain ⟨rfl, rfl⟩ := letBind_inv moved
        exact ⟨rfl, _, 0, _, _, (add_zero _).symm, Futures.single (ProdPos.secondQuery n w.scope g held),
          by simp [answers], by simp, by simp⟩
    | secondQuery n m g held =>
        obtain ⟨h, determined, rfl, rfl⟩ := query_inv moved
        have same := addressed_seen (live_bound n m g) determined
        subst same
        refine ⟨rfl, _, 0, _, _, ?_, prod_second_futures gs n m w.scope g w.fresh gs, by simp [answers, prodAnswer],
          ?_, by simp⟩
        · rw [held, add_zero, Multiset.map_coe, List.map_map]
          rfl
        · intro s member
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
          decide
    | secondRet n m q g h =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨rfl, _, 0, _, _, (add_zero _).symm, Futures.single (ProdPos.secondValue n m q g h), by simp [answers],
          by simp, by simp⟩
    | secondValue n m q g h => exact (finished_no_move moved).elim
  progress := by
    intro w b G r pos unfinished
    cases pos with
    | start held => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
    | first held => exact ⟨_, _, Move.query (D := D) (P := Q) (supply := supply) w [] spSeen rowP (.ret rowP)
        [prodFrame] [] seenAddr (determines_incl live_nil seenAddr)⟩
    | firstRet n g held => exact ⟨_, _, .ret _ _ _ _ _⟩
    | firstValue n g held => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
    | secondQuery n m g held => exact ⟨_, _, Move.query (D := D) (P := Q) (supply := supply) w (boundStore n m g)
        spSeen rowQ (.ret (tuple [sym "Pair", foD [m] [23] 0, rowQ])) [] [] seenAddr
        (determines_incl (live_bound n m g) seenAddr)⟩
    | secondRet n m q g h => exact ⟨_, _, .ret _ _ _ _ _⟩
    | secondValue n m q g h => exact absurd ⟨rfl, _, rfl⟩ unfinished
  answer := by
    intro w b G r pos finished
    cases pos with
    | start held =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | first held =>
        obtain ⟨frames, -⟩ := finished
        cases frames
    | firstRet n g held =>
        obtain ⟨frames, -⟩ := finished
        cases frames
    | firstValue n g held =>
        obtain ⟨frames, -⟩ := finished
        cases frames
    | secondQuery n m g held =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | secondRet n m q g h =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | secondValue n m q g h =>
        show _ = {Branch.answer (D := D) (secondValue n m q g h)}
        rw [answer_secondValue]

/-- **Two reads named apart answer the product, indexed by the world**: from any world whose space `seen`
holds rows with the closed atoms `gs`, every run of `(let $x (match seen $y $y) (match seen $z (Pair $x $z)))`
answers `(Pair g h)` once for each `g` and each `h` of `gs`. Beside `readTwin_outcomes`, which answers
`(Pair g g)` once for each `g`, the diagonal and the product stay apart for operands indexed by the world,
as for operands that are not. -/
theorem readProd_outcomes (gs : List MClosed) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨w, {⟨[], .eval readProd, [], []⟩}⟩ = {(gs.map (prodAnswer gs)).sum} :=
  (prodSystem (Q := Q) (supply := supply) gs).toWorld.answer_outcomes
    ⟨{6}, _, 0, _, (add_zero _).symm, Futures.single (ProdPos.start held), by simp [answers], by simp⟩

theorem card_twinAnswers (gs : List MClosed) : Multiset.card (gs.map twinAnswer).sum = gs.length := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih, twinAnswer, Multiset.card_singleton,
        List.length_cons]
      omega

theorem card_prodAnswer (gs : List MClosed) (g : MClosed) : Multiset.card (prodAnswer gs g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons h rest ih =>
      simp only [prodAnswer, List.map_cons, List.sum_cons, Multiset.card_add, Multiset.card_singleton,
        List.length_cons] at ih ⊢
      omega

theorem card_prodAnswers (gs hs : List MClosed) :
    Multiset.card (hs.map (prodAnswer gs)).sum = hs.length * gs.length := by
  induction hs with
  | nil => simp
  | cons h rest ih =>
      simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih, card_prodAnswer, List.length_cons]
      ring

/-- **The diagonal and the product stay apart for reads**: from any world whose `seen` holds two or more
rows with closed atoms, the read bound once and paired with itself answers fewer answers than the two
reads named apart. -/
theorem readTwin_ne_readProd (gs : List MClosed) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) (two : 2 ≤ gs.length) :
    SharedWorld.Outcomes D Q supply ⟨w, {⟨[], .eval readTwin, [], []⟩}⟩ ≠
      SharedWorld.Outcomes D Q supply ⟨w, {⟨[], .eval readProd, [], []⟩}⟩ := by
  rw [readTwin_outcomes gs w held, readProd_outcomes gs w held, Ne, Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  rw [card_twinAnswers, card_prodAnswers] at counted
  nlinarith

/-! ### A reached cut of the two reads, and an edit there -/

/-- The cut of `readProd` after the first read of the rows `gs` at scope `n`: each alternative has bound
its value, the `i`-th one at scope `s + i`, and stands before the second read. -/
def prodCut (n : ℕ) : ℕ → List MClosed → Multiset (Branch mkeys [] () MTy)
  | _, [] => 0
  | s, g :: rest => secondQuery n s g ::ₘ prodCut n (s + 1) rest

/-- The alternatives of the first read bind their values one after another. -/
theorem prod_binds (n hd : ℕ) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    ∀ (rest : List MClosed) (s : ℕ) (done : Multiset (Branch mkeys [] () MTy)),
      Runs D Q supply ⟨⟨s, hd, spaces⟩, ((rest.map (firstRet n) : List _) : Multiset _) + done⟩
        ⟨⟨s + rest.length, hd, spaces⟩, prodCut n s rest + done⟩
  | [], s, done => by
      simpa [prodCut] using (Relation.ReflTransGen.refl : Runs D Q supply ⟨⟨s, hd, spaces⟩, done⟩ _)
  | g :: rest, s, done => by
      have first : ((((g :: rest).map (firstRet n) : List _) : Multiset _) + done) =
          firstRet n g ::ₘ ((((rest.map (firstRet n)) : List _) : Multiset _) + done) := by
        rw [List.map_cons, ← Multiset.cons_coe, Multiset.cons_add]
      have last : prodCut n s (g :: rest) + done = prodCut n (s + 1) rest + (secondQuery n s g ::ₘ done) := by
        rw [prodCut, Multiset.cons_add, Multiset.add_cons]
      have moreScope : s + (g :: rest).length = s + 1 + rest.length := by
        simp only [List.length_cons]
        omega
      rw [first, last, moreScope]
      refine .head (stepOne (live_read n g) (.ret _ _ _ _ _)) ?_
      refine .head (stepOne (live_read n g) (.letBind _ _ _ _ _ _ _ _)) ?_
      have rest' := prod_binds n hd spaces rest (s + 1) (secondQuery n s g ::ₘ done)
      rw [Multiset.add_cons] at rest'
      exact rest'

/-- **The cut is reached by an actual run**: from any world whose `seen` holds rows with the closed atoms
`gs`, `(let $x (match seen $y $y) (match seen $z (Pair $x $z)))` runs to the cut `prodCut`, one unfinished
second read for each row read first, with the sources and equations unchanged. -/
theorem readProd_reaches_cut (gs : List MClosed) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    Runs D Q supply ⟨w, {⟨[], .eval readProd, [], []⟩}⟩
      ⟨⟨w.scope + 1 + gs.length, w.handles, w.spaces⟩, prodCut w.scope (w.scope + 1) gs⟩ := by
  refine .head (stepOne live_nil (Move.letStart _ _ _ _ _ _ _ _)) ?_
  have queried := Move.query (D := D) (P := Q) (supply := supply) w [] spSeen rowP (.ret rowP) [prodFrame] []
    seenAddr (determines_incl live_nil seenAddr)
  have branches : ((w.spaces seenAddr).map fun r =>
      (⟨[] ++ rowUse w.scope r rowP, .eval (.ret rowP), [prodFrame], []⟩ : Branch mkeys [] () MTy)) =
      ((gs.map (firstRet w.scope) : List _) : Multiset _) := by
    rw [held, Multiset.map_coe, List.map_map]
    rfl
  rw [branches] at queried
  have step : Step D Q supply ⟨w, {⟨[], .eval readOperand, [prodFrame], []⟩}⟩
      ⟨w.fresh, ((gs.map (firstRet w.scope) : List _) : Multiset _) + 0⟩ :=
    Step.of_eq rfl rfl live_nil queried
  refine .head step ?_
  have bound := prod_binds (Q := Q) (supply := supply) w.scope w.handles w.spaces gs (w.scope + 1) 0
  rw [← add_zero (prodCut w.scope (w.scope + 1) gs)]
  exact bound

theorem prodCut_futures (gs' : List MClosed) (n : ℕ) (w' : World mkeys [] ())
    (edited : w'.spaces seenAddr = ((gs'.map rowOfClosed : List _) : Multiset _)) : ∀ (gs : List MClosed) (s : ℕ),
    Futures (D := D) (ProdPos gs' w') (prodCut n s gs) (gs.map (prodAnswer gs')).sum
      ((gs.map fun _ => 2 : List ℕ) : Multiset ℕ)
  | [], s => by simpa [prodCut] using Futures.zero
  | g :: rest, s => by
      simpa [prodCut] using Futures.cons (ProdPos.secondQuery (gs := gs') n s g edited)
        (prodCut_futures gs' n w' edited rest (s + 1))

/-- **At the cut, an edit of `seen` gives the product of the rows read before and after it**: in any
world whose `seen` holds rows with the closed atoms `gs'`, the cut reached from the rows `gs` answers
`(Pair g h)` once for each `g` of `gs` and each `h` of `gs'`, for any lists, empty or with duplicates. -/
theorem prodCut_edited (gs gs' : List MClosed) (n s : ℕ) (w' : World mkeys [] ())
    (edited : w'.spaces seenAddr = ((gs'.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨w', prodCut n s gs⟩ = {(gs.map (prodAnswer gs')).sum} :=
  (prodSystem (Q := Q) (supply := supply) gs').toWorld.answer_outcomes
    ⟨_, _, 0, _, (add_zero _).symm, prodCut_futures gs' n w' edited gs s, by simp [answers], by simp⟩

/-- **Continuing from the edited cut against renewing**: from the world `w` whose `seen` holds `gs`, an
actual run reaches the cut; editing `seen` there to `gs'` gives `gs × gs'`, while running the whole
expression afresh in a world whose `seen` holds `gs'` gives `gs' × gs'`. -/
theorem prodCut_continued_and_renewed (gs gs' : List MClosed) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _))
    (spaces' : MClosed → Multiset (Row mkeys [] ()))
    (edited : spaces' seenAddr = ((gs'.map rowOfClosed : List _) : Multiset _)) :
    Runs D Q supply ⟨w, {⟨[], .eval readProd, [], []⟩}⟩
        ⟨⟨w.scope + 1 + gs.length, w.handles, w.spaces⟩, prodCut w.scope (w.scope + 1) gs⟩ ∧
      SharedWorld.Outcomes D Q supply
          ⟨⟨w.scope + 1 + gs.length, w.handles, spaces'⟩, prodCut w.scope (w.scope + 1) gs⟩ =
        {(gs.map (prodAnswer gs')).sum} ∧
      SharedWorld.Outcomes D Q supply ⟨⟨w.scope + 1 + gs.length, w.handles, spaces'⟩,
          {⟨[], .eval readProd, [], []⟩}⟩ = {(gs'.map (prodAnswer gs')).sum} :=
  ⟨readProd_reaches_cut gs w held, prodCut_edited gs gs' _ _ _ edited, readProd_outcomes gs' _ edited⟩

/-- **Continuing differs from renewing whenever the edit changes the number of rows**, `seen` being
nonempty after the edit: the cut answers `|gs| · |gs'|` answers, renewal `|gs'| · |gs'|`. -/
theorem prodCut_ne_renewed (gs gs' : List MClosed) (n s : ℕ) (w' : World mkeys [] ())
    (edited : w'.spaces seenAddr = ((gs'.map rowOfClosed : List _) : Multiset _)) (nonempty : gs' ≠ [])
    (resized : gs.length ≠ gs'.length) :
    SharedWorld.Outcomes D Q supply ⟨w', prodCut n s gs⟩ ≠
      SharedWorld.Outcomes D Q supply ⟨w', {⟨[], .eval readProd, [], []⟩}⟩ := by
  rw [prodCut_edited gs gs' n s w' edited, readProd_outcomes gs' w' edited, Ne, Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  rw [card_prodAnswers, card_prodAnswers] at counted
  have positive : 0 < gs'.length := List.length_pos_iff.mpr nonempty
  exact resized (Nat.eq_of_mul_eq_mul_right positive counted)

/-! ### A write beside a read: the answers depend on the schedule -/

/-- `(add-atom seen g d)`: write `g` into `seen`, then return `d`. -/
def writer (g d : MClosed) : Comp mkeys [] () MTy := .add spSeen (incl g) (.ret (incl d))

/-- The writer's alternative finished. -/
def wrote (d : MClosed) : Branch mkeys [] () MTy := ⟨[], .value (incl d), [], []⟩

theorem answer_wrote (d : MClosed) : Branch.answer (D := D) (wrote d) = {d} :=
  answer_of_determines rfl (determines_incl live_nil d)

/-- The space `seen` after writing `g` into the empty world. -/
theorem written_seen (g : MClosed) :
    setSpace sp seenAddr (sp seenAddr + {⟨incl g, []⟩}) seenAddr = {rowOfClosed g} := by
  rw [setSpace_same, zero_add]
  rfl

/-- The writer first: the reader then reads the written row. -/
theorem writer_first (g d : MClosed) :
    Runs D Q supply (Config.initial sp (.choice (writer g d) readOperand))
      ⟨⟨1, 0, setSpace sp seenAddr (sp seenAddr + {⟨incl g, []⟩})⟩, readValue 0 g ::ₘ wrote d ::ₘ 0⟩ := by
  have addressed : Determines [] spSeen seenAddr := determines_incl live_nil seenAddr
  refine .head (stepMany live_nil (.choice _ _ _ _ _ _)) ?_
  rw [add_zero]
  refine .head (stepOne live_nil (.add _ _ _ _ _ _ _ seenAddr addressed)) ?_
  refine .head (stepOne live_nil (.ret _ _ _ _ _)) ?_
  show Runs D Q supply ⟨⟨0, 0, setSpace sp seenAddr (sp seenAddr + {⟨incl g, []⟩})⟩,
    wrote d ::ₘ ⟨[], .eval readOperand, [], []⟩ ::ₘ 0⟩ _
  rw [Multiset.cons_swap]
  have read := Move.query (D := D) (P := Q) (supply := supply)
    ⟨0, 0, setSpace sp seenAddr (sp seenAddr + {⟨incl g, []⟩})⟩ [] spSeen rowP (.ret rowP) [] [] seenAddr addressed
  change Move D Q supply _ _ _ ((setSpace sp seenAddr (sp seenAddr + {⟨incl g, []⟩}) seenAddr).map _) at read
  rw [written_seen, Multiset.map_singleton] at read
  refine .head (stepOne live_nil read) ?_
  exact .single (stepOne (live_read 0 g) (.ret _ _ _ _ _))

/-- The reader first: it reads the empty space and leaves no alternative. -/
theorem reader_first (g d : MClosed) :
    Runs D Q supply (Config.initial sp (.choice (writer g d) readOperand))
      ⟨⟨1, 0, setSpace sp seenAddr (sp seenAddr + {⟨incl g, []⟩})⟩, wrote d ::ₘ 0⟩ := by
  have addressed : Determines [] spSeen seenAddr := determines_incl live_nil seenAddr
  refine .head (stepMany live_nil (.choice _ _ _ _ _ _)) ?_
  rw [add_zero]
  show Runs D Q supply ⟨⟨0, 0, sp⟩, ⟨[], .eval (writer g d), [], []⟩ ::ₘ ⟨[], .eval readOperand, [], []⟩ ::ₘ 0⟩ _
  rw [Multiset.cons_swap]
  have read := Move.query (D := D) (P := Q) (supply := supply) ⟨0, 0, sp⟩ [] spSeen rowP (.ret rowP) [] []
    seenAddr addressed
  have step : Step D Q supply
      ⟨⟨0, 0, sp⟩, ⟨[], .eval readOperand, [], []⟩ ::ₘ ⟨[], .eval (writer g d), [], []⟩ ::ₘ 0⟩
      ⟨(⟨0, 0, sp⟩ : World mkeys [] ()).fresh, ⟨[], .eval (writer g d), [], []⟩ ::ₘ 0⟩ :=
    Step.of_eq rfl (by simp) live_nil read
  refine .head step ?_
  refine .head (stepOne live_nil (.add _ _ _ _ _ _ _ seenAddr addressed)) ?_
  exact .single (stepOne live_nil (.ret _ _ _ _ _))

/-- **A write beside a read, the answers depend on the schedule**: `(superpose (add-atom seen g d)
(match seen $y $y))`, from the empty world, answers `g` and `d` when the write comes first, and only `d`
when the read does. -/
theorem writeBeside_outcomes (g d : MClosed) :
    ({g} ::ₘ {d} ::ₘ 0 : Multiset (Set MClosed)) ∈
        SharedWorld.Outcomes D Q supply (Config.initial sp (.choice (writer g d) readOperand)) ∧
      ({d} ::ₘ 0 : Multiset (Set MClosed)) ∈
        SharedWorld.Outcomes D Q supply (Config.initial sp (.choice (writer g d) readOperand)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨quiet, answered⟩ := finished_two (Q := Q) (supply := supply)
      (w := ⟨1, 0, setSpace sp seenAddr (sp seenAddr + {⟨incl g, []⟩})⟩) (b := readValue 0 g) (c := wrote d) rfl rfl
      (live_read 0 g) live_nil
    refine ⟨_, writer_first g d, quiet, ?_⟩
    rw [answered, answer_readValue, answer_wrote]
  · refine ⟨_, reader_first g d, fun b member _ w' bs moved => ?_, ?_⟩
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at member
      subst member
      exact finished_no_move moved
    · rw [Config.answers_cons_of_finished ⟨rfl, _, rfl⟩ live_nil, Config.answers_of_zero, answer_wrote]

/-- **No world-indexed system predicts a write beside a read**: the writer changes the space the reader's
answers depend on, so no positions for the reader survive the writer's move. -/
theorem writeBeside_no_world (g d : MClosed) (sys : WorldSystem D Q supply (answers (D := D)))
    (X : Multiset (Set MClosed)) : ¬ sys.Predicts X (Config.initial sp (.choice (writer g d) readOperand)) := by
  intro inv
  obtain ⟨first, second⟩ := writeBeside_outcomes (Q := Q) (supply := supply) g d
  rw [sys.answer_outcomes inv, Set.mem_singleton_iff] at first second
  have counted := congrArg Multiset.card (first.trans second.symm)
  simp at counted

/-! ### An edit in mid-run: revalidate the unfinished, keep the finished -/

theorem reader_values_futures (f : MClosed → Multiset (Set MClosed)) (n : ℕ) (w : World mkeys [] ()) :
    ∀ gs : List MClosed, Futures (D := D) (ReaderPos f w) ((gs.map (readValue n) : List _) : Multiset _)
      (gs.map f).sum ((gs.map fun _ => 0 : List ℕ) : Multiset ℕ)
  | [] => by simpa using Futures.zero
  | g :: rest => by
      simpa using Futures.cons (Or.inr ⟨n, g, Or.inr ⟨rfl, rfl⟩, rfl⟩ : ReaderPos f w (readValue n g) (f g) 0)
        (reader_values_futures f n w rest)

/-- The answers of a read of rows holding `gs`. -/
def readAnswers (gs : List MClosed) : Multiset (Set MClosed) :=
  (gs.map fun g => ({({g} : Set MClosed)} : Multiset (Set MClosed))).sum

/-- **Revalidating only the unfinished alternative is exact**: one reader has read the rows `gs` and
finished, and then the world is edited so that `seen` holds the rows `gs'`. The finished alternatives keep
their answers, and the unread reader is predicted afresh in the edited world: every run answers `gs`, as
read before the edit, and `gs'`. -/
theorem readers_revalidated (gs gs' : List MClosed) (n : ℕ) (w' : World mkeys [] ())
    (edited : w'.spaces seenAddr = ((gs'.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply
        ⟨w', ((gs.map (readValue n) : List _) : Multiset _) + {⟨[], .eval readOperand, [], []⟩}⟩ =
      {readAnswers gs + readAnswers gs'} :=
  (readersSystem (Q := Q) (supply := supply)).answer_outcomes
    ⟨_, _, 0, _, (add_zero _).symm,
      (reader_values_futures _ n w' gs).add (Futures.single (Or.inl ⟨gs', edited, rfl, rfl, rfl⟩)),
      by simp [answers, readAnswers], by simp⟩

/-- **Renewing the whole expression** in the edited world: both readers read `gs'`. -/
theorem readers_renewed (gs' : List MClosed) (w' : World mkeys [] ())
    (edited : w'.spaces seenAddr = ((gs'.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨w', {⟨[], .eval readOperand, [], []⟩, ⟨[], .eval readOperand, [], []⟩}⟩ =
      {readAnswers gs' + readAnswers gs'} :=
  readers_outcomes gs' w' edited

/-- **The exact criterion for a benign edit, for readers**: keeping the finished reader's answers and
revalidating the unread one agrees with renewing the whole expression in the edited world exactly when
the edit leaves the answers of `seen` unchanged. -/
theorem revalidated_eq_renewed_iff (gs gs' : List MClosed) (n : ℕ) (w' : World mkeys [] ())
    (edited : w'.spaces seenAddr = ((gs'.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply
        ⟨w', ((gs.map (readValue n) : List _) : Multiset _) + {⟨[], .eval readOperand, [], []⟩}⟩ =
      SharedWorld.Outcomes D Q supply ⟨w', {⟨[], .eval readOperand, [], []⟩, ⟨[], .eval readOperand, [], []⟩}⟩ ↔
      readAnswers gs = readAnswers gs' := by
  rw [readers_revalidated gs gs' n w' edited, readers_renewed gs' w' edited, Set.singleton_eq_singleton_iff,
    add_left_inj]

/-- A duplicate row is not benign once a reader has finished: with `seen` edited from `[g]` to `[g, g]`,
keeping the finished reader and revalidating the other differs from renewing the whole expression. -/
theorem duplicate_row_not_benign (g : MClosed) (n : ℕ) (w' : World mkeys [] ())
    (edited : w'.spaces seenAddr = (([g, g].map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply
        ⟨w', (([g].map (readValue n) : List _) : Multiset _) + {⟨[], .eval readOperand, [], []⟩}⟩ ≠
      SharedWorld.Outcomes D Q supply ⟨w', {⟨[], .eval readOperand, [], []⟩, ⟨[], .eval readOperand, [], []⟩}⟩ := by
  rw [Ne, revalidated_eq_renewed_iff [g] [g, g] n w' edited]
  intro same
  have counted := congrArg Multiset.card same
  simp [readAnswers] at counted

/-- **An already performed write against rerunning it**: in the world after `(add-atom seen g ...)` has
written `g`, continuing with the pending read answers `gs` and `g`, while rerunning the whole
write-then-read expression writes `g` again and answers it twice. -/
theorem continued_ne_rerun (gs : List MClosed) (g : MClosed) :
    SharedWorld.Outcomes D Q supply
        ⟨seenWorld 0 (((gs ++ [g]).map rowOfClosed : List _) : Multiset _), {⟨[], .eval readOperand, [], []⟩}⟩ ≠
      SharedWorld.Outcomes D Q supply
        ⟨seenWorld 0 (((gs ++ [g]).map rowOfClosed : List _) : Multiset _), {⟨[], .eval (writeRead g), [], []⟩}⟩ := by
  rw [read_outcomes, writeRead_outcomes, Ne, Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  simp at counted

/-! ### Running a write-then-read definition twice: the history, not the marginals -/

/-- The call `(wr)`. -/
def wrD : MData := tuple [sym "wr"]

/-- The pattern variable of the read in `wr`. -/
def wrY : MData := foD [] [40] 0

/-- The atom written. -/
def atomA : MClosed := csym "A"

/-- `(= (wr) (add-atom seen A (match seen $y $y)))`. -/
def wrE : Equation mkeys [] () MTy := ⟨[40], wrD, .add spSeen (incl atomA) (.query spSeen wrY (.ret wrY))⟩

/-- The program defining `wr` alone. -/
def wrQ : Program mkeys [] () MTy := ⟨[wrE], fun t => .apply t⟩

def aW : MData := foD [] [41] 0
def bW : MData := foD [] [42] 0

/-- `(let $a (wr) (let $b (wr) (Pair $a $b)))`: the computation run at each use, as by name. -/
def twoCalls : Comp mkeys [] () MTy :=
  .let_ [41] aW (.apply wrD) (.let_ [42] bW (.apply wrD) (.ret (tuple [sym "Pair", aW, bW])))

/-- The assignment reading every name as `A`; it solves every store of the runs below. -/
def allA : Assignment (fam mkeys) (fam mkeys) := fun _ => symAt "A"

theorem allA_name (scopes site : List ℕ) (index : ℕ) : instantiate allA (foD scopes site index) = incl atomA :=
  (instantiate_foD allA scopes site index).trans rfl

theorem allA_atom : instantiate allA (incl atomA) = incl atomA := Rigid.instantiate_include allA atomA

theorem allA_copy (n : ℕ) (t : MData) : instantiate allA (instantiate (copyAt mkeys n) t) = instantiate allA t := by
  rw [instantiate_comp]
  refine StoreSupport.instantiate_congr _ _ t fun x _ => ?_
  show instantiate allA (generator (fam mkeys) ⟨n :: x.scopes, x.key⟩) = allA x
  rw [instantiate_generator]
  rfl

theorem models_allA_copy {K : List (Constraint mkeys [] ())} (n : ℕ) (solved : Models allA K) :
    Models allA (copyStore n K) := by
  intro c member
  obtain ⟨c₀, member₀, rfl⟩ := List.mem_map.mp member
  rw [allA_copy, allA_copy]
  exact solved c₀ member₀

/-- The head equation of a call of `wr`. -/
def wrHead : Constraint mkeys [] () := (wrD, wrD)

/-- The stores of the run: the first call's head, its read of the first row, the binding of `$a`, the
second call's head, and its reads of the two rows. -/
def wrK1 : List (Constraint mkeys [] ()) := [] ++ [wrHead]
def wrRow1 : Row mkeys [] () := ⟨incl atomA, wrK1⟩
def wrK2 : List (Constraint mkeys [] ()) := wrK1 ++ rowUse 1 wrRow1 (foD [0] [40] 0)
def wrK3 : List (Constraint mkeys [] ()) := wrK2 ++ [(foD [2] [41] 0, foD [0] [40] 0)]
def wrK4 : List (Constraint mkeys [] ()) := wrK3 ++ [wrHead]
def wrRow2 : Row mkeys [] () := ⟨incl atomA, wrK4⟩

theorem allA_K1 : Models allA wrK1 := by
  intro c member
  simp only [wrK1, List.nil_append, List.mem_singleton] at member
  subst member
  rfl

theorem allA_rowUse {K : List (Constraint mkeys [] ())} (n : ℕ) (solved : Models allA K) (y : MData)
    (isName : instantiate allA y = incl atomA) : Models allA (rowUse n ⟨incl atomA, K⟩ y) := by
  rw [rowUse, models_append]
  refine ⟨models_allA_copy n solved, fun c member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  show instantiate allA y = instantiate allA (instantiate (copyAt mkeys n) (incl atomA))
  rw [allA_copy, allA_atom, isName]

theorem allA_K2 : Models allA wrK2 :=
  (models_append allA _ _).mpr ⟨allA_K1, allA_rowUse 1 allA_K1 _ (allA_name _ _ _)⟩

theorem allA_K3 : Models allA wrK3 := by
  refine (models_append allA _ _).mpr ⟨allA_K2, fun c member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  show instantiate allA (foD [2] [41] 0) = instantiate allA (foD [0] [40] 0)
  rw [allA_name, allA_name]

theorem allA_K4 : Models allA wrK4 := by
  refine (models_append allA _ _).mpr ⟨allA_K3, fun c member => ?_⟩
  rw [List.mem_singleton] at member
  subst member
  rfl

/-- The stores of the two final readers, each extended by the binding of `$b` at scope `s`. -/
def wrL (row : Row mkeys [] ()) : List (Constraint mkeys [] ()) := wrK4 ++ rowUse 4 row (foD [3] [40] 0)

theorem allA_L1 : Models allA (wrL wrRow1) :=
  (models_append allA _ _).mpr ⟨allA_K4, allA_rowUse 4 allA_K1 _ (allA_name _ _ _)⟩

theorem allA_L2 : Models allA (wrL wrRow2) :=
  (models_append allA _ _).mpr ⟨allA_K4, allA_rowUse 4 allA_K4 _ (allA_name _ _ _)⟩

/-- In every store extending the first read, `$a` holds `A`. -/
theorem wr_a_determined {L : List (Constraint mkeys [] ())} (live : Solvable (wrK3 ++ L)) :
    Determines (wrK3 ++ L) (foD [2] [41] 0) atomA := by
  refine ⟨live, fun target σ solved => ?_⟩
  have bindA : instantiate σ (foD [2] [41] 0) = instantiate σ (foD [0] [40] 0) :=
    solved _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have readY : instantiate σ (foD [0] [40] 0) = instantiate σ (instantiate (copyAt mkeys 1) (incl atomA)) := by
    have member : (foD [0] [40] 0, instantiate (copyAt mkeys 1) (incl atomA)) ∈ wrK3 ++ L := by
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_append_right _ (List.mem_singleton_self _)
    exact solved _ member
  rw [bindA, readY, incl, Rigid.instantiate_include, Rigid.instantiate_include]

/-- The stores of the final readers: solved by `allA`, with `$a` and the second read's value holding `A`. -/
def WrTail (L : List (Constraint mkeys [] ())) : Prop :=
  Models allA L ∧ Determines L (foD [2] [41] 0) atomA ∧ Determines L (foD [3] [40] 0) atomA

/-- The answer `(Pair A A)`. -/
def pairAA : Multiset (Set MClosed) := {({ctuple [csym "Pair", atomA, atomA]} : Set MClosed)}

/-- The second call's continuation: bind `$b` and return `(Pair $a $b)`. -/
def wrF2 : Frame mkeys [] () MTy := .bindTo [42] bW (.ret (tuple [sym "Pair", foD [2] [41] 0, bW]))

theorem tail_bound_live {L : List (Constraint mkeys [] ())} (s : ℕ) (tail : WrTail L) :
    Solvable (L ++ [(foD [s] [42] 0, foD [3] [40] 0)]) := by
  refine ⟨_, _, allA, (models_append allA _ _).mpr ⟨tail.1, fun c member => ?_⟩⟩
  rw [List.mem_singleton] at member
  subst member
  show instantiate allA (foD [s] [42] 0) = instantiate allA (foD [3] [40] 0)
  rw [allA_name, allA_name]

theorem tail_answer {L : List (Constraint mkeys [] ())} (s : ℕ) (tail : WrTail L) :
    Branch.answer (D := D) (⟨L ++ [(foD [s] [42] 0, foD [3] [40] 0)],
      .value (tuple [sym "Pair", foD [2] [41] 0, foD [s] [42] 0]), [], []⟩ : Branch mkeys [] () MTy) =
      {ctuple [csym "Pair", atomA, atomA]} := by
  have live := tail_bound_live s tail
  refine answer_of_determines rfl (determines_pair (Determines.extend tail.2.1 live) ⟨live, fun target σ solved => ?_⟩)
  have bound : instantiate σ (foD [s] [42] 0) = instantiate σ (foD [3] [40] 0) :=
    solved _ (List.mem_append_right _ (List.mem_singleton_self _))
  rw [bound]
  exact tail.2.2.2 target σ ((models_append σ _ _).mp solved).1

/-- The positions of the final readers: about to return the value read, holding it at the frame, the pair
bound, and the pair returned. -/
inductive TailPos : Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → Prop
  | reading {L : List (Constraint mkeys [] ())} : WrTail L →
      TailPos ⟨L, .eval (.ret (foD [3] [40] 0)), [wrF2], []⟩ pairAA 3
  | read {L : List (Constraint mkeys [] ())} : WrTail L → TailPos ⟨L, .value (foD [3] [40] 0), [wrF2], []⟩ pairAA 2
  | bound {L : List (Constraint mkeys [] ())} (s : ℕ) : WrTail L →
      TailPos ⟨L ++ [(foD [s] [42] 0, foD [3] [40] 0)],
        .eval (.ret (tuple [sym "Pair", foD [2] [41] 0, foD [s] [42] 0])), [], []⟩ pairAA 1
  | done {L : List (Constraint mkeys [] ())} (s : ℕ) : WrTail L →
      TailPos ⟨L ++ [(foD [s] [42] 0, foD [3] [40] 0)],
        .value (tuple [sym "Pair", foD [2] [41] 0, foD [s] [42] 0]), [], []⟩ pairAA 0

/-- **The final readers answer `(Pair A A)` each**, whatever the world: nothing they do reads it. -/
noncomputable def tailSystem : PredictionSystem D wrQ supply (answers (D := D)) :=
  PredictionSystem.ofAnswers TailPos
    (by
      intro b G r pos
      cases pos with
      | reading tail => exact ⟨_, _, allA, tail.1⟩
      | read tail => exact ⟨_, _, allA, tail.1⟩
      | bound s tail => exact tail_bound_live s tail
      | done s tail => exact tail_bound_live s tail)
    (by
      intro b G r w w' bs pos moved
      cases pos with
      | reading tail =>
          obtain ⟨rfl, rfl⟩ := ret_inv moved
          exact ⟨_, 0, {2}, (add_zero _).symm, Futures.single (TailPos.read tail), by simp, by simp⟩
      | read tail =>
          obtain ⟨rfl, rfl⟩ := letBind_inv moved
          exact ⟨_, 0, {1}, (add_zero _).symm, Futures.single (TailPos.bound w.scope tail), by simp, by simp⟩
      | bound s tail =>
          obtain ⟨rfl, rfl⟩ := ret_inv moved
          exact ⟨_, 0, {0}, (add_zero _).symm, Futures.single (TailPos.done s tail), by simp, by simp⟩
      | done s tail => exact (finished_no_move moved).elim)
    (by
      intro b G r pos unfinished w
      cases pos with
      | reading tail => exact ⟨_, _, .ret _ _ _ _ _⟩
      | read tail => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
      | bound s tail => exact ⟨_, _, .ret _ _ _ _ _⟩
      | done s tail => exact absurd ⟨rfl, _, rfl⟩ unfinished)
    (by
      intro b G r pos finished
      cases pos with
      | reading tail =>
          obtain ⟨frames, -⟩ := finished
          cases frames
      | read tail =>
          obtain ⟨frames, -⟩ := finished
          cases frames
      | bound s tail =>
          obtain ⟨-, t, focus⟩ := finished
          cases focus
      | done s tail =>
          show pairAA = {Branch.answer (D := D) _}
          rw [tail_answer s tail]
          rfl)

/-- **A move with a unique result keeps the outcomes** of a configuration with one alternative. -/
theorem outcomes_single {Q' : Program mkeys [] () MTy} {w w' : World mkeys [] ()} {b : Branch mkeys [] () MTy}
    {bs : Multiset (Branch mkeys [] () MTy)} (live : Solvable b.store) (moved : Move D Q' supply w b w' bs)
    (unique : ∀ w'' bs', Move D Q' supply w b w'' bs' → w'' = w' ∧ bs' = bs) :
    SharedWorld.Outcomes D Q' supply ⟨w, {b}⟩ = SharedWorld.Outcomes D Q' supply ⟨w', bs⟩ := by
  have step : Step D Q' supply ⟨w, {b}⟩ ⟨w', bs⟩ := Step.of_eq rfl (add_zero _).symm live moved
  refine outcomes_forced step (fun C' st => ?_) fun quiet => quiet _ (Multiset.mem_singleton_self _) live _ _ moved
  obtain ⟨w'', bs', moved', rfl⟩ := step_of_live (dead := 0) (by simp) st
  obtain ⟨rfl, rfl⟩ := unique w'' bs' moved'
  simp

/-- A write moves to one alternative, adding the atom with the store to the space addressed. -/
theorem add_inv {D' : Discipline MSig [] ()} {Q' : Program mkeys [] () D'.Ty} {supply' : ℕ → MClosed}
    {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {sp t : MData} {k : Comp mkeys [] () D'.Ty}
    {fs : List (Frame mkeys [] () D'.Ty)} {ps : List (MData × Comp mkeys [] () D'.Ty)}
    {bs : Multiset (Branch mkeys [] () D'.Ty)} (moved : Move D' Q' supply' w ⟨K, .eval (.add sp t k), fs, ps⟩ w' bs) :
    ∃ h, Determines K sp h ∧ w' = ⟨w.scope, w.handles, setSpace w.spaces h (w.spaces h + {⟨t, K⟩})⟩ ∧
      bs = {⟨K, .eval k, fs, ps⟩} := by
  cases moved with
  | add _ _ _ _ _ _ h determined => exact ⟨h, determined, rfl, rfl⟩

/-- The first call's continuation: bind `$a`, then call `wr` again. -/
def wrF1 : Frame mkeys [] () MTy := .bindTo [41] aW (.let_ [42] bW (.apply wrD) (.ret (tuple [sym "Pair", aW, bW])))

/-- The space `seen` after the first write, and after the second. -/
noncomputable def wrS1 : MClosed → Multiset (Row mkeys [] ()) := setSpace sp seenAddr (sp seenAddr + {wrRow1})
noncomputable def wrS2 : MClosed → Multiset (Row mkeys [] ()) := setSpace wrS1 seenAddr (wrS1 seenAddr + {wrRow2})

theorem wrS1_seen : wrS1 seenAddr = {wrRow1} := by
  rw [wrS1, setSpace_same]
  exact zero_add _

theorem wrS2_seen : wrS2 seenAddr = {wrRow1} + {wrRow2} := by
  rw [wrS2, setSpace_same, wrS1_seen]

theorem wr_matched (n : ℕ) {K : List (Constraint mkeys [] ())} (live : Solvable K) :
    ∃ e ∈ wrQ.equations, Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, wrD)]) := by
  refine ⟨wrE, List.mem_singleton_self _, ?_⟩
  obtain ⟨X, tg, σ, solved⟩ := live
  refine ⟨X, tg, σ, (models_append σ _ _).mpr ⟨solved, fun c member => ?_⟩⟩
  rw [List.mem_singleton] at member
  subst member
  rfl

theorem wrL_eq (r : Row mkeys [] ()) : wrL r = wrK3 ++ ([wrHead] ++ rowUse 4 r (foD [3] [40] 0)) := by
  rw [wrL, wrK4, List.append_assoc]

theorem wrL_tail (r : Row mkeys [] ()) (atom : r.atom = incl atomA) (solved : Models allA (wrL r)) :
    WrTail (wrL r) := by
  have live : Solvable (wrL r) := ⟨_, _, allA, solved⟩
  refine ⟨solved, ?_, ⟨live, fun target σ models => ?_⟩⟩
  · rw [wrL_eq] at live ⊢
    exact wr_a_determined live
  · have member : (foD [3] [40] 0, instantiate (copyAt mkeys 4) r.atom) ∈ wrL r := by
      rw [wrL, rowUse]
      simp
    rw [models _ member, atom, incl, Rigid.instantiate_include, Rigid.instantiate_include]

/-- **Running the write-then-read definition twice reads the first run's write**: from the empty world,
every run of `(let $a (wr) (let $b (wr) (Pair $a $b)))`, with `(= (wr) (add-atom seen A (match seen $y $y)))`,
answers `(Pair A A)` exactly twice. The first call reads its own row; the second reads both rows, its own and
the first call's. -/
theorem twoCalls_outcomes :
    SharedWorld.Outcomes D wrQ supply (Config.initial sp twoCalls) = {pairAA + pairAA} := by
  have addressed : ∀ {K : List (Constraint mkeys [] ())}, Solvable K → Determines K spSeen seenAddr :=
    fun live => determines_incl live seenAddr
  have liveK1 : Solvable wrK1 := ⟨_, _, allA, allA_K1⟩
  have liveK2 : Solvable wrK2 := ⟨_, _, allA, allA_K2⟩
  have liveK3 : Solvable wrK3 := ⟨_, _, allA, allA_K3⟩
  have liveK4 : Solvable wrK4 := ⟨_, _, allA, allA_K4⟩
  have e1 : SharedWorld.Outcomes D wrQ supply (Config.initial sp twoCalls) =
      SharedWorld.Outcomes D wrQ supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply wrD), [wrF1], []⟩}⟩ :=
    outcomes_single live_nil (Move.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e2 : SharedWorld.Outcomes D wrQ supply ⟨⟨0, 0, sp⟩, {⟨[], .eval (.apply wrD), [wrF1], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, sp⟩, {⟨wrK1, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0)))), [wrF1], []⟩}⟩ :=
    outcomes_single live_nil (Move.apply _ _ _ _ _ (wr_matched 0 live_nil)) fun _ _ m =>
      apply_inv m (wr_matched 0 live_nil)
  have e3 : SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, sp⟩, {⟨wrK1, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0)))), [wrF1], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, wrS1⟩,
        {⟨wrK1, .eval (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0))), [wrF1], []⟩}⟩ :=
    outcomes_single liveK1 (Move.add _ _ _ _ _ _ _ seenAddr (addressed liveK1)) fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := add_inv m
      obtain rfl := addressed_seen liveK1 det
      exact ⟨rfl, rfl⟩
  have m4 := Move.query (D := D) (P := wrQ) (supply := supply) ⟨1, 0, wrS1⟩ wrK1 spSeen (foD [0] [40] 0)
    (.ret (foD [0] [40] 0)) [wrF1] [] seenAddr (addressed liveK1)
  change Move D wrQ supply _ _ _ ((wrS1 seenAddr).map _) at m4
  rw [wrS1_seen, Multiset.map_singleton] at m4
  have e4 : SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, wrS1⟩,
        {⟨wrK1, .eval (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0))), [wrF1], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨2, 0, wrS1⟩, {⟨wrK2, .eval (.ret (foD [0] [40] 0)), [wrF1], []⟩}⟩ :=
    outcomes_single liveK1 m4 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveK1 det
      refine ⟨rfl, ?_⟩
      change ((wrS1 seenAddr).map _) = _
      rw [wrS1_seen, Multiset.map_singleton]
      rfl
  have e5 : SharedWorld.Outcomes D wrQ supply ⟨⟨2, 0, wrS1⟩, {⟨wrK2, .eval (.ret (foD [0] [40] 0)), [wrF1], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨2, 0, wrS1⟩, {⟨wrK2, .value (foD [0] [40] 0), [wrF1], []⟩}⟩ :=
    outcomes_single liveK2 (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  have e6 : SharedWorld.Outcomes D wrQ supply ⟨⟨2, 0, wrS1⟩, {⟨wrK2, .value (foD [0] [40] 0), [wrF1], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, wrS1⟩, {⟨wrK3, .eval (.let_ [42] bW (.apply wrD)
        (.ret (tuple [sym "Pair", foD [2] [41] 0, bW]))), [], []⟩}⟩ :=
    outcomes_single liveK2 (.letBind _ _ _ _ _ _ _ _) fun _ _ m => letBind_inv m
  have e7 : SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, wrS1⟩, {⟨wrK3, .eval (.let_ [42] bW (.apply wrD)
        (.ret (tuple [sym "Pair", foD [2] [41] 0, bW]))), [], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, wrS1⟩, {⟨wrK3, .eval (.apply wrD), [wrF2], []⟩}⟩ :=
    outcomes_single liveK3 (Move.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e8 : SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, wrS1⟩, {⟨wrK3, .eval (.apply wrD), [wrF2], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, wrS1⟩, {⟨wrK4, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0)))), [wrF2], []⟩}⟩ :=
    outcomes_single liveK3 (Move.apply _ _ _ _ _ (wr_matched 3 liveK3)) fun _ _ m =>
      apply_inv m (wr_matched 3 liveK3)
  have e9 : SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, wrS1⟩, {⟨wrK4, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0)))), [wrF2], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, wrS2⟩,
        {⟨wrK4, .eval (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0))), [wrF2], []⟩}⟩ :=
    outcomes_single liveK4 (Move.add _ _ _ _ _ _ _ seenAddr (addressed liveK4)) fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := add_inv m
      obtain rfl := addressed_seen liveK4 det
      exact ⟨rfl, rfl⟩
  have m10 := Move.query (D := D) (P := wrQ) (supply := supply) ⟨4, 0, wrS2⟩ wrK4 spSeen (foD [3] [40] 0)
    (.ret (foD [3] [40] 0)) [wrF2] [] seenAddr (addressed liveK4)
  change Move D wrQ supply _ _ _ ((wrS2 seenAddr).map _) at m10
  rw [wrS2_seen, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Multiset.singleton_add] at m10
  have e10 : SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, wrS2⟩,
        {⟨wrK4, .eval (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0))), [wrF2], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨5, 0, wrS2⟩,
        {⟨wrL wrRow1, .eval (.ret (foD [3] [40] 0)), [wrF2], []⟩, ⟨wrL wrRow2, .eval (.ret (foD [3] [40] 0)), [wrF2], []⟩}⟩ :=
    outcomes_single liveK4 m10 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveK4 det
      refine ⟨rfl, ?_⟩
      change ((wrS2 seenAddr).map _) = _
      rw [wrS2_seen, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Multiset.singleton_add]
      rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  exact (tailSystem (supply := supply)).answer_outcomes
    ⟨{3, 3}, _, 0, _, (add_zero _).symm,
      Futures.pair (TailPos.reading (wrL_tail wrRow1 rfl allA_L1)) (TailPos.reading (wrL_tail wrRow2 rfl allA_L2)),
      by simp [answers], by simp⟩

/-- A configuration whose one alternative has finished, with a solvable store, answers its answer. -/
theorem outcomes_finished_single {Q' : Program mkeys [] () MTy} {w : World mkeys [] ()}
    {K : List (Constraint mkeys [] ())} {t : MData} (live : Solvable K) :
    SharedWorld.Outcomes D Q' supply ⟨w, {⟨K, .value t, [], []⟩}⟩ =
      {{Branch.answer (D := D) (⟨K, .value t, [], []⟩ : Branch mkeys [] () MTy)}} := by
  have quiet : Config.Quiescent (D := D) Q' supply (⟨w, {⟨K, .value t, [], []⟩}⟩ : Config mkeys [] () MTy) :=
    Config.quiescent_single
  ext A
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, run, -, rfl⟩
    rcases Relation.ReflTransGen.cases_head run with rfl | ⟨C', first, -⟩
    · show Config.answers (D := D) (⟨w, ⟨K, .value t, [], []⟩ ::ₘ 0⟩ : Config mkeys [] () MTy) = _
      rw [Config.answers_cons_of_finished (D := D) ⟨rfl, _, rfl⟩ live,
        Config.answers_of_zero]
      rfl
    · obtain ⟨w', bs, moved, -⟩ := step_of_live (dead := 0) (by simp) first
      exact (finished_no_move moved).elim
  · rintro rfl
    refine ⟨_, .refl, quiet, ?_⟩
    show Config.answers (D := D) (⟨w, ⟨K, .value t, [], []⟩ ::ₘ 0⟩ : Config mkeys [] () MTy) = _
    rw [Config.answers_cons_of_finished (D := D) ⟨rfl, _, rfl⟩ live,
      Config.answers_of_zero]
    rfl

/-- **One call of the write-then-read definition answers `A` once**, from the empty world: its marginal. -/
theorem oneCall_outcomes :
    SharedWorld.Outcomes D wrQ supply (Config.initial sp (.apply wrD)) = {{({atomA} : Set MClosed)}} := by
  have liveK1 : Solvable wrK1 := ⟨_, _, allA, allA_K1⟩
  have liveK2 : Solvable wrK2 := ⟨_, _, allA, allA_K2⟩
  have e2 : SharedWorld.Outcomes D wrQ supply (Config.initial sp (.apply wrD)) =
      SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, sp⟩, {⟨wrK1, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0)))), [], []⟩}⟩ :=
    outcomes_single live_nil (Move.apply _ _ _ _ _ (wr_matched 0 live_nil)) fun _ _ m =>
      apply_inv m (wr_matched 0 live_nil)
  have e3 : SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, sp⟩, {⟨wrK1, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0)))), [], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, wrS1⟩,
        {⟨wrK1, .eval (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0))), [], []⟩}⟩ :=
    outcomes_single liveK1 (Move.add _ _ _ _ _ _ _ seenAddr (determines_incl liveK1 seenAddr)) fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := add_inv m
      obtain rfl := addressed_seen liveK1 det
      exact ⟨rfl, rfl⟩
  have m4 := Move.query (D := D) (P := wrQ) (supply := supply) ⟨1, 0, wrS1⟩ wrK1 spSeen (foD [0] [40] 0)
    (.ret (foD [0] [40] 0)) [] [] seenAddr (determines_incl liveK1 seenAddr)
  change Move D wrQ supply _ _ _ ((wrS1 seenAddr).map _) at m4
  rw [wrS1_seen, Multiset.map_singleton] at m4
  have e4 : SharedWorld.Outcomes D wrQ supply ⟨⟨1, 0, wrS1⟩,
        {⟨wrK1, .eval (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0))), [], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨2, 0, wrS1⟩, {⟨wrK2, .eval (.ret (foD [0] [40] 0)), [], []⟩}⟩ :=
    outcomes_single liveK1 m4 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveK1 det
      refine ⟨rfl, ?_⟩
      change ((wrS1 seenAddr).map _) = _
      rw [wrS1_seen, Multiset.map_singleton]
      rfl
  have e5 : SharedWorld.Outcomes D wrQ supply ⟨⟨2, 0, wrS1⟩, {⟨wrK2, .eval (.ret (foD [0] [40] 0)), [], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨2, 0, wrS1⟩, {⟨wrK2, .value (foD [0] [40] 0), [], []⟩}⟩ :=
    outcomes_single liveK2 (.ret _ _ _ _ _) fun _ _ m => ret_inv m
  rw [e2, e3, e4, e5, outcomes_finished_single liveK2]
  congr 2
  refine answer_of_determines rfl ⟨liveK2, fun target σ solved => ?_⟩
  have member : (foD [0] [40] 0, instantiate (copyAt mkeys 1) (incl atomA)) ∈ wrK2 := by
    rw [wrK2, rowUse]
    simp [wrRow1]
  rw [solved _ member, incl, Rigid.instantiate_include, Rigid.instantiate_include]

/-- **Run at each use, a write-then-read computation answers by its history, not by the product of its
marginals**: one call answers `A` once (`oneCall_outcomes`), so the product of two independent calls would
answer `(Pair A A)` once; the two calls in sequence answer it twice (`twoCalls_outcomes`), because the
second reads the first one's write. -/
theorem twoCalls_not_marginals :
    SharedWorld.Outcomes D wrQ supply (Config.initial sp twoCalls) ≠ {prodBag [atomA] [atomA]} := by
  rw [twoCalls_outcomes, Ne, Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  simp [pairAA, prodBag, rowBag] at counted

/-! ### A reached cut between the two calls, and an edit there -/

/-- The cut of `twoCalls` after the first call: `$a` bound to what it read, the second call about to start. -/
def wrCut : Branch mkeys [] () MTy :=
  ⟨wrK3, .eval (.let_ [42] bW (.apply wrD) (.ret (tuple [sym "Pair", foD [2] [41] 0, bW]))), [], []⟩

/-- **The cut between the two calls is reached by an actual run** from the empty world: the first call
writes its row, reads it, and binds `$a`. -/
theorem twoCalls_reaches_cut : Runs D wrQ supply (Config.initial sp twoCalls) ⟨⟨3, 0, wrS1⟩, {wrCut}⟩ := by
  have liveK1 : Solvable wrK1 := ⟨_, _, allA, allA_K1⟩
  have liveK2 : Solvable wrK2 := ⟨_, _, allA, allA_K2⟩
  refine .head (stepOne (b' := ⟨[], .eval (.apply wrD), [wrF1], []⟩) live_nil (Move.letStart _ _ _ _ _ _ _ _)) ?_
  refine .head (stepOne (w' := ⟨1, 0, sp⟩) (b' := ⟨wrK1, .eval (.add spSeen (incl atomA)
    (.query spSeen (foD [0] [40] 0) (.ret (foD [0] [40] 0)))), [wrF1], []⟩) live_nil
    (Move.apply _ _ _ _ _ (wr_matched 0 live_nil))) ?_
  refine .head (stepOne (w' := ⟨1, 0, wrS1⟩) (b' := ⟨wrK1, .eval (.query spSeen (foD [0] [40] 0)
    (.ret (foD [0] [40] 0))), [wrF1], []⟩) liveK1 (Move.add _ _ _ _ _ _ _ seenAddr (determines_incl liveK1 seenAddr))) ?_
  have m4 := Move.query (D := D) (P := wrQ) (supply := supply) ⟨1, 0, wrS1⟩ wrK1 spSeen (foD [0] [40] 0)
    (.ret (foD [0] [40] 0)) [wrF1] [] seenAddr (determines_incl liveK1 seenAddr)
  change Move D wrQ supply _ _ _ ((wrS1 seenAddr).map _) at m4
  rw [wrS1_seen, Multiset.map_singleton] at m4
  refine .head (stepOne liveK1 m4) ?_
  refine .head (stepOne (b' := ⟨wrK2, .value (foD [0] [40] 0), [wrF1], []⟩) liveK2 (.ret _ _ _ _ _)) ?_
  exact .single (stepOne (w' := ⟨3, 0, wrS1⟩) (b' := wrCut) liveK2 (.letBind _ _ _ _ _ _ _ _))

/-- The second call's reader of the row `r`, about to return what it read. -/
def wrReading (r : Row mkeys [] ()) : Branch mkeys [] () MTy := ⟨wrL r, .eval (.ret (foD [3] [40] 0)), [wrF2], []⟩

/-- Rows holding `A` with stores that `allA` solves, as the program's own writes are. -/
def AtomRow (r : Row mkeys [] ()) : Prop := r.atom = incl atomA ∧ Models allA r.store

theorem atomRow_tail {r : Row mkeys [] ()} (row : AtomRow r) : WrTail (wrL r) := by
  refine wrL_tail r row.1 ((models_append allA _ _).mpr ⟨allA_K4, ?_⟩)
  obtain ⟨atom, store⟩ := r
  obtain ⟨atomEq, solved⟩ := row
  change atom = incl atomA at atomEq
  subst atomEq
  exact allA_rowUse 4 solved _ (allA_name _ _ _)

theorem readings_futures : ∀ rows : List (Row mkeys [] ()), (∀ r ∈ rows, AtomRow r) →
    Futures (D := D) TailPos ((rows.map wrReading : List _) : Multiset _) (rows.map fun _ => pairAA).sum
      ((rows.map fun _ => 3 : List ℕ) : Multiset ℕ)
  | [], _ => by simpa using Futures.zero
  | r :: rest, all => by
      have head : TailPos (wrReading r) pairAA 3 := TailPos.reading (atomRow_tail (all r (List.mem_cons_self ..)))
      have tail := readings_futures rest fun r' member => all r' (List.mem_cons_of_mem _ member)
      simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe]
      exact Futures.cons head tail

/-- **From the cut, the second call reads exactly the rows there, and its own write**: in a world whose
`seen` holds the rows `rs`, each holding `A` with a store solved by `allA`, the cut answers `(Pair A A)`
once for each row of `rs` and once more for the row the second call writes. -/
theorem wrCut_outcomes (rs : List (Row mkeys [] ())) (all : ∀ r ∈ rs, AtomRow r)
    (S : MClosed → Multiset (Row mkeys [] ())) (seen : S seenAddr = (rs : Multiset _)) :
    SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, S⟩, {wrCut}⟩ = {((rs ++ [wrRow2]).map fun _ => pairAA).sum} := by
  have liveK3 : Solvable wrK3 := ⟨_, _, allA, allA_K3⟩
  have liveK4 : Solvable wrK4 := ⟨_, _, allA, allA_K4⟩
  have e7 : SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, S⟩, {wrCut}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, S⟩, {⟨wrK3, .eval (.apply wrD), [wrF2], []⟩}⟩ :=
    outcomes_single liveK3 (Move.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e8 : SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, S⟩, {⟨wrK3, .eval (.apply wrD), [wrF2], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, S⟩, {⟨wrK4, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0)))), [wrF2], []⟩}⟩ :=
    outcomes_single liveK3 (Move.apply _ _ _ _ _ (wr_matched 3 liveK3)) fun _ _ m =>
      apply_inv m (wr_matched 3 liveK3)
  have e9 : SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, S⟩, {⟨wrK4, .eval (.add spSeen (incl atomA)
        (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0)))), [wrF2], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, setSpace S seenAddr (S seenAddr + {wrRow2})⟩,
        {⟨wrK4, .eval (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0))), [wrF2], []⟩}⟩ :=
    outcomes_single liveK4 (Move.add _ _ _ _ _ _ _ seenAddr (determines_incl liveK4 seenAddr)) fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := add_inv m
      obtain rfl := addressed_seen liveK4 det
      exact ⟨rfl, rfl⟩
  have rowsAfter : setSpace S seenAddr (S seenAddr + {wrRow2}) seenAddr = ((rs ++ [wrRow2] : List _) : Multiset _) := by
    rw [setSpace_same, seen, ← Multiset.coe_add]
    rfl
  have m10 := Move.query (D := D) (P := wrQ) (supply := supply) ⟨4, 0, setSpace S seenAddr (S seenAddr + {wrRow2})⟩
    wrK4 spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0)) [wrF2] [] seenAddr (determines_incl liveK4 seenAddr)
  change Move D wrQ supply _ _ _ ((setSpace S seenAddr (S seenAddr + {wrRow2}) seenAddr).map _) at m10
  rw [rowsAfter, Multiset.map_coe] at m10
  have e10 : SharedWorld.Outcomes D wrQ supply ⟨⟨4, 0, setSpace S seenAddr (S seenAddr + {wrRow2})⟩,
        {⟨wrK4, .eval (.query spSeen (foD [3] [40] 0) (.ret (foD [3] [40] 0))), [wrF2], []⟩}⟩ =
      SharedWorld.Outcomes D wrQ supply ⟨⟨5, 0, setSpace S seenAddr (S seenAddr + {wrRow2})⟩,
        (((rs ++ [wrRow2]).map wrReading : List _) : Multiset _)⟩ :=
    outcomes_single liveK4 m10 fun _ _ m => by
      obtain ⟨h, det, rfl, rfl⟩ := query_inv m
      obtain rfl := addressed_seen liveK4 det
      refine ⟨rfl, ?_⟩
      change ((setSpace S seenAddr (S seenAddr + {wrRow2}) seenAddr).map _) = _
      rw [rowsAfter, Multiset.map_coe]
      rfl
  rw [e7, e8, e9, e10]
  refine (tailSystem (supply := supply)).answer_outcomes
    ⟨_, _, 0, _, (add_zero _).symm, readings_futures (rs ++ [wrRow2]) fun r member => ?_, by simp [answers], by simp⟩
  rcases List.mem_append.mp member with inRs | own
  · exact all r inRs
  · rw [List.mem_singleton] at own
    subst own
    exact ⟨rfl, allA_K4⟩

/-- **Without an edit at the cut**, the first call's row is read again: two answers, as `twoCalls_outcomes`. -/
theorem wrCut_unedited : SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, wrS1⟩, {wrCut}⟩ = {pairAA + pairAA} := by
  rw [wrCut_outcomes [wrRow1] (fun r member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨rfl, allA_K1⟩) wrS1 wrS1_seen]
  simp

/-- **Deleting the first call's write at the cut**: the second call reads only its own row, one answer. -/
theorem wrCut_deleted (S : MClosed → Multiset (Row mkeys [] ())) (empty : S seenAddr = 0) :
    SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, S⟩, {wrCut}⟩ = {pairAA} := by
  rw [wrCut_outcomes [] (fun r member => by simp at member) S empty]
  simp

/-- **The write already performed decides the continuation**: at the same cut, with the first call's row
in `seen` the run answers twice, and with it deleted once. -/
theorem wrCut_write_control (S : MClosed → Multiset (Row mkeys [] ())) (empty : S seenAddr = 0) :
    SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, wrS1⟩, {wrCut}⟩ ≠ SharedWorld.Outcomes D wrQ supply ⟨⟨3, 0, S⟩, {wrCut}⟩ := by
  rw [wrCut_unedited, wrCut_deleted S empty, Ne, Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  simp [pairAA] at counted

/-! ### By value through the selector, for the read, indexed by the world -/

/-- The by-value continuation never writes a space. -/
theorem valueCont_keeps {S : Set (List ℕ)} {b : Branch mkeys [] () MTy} {p : Multiset (Set MClosed)} {r : ℕ}
    {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () MTy)}
    (pos : ValueCont S b p r) (moved : Move D Q supply w b w' bs) : w'.spaces = w.spaces := by
  cases pos with
  | returned res =>
      obtain ⟨rfl, -⟩ := letBind_inv moved
      rfl
  | bound res n =>
      obtain ⟨rfl, -⟩ := letStart_inv moved
      rfl
  | firstRet res n =>
      obtain ⟨rfl, -⟩ := ret_inv moved
      rfl
  | firstValue res n =>
      obtain ⟨rfl, -⟩ := letBind_inv moved
      rfl
  | firstBound res n n' =>
      obtain ⟨rfl, -⟩ := letStart_inv moved
      rfl
  | secondRet res n n' =>
      obtain ⟨rfl, -⟩ := ret_inv moved
      rfl
  | secondValue res n n' =>
      obtain ⟨rfl, -⟩ := letBind_inv moved
      rfl
  | secondBound res n n' m =>
      obtain ⟨rfl, -⟩ := ret_inv moved
      rfl
  | done res n n' m => exact (finished_no_move moved).elim

/-- **The by-value continuation under the rely condition that spaces are unchanged.** -/
noncomputable def valueContRely (outside : ∀ s ∈ ({[15]} : Set (List ℕ)), s ∉ valueSites) :
    RelySystem D Q supply (answers (D := D)) (fun w w' => w'.spaces = w.spaces) :=
  (valueCont (S := {[15]}) (Q := Q) (supply := supply) outside).toRely fun pos moved => valueCont_keeps pos moved

/-- The read, copied at scope `c`, inside the by-value selector called at scope `k`: before reading, after
reading the row holding `g` at scope `n`, and holding it. -/
def readAtV (k c : ℕ) : Branch mkeys [] () MTy :=
  ⟨colorStoreV k, .eval (.query spSeen (foD [c] [15] 0) (.ret (foD [c] [15] 0))), [], []⟩
def readRetV (k c n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨colorStoreV k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0), .eval (.ret (foD [c] [15] 0)), [], []⟩
def readValV (k c n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨colorStoreV k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0), .value (foD [c] [15] 0), [], []⟩

theorem rowUse_closedAt (n : ℕ) (g : MClosed) (p : MData) : rowUse n (rowOfClosed g) p = [(p, incl g)] := by
  simp [rowUse, rowOfClosed, copyStore, incl, Rigid.instantiate_include]

theorem live_readV (k c n : ℕ) (g : MClosed) :
    Solvable (colorStoreV k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0)) := by
  rw [rowUse_closedAt]
  refine solvable_bind_fresh ?_ (by rw [support_inclM]; exact Set.notMem_empty _) (live_callVIn k)
  intro h
  exact fo_site_ne (by decide) (headV_support k _ h)

theorem readV_result (k c n : ℕ) (g : MClosed) :
    ResultV {[15]} k (rowUse n (rowOfClosed g) (foD [c] [15] 0)) (foD [c] [15] 0) g := by
  refine ⟨?_, ?_, ⟨live_readV k c n g, fun target σ solved => ?_⟩⟩
  · intro x hx
    rw [rowUse_closedAt, storeSupport_singleton, support_foD, support_inclM, Set.union_empty,
      Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_singleton_iff.mpr rfl
  · intro x hx
    rw [support_foD, Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_singleton_iff.mpr rfl
  · have member : (foD [c] [15] 0, incl g) ∈ colorStoreV k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0) := by
      rw [rowUse_closedAt]
      simp
    rw [solved _ member, incl, Rigid.instantiate_include]

/-- The positions of the read inside the by-value selector: before reading, in a world whose `seen`
holds rows with the closed atoms `gs`, it predicts the diagonal of `gs`; after reading a row, its pair. -/
inductive ReadVPos (gs : List MClosed) (k c : ℕ) :
    World mkeys [] () → Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → Prop
  | unread {w : World mkeys [] ()} : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) →
      ReadVPos gs k c w (readAtV k c) (diagOf gs) 2
  | read {w : World mkeys [] ()} (n : ℕ) (g : MClosed) : ReadVPos gs k c w (readRetV k c n g) {pairOf g g} 1
  | value {w : World mkeys [] ()} (n : ℕ) (g : MClosed) : ReadVPos gs k c w (readValV k c n g) {pairOf g g} 0

theorem readV_futures (gs : List MClosed) (k c n : ℕ) (w : World mkeys [] ()) : ∀ hs : List MClosed,
    Futures (D := D) (ReadVPos gs k c w) ((hs.map (readRetV k c n) : List _) : Multiset _) (diagOf hs)
      ((hs.map fun _ => 1 : List ℕ) : Multiset ℕ)
  | [] => by simpa [diagOf] using Futures.zero
  | g :: rest => by
      have head : ReadVPos gs k c w (readRetV k c n g) {pairOf g g} 1 := ReadVPos.read n g
      have tail := readV_futures gs k c n w rest
      simp only [diagOf, List.map_cons, List.sum_cons, ← Multiset.cons_coe] at tail ⊢
      exact Futures.cons head tail

/-- **The read hands its values to the by-value continuation**, under the rely condition that spaces are
unchanged. -/
noncomputable def readVHandoff (outside : ∀ s ∈ ({[15]} : Set (List ℕ)), s ∉ valueSites) (gs : List MClosed)
    (k c : ℕ) : RelyHandoff (valueContRely (Q := Q) (supply := supply) outside) [frameVAt k] 8 where
  Pos := ReadVPos gs k c
  live := by
    intro w b G r pos
    cases pos with
    | unread held => exact live_callVIn k
    | read n g => exact live_readV k c n g
    | value n g => exact live_readV k c n g
  stable := by
    intro w w' b G r same pos
    cases pos with
    | unread held => exact .unread ((congrFun same seenAddr).trans held)
    | read n g => exact .read n g
    | value n g => exact .value n g
  move := by
    intro w b G r w' bs pos moved
    cases pos with
    | unread held =>
        obtain ⟨h, det, rfl, rfl⟩ := query_inv moved
        have same := addressed_seen (live_callVIn k) det
        subst same
        refine ⟨rfl, _, 0, _, _, ?_, readV_futures gs k c w.scope w.fresh gs, by simp [answers], ?_, by simp⟩
        · rw [held, add_zero, Multiset.map_coe, List.map_map]
          rfl
        · intro s member
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
          decide
    | read n g =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨rfl, _, 0, _, _, (add_zero _).symm, Futures.single (ReadVPos.value n g), by simp [answers], by simp,
          by simp⟩
    | value n g => exact (finished_no_move moved).elim
  progress := by
    intro w b G r pos unfinished
    cases pos with
    | unread held => exact ⟨_, _, Move.query (D := D) (P := Q) (supply := supply) w (colorStoreV k) spSeen
        (foD [c] [15] 0) (.ret (foD [c] [15] 0)) [] [] seenAddr (determines_incl (live_callVIn k) seenAddr)⟩
    | read n g => exact ⟨_, _, .ret _ _ _ _ _⟩
    | value n g => exact absurd ⟨rfl, _, rfl⟩ unfinished
  handoff := by
    intro w b G r pos finished
    cases pos with
    | unread held =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | read n g =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | value n g => exact ⟨8, le_refl _, ValueCont.returned (readV_result k c n g)⟩

/-- A move with a unique result, from one live alternative beside dead ones, keeps the outcomes. -/
theorem outcomes_single_dead {Q' : Program mkeys [] () MTy} {w w' : World mkeys [] ()} {b : Branch mkeys [] () MTy}
    {bs dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ d ∈ dead, ¬ Solvable d.store) (live : Solvable b.store)
    (moved : Move D Q' supply w b w' bs) (unique : ∀ w'' bs', Move D Q' supply w b w'' bs' → w'' = w' ∧ bs' = bs) :
    SharedWorld.Outcomes D Q' supply ⟨w, b ::ₘ dead⟩ = SharedWorld.Outcomes D Q' supply ⟨w', bs + dead⟩ := by
  have step : Step D Q' supply ⟨w, b ::ₘ dead⟩ ⟨w', bs + dead⟩ := Step.of_eq rfl rfl live moved
  refine outcomes_forced step (fun C' st => ?_) fun quiet => quiet _ (Multiset.mem_cons_self _ _) live _ _ moved
  obtain ⟨w'', bs', moved', rfl⟩ := step_of_live deadAll st
  obtain ⟨rfl, rfl⟩ := unique w'' bs' moved'
  rfl

/-- **By value through the selector, a read is exact indexed by the world**: in every program carrying
the selector with `(color)` defined as `(match seen $y $y)`, from a world whose `seen` holds rows with the
closed atoms `gs`, every run of `(use Value (color))` answers the diagonal of `gs`, `(Pair g g)` once for
each row. The read is run once, at the call, and its value used twice. -/
theorem value_read_outcomes (hQ : SelectorProgram Q readOperand) (gs : List MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ()))
    (held : spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Value")), [], []⟩}⟩ = {diagOf gs} := by
  have outside : ∀ s ∈ ({[15]} : Set (List ℕ)), s ∉ valueSites := by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    simp [valueSites]
  obtain ⟨bV, aV, splitV, deadV⟩ := hQ.valueSplit
  have matchedV : ∃ e ∈ Q.equations, Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, call "Value")]) :=
    ⟨valueE, by rw [splitV]; simp, solvable_of_append (live_callVIn 0)⟩
  obtain ⟨eqnV, deadAllV⟩ := call_split_dead (fs := []) (ps := []) splitV (deadV · · 0)
  have e1 : SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Value")), [], []⟩}⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, cb 0 [] (call "Value") [] [] valueE ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single live_nil (Move.apply (D := D) (P := Q) (supply := supply) ⟨0, 0, spaces⟩ [] (call "Value") [] []
      matchedV) fun _ _ m => apply_inv m matchedV, eqnV]
    rfl
  have e2 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, cb 0 [] (call "Value") [] [] valueE ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, {⟨callVIn 0, .eval (.run (codeVAt 0)), [frameVAt 0], []⟩} +
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllV (solvable_of_append (live_callVIn 0)) (Move.letStart _ _ _ _ _ _ _ _)
      fun _ _ m => letStart_inv m
  obtain ⟨θ, principal⟩ := principal_callIn (H := []) (site := [103]) (by decide) .written 0
  have code : ∀ θ' : Assignment (fam mkeys) (fam mkeys), Principal (callVIn 0) θ' →
      instantiate θ' (codeVAt 0) = color := fun θ' principal' =>
    code_of_call (mode := "Value") (sc := [0]) (site := [103]) (y := sym "Value")
      (List.mem_append_right _ (List.mem_singleton_self _)) principal'.1
  have m3 := Move.run (D := D) (P := Q) (supply := supply) ⟨1, 0, spaces⟩ (callVIn 0) (codeVAt 0) [frameVAt 0] [] θ
    principal
  rw [hQ.reflect, code θ principal] at m3
  have e3 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, ⟨callVIn 0, .eval (.run (codeVAt 0)), [frameVAt 0], []⟩ ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, {⟨callVIn 0, .eval (.apply color), [frameVAt 0], []⟩} +
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllV (solvable_of_append (live_callVIn 0)) m3 fun _ _ m => by
      obtain ⟨θ', principal', rfl, rfl⟩ := run_inv m
      rw [hQ.reflect, code θ' principal']
      exact ⟨rfl, rfl⟩
  obtain ⟨bC, aC, splitC, deadC⟩ := hQ.colorSplit
  have matchedC : ∃ e ∈ Q.equations, Solvable (callVIn 0 ++ [(instantiate (copyAt mkeys 1) e.lhs, color)]) :=
    ⟨colorAt readOperand, by rw [splitC]; simp, live_callVIn 0⟩
  obtain ⟨eqnC, deadAllC⟩ := call_split_dead (n := 1) (fs := [frameVAt 0]) (ps := []) splitC
    (deadC · · 1 (callVIn 0))
  have e4 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, ⟨callVIn 0, .eval (.apply color), [frameVAt 0], []⟩ ::ₘ
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        (callBranch D 1 (callVIn 0) color [frameVAt 0] [] (colorAt readOperand) ::ₘ
          (((bC ++ aC).map (callBranch D 1 (callVIn 0) color [frameVAt 0] []) : List _) : Multiset _)) +
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single_dead deadAllV (solvable_of_append (live_callVIn 0))
      (Move.apply (D := D) (P := Q) (supply := supply) ⟨1, 0, spaces⟩ (callVIn 0) color [frameVAt 0] [] matchedC)
      fun _ _ m => apply_inv m matchedC, eqnC]
    rfl
  rw [e1, e2, Multiset.singleton_add, e3, Multiset.singleton_add, e4]
  refine (readVHandoff (Q := Q) (supply := supply) outside gs 0 1).compose.toWorld.answer_outcomes
    ⟨{2 + 1 + 8}, {plug [frameVAt 0] (readAtV 0 1)},
      (((bC ++ aC).map (callBranch D 1 (callVIn 0) color [frameVAt 0] []) : List _) : Multiset _) +
        (((bV ++ aV).map (callBranch D 0 [] (call "Value") [] []) : List _) : Multiset _), _, ?_,
      Futures.single (.inl ⟨readAtV 0 1, 2, rfl, ReadVPos.unread held, (fun ⟨_, _, focus⟩ => by cases focus), rfl⟩),
      by simp [answers], ?_⟩
  · rw [Multiset.cons_add, ← Multiset.singleton_add]
    rfl
  · intro d member
    rcases Multiset.mem_add.mp member with inC | inV
    · exact deadAllC d inC
    · exact deadAllV d inV

/-! ### By need through the selector, for the read, indexed by the world -/

/-- The sharing continuation never writes a space. -/
theorem shareCont_keeps {S : Set (List ℕ)} {b : Branch mkeys [] () MTy} {p : Multiset (Set MClosed)} {r : ℕ}
    {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () MTy)}
    (pos : ShareCont S b p r) (moved : Move D Q supply w b w' bs) : w'.spaces = w.spaces := by
  cases pos with
  | returned res =>
      obtain ⟨rfl, -⟩ := memo_inv moved
      rfl
  | filled res =>
      obtain ⟨rfl, -⟩ := letBind_inv moved
      rfl
  | firstBound res n =>
      obtain ⟨rfl, -⟩ := letStart_inv moved
      rfl
  | secondForce res n =>
      obtain ⟨rfl, -⟩ := forceDone_inv rfl moved
      rfl
  | secondRead res n =>
      obtain ⟨rfl, -⟩ := letBind_inv moved
      rfl
  | secondBound res n m =>
      obtain ⟨rfl, -⟩ := ret_inv moved
      rfl
  | done res n m => exact (finished_no_move moved).elim

/-- **The sharing continuation under the rely condition that spaces are unchanged.** -/
noncomputable def shareContRely (outside : ∀ s ∈ ({[15]} : Set (List ℕ)), s ∉ shareSites) :
    RelySystem D Q supply (answers (D := D)) (fun w w' => w'.spaces = w.spaces) :=
  (shareCont (S := {[15]}) (Q := Q) (supply := supply) outside).toRely fun pos moved => shareCont_keeps pos moved

/-- The read, copied at scope `c`, inside the sharing selector called at scope `k`. -/
def readAtS (k c : ℕ) : Branch mkeys [] () MTy :=
  ⟨headS k, .eval (.query spSeen (foD [c] [15] 0) (.ret (foD [c] [15] 0))), [], []⟩
def readRetS (k c n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨headS k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0), .eval (.ret (foD [c] [15] 0)), [], []⟩
def readValS (k c n : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨headS k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0), .value (foD [c] [15] 0), [], []⟩

theorem live_readS (k c n : ℕ) (g : MClosed) : Solvable (headS k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0)) := by
  rw [rowUse_closedAt]
  refine solvable_bind_fresh ?_ (by rw [support_inclM]; exact Set.notMem_empty _) (live_colorStoreS .written k)
  intro h
  exact fo_site_ne (by decide) (headS_support k _ h)

theorem readS_result (k c n : ℕ) (g : MClosed) :
    Result {[15]} k (rowUse n (rowOfClosed g) (foD [c] [15] 0)) (foD [c] [15] 0) g := by
  refine ⟨?_, ?_, ⟨live_readS k c n g, fun target σ solved => ?_⟩⟩
  · intro x hx
    rw [rowUse_closedAt, storeSupport_singleton, support_foD, support_inclM, Set.union_empty,
      Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_singleton_iff.mpr rfl
  · intro x hx
    rw [support_foD, Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_singleton_iff.mpr rfl
  · have member : (foD [c] [15] 0, incl g) ∈ headS k ++ rowUse n (rowOfClosed g) (foD [c] [15] 0) := by
      rw [rowUse_closedAt]
      simp
    rw [solved _ member, incl, Rigid.instantiate_include]

/-- The positions of the read inside the sharing selector, as `ReadVPos` for the by-value one. -/
inductive ReadSPos (gs : List MClosed) (k c : ℕ) :
    World mkeys [] () → Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → Prop
  | unread {w : World mkeys [] ()} : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) →
      ReadSPos gs k c w (readAtS k c) (diagOf gs) 2
  | read {w : World mkeys [] ()} (n : ℕ) (g : MClosed) : ReadSPos gs k c w (readRetS k c n g) {pairOf g g} 1
  | value {w : World mkeys [] ()} (n : ℕ) (g : MClosed) : ReadSPos gs k c w (readValS k c n g) {pairOf g g} 0

theorem readS_futures (gs : List MClosed) (k c n : ℕ) (w : World mkeys [] ()) : ∀ hs : List MClosed,
    Futures (D := D) (ReadSPos gs k c w) ((hs.map (readRetS k c n) : List _) : Multiset _) (diagOf hs)
      ((hs.map fun _ => 1 : List ℕ) : Multiset ℕ)
  | [] => by simpa [diagOf] using Futures.zero
  | g :: rest => by
      have head : ReadSPos gs k c w (readRetS k c n g) {pairOf g g} 1 := ReadSPos.read n g
      have tail := readS_futures gs k c n w rest
      simp only [diagOf, List.map_cons, List.sum_cons, ← Multiset.cons_coe] at tail ⊢
      exact Futures.cons head tail

/-- **The read hands its values to the sharing continuation**, filling the cell, under the rely condition
that spaces are unchanged. -/
noncomputable def readSHandoff (outside : ∀ s ∈ ({[15]} : Set (List ℕ)), s ∉ shareSites) (gs : List MClosed)
    (k d c : ℕ) : RelyHandoff (shareContRely (Q := Q) (supply := supply) outside) (memoAt k d) 6 where
  Pos := ReadSPos gs k c
  live := by
    intro w b G r pos
    cases pos with
    | unread held => exact live_colorStoreS .written k
    | read n g => exact live_readS k c n g
    | value n g => exact live_readS k c n g
  stable := by
    intro w w' b G r same pos
    cases pos with
    | unread held => exact .unread ((congrFun same seenAddr).trans held)
    | read n g => exact .read n g
    | value n g => exact .value n g
  move := by
    intro w b G r w' bs pos moved
    cases pos with
    | unread held =>
        obtain ⟨h, det, rfl, rfl⟩ := query_inv moved
        have same := addressed_seen (live_colorStoreS .written k) det
        subst same
        refine ⟨rfl, _, 0, _, _, ?_, readS_futures gs k c w.scope w.fresh gs, by simp [answers], ?_, by simp⟩
        · rw [held, add_zero, Multiset.map_coe, List.map_map]
          rfl
        · intro s member
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
          decide
    | read n g =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨rfl, _, 0, _, _, (add_zero _).symm, Futures.single (ReadSPos.value n g), by simp [answers], by simp,
          by simp⟩
    | value n g => exact (finished_no_move moved).elim
  progress := by
    intro w b G r pos unfinished
    cases pos with
    | unread held => exact ⟨_, _, Move.query (D := D) (P := Q) (supply := supply) w (headS k) spSeen
        (foD [c] [15] 0) (.ret (foD [c] [15] 0)) [] [] seenAddr (determines_incl (live_colorStoreS .written k) seenAddr)⟩
    | read n g => exact ⟨_, _, .ret _ _ _ _ _⟩
    | value n g => exact absurd ⟨rfl, _, rfl⟩ unfinished
  handoff := by
    intro w b G r pos finished
    cases pos with
    | unread held =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | read n g =>
        obtain ⟨-, t, focus⟩ := finished
        cases focus
    | value n g => exact ⟨6, le_refl _, ShareCont.returned (readS_result k c n g)⟩

/-- **By need through the selector, a read is exact indexed by the world**: in every program carrying
the selector with `(color)` defined as `(match seen $y $y)`, from a world whose `seen` holds rows with the
closed atoms `gs`, every run of `(use Share (color))` answers the diagonal of `gs`. The read runs once, at
the first demand, and both uses read the filled cell. -/
theorem need_read_outcomes (hQ : SelectorProgram Q readOperand) (gs : List MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ()))
    (held : spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Share")), [], []⟩}⟩ = {diagOf gs} := by
  show SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (useOf (sym "Share"))), [], []⟩}⟩ = _
  have outside : ∀ s ∈ ({[15]} : Set (List ℕ)), s ∉ shareSites := by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    simp [shareSites]
  obtain ⟨bS, aS, splitS, deadS⟩ := hQ.shareSplit
  have matchedS : ∃ e ∈ Q.equations, Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, useOf (sym "Share"))]) :=
    ⟨shareE, by rw [splitS]; simp, live_callSIn .written 0⟩
  obtain ⟨eqnS, deadAllS⟩ := call_split_dead (fs := []) (ps := []) splitS (deadS · · 0)
  have e1 : SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (useOf (sym "Share"))), [], []⟩}⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, cb 0 [] (useOf (sym "Share")) [] [] shareE ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single live_nil (Move.apply (D := D) (P := Q) (supply := supply) ⟨0, 0, spaces⟩ [] (useOf (sym "Share")) [] []
      matchedS) fun _ _ m => apply_inv m matchedS, eqnS]
    rfl
  have e2 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, cb 0 [] (useOf (sym "Share")) [] [] shareE ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (restAt 0 1), [], pendAt 0 1⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0) (Move.delay _ _ _ _ _ _ _ _) fun _ _ m => delay_inv m
  have e3 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (restAt 0 1), [], pendAt 0 1⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (.force (cellAt 0 1)), [frameAt 0 1], pendAt 0 1⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0) (Move.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  have e4 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (.force (cellAt 0 1)), [frameAt 0 1], pendAt 0 1⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (.run (codeSAt 0)), memoAt 0 1, []⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0)
      (Move.forcePending _ _ _ (cellAt 0 1) _ _ [] [] fun _ _ _ => rfl) fun _ _ m => forceOne_inv rfl m
  obtain ⟨θ, principal⟩ := principal_callIn (H := []) (site := [101]) (by decide) ModeArg.written 0
  have code : ∀ θ' : Assignment (fam mkeys) (fam mkeys), Principal (callSIn [] (sym "Share") 0) θ' →
      instantiate θ' (codeSAt 0) = color := fun θ' principal' =>
    code_of_call (mode := "Share") (sc := [0]) (site := [101])
      (List.mem_append_right _ (List.mem_singleton_self _)) principal'.1
  have m5 := Move.run (D := D) (P := Q) (supply := supply) ⟨2, 0, spaces⟩ (callSIn [] (sym "Share") 0) (codeSAt 0)
    (memoAt 0 1) [] θ principal
  rw [hQ.reflect, code θ principal] at m5
  have e5 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (.run (codeSAt 0)), memoAt 0 1, []⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        {⟨callSIn [] (sym "Share") 0, .eval (.apply color), memoAt 0 1, []⟩} +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllS (live_callSIn .written 0) m5 fun _ _ m => by
      obtain ⟨θ', principal', rfl, rfl⟩ := run_inv m
      rw [hQ.reflect, code θ' principal']
      exact ⟨rfl, rfl⟩
  obtain ⟨bC, aC, splitC, deadC⟩ := hQ.colorSplit
  have matchedC : ∃ e ∈ Q.equations,
      Solvable (callSIn [] (sym "Share") 0 ++ [(instantiate (copyAt mkeys 2) e.lhs, color)]) :=
    ⟨colorAt readOperand, by rw [splitC]; simp, live_colorStoreS .written 0⟩
  obtain ⟨eqnC, deadAllC⟩ := call_split_dead (n := 2) (fs := memoAt 0 1) (ps := []) splitC
    (deadC · · 2 (callSIn [] (sym "Share") 0))
  have e6 : SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        ⟨callSIn [] (sym "Share") 0, .eval (.apply color), memoAt 0 1, []⟩ ::ₘ
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨3, 0, spaces⟩,
        (callBranch D 2 (callSIn [] (sym "Share") 0) color (memoAt 0 1) [] (colorAt readOperand) ::ₘ
          (((bC ++ aC).map (callBranch D 2 (callSIn [] (sym "Share") 0) color (memoAt 0 1) []) : List _) :
            Multiset _)) +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single_dead deadAllS (live_callSIn .written 0)
      (Move.apply (D := D) (P := Q) (supply := supply) ⟨2, 0, spaces⟩ (callSIn [] (sym "Share") 0) color (memoAt 0 1)
        [] matchedC) fun _ _ m => apply_inv m matchedC, eqnC]
    rfl
  rw [e1, e2, Multiset.singleton_add, e3, Multiset.singleton_add, e4, Multiset.singleton_add, e5,
    Multiset.singleton_add, e6]
  refine (readSHandoff (Q := Q) (supply := supply) outside gs 0 1 2).compose.toWorld.answer_outcomes
    ⟨{2 + 1 + 6}, {plug (memoAt 0 1) (readAtS 0 2)},
      (((bC ++ aC).map (callBranch D 2 (callSIn [] (sym "Share") 0) color (memoAt 0 1) []) : List _) : Multiset _) +
        (((bS ++ aS).map (callBranch D 0 [] (useOf (sym "Share")) [] []) : List _) : Multiset _), _, ?_,
      Futures.single (.inl ⟨readAtS 0 2, 2, rfl, ReadSPos.unread held, (fun ⟨_, _, focus⟩ => by cases focus), rfl⟩),
      by simp [answers], ?_⟩
  · rw [Multiset.cons_add, ← Multiset.singleton_add]
    rfl
  · intro d member
    rcases Multiset.mem_add.mp member with inC | inS
    · exact deadAllC d inC
    · exact deadAllS d inS

end ReadBoundary

/-! ## Yielding is closed under calls -/

section Calls

/-- **Yielding is closed under calls**: a call of a closed datum `t`, matched by the equation `e` of the
program and by no other, yields what the body of `e`, copied at the scope of the call, yields from the
store with the call's head equation. The names of that equation lie at the sites `Seq`, which the body's
own sites avoid and its results may contain. -/
theorem yields_call {Pre Post : List (Constraint mkeys [] ()) → Prop} {Sk Seq Sout : Set (List ℕ)} {t : MData}
    {before after : List (Equation mkeys [] () MTy)} {e : Equation mkeys [] () MTy} {vals : List MClosed} {R : ℕ}
    (split : Q.equations = before ++ e :: after) (closedT : StoreSupport.support t = ∅)
    (matched : ∀ n K, Pre K → Solvable K → Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, t)]))
    (others : ∀ e' ∈ before ++ after, ∀ n K, Pre K →
      ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, t)]))
    (headSites : ∀ n, ∀ x ∈ StoreSupport.support (instantiate (copyAt mkeys n) e.lhs), x.key.site ∈ Seq)
    (apart : ∀ x ∈ Seq, x ∉ Sk) (inOut : ∀ x ∈ Seq, x ∈ Sout)
    (carry : ∀ n K, Pre K → Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, t)]) →
      Post (K ++ [(instantiate (copyAt mkeys n) e.lhs, t)]))
    (body : ∀ n, YieldsFrom (Q := Q) (supply := supply) Post Sk Sout (e.rhs.inst (copyAt mkeys n)) vals R) :
    YieldsFrom (Q := Q) (supply := supply) Pre Sk Sout (.apply t) vals (R + 1) := by
  intro target sfx B f K ps pre live outside entry
  let head : ℕ → Constraint mkeys [] () := fun n => (instantiate (copyAt mkeys n) e.lhs, t)
  have bodyExists : ∀ n, ∃ (h : OpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D)) target sfx B)
      (r : ℕ), r ≤ R ∧ h.Pos ⟨K ++ [head n], .eval (e.rhs.inst (copyAt mkeys n)), [], ps⟩ (vals.map f).sum r := by
    intro n
    have live' := matched n K pre live
    refine body n target sfx B f _ ps (carry n K pre live') live' ?_ ?_
    · intro x hx inK
      rw [storeSupport_append, storeSupport_singleton, closedT, Set.union_empty] at hx
      rcases hx with hx | hx
      · exact outside x hx inK
      · exact apart _ (headSites n x hx) inK
    · intro g member L tb sitesL sitesT determined
      have whole : K ++ ([head n] ++ L) = (K ++ [head n]) ++ L := by simp [List.append_assoc]
      have sitesL' : SitesIn Sout ([head n] ++ L) := by
        intro y hy
        rw [storeSupport_append, storeSupport_singleton, closedT, Set.union_empty] at hy
        rcases hy with hy | hy
        · exact inOut _ (headSites n y hy)
        · exact sitesL _ hy
      obtain ⟨rc, le, reached⟩ := entry g member ([head n] ++ L) tb sitesL' sitesT (by rw [whole]; exact determined)
      rw [whole] at reached
      exact ⟨rc, le, reached⟩
  choose bodySys bodyRank bodyBound bodyRoot using bodyExists
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → Prop := fun b p r =>
    b = ⟨K, .eval (.apply t), [], ps⟩ ∧ p = (vals.map f).sum ∧ r = R + 1
  refine ⟨OpenHandoff.extend (ι := ℕ) bodySys RootPos
    (by
      rintro b p r ⟨rfl, -, -⟩
      exact live)
    (by
      rintro b p r w w' bs ⟨rfl, rfl, rfl⟩ moved
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨e, by rw [split]; simp, matched w.scope K pre live⟩
      rw [split, callBranches_split]
      refine ⟨_, _, _, {bodyRank w.scope}, (Multiset.singleton_add _ _).symm,
        Futures.single (Or.inr ⟨w.scope, bodyRoot w.scope⟩), rfl, ?_, ?_⟩
      · intro s hs
        simp at hs
        have := bodyBound w.scope
        omega
      · intro d member
        obtain ⟨e', member', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
        exact others e' member' w.scope K pre)
    (by
      rintro b p r ⟨rfl, -, -⟩ w
      exact ⟨_, _, .apply _ _ _ _ _ ⟨e, by rw [split]; simp, matched w.scope K pre live⟩⟩)
    (by
      rintro b p r ⟨rfl, -, -⟩ finished
      obtain ⟨-, t', focus⟩ := finished
      cases focus), R + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- **Yielding with scopes is closed under calls whose equation's head is the call**: a call of a datum
`t` with no names, matched by the equation `e` whose head, copied at every scope, is `t` itself, and by
no other equation, yields with scopes what the body of `e`, copied at the scope of the call, yields with
scopes from the next floor. The call's head equation is then trivial, so it keeps principal solutions. -/
theorem scopedYields_call {Pre Post : List (Constraint mkeys [] ()) → Prop} {Sk Sout : Set (List ℕ)} {t : MData}
    {before after : List (Equation mkeys [] () MTy)} {e : Equation mkeys [] () MTy} {vals : List MClosed}
    {R lo : ℕ} (split : Q.equations = before ++ e :: after) (closedT : StoreSupport.support t = ∅)
    (headIs : ∀ n, instantiate (copyAt mkeys n) e.lhs = t)
    (others : ∀ e' ∈ before ++ after, ∀ n K, Pre K →
      ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, t)]))
    (carry : ∀ K, Pre K → Solvable K → Post (K ++ [(t, t)]))
    (body : ∀ n, lo ≤ n → ScopedYieldsFrom (Q := Q) (supply := supply) Post Sk Sout (e.rhs.inst (copyAt mkeys n))
      vals R (n + 1)) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sk Sout (.apply t) vals (R + 1) lo := by
  intro target sfx B f K ps f₀ lo' pre live below entry
  have liveT : Solvable (K ++ [(t, t)]) := by
    obtain ⟨X, tg, σ, solved⟩ := live
    refine ⟨X, tg, σ, (models_append σ _ _).mpr ⟨solved, fun c member => ?_⟩⟩
    rw [List.mem_singleton] at member
    subst member
    rfl
  have bodyExists : ∀ n, f₀ ≤ n → ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      target sfx B) (r : ℕ), r ≤ R ∧ h.Pos ⟨K ++ [(t, t)], .eval (e.rhs.inst (copyAt mkeys n)), [], ps⟩
        (vals.map f).sum r (n + 1) := by
    intro n above
    refine body n (by omega) target sfx B f _ ps (n + 1) (le_refl _) (carry K pre live) liveT ?_ ?_
    · intro x hx inK i hi
      simp only [storeSupport_append, storeSupport_singleton, closedT, Set.union_empty] at hx
      have := below x hx inK i hi
      omega
    · intro g member L tb f₂ le₂ freshL belowL belowT determined
      have whole : K ++ ([(t, t)] ++ L) = (K ++ [(t, t)]) ++ L := by simp [List.append_assoc]
      have freshAll : KeepsPrincipal K ([(t, t)] ++ L) :=
        KeepsPrincipal.append (FreshBindings.same .nil).keepsPrincipal freshL
      have belowAll : AtBelow Sout f₂ (storeSupport ([(t, t)] ++ L)) := by
        intro y hy
        simp only [storeSupport_append, storeSupport_singleton, closedT, Set.union_empty, Set.empty_union] at hy
        exact belowL y hy
      obtain ⟨rc, leB, fc, leF, reached⟩ := entry g member ([(t, t)] ++ L) tb f₂ (by omega) freshAll belowAll belowT
        (by rw [whole]; exact determined)
      rw [whole] at reached
      exact ⟨rc, leB, fc, leF, reached⟩
  let Idx := {n : ℕ // f₀ ≤ n}
  have bodyExists' : ∀ i : Idx, ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      target sfx B) (r : ℕ), r ≤ R ∧ h.Pos ⟨K ++ [(t, t)], .eval (e.rhs.inst (copyAt mkeys i.1)), [], ps⟩
        (vals.map f).sum r (i.1 + 1) := fun i => bodyExists i.1 i.2
  choose bodySys bodyRank bodyBound bodyRoot using bodyExists'
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop := fun b p r fl =>
    b = ⟨K, .eval (.apply t), [], ps⟩ ∧ p = (vals.map f).sum ∧ r = R + 1 ∧ fl = f₀
  refine ⟨ScopedOpenHandoff.extend (ι := Idx) bodySys RootPos
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩
      exact live)
    (by
      rintro b p r fl w w' bs ⟨rfl, rfl, rfl, rfl⟩ atFloor moved
      have matchedNow : Solvable (K ++ [(instantiate (copyAt mkeys w.scope) e.lhs, t)]) := by
        rw [headIs]
        exact liveT
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨e, by rw [split]; simp, matchedNow⟩
      rw [split, callBranches_split]
      let j : Idx := ⟨w.scope, atFloor⟩
      have branch : callBranch D w.scope K t [] ps e = ⟨K ++ [(t, t)], .eval (e.rhs.inst (copyAt mkeys w.scope)), [], ps⟩ := by
        show (⟨K ++ [(instantiate (copyAt mkeys w.scope) e.lhs, t)], .eval (e.rhs.inst (copyAt mkeys w.scope)), [], ps⟩ :
          Branch mkeys [] () MTy) = _
        rw [headIs]
      rw [branch]
      refine ⟨_, _, _, {bodyRank j}, (Multiset.singleton_add _ _).symm,
        Futures.single ⟨w.scope + 1, by simp [World.fresh], Or.inr ⟨j, bodyRoot j⟩⟩, rfl, ?_, ?_⟩
      · intro s hs
        simp at hs
        have := bodyBound j
        omega
      · intro d member
        obtain ⟨e', member', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
        exact others e' member' w.scope K pre)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ w _
      exact ⟨_, _, .apply _ _ _ _ _ ⟨e, by rw [split]; simp, by rw [headIs]; exact liveT⟩⟩)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ finished
      obtain ⟨-, t', focus⟩ := finished
      cases focus), R + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Yielding with scopes is closed under calls with one argument**: a call `(fn a)` matched by the
equation `(= (fn $x) body)` alone, `$x` at the site `xs`, yields with scopes what the body, copied at the
scope `n` of the call, yields with scopes from the floor `n + 1` from the store with the head equation,
which binds `$x` to `a` under `fn`. The argument's names lie at the result sites below the floor, and
away from `xs`. -/
theorem scopedYields_callArg {Pre : List (Constraint mkeys [] ()) → Prop}
    {Post : ℕ → List (Constraint mkeys [] ()) → Prop} {Sk Sout : Set (List ℕ)} {fn : String} {a : MData}
    {xs : List ℕ} {before after : List (Equation mkeys [] () MTy)} {e : Equation mkeys [] () MTy}
    {vals : List MClosed} {R lo : ℕ}
    (split : Q.equations = before ++ e :: after)
    (headIs : ∀ n, instantiate (copyAt mkeys n) e.lhs = tuple [sym fn, foD [n] xs 0])
    (argBelow : AtBelow Sout lo (StoreSupport.support a))
    (argApart : ∀ y ∈ StoreSupport.support a, y.key.site ≠ xs) (xsIn : xs ∈ Sk) (xsOut : xs ∈ Sout)
    (others : ∀ e' ∈ before ++ after, ∀ n K, Pre K →
      ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, tuple [sym fn, a])]))
    (carry : ∀ n K, Pre K → Solvable (K ++ [(tuple [sym fn, foD [n] xs 0], tuple [sym fn, a])]) →
      Post n (K ++ [(tuple [sym fn, foD [n] xs 0], tuple [sym fn, a])]))
    (body : ∀ n, lo ≤ n → ScopedYieldsFrom (Q := Q) (supply := supply) (Post n) Sk Sout
      (e.rhs.inst (copyAt mkeys n)) vals R (n + 1)) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sk Sout (.apply (tuple [sym fn, a])) vals (R + 1) lo := by
  intro target sfx B f K ps f₀ lo' pre live below entry
  let hd : ℕ → Constraint mkeys [] () := fun n => (tuple [sym fn, foD [n] xs 0], tuple [sym fn, a])
  have freshK : ∀ n, f₀ ≤ n → fo [n] xs 0 ∉ storeSupport K := by
    intro n above h
    have := below _ h xsIn n (by simp)
    omega
  have freshA : ∀ n, fo [n] xs 0 ∉ StoreSupport.support a := fun n h => argApart _ h rfl
  have liveH : ∀ n, f₀ ≤ n → Solvable (K ++ [hd n]) := by
    intro n above
    obtain ⟨X, tg, σ, solved⟩ := solvable_bind_fresh (freshK n above) (freshA n) live
    exact ⟨X, tg, σ, (models_wrapped_iff σ K fn _ _).mpr solved⟩
  have supportHd : ∀ n y, y ∈ storeSupport [hd n] → y = fo [n] xs 0 ∨ y ∈ StoreSupport.support a := by
    intro n y hy
    rw [storeSupport_singleton, support_tuple, support_tuple] at hy
    rcases hy with ⟨t, ht, hy⟩ | ⟨t, ht, hy⟩
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · rw [support_sym] at hy
        exact absurd hy (Set.notMem_empty _)
      · rw [support_foD, Set.mem_singleton_iff] at hy
        exact Or.inl hy
      · simp at ht
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · rw [support_sym] at hy
        exact absurd hy (Set.notMem_empty _)
      · exact Or.inr hy
      · simp at ht
  have bodyExists : ∀ n, f₀ ≤ n → ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      target sfx B) (r : ℕ), r ≤ R ∧ h.Pos ⟨K ++ [hd n], .eval (e.rhs.inst (copyAt mkeys n)), [], ps⟩
        (vals.map f).sum r (n + 1) := by
    intro n above
    refine body n (by omega) target sfx B f _ ps (n + 1) (le_refl _) (carry n K pre (liveH n above)) (liveH n above)
      ?_ ?_
    · intro x hx inK i hi
      rw [storeSupport_append] at hx
      rcases hx with hx | hx
      · have := below x hx inK i hi
        omega
      · rcases supportHd n x hx with rfl | ha
        · simp at hi
          omega
        · have := (argBelow x ha).2 i hi
          omega
    · intro g member L tb f₂ le₂ freshL belowL belowT determined
      have whole : K ++ ([hd n] ++ L) = (K ++ [hd n]) ++ L := by simp [List.append_assoc]
      have freshAll : KeepsPrincipal K ([hd n] ++ L) :=
        KeepsPrincipal.append (FreshBindings.wrapped .nil (by simpa using freshK n above) (freshA n)).keepsPrincipal freshL
      have belowAll : AtBelow Sout f₂ (storeSupport ([hd n] ++ L)) := by
        intro y hy
        rw [storeSupport_append] at hy
        rcases hy with hy | hy
        · rcases supportHd n y hy with rfl | ha
          · refine ⟨xsOut, fun i hi => ?_⟩
            simp at hi
            omega
          · exact ⟨(argBelow y ha).1, fun i hi => by have := (argBelow y ha).2 i hi; omega⟩
        · exact belowL y hy
      obtain ⟨rc, leB, fc, leF, reached⟩ := entry g member ([hd n] ++ L) tb f₂ (by omega) freshAll belowAll belowT
        (by rw [whole]; exact determined)
      rw [whole] at reached
      exact ⟨rc, leB, fc, leF, reached⟩
  let Idx := {n : ℕ // f₀ ≤ n}
  have bodyExists' : ∀ i : Idx, ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      target sfx B) (r : ℕ), r ≤ R ∧ h.Pos ⟨K ++ [hd i.1], .eval (e.rhs.inst (copyAt mkeys i.1)), [], ps⟩
        (vals.map f).sum r (i.1 + 1) := fun i => bodyExists i.1 i.2
  choose bodySys bodyRank bodyBound bodyRoot using bodyExists'
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop := fun b p r fl =>
    b = ⟨K, .eval (.apply (tuple [sym fn, a])), [], ps⟩ ∧ p = (vals.map f).sum ∧ r = R + 1 ∧ fl = f₀
  refine ⟨ScopedOpenHandoff.extend (ι := Idx) bodySys RootPos
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩
      exact live)
    (by
      rintro b p r fl w w' bs ⟨rfl, rfl, rfl, rfl⟩ atFloor moved
      have matchedNow : Solvable (K ++ [(instantiate (copyAt mkeys w.scope) e.lhs, tuple [sym fn, a])]) := by
        rw [headIs]
        exact liveH w.scope atFloor
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨e, by rw [split]; simp, matchedNow⟩
      rw [split, callBranches_split]
      let j : Idx := ⟨w.scope, atFloor⟩
      have branch : callBranch D w.scope K (tuple [sym fn, a]) [] ps e =
          ⟨K ++ [hd w.scope], .eval (e.rhs.inst (copyAt mkeys w.scope)), [], ps⟩ := by
        show (⟨K ++ [(instantiate (copyAt mkeys w.scope) e.lhs, tuple [sym fn, a])],
          .eval (e.rhs.inst (copyAt mkeys w.scope)), [], ps⟩ : Branch mkeys [] () MTy) = _
        rw [headIs]
      rw [branch]
      refine ⟨_, _, _, {bodyRank j}, (Multiset.singleton_add _ _).symm,
        Futures.single ⟨w.scope + 1, by simp [World.fresh], Or.inr ⟨j, bodyRoot j⟩⟩, rfl, ?_, ?_⟩
      · intro s hs
        simp at hs
        have := bodyBound j
        omega
      · intro d member
        obtain ⟨e', member', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
        exact others e' member' w.scope K pre)
    (by
      rintro b p r fl ⟨rfl, -, -, rfl⟩ w atFloor
      exact ⟨_, _, .apply _ _ _ _ _ ⟨e, by rw [split]; simp, by rw [headIs]; exact liveH w.scope atFloor⟩⟩)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ finished
      obtain ⟨-, t', focus⟩ := finished
      cases focus), R + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **Yielding with scopes is closed under calls, in general**: a call of `t` matched by the equation `e`
alone yields with scopes what the body of `e`, copied at the scope `n` of the call, yields with scopes from
the floor `n + 1`, provided that, beside any store whose names at the body's sites lie below `n`, the head
equation is solvable and keeps principal solutions, and that its names lie at the result sites below
`n + 1`. -/
theorem scopedYields_callGeneral {Pre : List (Constraint mkeys [] ()) → Prop}
    {Post : ℕ → List (Constraint mkeys [] ()) → Prop} {Sk Sout : Set (List ℕ)} {t : MData}
    {before after : List (Equation mkeys [] () MTy)} {e : Equation mkeys [] () MTy} {vals : List MClosed} {R lo : ℕ}
    (split : Q.equations = before ++ e :: after)
    (matched : ∀ n K, Pre K → Solvable K → (∀ x ∈ storeSupport K, x.key.site ∈ Sk → ∀ i ∈ x.scopes, i < n) →
      Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, t)]))
    (keeps : ∀ n K, Pre K → (∀ x ∈ storeSupport K, x.key.site ∈ Sk → ∀ i ∈ x.scopes, i < n) →
      KeepsPrincipal K [(instantiate (copyAt mkeys n) e.lhs, t)])
    (headBelow : ∀ n, lo ≤ n → AtBelow Sout (n + 1) (storeSupport [(instantiate (copyAt mkeys n) e.lhs, t)]))
    (others : ∀ e' ∈ before ++ after, ∀ n K, Pre K → ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, t)]))
    (carry : ∀ n K, Pre K → Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, t)]) →
      Post n (K ++ [(instantiate (copyAt mkeys n) e.lhs, t)]))
    (body : ∀ n, lo ≤ n → ScopedYieldsFrom (Q := Q) (supply := supply) (Post n) Sk Sout
      (e.rhs.inst (copyAt mkeys n)) vals R (n + 1)) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sk Sout (.apply t) vals (R + 1) lo := by
  intro target sfx B f K ps f₀ lo' pre live below entry
  let hd : ℕ → Constraint mkeys [] () := fun n => (instantiate (copyAt mkeys n) e.lhs, t)
  have bodyExists : ∀ n, f₀ ≤ n → ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      target sfx B) (r : ℕ), r ≤ R ∧ h.Pos ⟨K ++ [hd n], .eval (e.rhs.inst (copyAt mkeys n)), [], ps⟩
        (vals.map f).sum r (n + 1) := by
    intro n above
    have lower : ∀ x ∈ storeSupport K, x.key.site ∈ Sk → ∀ i ∈ x.scopes, i < n :=
      fun x hx inK i hi => lt_of_lt_of_le (below x hx inK i hi) above
    have liveH := matched n K pre live lower
    refine body n (by omega) target sfx B f _ ps (n + 1) (le_refl _) (carry n K pre liveH) liveH ?_ ?_
    · intro x hx inK i hi
      rw [storeSupport_append] at hx
      rcases hx with hx | hx
      · have := below x hx inK i hi
        omega
      · exact (headBelow n (by omega) x hx).2 i hi
    · intro g member L tb f₂ le₂ freshL belowL belowT determined
      have whole : K ++ ([hd n] ++ L) = (K ++ [hd n]) ++ L := by simp [List.append_assoc]
      have freshAll : KeepsPrincipal K ([hd n] ++ L) := (keeps n K pre lower).append freshL
      have belowAll : AtBelow Sout f₂ (storeSupport ([hd n] ++ L)) := by
        intro y hy
        rw [storeSupport_append] at hy
        rcases hy with hy | hy
        · exact ⟨(headBelow n (by omega) y hy).1,
            fun i hi => by have := (headBelow n (by omega) y hy).2 i hi; omega⟩
        · exact belowL y hy
      obtain ⟨rc, leB, fc, leF, reached⟩ := entry g member ([hd n] ++ L) tb f₂ (by omega) freshAll belowAll belowT
        (by rw [whole]; exact determined)
      rw [whole] at reached
      exact ⟨rc, leB, fc, leF, reached⟩
  let Idx := {n : ℕ // f₀ ≤ n}
  have bodyExists' : ∀ i : Idx, ∃ (h : ScopedOpenHandoff (Q := Q) (supply := supply) (obs := answers (D := D))
      target sfx B) (r : ℕ), r ≤ R ∧ h.Pos ⟨K ++ [hd i.1], .eval (e.rhs.inst (copyAt mkeys i.1)), [], ps⟩
        (vals.map f).sum r (i.1 + 1) := fun i => bodyExists i.1 i.2
  choose bodySys bodyRank bodyBound bodyRoot using bodyExists'
  let RootPos : Branch mkeys [] () MTy → Multiset (Set MClosed) → ℕ → ℕ → Prop := fun b p r fl =>
    b = ⟨K, .eval (.apply t), [], ps⟩ ∧ p = (vals.map f).sum ∧ r = R + 1 ∧ fl = f₀
  refine ⟨ScopedOpenHandoff.extend (ι := Idx) bodySys RootPos
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩
      exact live)
    (by
      rintro b p r fl w w' bs ⟨rfl, rfl, rfl, rfl⟩ atFloor moved
      obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨e, by rw [split]; simp,
        matched w.scope K pre live fun x hx inK i hi => lt_of_lt_of_le (below x hx inK i hi) atFloor⟩
      rw [split, callBranches_split]
      let j : Idx := ⟨w.scope, atFloor⟩
      refine ⟨_, _, _, {bodyRank j}, (Multiset.singleton_add _ _).symm,
        Futures.single ⟨w.scope + 1, by simp [World.fresh], Or.inr ⟨j, bodyRoot j⟩⟩, rfl, ?_, ?_⟩
      · intro s hs
        simp at hs
        have := bodyBound j
        omega
      · intro d member
        obtain ⟨e', member', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
        exact others e' member' w.scope K pre)
    (by
      rintro b p r fl ⟨rfl, -, -, rfl⟩ w atFloor
      exact ⟨_, _, .apply _ _ _ _ _ ⟨e, by rw [split]; simp,
        matched w.scope K pre live fun x hx inK i hi => lt_of_lt_of_le (below x hx inK i hi) atFloor⟩⟩)
    (by
      rintro b p r fl ⟨rfl, -, -, -⟩ finished
      obtain ⟨-, t', focus⟩ := finished
      cases focus), R + 1, le_refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ### A let over a call -/

/-- The head `(shade)`. -/
def shadeD : MData := tuple [sym "shade"]

/-- The program `(= (shade) (superpose vs))`. -/
def shadeProgram (vs : List MClosed) : Program mkeys [] () MTy := ⟨[⟨[200], shadeD, bagBody vs⟩], fun t => .apply t⟩

theorem support_shadeD (n : ℕ) : StoreSupport.support (instantiate (copyAt mkeys n) shadeD) = (∅ : Set (Name mkeys)) := by
  show StoreSupport.support (tuple [sym "shade"]) = _
  rw [support_tuple]
  ext x
  simp [support_sym]

theorem live_shade {K : List (Constraint mkeys [] ())} (live : Solvable K) (n : ℕ) :
    Solvable (K ++ [(instantiate (copyAt mkeys n) shadeD, shadeD)]) := by
  obtain ⟨X, target, σ, solved⟩ := live
  refine ⟨X, target, σ, (models_append σ _ _).mpr ⟨solved, ?_⟩⟩
  intro c member
  rw [List.mem_singleton] at member
  subst member
  rfl

/-- **The call yields the callee's values**: in `(= (shade) (superpose vs))`, the call `(shade)` yields
the values of the bag, by the closure under calls. -/
theorem shade_yields (vs : List MClosed) :
    Yields (Q := shadeProgram vs) (supply := supply) ∅ (.apply shadeD) vs (2 * vs.length + 1) :=
  YieldsFrom.yields (yields_call (Q := shadeProgram vs) (supply := supply) (Post := fun _ => True) (Seq := ∅)
    (before := []) (after := []) (e := ⟨[200], shadeD, bagBody vs⟩) rfl
    (by rw [shadeD, support_tuple]; ext x; simp [support_sym])
    (fun n K _ live => live_shade live n) (by simp) (fun n x hx => by rw [support_shadeD] at hx; exact hx)
    (by simp) (by simp) (fun _ _ _ _ => trivial)
    fun n => by
      show YieldsFrom _ _ _ ((bagBody vs).inst (copyAt mkeys n)) _ _
      rw [bagBody_inst]
      exact bag_yieldsFrom _ ∅ ∅ vs)

/-- **Calls compose with the let law**: in `(= (shade) (superpose vs))`, every run of
`(let $x (shade) (Pair $x $x))` answers exactly `(Pair g g)` once for each value `g` of the bag. -/
theorem call_dup_outcomes (vs : List MClosed) (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D (shadeProgram vs) supply
      (Config.initial spaces (.let_ [11] xP (.apply shadeD) (.ret (tuple [sym "Pair", xP, xP])))) = {diagBag vs} := by
  rw [diagBag_eq]
  exact let_outcomes_any (shade_yields vs) (dupBody_yields (by simp) vs) spaces

/-- **The call yields the callee's values with scopes**, from any floor: in `(= (shade) (superpose vs))`. -/
theorem shade_scopedYields (vs : List MClosed) (lo : ℕ) :
    ScopedYields (Q := shadeProgram vs) (supply := supply) ∅ (.apply shadeD) vs (2 * vs.length + 1) lo :=
  ScopedYieldsFrom.yields (scopedYields_call (Q := shadeProgram vs) (supply := supply) (Post := fun _ => True)
    (before := []) (after := []) (e := ⟨[200], shadeD, bagBody vs⟩) rfl
    (by rw [shadeD, support_tuple]; ext x; simp [support_sym]) (fun _ => rfl) (by simp) (fun _ _ _ => trivial)
    fun n _ => by
      show ScopedYieldsFrom _ _ _ ((bagBody vs).inst (copyAt mkeys n)) _ _ _
      rw [bagBody_inst]
      exact bag_scopedYieldsFrom _ ∅ ∅ vs (n + 1))

/-! ### Calls inside the selector's operand, under all three strategies -/

/-- Two one-symbol data with different symbols clash. -/
theorem dead_of_sym {K : List (Constraint mkeys [] ())} {a b : String}
    (member : (tuple [sym a], tuple [sym b]) ∈ K) (different : a ≠ b) : ¬ Solvable K := by
  rintro ⟨X, target, σ, solved⟩
  have same : tupleAt [instantiate σ (sym a)] = tupleAt [instantiate σ (sym b)] := solved _ member
  have heads := (Args.cons.inj (op_inj same)).1
  change (Term.op (Sum.inl (MOp.sym a)) .nil : Term (signature MSig target) [] ()) =
    Term.op (Sum.inl (MOp.sym b)) .nil at heads
  cases heads
  exact different rfl

/-- The selector program with `(color)` defined as `body`, and one more definition, `(= (shade) (superpose ws))`. -/
def shadePat (body : Comp mkeys [] () MTy) (ws : List MClosed) : Program mkeys [] () MTy :=
  ⟨[colorAt body, shareE, freshE, valueE, ⟨[200], shadeD, bagBody ws⟩], fun t => .apply t⟩

theorem shade_dead_use (n : ℕ) (K : List (Constraint mkeys [] ())) (m : String) :
    ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) shadeD, useOf (sym m))]) := by
  show ¬ Solvable (K ++ [(tuple [sym "shade"], tuple [sym "use", sym m, color])])
  exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

theorem shade_dead_color (n : ℕ) (K : List (Constraint mkeys [] ())) :
    ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) shadeD, color)]) := by
  show ¬ Solvable (K ++ [(tuple [sym "shade"], tuple [sym "color"])])
  exact dead_of_sym (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

/-- **The extended program carries the selector**: the definition of `(shade)` matches neither the
selector's calls nor `(color)`. -/
theorem shadeSelector (body : Comp mkeys [] () MTy) (ws : List MClosed) : SelectorProgram (shadePat body ws) body where
  reflect := fun _ => rfl
  shareSplit := ⟨[colorAt body], [freshE, valueE, ⟨[200], shadeD, bagBody ws⟩], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] (colorAt body)) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] freshE) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] valueE) (by simp)
    · exact shade_dead_use n [] "Share"⟩
  freshSplit := ⟨[colorAt body, shareE], [valueE, ⟨[200], shadeD, bagBody ws⟩], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] (colorAt body)) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] shareE) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] valueE) (by simp)
    · exact shade_dead_use n [] "Fresh"⟩
  valueSplit := ⟨[colorAt body, shareE, freshE], [⟨[200], shadeD, bagBody ws⟩], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadValueCall body n (cb n [] (call "Value") [] [] (colorAt body)) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] shareE) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] freshE) (by simp)
    · exact shade_dead_use n [] "Value"⟩
  colorSplit := ⟨[], [shareE, freshE, valueE, ⟨[200], shadeD, bagBody ws⟩], rfl, fun e member n K => by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadColorF_dead n K [] (cb n K color [] [] shareE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] freshE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] valueE) (by simp)
    · exact shade_dead_color n K⟩

/-- `(color)` defined as a call of `(shade)`. -/
def shadeCall : Comp mkeys [] () MTy := .apply shadeD

/-- The other equations of the extended program do not match a call of `(shade)`. -/
theorem shadeCall_copy (c : ℕ) : shadeCall.inst (copyAt mkeys c) = .apply shadeD := rfl

theorem shadeCall_others :
    ∀ e' ∈ [colorAt shadeCall, shareE, freshE, valueE] ++ [], ∀ (n : ℕ) (K : List (Constraint mkeys [] ())),
      ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, shadeD)]) := by
  intro e' member n K
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · show ¬ Solvable (K ++ [(tuple [sym "color"], tuple [sym "shade"])])
    exact dead_of_sym (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Share", foD [n] [101] 0], tuple [sym "shade"])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Fresh", foD [n] [102] 0], tuple [sym "shade"])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Value", foD [n] [103] 0], tuple [sym "shade"])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

theorem shadeCall_yields (ws : List MClosed) (c : ℕ) :
    Yields (Q := shadePat shadeCall ws) (supply := supply) ∅ (shadeCall.inst (copyAt mkeys c)) ws
      (2 * ws.length + 1) := by
  rw [shadeCall_copy]
  exact YieldsFrom.yields (yields_call (Q := shadePat shadeCall ws) (supply := supply) (Post := fun _ => True) (Seq := ∅)
    (before := [colorAt shadeCall, shareE, freshE, valueE]) (after := []) (e := ⟨[200], shadeD, bagBody ws⟩) rfl
    (by rw [shadeD, support_tuple]; ext x; simp [support_sym])
    (fun n K _ live => live_shade live n) (fun e' member n K _ => shadeCall_others e' member n K)
    (fun n x hx => by rw [support_shadeD] at hx; exact hx) (by simp) (by simp) (fun _ _ _ _ => trivial)
    fun n => by
      show YieldsFrom _ _ _ ((bagBody ws).inst (copyAt mkeys n)) _ _
      rw [bagBody_inst]
      exact bag_yieldsFrom _ ∅ ∅ ws)

theorem shadeCall_scopedYields (ws : List MClosed) (c : ℕ) :
    ScopedYields (Q := shadePat shadeCall ws) (supply := supply) ∅ (shadeCall.inst (copyAt mkeys c)) ws
      (2 * ws.length + 1) (c + 1) := by
  rw [shadeCall_copy]
  exact ScopedYieldsFrom.yields (scopedYields_call (Q := shadePat shadeCall ws) (supply := supply)
    (Post := fun _ => True) (before := [colorAt shadeCall, shareE, freshE, valueE]) (after := [])
    (e := ⟨[200], shadeD, bagBody ws⟩) rfl (by rw [shadeD, support_tuple]; ext x; simp [support_sym]) (fun _ => rfl)
    (fun e' member n K _ => shadeCall_others e' member n K) (fun _ _ _ => trivial)
    fun n _ => by
      show ScopedYieldsFrom _ _ _ ((bagBody ws).inst (copyAt mkeys n)) _ _ _
      rw [bagBody_inst]
      exact bag_scopedYieldsFrom _ ∅ ∅ ws (n + 1))

/-- **An operand that calls another definition, under all three strategies**: in the selector program
extended by `(= (shade) (superpose ws))`, with `(color)` defined as `(shade)`, by need and by value every
run answers exactly the diagonal of `ws`, and by name exactly their product. -/
theorem shadeCall_outcomes (ws : List MClosed) :
    SharedWorld.Outcomes D (shadePat shadeCall ws) supply (start "Share") = {diagBag ws} ∧
      SharedWorld.Outcomes D (shadePat shadeCall ws) supply (start "Value") = {diagBag ws} ∧
      SharedWorld.Outcomes D (shadePat shadeCall ws) supply (start "Fresh") = {prodBag ws ws} :=
  strategies_exact_in (S := ∅) (by simp) (by simp) (by simp) (shadeSelector shadeCall ws)
    (fun c => shadeCall_yields ws c) (fun c => shadeCall_scopedYields ws c)

/-! ### A call with an argument inside the selector's operand -/

/-- After the head equation of a call binds `x` to a datum the store determines as `g`, under one head
symbol, the store determines `x` as `g`. -/
theorem determines_wrapped {K : List (Constraint mkeys [] ())} {fn : String} {x a : MData} {g : MClosed}
    (determined : Determines K a g) (live : Solvable (K ++ [(tuple [sym fn, x], tuple [sym fn, a])])) :
    Determines (K ++ [(tuple [sym fn, x], tuple [sym fn, a])]) x g := by
  refine ⟨live, fun target σ solved => ?_⟩
  have plain := (models_wrapped_iff σ K fn x a).mp solved
  have bound : instantiate σ x = instantiate σ a := plain (x, a) (by simp)
  rw [bound]
  exact determined.2 target σ ((models_append σ K _).mp plain).1

/-- The pattern variable `$x` of `twice`. -/
def xtP : MData := foD [] [16] 0

/-- `(= (twice $x) (Pair $x $x))`. -/
def twiceEq : Equation mkeys [] () MTy := ⟨[300], tuple [sym "twice", xtP], .ret (tuple [sym "Pair", xtP, xtP])⟩

/-- The selector program with `(color)` defined as `body`, and `(= (twice $x) (Pair $x $x))`. -/
def twicePat (body : Comp mkeys [] () MTy) : Program mkeys [] () MTy :=
  ⟨[colorAt body, shareE, freshE, valueE, twiceEq], fun t => .apply t⟩

theorem twice_dead_use (n : ℕ) (K : List (Constraint mkeys [] ())) (m : String) :
    ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) twiceEq.lhs, useOf (sym m))]) := by
  show ¬ Solvable (K ++ [(tuple [sym "twice", foD [n] [16] 0], tuple [sym "use", sym m, color])])
  exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

theorem twice_dead_color (n : ℕ) (K : List (Constraint mkeys [] ())) :
    ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) twiceEq.lhs, color)]) := by
  show ¬ Solvable (K ++ [(tuple [sym "twice", foD [n] [16] 0], tuple [sym "color"])])
  exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

/-- **The program with `twice` carries the selector.** -/
theorem twiceSelector (body : Comp mkeys [] () MTy) : SelectorProgram (twicePat body) body where
  reflect := fun _ => rfl
  shareSplit := ⟨[colorAt body], [freshE, valueE, twiceEq], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] (colorAt body)) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] freshE) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] valueE) (by simp)
    · exact twice_dead_use n [] "Share"⟩
  freshSplit := ⟨[colorAt body, shareE], [valueE, twiceEq], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] (colorAt body)) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] shareE) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] valueE) (by simp)
    · exact twice_dead_use n [] "Fresh"⟩
  valueSplit := ⟨[colorAt body, shareE, freshE], [twiceEq], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadValueCall body n (cb n [] (call "Value") [] [] (colorAt body)) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] shareE) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] freshE) (by simp)
    · exact twice_dead_use n [] "Value"⟩
  colorSplit := ⟨[], [shareE, freshE, valueE, twiceEq], rfl, fun e member n K => by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadColorF_dead n K [] (cb n K color [] [] shareE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] freshE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] valueE) (by simp)
    · exact twice_dead_color n K⟩

/-- No other equation of the program matches a call `(twice a)`. -/
theorem twice_others (a : MData) (body : Comp mkeys [] () MTy) :
    ∀ e' ∈ [colorAt body, shareE, freshE, valueE] ++ [], ∀ (n : ℕ) (K : List (Constraint mkeys [] ())),
      ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, tuple [sym "twice", a])]) := by
  intro e' member n K
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · show ¬ Solvable (K ++ [(tuple [sym "color"], tuple [sym "twice", a])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Share", foD [n] [101] 0], tuple [sym "twice", a])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Fresh", foD [n] [102] 0], tuple [sym "twice", a])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Value", foD [n] [103] 0], tuple [sym "twice", a])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

/-- `(color)` defined as `(let $z (superpose vs) (twice $z))`. -/
def twiceOperand (vs : List MClosed) : Comp mkeys [] () MTy :=
  .let_ [13] zP (bagBody vs) (.apply (tuple [sym "twice", zP]))

/-- Its values: `(Pair g g)` for each value `g` of the bag. -/
def twiceValues (vs : List MClosed) : List MClosed := vs.flatMap fun g => [ctuple [csym "Pair", g, g]]

theorem twiceOperand_copy (vs : List MClosed) (c : ℕ) :
    (twiceOperand vs).inst (copyAt mkeys c) =
      .let_ [13] (zAt c) (bagBody vs) (.apply (tuple [sym "twice", zAt c])) := by
  show Comp.let_ [13] (instantiate (copyAt mkeys c) zP) ((bagBody vs).inst (copyAt mkeys c))
    ((Comp.apply (tuple [sym "twice", zP])).inst (copyAt mkeys c)) = _
  rw [bagBody_inst]
  rfl

theorem twiceCall_open (c n : ℕ) :
    (Comp.apply (tuple [sym "twice", zAt c]) : Comp mkeys [] () MTy).inst (openAt mkeys [13] n) =
      .apply (tuple [sym "twice", foD [n, c] [13] 0]) := rfl

theorem twiceBody_copy (m : ℕ) :
    twiceEq.rhs.inst (copyAt mkeys m) = .ret (tuple [sym "Pair", foD [m] [16] 0, foD [m] [16] 0]) := rfl

/-- **The operand calling `twice` on its bound name yields its pairs with scopes**, by the closures under
let and under calls with an argument. -/
theorem twiceOperand_scopedYields (vs : List MClosed) (c : ℕ) :
    ScopedYields (Q := twicePat (twiceOperand vs)) (supply := supply) {[13], [16]}
      ((twiceOperand vs).inst (copyAt mkeys c)) (twiceValues vs) (2 * vs.length + (1 + 1) + 3) (c + 1) := by
  rw [twiceOperand_copy]
  have closed := scopedYields_let (Q := twicePat (twiceOperand vs)) (supply := supply) (Pre := fun _ => True)
    (Sci := ∅) (Sco := ∅) (Sk := {[16]}) (So := {[13], [16]}) (s := [13]) (sc := [c]) (c := bagBody vs)
    (k := .apply (tuple [sym "twice", zAt c])) (vals₁ := vs) (vals₂ := fun g => [ctuple [csym "Pair", g, g]])
    (Rc := 2 * vs.length) (Rk := 1 + 1) (lo := c + 1) (fun _ _ _ _ => trivial) (by intro i hi; simp at hi; omega)
    (bag_scopedYieldsFrom _ ∅ ∅ vs (c + 1))
    fun g₁ _ n hn => by
      rw [twiceCall_open]
      refine scopedYields_callArg (Q := twicePat (twiceOperand vs)) (supply := supply)
        (Pre := fun K => True ∧ Determines K (foD (n :: [c]) [13] 0) g₁)
        (Post := fun m K => Determines K (foD [m] [16] 0) g₁) (Sk := {[16]}) (Sout := {[13], [16]})
        (fn := "twice") (a := foD [n, c] [13] 0) (xs := [16])
        (before := [colorAt (twiceOperand vs), shareE, freshE, valueE]) (after := []) (e := twiceEq)
        (vals := [ctuple [csym "Pair", g₁, g₁]]) (R := 1) (lo := n + 1) rfl (fun _ => rfl) ?_ ?_ rfl (Or.inr rfl)
        (fun e' member m K _ => twice_others _ _ e' member m K) (fun m K pre live => determines_wrapped pre.2 live)
        fun m _ => ?_
      · intro x hx
        rw [support_foD, Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨Or.inl rfl, fun i hi => ?_⟩
        simp at hi
        omega
      · intro y hy
        rw [support_foD, Set.mem_singleton_iff] at hy
        subst hy
        show [13] ≠ [16]
        decide
      · rw [twiceBody_copy]
        exact (ret_scopedYields (Q := twicePat (twiceOperand vs)) (supply := supply) {[16]}
          (t := tuple [sym "Pair", foD [m] [16] 0, foD [m] [16] 0])
          (by
            intro x hx
            rw [support_tuple] at hx
            obtain ⟨t, member, hx⟩ := hx
            simp only [List.mem_cons] at member
            rcases member with rfl | rfl | rfl | member
            · rw [support_sym] at hx
              exact absurd hx (Set.notMem_empty _)
            · rw [support_foD, Set.mem_singleton_iff] at hx
              subst hx
              refine ⟨Or.inr rfl, fun i hi => ?_⟩
              simp at hi
              omega
            · rw [support_foD, Set.mem_singleton_iff] at hx
              subst hx
              refine ⟨Or.inr rfl, fun i hi => ?_⟩
              simp at hi
              omega
            · simp at member)
          (ctuple [csym "Pair", g₁, g₁])).weaken fun _ post => determines_pair post post
  have sitesIn : (∅ ∪ {[13]} ∪ {[16]} : Set (List ℕ)) = {[13], [16]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or]
  have sitesOut : (∅ ∪ {[13]} ∪ {[13], [16]} : Set (List ℕ)) = {[13], [16]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or]
    tauto
  rw [sitesIn, sitesOut] at closed
  exact closed.yields

/-- **A call with an argument inside the operand, under all three strategies**: in the selector program
extended by `(= (twice $x) (Pair $x $x))`, with `(color)` defined as `(let $z (superpose vs) (twice $z))`,
by need and by value every run answers exactly the diagonal of its values `(Pair g g)`, and by name
exactly their product. Only the scoped interface is used. -/
theorem twiceCall_outcomes (vs : List MClosed) :
    SharedWorld.Outcomes D (twicePat (twiceOperand vs)) supply (start "Share") = {diagBag (twiceValues vs)} ∧
      SharedWorld.Outcomes D (twicePat (twiceOperand vs)) supply (start "Value") = {diagBag (twiceValues vs)} ∧
      SharedWorld.Outcomes D (twicePat (twiceOperand vs)) supply (start "Fresh") =
        {prodBag (twiceValues vs) (twiceValues vs)} :=
  strategies_scoped_in (S := {[13], [16]})
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [shareSites])
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [valueSites])
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [freshSites])
    (twiceSelector (twiceOperand vs)) fun c => twiceOperand_scopedYields vs c

/-! ### Live revision in every program carrying the selector -/

/-- **By need, paused before the first use, in every program carrying the selector**: a revision whose
operand yields `vals` with scopes is seen in full, as the diagonal of `vals`. -/
theorem need_resume_before_scoped_in {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ shareSites)
    {body : Comp mkeys [] () MTy} (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) (k d : ℕ)
    (w : World mkeys [] ()) {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D Q supply
      ⟨w, ⟨callSIn [] (sym "Share") k, .eval (.force (cellAt k d)), [frameAt k d], pendAt k d⟩ ::ₘ dead⟩ =
        {diagBag vals} := by
  rw [diagBag_eq]
  exact (needSystemScopedIn hQ outside yields).outcomes_paused (Or.inl ⟨SharePrefix.demanded k d, rfl⟩) w
    (Nat.zero_le _) deadAll

/-- **By name, a revision between the uses reaches the second use, in every program carrying the
selector**: as `name_resume_between_scoped`, for revisions that also change the other definitions. -/
theorem name_resume_between_in {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1))
    {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
    (first : FirstS S c L₁ t₁ g₁ f₁) (w : World mkeys [] ()) (reached : f₁ ≤ w.scope)
    {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store) :
    SharedWorld.Outcomes D Q supply ⟨w, ⟨headF c ++ L₁, .value t₁, [frameAFAt c], []⟩ ::ₘ dead⟩ =
      {rowBag g₁ vals} := by
  rw [rowBag_eq]
  exact (midSystemSIn outside hQ yields).outcomes_paused (Or.inl (MidPosS.returned first)) w reached deadAll

/-- **A live revision that adds a definition**: paused once the first use of `(let $z (superpose (g₁)) $z)`
by name has returned `g₁`, reached by an explicit run, revising the program to add
`(= (twice $x) (Pair $x $x))` and to define `(color)` as `(let $z (superpose vs) (twice $z))` answers exactly
`g₁` paired once with each value `(Pair g g)` of the revision. -/
theorem name_revised_calling_reached (g₁ : MClosed) (vs : List MClosed) :
    Runs D (Pat (letOperand [g₁])) supply (start "Fresh")
        ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ ∧
      SharedWorld.Outcomes D (twicePat (twiceOperand vs)) supply
          ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ = {rowBag g₁ (twiceValues vs)} := by
  have names : AtBelow {[13], [16]} 3 (StoreSupport.support (zIn 1 2)) := by
    intro x hx
    rw [zIn, support_foD, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨Or.inl rfl, fun i hi => ?_⟩
    simp at hi
    omega
  have fresh : fo [2, 1] [13] 0 ∉ storeSupport (headF 0) := fun h => fo_site_ne (by decide) (mem_headF h)
  have freshD : fo [2, 1] [13] 0 ∉ StoreSupport.support (incl g₁) := by
    rw [support_inclM]
    exact Set.notMem_empty _
  have live : Solvable (headF 0 ++ [(zIn 1 2, incl g₁)]) :=
    solvable_bind_fresh fresh freshD (live_colorStoreF .written 0)
  refine ⟨name_first_returned g₁, name_resume_between_in (S := {[13], [16]})
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> simp [freshSites])
    (twiceSelector (twiceOperand vs)) (fun c => twiceOperand_scopedYields vs c) (L₁ := [(zIn 1 2, incl g₁)])
    ⟨(FreshBindings.snoc .nil (by rw [List.append_nil]; exact fresh) freshD).keepsPrincipal, ?_, names, live,
      fun target σ solved => ?_⟩
    _ le_rfl (deadPause_dead _)⟩
  · intro x hx
    rw [storeSupport_singleton] at hx
    rcases hx with hx | hx
    · exact names x hx
    · rw [support_inclM] at hx
      exact absurd hx (Set.notMem_empty _)
  · have bound : instantiate σ (zIn 1 2) = instantiate σ (incl g₁) := solved (zIn 1 2, incl g₁) (by simp)
    rw [bound, incl, Rigid.instantiate_include]

/-! ### A recursive definition, under all three strategies -/

/-- A precondition implied on live stores keeps yielding. -/
theorem ScopedYieldsFrom.weaken_live {Pre Pre' : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)}
    {c : Comp mkeys [] () MTy} {vals : List MClosed} {R lo : ℕ} (stronger : ∀ K, Pre' K → Solvable K → Pre K)
    (yields : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals R lo) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre' Sin Sout c vals R lo :=
  fun target sfx B f K ps f₀ above pre live below entry =>
    yields target sfx B f K ps f₀ above (stronger K pre live) live below entry

/-- A larger rank bound keeps yielding. -/
theorem ScopedYieldsFrom.rank_mono {Pre : List (Constraint mkeys [] ()) → Prop} {Sin Sout : Set (List ℕ)}
    {c : Comp mkeys [] () MTy} {vals : List MClosed} {R R' lo : ℕ} (le : R ≤ R')
    (yields : ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals R lo) :
    ScopedYieldsFrom (Q := Q) (supply := supply) Pre Sin Sout c vals R' lo :=
  fun target sfx B f K ps f₀ above pre live below entry =>
    let ⟨h, r, bounded, pos⟩ := yields target sfx B f K ps f₀ above pre live below entry
    ⟨h, r, bounded.trans le, pos⟩

/-- Unary numerals as closed values: `Z`, `(S Z)`, `(S (S Z))`, ... -/
def nat : ℕ → MClosed
  | 0 => csym "Z"
  | k + 1 => ctuple [csym "S", nat k]

/-- Unary numerals as data. -/
def natD : ℕ → MData
  | 0 => sym "Z"
  | k + 1 => tuple [sym "S", natD k]

theorem instantiate_natD {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target) :
    ∀ k, instantiate σ (natD k) = Rigid.includeTerm target (nat k)
  | 0 => rfl
  | k + 1 => by
      show tupleAt [instantiate σ (sym "S"), instantiate σ (natD k)] = _
      rw [instantiate_natD σ k]
      rfl

theorem support_natD : ∀ k, StoreSupport.support (natD k) = (∅ : Set (Name mkeys))
  | 0 => rfl
  | k + 1 => by
      show StoreSupport.support (tuple [sym "S", natD k]) = _
      rw [support_tuple]
      ext x
      constructor
      · rintro ⟨t, member, hx⟩
        simp only [List.mem_cons] at member
        rcases member with rfl | rfl | member
        · rw [support_sym] at hx
          exact hx
        · rw [support_natD k] at hx
          exact hx
        · simp at member
      · intro h
        exact absurd h (Set.notMem_empty _)

/-- **A closed head that agrees with a determined call keeps principal solutions**: if every solution reads
`a` as `v`, and the store determines `b` as `v`, the equation `a = b` is solvable beside the store and keeps
each principal solution. -/
theorem keeps_closed_det {K : List (Constraint mkeys [] ())} {a b : MData} {v : MClosed}
    (closed : ∀ {X : Type} (target : X → MetaArity MSig) (σ : Assignment (fam mkeys) target),
      instantiate σ a = Rigid.includeTerm target v) (determined : Determines K b v) :
    Solvable (K ++ [(a, b)]) ∧ KeepsPrincipal K [(a, b)] := by
  refine ⟨?_, fun θ principal => ⟨θ, ?_⟩⟩
  · obtain ⟨X, target, σ, solved⟩ := determined.1
    refine ⟨X, target, σ, (models_append σ _ _).mpr ⟨solved, fun c member => ?_⟩⟩
    rw [List.mem_singleton] at member
    subst member
    exact (closed target σ).trans (determined.2 target σ solved).symm
  · refine ⟨(models_append θ _ _).mpr ⟨principal.1, fun c member => ?_⟩,
      fun target σ solved => principal.2 target σ ((models_append σ _ _).mp solved).1⟩
    rw [List.mem_singleton] at member
    subst member
    exact (closed _ θ).trans (determined.2 _ θ principal.1).symm

/-- **A head `(f (g x))` against a call whose argument the store determines as `(g v)` binds `x` to `v`**:
beside such a store the two equations have the same solutions. -/
theorem models_match_iff {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    {K : List (Constraint mkeys [] ())} {f g : String} {x t : MData} {v : MClosed}
    (determined : Determines K t (ctuple [csym g, v])) :
    Models σ (K ++ [(tuple [sym f, tuple [sym g, x]], tuple [sym f, t])]) ↔ Models σ (K ++ [(x, incl v)]) := by
  rw [models_wrapped_iff, models_append, models_append]
  refine and_congr_right fun solvedK => ⟨fun h c member => ?_, fun h c member => ?_⟩
  · rw [List.mem_singleton] at member
    subst member
    have same : instantiate σ (tuple [sym g, x]) = instantiate σ t := h _ (List.mem_singleton_self _)
    rw [determined.2 target σ solvedK] at same
    have pieces : tupleAt [instantiate σ (sym g), instantiate σ x] =
        tupleAt [Rigid.includeTerm target (csym g), Rigid.includeTerm target v] := same
    show instantiate σ x = instantiate σ (incl v)
    rw [(tuple2_inj pieces).2, incl, Rigid.instantiate_include]
  · rw [List.mem_singleton] at member
    subst member
    have bound : instantiate σ x = instantiate σ (incl v) := h _ (List.mem_singleton_self _)
    show tupleAt [instantiate σ (sym g), instantiate σ x] = instantiate σ t
    rw [determined.2 target σ solvedK, bound, incl, Rigid.instantiate_include]
    rfl

/-- **Matching a determined argument keeps principal solutions**, for a fresh pattern name. -/
theorem keeps_match {K : List (Constraint mkeys [] ())} {f g : String} {scopes site : List ℕ} {index : ℕ}
    {t : MData} {v : MClosed} (determined : Determines K t (ctuple [csym g, v]))
    (fresh : fo scopes site index ∉ storeSupport K) :
    Solvable (K ++ [(tuple [sym f, tuple [sym g, foD scopes site index]], tuple [sym f, t])]) ∧
      KeepsPrincipal K [(tuple [sym f, tuple [sym g, foD scopes site index]], tuple [sym f, t])] := by
  have freshD : fo scopes site index ∉ StoreSupport.support (incl v) := by
    rw [support_inclM]
    exact Set.notMem_empty _
  refine ⟨?_, fun θ principal => ?_⟩
  · obtain ⟨X, target, σ, solved⟩ := solvable_bind_fresh fresh freshD determined.1
    exact ⟨X, target, σ, (models_match_iff σ determined).mpr solved⟩
  · obtain principal' := principal_bind_fresh principal fresh freshD
    refine ⟨_, (models_match_iff _ determined).mpr principal'.1, fun target σ solved => ?_⟩
    exact principal'.2 target σ ((models_match_iff σ determined).mp solved)

/-- `(f Z)` and `(f t)` clash when the store determines `t` as `(S v)`. -/
theorem dead_Z_S {K : List (Constraint mkeys [] ())} {f : String} {t : MData} {v : MClosed}
    (determined : Determines K t (ctuple [csym "S", v])) :
    ¬ Solvable (K ++ [(tuple [sym f, sym "Z"], tuple [sym f, t])]) := by
  rintro ⟨X, target, σ, solved⟩
  have same : tupleAt [instantiate σ (sym f), instantiate σ (sym "Z")] = tupleAt [instantiate σ (sym f), instantiate σ t] :=
    ((models_append σ _ _).mp solved).2 _ (List.mem_singleton_self _)
  have inner := (tuple2_inj same).2
  rw [determined.2 target σ ((models_append σ _ _).mp solved).1] at inner
  change (Term.op (Sum.inl (MOp.sym "Z")) .nil : Term (signature MSig target) [] ()) =
    Term.op (Sum.inl (MOp.tup 2)) _ at inner
  cases inner

/-- `(f (S x))` and `(f t)` clash when the store determines `t` as `Z`. -/
theorem dead_S_Z {K : List (Constraint mkeys [] ())} {f : String} {x t : MData}
    (determined : Determines K t (csym "Z")) :
    ¬ Solvable (K ++ [(tuple [sym f, tuple [sym "S", x]], tuple [sym f, t])]) := by
  rintro ⟨X, target, σ, solved⟩
  have same : tupleAt [instantiate σ (sym f), instantiate σ (tuple [sym "S", x])] =
      tupleAt [instantiate σ (sym f), instantiate σ t] :=
    ((models_append σ _ _).mp solved).2 _ (List.mem_singleton_self _)
  have inner := (tuple2_inj same).2
  rw [determined.2 target σ ((models_append σ _ _).mp solved).1] at inner
  change Term.op (Sum.inl (MOp.tup 2)) _ = (Term.op (Sum.inl (MOp.sym "Z")) .nil : Term (signature MSig target) [] ())
    at inner
  cases inner

/-- A store determining `t` as `v` determines `(f t)` as `(f v)`. -/
theorem determines_under {K : List (Constraint mkeys [] ())} {f : String} {t : MData} {v : MClosed}
    (determined : Determines K t v) : Determines K (tuple [sym f, t]) (ctuple [csym f, v]) := by
  refine ⟨determined.1, fun target σ solved => ?_⟩
  show tupleAt [instantiate σ (sym f), instantiate σ t] = _
  rw [determined.2 target σ solved]
  rfl

/-- The pattern variable `$n` of `down`. -/
def nP : MData := foD [] [20] 0

/-- `(= (down Z) (superpose))`. -/
def downZE : Equation mkeys [] () MTy := ⟨[400], tuple [sym "down", sym "Z"], bagBody []⟩

/-- `(= (down (S $n)) (superpose $n (down $n)))`. -/
def downSE : Equation mkeys [] () MTy :=
  ⟨[401], tuple [sym "down", tuple [sym "S", nP]], .choice (.ret nP) (.apply (tuple [sym "down", nP]))⟩

/-- The selector program with `(color)` defined as `body`, and the two equations of `down`. -/
def downPat (body : Comp mkeys [] () MTy) : Program mkeys [] () MTy :=
  ⟨[colorAt body, shareE, freshE, valueE, downZE, downSE], fun t => .apply t⟩

/-- What `(down (S^k Z))` yields: `S^(k-1) Z`, ..., `Z`. -/
def downVals : ℕ → List MClosed
  | 0 => []
  | k + 1 => nat k :: downVals k

def downRank : ℕ → ℕ
  | 0 => 1
  | k + 1 => downRank k + 3

/-- No equation of the selector matches a call of `down`. -/
theorem down_selector_dead (body : Comp mkeys [] () MTy) (t : MData) :
    ∀ e' ∈ [colorAt body, shareE, freshE, valueE], ∀ (n : ℕ) (K : List (Constraint mkeys [] ())),
      ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, tuple [sym "down", t])]) := by
  intro e' member n K
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · show ¬ Solvable (K ++ [(tuple [sym "color"], tuple [sym "down", t])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Share", foD [n] [101] 0], tuple [sym "down", t])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Fresh", foD [n] [102] 0], tuple [sym "down", t])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Value", foD [n] [103] 0], tuple [sym "down", t])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

/-- The names of `(f t)` against a closed head are those of `t`. -/
theorem support_head_closed {a t : MData} (closedA : StoreSupport.support a = ∅) (f : String) {y : Name mkeys}
    (member : y ∈ storeSupport [(a, tuple [sym f, t])]) : y ∈ StoreSupport.support t := by
  rw [storeSupport_singleton, closedA, Set.empty_union, support_tuple] at member
  obtain ⟨u, mem, hy⟩ := member
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · rw [support_sym] at hy
    exact absurd hy (Set.notMem_empty _)
  · exact hy
  · simp at mem

/-- **A recursive definition yields with scopes, by induction on its argument**: in the selector program
with the equations of `down`, a call `(down t)`, with `t` determined as `S^k Z` and its names below the
floor, yields `S^(k-1) Z`, ..., `Z`. -/
theorem down_scopedYields (body : Comp mkeys [] () MTy) : ∀ (k : ℕ) (t : MData) (lo : ℕ),
    AtBelow {[20]} lo (StoreSupport.support t) →
    ScopedYieldsFrom (Q := downPat body) (supply := supply) (fun K => Determines K t (nat k)) {[20]} {[20]}
      (.apply (tuple [sym "down", t])) (downVals k) (downRank k) lo
  | 0, t, lo, tBelow => by
      have closedZ : StoreSupport.support (tuple [sym "down", sym "Z"]) = (∅ : Set (Name mkeys)) := by
        rw [support_tuple]
        ext x
        constructor
        · rintro ⟨u, mem, hu⟩
          simp only [List.mem_cons] at mem
          rcases mem with rfl | rfl | mem
          · rw [support_sym] at hu
            exact hu
          · rw [support_sym] at hu
            exact hu
          · simp at mem
        · intro h
          exact absurd h (Set.notMem_empty _)
      refine scopedYields_callGeneral (Q := downPat body) (supply := supply) (Post := fun _ _ => True)
        (before := [colorAt body, shareE, freshE, valueE]) (after := [downSE]) (e := downZE) rfl
        (fun n K det _ _ => (keeps_closed_det (v := ctuple [csym "down", csym "Z"]) (fun _ _ => rfl)
          (determines_under det)).1)
        (fun n K det _ => (keeps_closed_det (v := ctuple [csym "down", csym "Z"]) (fun _ _ => rfl)
          (determines_under det)).2)
        (fun n above y hy => by
          have ht := support_head_closed closedZ "down" hy
          exact ⟨(tBelow y ht).1, fun i hi => by have := (tBelow y ht).2 i hi; omega⟩)
        (fun e' member n K det => by
          rcases List.mem_append.mp member with inSel | inDown
          · exact down_selector_dead body t e' inSel n K
          · rw [List.mem_singleton] at inDown
            subst inDown
            exact dead_S_Z (x := foD [n] [20] 0) det)
        (fun _ _ _ _ => trivial) fun n _ => ?_
      show ScopedYieldsFrom _ _ _ ((bagBody []).inst (copyAt mkeys n)) _ _ _
      rw [bagBody_inst]
      exact fail_scopedYields _ _ _ (n + 1)
  | k + 1, t, lo, tBelow => by
      refine (scopedYields_callGeneral (Q := downPat body) (supply := supply)
        (Post := fun n K => Determines K (foD [n] [20] 0) (nat k))
        (before := [colorAt body, shareE, freshE, valueE, downZE]) (after := []) (e := downSE)
        (R := 1 + downRank k + 1) rfl
        (fun n K det _ lower => (keeps_match (f := "down") (g := "S") (scopes := [n]) (site := [20]) (index := 0)
          (v := nat k) det fun h => absurd (lower (fo [n] [20] 0) h rfl n (by simp)) (lt_irrefl n)).1)
        (fun n K det lower => (keeps_match (f := "down") (g := "S") (scopes := [n]) (site := [20]) (index := 0)
          (v := nat k) det fun h => absurd (lower (fo [n] [20] 0) h rfl n (by simp)) (lt_irrefl n)).2)
        (fun n above y hy => ?_) (fun e' member n K det => ?_)
        (fun n K det live => ⟨live, fun target σ solved =>
          ((models_match_iff (f := "down") (g := "S") (x := foD [n] [20] 0) (v := nat k) σ det).mp solved)
            (foD [n] [20] 0, incl (nat k)) (List.mem_append_right _ (List.mem_singleton_self _)) |>.trans
            (Rigid.instantiate_include σ (nat k))⟩)
        fun n _ => ?_).rank_mono (by simp only [downRank]; omega)
      · rw [storeSupport_singleton] at hy
        rcases hy with hy | hy
        · change y ∈ StoreSupport.support (tuple [sym "down", tuple [sym "S", foD [n] [20] 0]]) at hy
          rw [support_tuple] at hy
          obtain ⟨u, mem, hu⟩ := hy
          simp only [List.mem_cons] at mem
          rcases mem with rfl | rfl | mem
          · rw [support_sym] at hu
            exact absurd hu (Set.notMem_empty _)
          · rw [support_tuple] at hu
            obtain ⟨u', mem', hu'⟩ := hu
            simp only [List.mem_cons] at mem'
            rcases mem' with rfl | rfl | mem'
            · rw [support_sym] at hu'
              exact absurd hu' (Set.notMem_empty _)
            · rw [support_foD, Set.mem_singleton_iff] at hu'
              subst hu'
              exact ⟨rfl, fun i hi => by simp at hi; omega⟩
            · simp at mem'
          · simp at mem
        · rw [support_tuple] at hy
          obtain ⟨u, mem, hu⟩ := hy
          simp only [List.mem_cons] at mem
          rcases mem with rfl | rfl | mem
          · rw [support_sym] at hu
            exact absurd hu (Set.notMem_empty _)
          · exact ⟨(tBelow y hu).1, fun i hi => by have := (tBelow y hu).2 i hi; omega⟩
          · simp at mem
      · rcases List.mem_append.mp member with inSel | inZ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at inSel
          rcases inSel with rfl | rfl | rfl | rfl | rfl
          · exact down_selector_dead body t _ (by simp) n K
          · exact down_selector_dead body t _ (by simp) n K
          · exact down_selector_dead body t _ (by simp) n K
          · exact down_selector_dead body t _ (by simp) n K
          · exact dead_Z_S det
        · simp at inZ
      · show ScopedYieldsFrom _ _ _ (.choice (.ret (foD [n] [20] 0)) (.apply (tuple [sym "down", foD [n] [20] 0]))) _ _ _
        have xBelow : AtBelow {[20]} (n + 1) (StoreSupport.support (foD [n] [20] 0)) := by
          intro y hy
          rw [support_foD, Set.mem_singleton_iff] at hy
          subst hy
          exact ⟨rfl, fun i hi => by simp at hi; omega⟩
        exact scopedYields_choice (vals₁ := [nat k]) (vals₂ := downVals k)
          (ret_scopedYields (Q := downPat body) (supply := supply) {[20]} xBelow (nat k))
          (down_scopedYields body k (foD [n] [20] 0) (n + 1) xBelow)

theorem down_dead_use (n : ℕ) (K : List (Constraint mkeys [] ())) (m : String) (e : Equation mkeys [] () MTy)
    (member : e ∈ [downZE, downSE]) : ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, useOf (sym m))]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · show ¬ Solvable (K ++ [(tuple [sym "down", sym "Z"], tuple [sym "use", sym m, color])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "down", tuple [sym "S", foD [n] [20] 0]], tuple [sym "use", sym m, color])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

theorem down_dead_color (n : ℕ) (K : List (Constraint mkeys [] ())) (e : Equation mkeys [] () MTy)
    (member : e ∈ [downZE, downSE]) : ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e.lhs, color)]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · show ¬ Solvable (K ++ [(tuple [sym "down", sym "Z"], tuple [sym "color"])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "down", tuple [sym "S", foD [n] [20] 0]], tuple [sym "color"])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

/-- **The program with `down` carries the selector.** -/
theorem downSelector (body : Comp mkeys [] () MTy) : SelectorProgram (downPat body) body where
  reflect := fun _ => rfl
  shareSplit := ⟨[colorAt body], [freshE, valueE, downZE, downSE], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] (colorAt body)) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] freshE) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] valueE) (by simp)
    · exact down_dead_use n [] "Share" downZE (by simp)
    · exact down_dead_use n [] "Share" downSE (by simp)⟩
  freshSplit := ⟨[colorAt body, shareE], [valueE, downZE, downSE], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] (colorAt body)) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] shareE) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] valueE) (by simp)
    · exact down_dead_use n [] "Fresh" downZE (by simp)
    · exact down_dead_use n [] "Fresh" downSE (by simp)⟩
  valueSplit := ⟨[colorAt body, shareE, freshE], [downZE, downSE], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact deadValueCall body n (cb n [] (call "Value") [] [] (colorAt body)) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] shareE) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] freshE) (by simp)
    · exact down_dead_use n [] "Value" downZE (by simp)
    · exact down_dead_use n [] "Value" downSE (by simp)⟩
  colorSplit := ⟨[], [shareE, freshE, valueE, downZE, downSE], rfl, fun e member n K => by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact deadColorF_dead n K [] (cb n K color [] [] shareE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] freshE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] valueE) (by simp)
    · exact down_dead_color n K downZE (by simp)
    · exact down_dead_color n K downSE (by simp)⟩

/-- `(color)` defined as `(down (S^k Z))`. -/
def downOperand (k : ℕ) : Comp mkeys [] () MTy := .apply (tuple [sym "down", natD k])

theorem natD_copy (c : ℕ) : ∀ k, instantiate (copyAt mkeys c) (natD k) = natD k
  | 0 => rfl
  | k + 1 => by
      show tuple [sym "S", instantiate (copyAt mkeys c) (natD k)] = _
      rw [natD_copy c k]
      rfl

theorem downOperand_copy (k c : ℕ) : (downOperand k).inst (copyAt mkeys c) = downOperand k := by
  show Comp.apply (tuple [sym "down", instantiate (copyAt mkeys c) (natD k)]) = _
  rw [natD_copy]
  rfl

theorem downOperand_scopedYields (k c : ℕ) :
    ScopedYields (Q := downPat (downOperand k)) (supply := supply) {[20]} ((downOperand k).inst (copyAt mkeys c))
      (downVals k) (downRank k) (c + 1) := by
  rw [downOperand_copy]
  exact ScopedYieldsFrom.yields ((down_scopedYields (downOperand k) k (natD k) (c + 1)
    (by rw [support_natD]; intro x hx; exact absurd hx (Set.notMem_empty _))).weaken_live
    fun K _ live => ⟨live, fun target σ _ => instantiate_natD σ k⟩)

/-- **A recursive definition, under all three strategies**: in the selector program extended by
`(= (down Z) (superpose))` and `(= (down (S $n)) (superpose $n (down $n)))`, with `(color)` defined as
`(down (S^k Z))`, by need and by value every run answers exactly the diagonal of `S^(k-1) Z`, ..., `Z`,
and by name exactly their product. -/
theorem down_outcomes (k : ℕ) :
    SharedWorld.Outcomes D (downPat (downOperand k)) supply (start "Share") = {diagBag (downVals k)} ∧
      SharedWorld.Outcomes D (downPat (downOperand k)) supply (start "Value") = {diagBag (downVals k)} ∧
      SharedWorld.Outcomes D (downPat (downOperand k)) supply (start "Fresh") =
        {prodBag (downVals k) (downVals k)} :=
  strategies_scoped_in (S := {[20]})
    (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; simp [shareSites])
    (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; simp [valueSites])
    (by intro s hs; rw [Set.mem_singleton_iff.mp hs]; simp [freshSites])
    (downSelector (downOperand k)) fun c => downOperand_scopedYields k c

/-! ### Calls with two arguments -/

/-- **A head `(f x y)` against `(f a b)` is solved exactly when `x = a` and `y = b` are.** -/
theorem models_pair_head_iff {X : Type} {target : X → MetaArity MSig} (σ : Assignment (fam mkeys) target)
    (K : List (Constraint mkeys [] ())) (f : String) (x y a b : MData) :
    Models σ (K ++ [(tuple [sym f, x, y], tuple [sym f, a, b])]) ↔ Models σ (K ++ [(x, a)] ++ [(y, b)]) := by
  rw [models_append, models_append, models_append]
  constructor
  · rintro ⟨solved, h⟩
    have same : tupleAt [instantiate σ (sym f), instantiate σ x, instantiate σ y] =
        tupleAt [instantiate σ (sym f), instantiate σ a, instantiate σ b] := h _ (List.mem_singleton_self _)
    obtain ⟨-, hx, hy⟩ := tuple3_inj same
    refine ⟨⟨solved, fun c member => ?_⟩, fun c member => ?_⟩
    · rw [List.mem_singleton] at member
      subst member
      exact hx
    · rw [List.mem_singleton] at member
      subst member
      exact hy
  · rintro ⟨⟨solved, hx⟩, hy⟩
    refine ⟨solved, fun c member => ?_⟩
    rw [List.mem_singleton] at member
    subst member
    show tupleAt [instantiate σ (sym f), instantiate σ x, instantiate σ y] =
      tupleAt [instantiate σ (sym f), instantiate σ a, instantiate σ b]
    rw [hx _ (List.mem_singleton_self _), hy _ (List.mem_singleton_self _)]

/-- **A two-argument head binding two fresh names keeps principal solutions.** -/
theorem keeps_pair_head {K : List (Constraint mkeys [] ())} {f : String} {sx sitex sy sitey : List ℕ}
    {a b : MData} (live : Solvable K)
    (freshX : fo sx sitex 0 ∉ storeSupport K) (freshXa : fo sx sitex 0 ∉ StoreSupport.support a)
    (freshY : fo sy sitey 0 ∉ storeSupport K) (freshYb : fo sy sitey 0 ∉ StoreSupport.support b)
    (freshYa : fo sy sitey 0 ∉ StoreSupport.support a) (apart : fo sy sitey 0 ≠ fo sx sitex 0) :
    Solvable (K ++ [(tuple [sym f, foD sx sitex 0, foD sy sitey 0], tuple [sym f, a, b])]) ∧
      KeepsPrincipal K [(tuple [sym f, foD sx sitex 0, foD sy sitey 0], tuple [sym f, a, b])] := by
  have freshY' : fo sy sitey 0 ∉ storeSupport (K ++ [(foD sx sitex 0, a)]) := by
    rw [storeSupport_append, storeSupport_singleton, support_foD]
    rintro (h | h | h)
    · exact freshY h
    · exact apart (Set.mem_singleton_iff.mp h)
    · exact freshYa h
  refine ⟨?_, fun θ principal => ?_⟩
  · obtain ⟨X, target, σ, solved⟩ := solvable_bind_fresh freshY' freshYb (solvable_bind_fresh freshX freshXa live)
    exact ⟨X, target, σ, (models_pair_head_iff σ K f _ _ a b).mpr solved⟩
  · have principal' := principal_bind_fresh (principal_bind_fresh principal freshX freshXa) freshY' freshYb
    exact ⟨_, (models_pair_head_iff _ K f _ _ a b).mpr principal'.1, fun target σ solved =>
      principal'.2 target σ ((models_pair_head_iff σ K f _ _ a b).mp solved)⟩

/-- Three-element data with different head symbols clash. -/
theorem dead_of_head3 {K : List (Constraint mkeys [] ())} {f g : String} {x y u v : MData}
    (member : (tuple [sym f, x, y], tuple [sym g, u, v]) ∈ K) (different : f ≠ g) : ¬ Solvable K := by
  rintro ⟨X, target, σ, solved⟩
  have same : tupleAt [instantiate σ (sym f), instantiate σ x, instantiate σ y] =
      tupleAt [instantiate σ (sym g), instantiate σ u, instantiate σ v] := solved _ member
  have heads := (tuple3_inj same).1
  change (Term.op (Sum.inl (MOp.sym f)) .nil : Term (signature MSig target) [] ()) =
    Term.op (Sum.inl (MOp.sym g)) .nil at heads
  cases heads
  exact different rfl

/-- `(= (pair2 $x $y) (Pair $x $y))`. -/
def pair2Eq : Equation mkeys [] () MTy :=
  ⟨[500], tuple [sym "pair2", foD [] [21] 0, foD [] [22] 0],
    .ret (tuple [sym "Pair", foD [] [21] 0, foD [] [22] 0])⟩

/-- The selector program with `(color)` defined as `body`, and `(= (pair2 $x $y) (Pair $x $y))`. -/
def pair2Pat (body : Comp mkeys [] () MTy) : Program mkeys [] () MTy :=
  ⟨[colorAt body, shareE, freshE, valueE, pair2Eq], fun t => .apply t⟩

theorem pair2_dead_use (n : ℕ) (K : List (Constraint mkeys [] ())) (m : String) :
    ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) pair2Eq.lhs, useOf (sym m))]) := by
  show ¬ Solvable (K ++ [(tuple [sym "pair2", foD [n] [21] 0, foD [n] [22] 0], tuple [sym "use", sym m, color])])
  exact dead_of_head3 (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

theorem pair2_dead_color (n : ℕ) (K : List (Constraint mkeys [] ())) :
    ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) pair2Eq.lhs, color)]) := by
  show ¬ Solvable (K ++ [(tuple [sym "pair2", foD [n] [21] 0, foD [n] [22] 0], tuple [sym "color"])])
  exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)

/-- **The program with `pair2` carries the selector.** -/
theorem pair2Selector (body : Comp mkeys [] () MTy) : SelectorProgram (pair2Pat body) body where
  reflect := fun _ => rfl
  shareSplit := ⟨[colorAt body], [freshE, valueE, pair2Eq], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] (colorAt body)) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] freshE) (by simp)
    · exact deadShareCallIn (body := body) .written n (cb n [] (useOf (sym "Share")) [] [] valueE) (by simp)
    · exact pair2_dead_use n [] "Share"⟩
  freshSplit := ⟨[colorAt body, shareE], [valueE, pair2Eq], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] (colorAt body)) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] shareE) (by simp)
    · exact deadFreshCallIn (body := body) .written n (cb n [] (useOf (sym "Fresh")) [] [] valueE) (by simp)
    · exact pair2_dead_use n [] "Fresh"⟩
  valueSplit := ⟨[colorAt body, shareE, freshE], [pair2Eq], rfl, fun e member n => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadValueCall body n (cb n [] (call "Value") [] [] (colorAt body)) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] shareE) (by simp)
    · exact deadValueCall body n (cb n [] (call "Value") [] [] freshE) (by simp)
    · exact pair2_dead_use n [] "Value"⟩
  colorSplit := ⟨[], [shareE, freshE, valueE, pair2Eq], rfl, fun e member n K => by
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact deadColorF_dead n K [] (cb n K color [] [] shareE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] freshE) (by simp)
    · exact deadColorF_dead n K [] (cb n K color [] [] valueE) (by simp)
    · exact pair2_dead_color n K⟩

/-- No selector equation matches a call `(pair2 a b)`. -/
theorem pair2_others (a b : MData) (body : Comp mkeys [] () MTy) :
    ∀ e' ∈ [colorAt body, shareE, freshE, valueE] ++ [], ∀ (n : ℕ) (K : List (Constraint mkeys [] ())),
      ¬ Solvable (K ++ [(instantiate (copyAt mkeys n) e'.lhs, tuple [sym "pair2", a, b])]) := by
  intro e' member n K
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · show ¬ Solvable (K ++ [(tuple [sym "color"], tuple [sym "pair2", a, b])])
    exact dead_of_length (List.mem_append_right _ (List.mem_singleton_self _)) (by simp)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Share", foD [n] [101] 0], tuple [sym "pair2", a, b])])
    exact dead_of_head3 (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Fresh", foD [n] [102] 0], tuple [sym "pair2", a, b])])
    exact dead_of_head3 (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)
  · show ¬ Solvable (K ++ [(tuple [sym "use", sym "Value", foD [n] [103] 0], tuple [sym "pair2", a, b])])
    exact dead_of_head3 (List.mem_append_right _ (List.mem_singleton_self _)) (by decide)

/-- `(color)` defined as `(let $z (superpose vs) (let $w (superpose ws) (pair2 $z $w)))`. -/
def pair2Operand (vs ws : List MClosed) : Comp mkeys [] () MTy :=
  .let_ [13] zP (bagBody vs) (.let_ [14] wP (bagBody ws) (.apply (tuple [sym "pair2", zP, wP])))

theorem pair2Operand_copy (vs ws : List MClosed) (c : ℕ) :
    (pair2Operand vs ws).inst (copyAt mkeys c) =
      .let_ [13] (zAt c) (bagBody vs) (.let_ [14] (wAt c) (bagBody ws) (.apply (tuple [sym "pair2", zAt c, wAt c]))) := by
  show Comp.let_ [13] (instantiate (copyAt mkeys c) zP) ((bagBody vs).inst (copyAt mkeys c))
    (Comp.let_ [14] (instantiate (copyAt mkeys c) wP) ((bagBody ws).inst (copyAt mkeys c))
      ((Comp.apply (tuple [sym "pair2", zP, wP])).inst (copyAt mkeys c))) = _
  rw [bagBody_inst, bagBody_inst]
  rfl

theorem pair2Body_open (ws : List MClosed) (c n : ℕ) :
    (Comp.let_ [14] (wAt c) (bagBody ws) (.apply (tuple [sym "pair2", zAt c, wAt c]))).inst (openAt mkeys [13] n) =
      .let_ [14] (wAt c) (bagBody ws) (.apply (tuple [sym "pair2", foD [n, c] [13] 0, wAt c])) := by
  show Comp.let_ [14] (instantiate (openAt mkeys [13] n) (wAt c)) ((bagBody ws).inst (openAt mkeys [13] n))
    ((Comp.apply (tuple [sym "pair2", zAt c, wAt c])).inst (openAt mkeys [13] n)) = _
  rw [bagBody_inst]
  rfl

theorem pair2Call_open (c n m : ℕ) :
    (Comp.apply (tuple [sym "pair2", foD [n, c] [13] 0, wAt c]) : Comp mkeys [] () MTy).inst (openAt mkeys [14] m) =
      .apply (tuple [sym "pair2", foD [n, c] [13] 0, foD [m, c] [14] 0]) := rfl

theorem pair2Body_copy (m : ℕ) :
    pair2Eq.rhs.inst (copyAt mkeys m) = .ret (tuple [sym "Pair", foD [m] [21] 0, foD [m] [22] 0]) := rfl

/-- **An operand calling a two-argument definition on two bound names yields its pairs with scopes**,
by the closures under let and under calls in general: the head `(pair2 $x $y)` binds two fresh names to the
call's arguments, which the store determines. -/
theorem pair2Operand_scopedYields (vs ws : List MClosed) (c : ℕ) :
    ScopedYields (Q := pair2Pat (pair2Operand vs ws)) (supply := supply) {[13], [14], [21], [22]}
      ((pair2Operand vs ws).inst (copyAt mkeys c)) (twoValues vs ws)
      (2 * vs.length + (2 * ws.length + (1 + 1) + 3) + 3) (c + 1) := by
  rw [pair2Operand_copy]
  have closed := scopedYields_let (Q := pair2Pat (pair2Operand vs ws)) (supply := supply) (Pre := fun _ => True)
    (Sci := ∅) (Sco := ∅) (Sk := ∅ ∪ {[14]} ∪ {[21], [22]}) (So := ∅ ∪ {[14]} ∪ {[13], [14], [21], [22]})
    (s := [13]) (sc := [c]) (c := bagBody vs)
    (k := .let_ [14] (wAt c) (bagBody ws) (.apply (tuple [sym "pair2", zAt c, wAt c]))) (vals₁ := vs)
    (vals₂ := fun g₁ => ws.flatMap fun g₂ => [ctuple [csym "Pair", g₁, g₂]]) (Rc := 2 * vs.length)
    (Rk := 2 * ws.length + (1 + 1) + 3) (lo := c + 1) (fun _ _ _ _ => trivial) (by intro i hi; simp at hi; omega)
    (bag_scopedYieldsFrom _ ∅ ∅ vs (c + 1))
    fun g₁ _ n hn => by
      rw [pair2Body_open]
      exact scopedYields_let (Q := pair2Pat (pair2Operand vs ws)) (supply := supply)
        (Pre := fun K => True ∧ Determines K (foD (n :: [c]) [13] 0) g₁) (Sci := ∅) (Sco := ∅)
        (Sk := {[21], [22]}) (So := {[13], [14], [21], [22]}) (s := [14]) (sc := [c]) (lo := n + 1)
        (fun _ _ pre live => ⟨trivial, Determines.extend pre.2 live⟩) (by intro i hi; simp at hi; omega)
        (bag_scopedYieldsFrom _ ∅ ∅ ws (n + 1))
        fun g₂ _ m hm => by
          rw [pair2Call_open]
          have apartXY : fo [0] [22] 0 ≠ fo [0] [21] 0 := by simp [fo]
          refine scopedYields_callGeneral (Q := pair2Pat (pair2Operand vs ws)) (supply := supply)
            (Pre := fun K => (True ∧ Determines K (foD (n :: [c]) [13] 0) g₁) ∧
              Determines K (foD (m :: [c]) [14] 0) g₂)
            (Post := fun p K => Determines K (foD [p] [21] 0) g₁ ∧ Determines K (foD [p] [22] 0) g₂)
            (Sk := {[21], [22]}) (Sout := {[13], [14], [21], [22]})
            (before := [colorAt (pair2Operand vs ws), shareE, freshE, valueE]) (after := []) (e := pair2Eq)
            (vals := [ctuple [csym "Pair", g₁, g₂]]) (R := 1) (lo := m + 1) rfl ?_ ?_ ?_
            (fun e' member p K _ => pair2_others _ _ _ e' member p K) ?_ fun p _ => ?_
          · intro p K _ live lower
            exact (keeps_pair_head (f := "pair2") (sx := [p]) (sitex := [21]) (sy := [p]) (sitey := [22])
              (a := foD [n, c] [13] 0) (b := foD [m, c] [14] 0) live
              (fun h => absurd (lower _ h (Or.inl rfl) p (by simp)) (lt_irrefl p))
              (by rw [support_foD, Set.mem_singleton_iff]; simp [fo])
              (fun h => absurd (lower _ h (Or.inr rfl) p (by simp)) (lt_irrefl p))
              (by rw [support_foD, Set.mem_singleton_iff]; simp [fo])
              (by rw [support_foD, Set.mem_singleton_iff]; simp [fo]) (by simp [fo])).1
          · intro p K _ lower θ principal
            exact (keeps_pair_head (f := "pair2") (sx := [p]) (sitex := [21]) (sy := [p]) (sitey := [22])
              (a := foD [n, c] [13] 0) (b := foD [m, c] [14] 0) ⟨_, _, θ, principal.1⟩
              (fun h => absurd (lower _ h (Or.inl rfl) p (by simp)) (lt_irrefl p))
              (by rw [support_foD, Set.mem_singleton_iff]; simp [fo])
              (fun h => absurd (lower _ h (Or.inr rfl) p (by simp)) (lt_irrefl p))
              (by rw [support_foD, Set.mem_singleton_iff]; simp [fo])
              (by rw [support_foD, Set.mem_singleton_iff]; simp [fo]) (by simp [fo])).2 θ principal
          · intro p above y hy
            rw [storeSupport_singleton] at hy
            rcases hy with hy | hy
            · change y ∈ StoreSupport.support (tuple [sym "pair2", foD [p] [21] 0, foD [p] [22] 0]) at hy
              rw [support_tuple] at hy
              obtain ⟨u, mem, hu⟩ := hy
              simp only [List.mem_cons] at mem
              rcases mem with rfl | rfl | rfl | mem
              · rw [support_sym] at hu
                exact absurd hu (Set.notMem_empty _)
              · rw [support_foD, Set.mem_singleton_iff] at hu
                subst hu
                exact ⟨by simp, fun i hi => by simp at hi; omega⟩
              · rw [support_foD, Set.mem_singleton_iff] at hu
                subst hu
                exact ⟨by simp, fun i hi => by simp at hi; omega⟩
              · simp at mem
            · rw [support_tuple] at hy
              obtain ⟨u, mem, hu⟩ := hy
              simp only [List.mem_cons] at mem
              rcases mem with rfl | rfl | rfl | mem
              · rw [support_sym] at hu
                exact absurd hu (Set.notMem_empty _)
              · rw [support_foD, Set.mem_singleton_iff] at hu
                subst hu
                exact ⟨by simp, fun i hi => by simp at hi; omega⟩
              · rw [support_foD, Set.mem_singleton_iff] at hu
                subst hu
                exact ⟨by simp, fun i hi => by simp at hi; omega⟩
              · simp at mem
          · intro p K pre live
            have parts : ∀ {X : Type} (target : X → MetaArity MSig) (σ : Assignment (fam mkeys) target),
                Models σ (K ++ [(instantiate (copyAt mkeys p) pair2Eq.lhs,
                  tuple [sym "pair2", foD [n, c] [13] 0, foD [m, c] [14] 0])]) →
                (Models σ K ∧ Models σ [(foD [p] [21] 0, foD [n, c] [13] 0)]) ∧
                  Models σ [(foD [p] [22] 0, foD [m, c] [14] 0)] := by
              intro X target σ solved
              have split := (models_pair_head_iff σ K "pair2" (foD [p] [21] 0) (foD [p] [22] 0)
                (foD [n, c] [13] 0) (foD [m, c] [14] 0)).mp solved
              rw [models_append, models_append] at split
              exact split
            refine ⟨⟨live, fun target σ solved => ?_⟩, ⟨live, fun target σ solved => ?_⟩⟩
            · have split := parts target σ solved
              exact (split.1.2 _ (List.mem_singleton_self _)).trans (pre.1.2.2 target σ split.1.1)
            · have split := parts target σ solved
              exact (split.2 _ (List.mem_singleton_self _)).trans (pre.2.2 target σ split.1.1)
          · rw [pair2Body_copy]
            exact (ret_scopedYields (Q := pair2Pat (pair2Operand vs ws)) (supply := supply) {[21], [22]}
              (t := tuple [sym "Pair", foD [p] [21] 0, foD [p] [22] 0])
              (by
                intro x hx
                rw [support_tuple] at hx
                obtain ⟨t, member, hx⟩ := hx
                simp only [List.mem_cons] at member
                rcases member with rfl | rfl | rfl | member
                · rw [support_sym] at hx
                  exact absurd hx (Set.notMem_empty _)
                · rw [support_foD, Set.mem_singleton_iff] at hx
                  subst hx
                  exact ⟨by simp, fun i hi => by simp at hi; omega⟩
                · rw [support_foD, Set.mem_singleton_iff] at hx
                  subst hx
                  exact ⟨by simp, fun i hi => by simp at hi; omega⟩
                · simp at member)
              (ctuple [csym "Pair", g₁, g₂])).weaken fun _ post => determines_pair post.1 post.2
  have sitesIn : (∅ ∪ {[13]} ∪ (∅ ∪ {[14]} ∪ {[21], [22]}) : Set (List ℕ)) = {[13], [14], [21], [22]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or]
  have sitesOut : (∅ ∪ {[13]} ∪ (∅ ∪ {[14]} ∪ {[13], [14], [21], [22]}) : Set (List ℕ)) =
      {[13], [14], [21], [22]} := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or]
    tauto
  rw [sitesIn, sitesOut] at closed
  exact closed.yields

/-- **A call with two arguments, under all three strategies**: in the selector program extended by
`(= (pair2 $x $y) (Pair $x $y))`, with `(color)` defined as
`(let $z (superpose vs) (let $w (superpose ws) (pair2 $z $w)))`, by need and by value every run answers
exactly the diagonal of its values `(Pair g₁ g₂)`, and by name exactly their product. -/
theorem pair2Call_outcomes (vs ws : List MClosed) :
    SharedWorld.Outcomes D (pair2Pat (pair2Operand vs ws)) supply (start "Share") =
        {diagBag (twoValues vs ws)} ∧
      SharedWorld.Outcomes D (pair2Pat (pair2Operand vs ws)) supply (start "Value") =
        {diagBag (twoValues vs ws)} ∧
      SharedWorld.Outcomes D (pair2Pat (pair2Operand vs ws)) supply (start "Fresh") =
        {prodBag (twoValues vs ws) (twoValues vs ws)} :=
  strategies_scoped_in (S := {[13], [14], [21], [22]})
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [shareSites])
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [valueSites])
    (by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [freshSites])
    (pair2Selector (pair2Operand vs ws)) fun c => pair2Operand_scopedYields vs ws c

end Calls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleComposition
