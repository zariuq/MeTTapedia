module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.PositionSystems

/-!
# A shared counter correlates alternatives: counts are predicted, answers are not

Two alternatives each allocate a handle, and each answers its own:

```
(superpose (new $a (A $a)) (new $b (B $b)))
```

The supply is injective (`supply n = n`), so a handle is the value of the shared handle counter when
the `new` moves.

* **The answers depend on the schedule** (`schedule_A_first`, `schedule_B_first`, `schedules_differ`).
  If the first alternative allocates first, the run answers `{(A 0), (B 1)}`; if the second does,
  `{(A 1), (B 0)}`. Which alternative receives which handle is a correlation between the alternatives,
  fixed by the schedule and not by either alternative alone.
* **So no prediction system exists for the answers** (`no_answer_prediction`): a prediction system
  would make the outcome set a single bag.
* **The count of allocations is predicted exactly** (`handles_counted`): every quiescent run has made
  two allocations. The count is a sum over alternatives in a commutative monoid, each `new` adding one,
  so a prediction system exists for it (`countSystem`).

This is the boundary of `PositionSystems`: observations that are sums over alternatives are exact on
every interleaving; observations that correlate alternatives through shared state are not. Names
opened at scopes do not cross it, because readings never show a scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleCorrelation

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Elaboration Toolkit PositionSystems

abbrev D : Discipline MSig [] () := ⟨MTy, fun _ _ => True⟩

def program : Program mkeys [] () MTy := ⟨[], fun t => .apply t⟩

/-- An injective supply: handle `n` is the number `n`. -/
def supply : ℕ → MClosed := fun n => cnum n

abbrev sp : MClosed → Multiset (Row mkeys [] ()) := fun _ => 0

def xa : MData := mvar [8] 0
def xb : MData := mvar [9] 0

def altA : Comp mkeys [] () MTy := .new [8] xa (.ret (tuple [sym "A", xa]))
def altB : Comp mkeys [] () MTy := .new [9] xb (.ret (tuple [sym "B", xb]))

/-- `(superpose (new $a (A $a)) (new $b (B $b)))`. -/
def query : Comp mkeys [] () MTy := .choice altA altB

def start : Config mkeys [] () MTy := Config.initial sp query

/-- The handle names, opened at scope `n`, and the stores binding them to handle `h`. -/
def xaAt (n : ℕ) : MData := foD [n] [8] 0
def xbAt (n : ℕ) : MData := foD [n] [9] 0

def Ka (n h : ℕ) : List (Constraint mkeys [] ()) := [] ++ [(xaAt n, Rigid.includeTerm (fam mkeys) (cnum h))]
def Kb (n h : ℕ) : List (Constraint mkeys [] ()) := [] ++ [(xbAt n, Rigid.includeTerm (fam mkeys) (cnum h))]

/-- A solution reading every handle name as the handle `h`. -/
def closeHandle (h : ℕ) : Assignment (fam mkeys) noNames := fun x =>
  Rigid.includeTerm noNames (match x with
    | ⟨_, ⟨_, _, ([], ())⟩⟩ => cnum h
    | ⟨_, ⟨_, _, (_, _)⟩⟩ => rename (Γ := []) (fun _ impossible => nomatch impossible) (csym "a"))

theorem Ka_live (n h : ℕ) : Solvable (Ka n h) :=
  ⟨Empty, noNames, closeHandle h, fun e member => by
    simp only [Ka, List.nil_append, List.mem_singleton] at member
    subst member
    show instantiate _ (foD [n] [8] 0) = instantiate _ (Rigid.includeTerm (fam mkeys) (cnum h))
    rw [instantiate_foD, Rigid.instantiate_include]
    rfl⟩

theorem Kb_live (n h : ℕ) : Solvable (Kb n h) :=
  ⟨Empty, noNames, closeHandle h, fun e member => by
    simp only [Kb, List.nil_append, List.mem_singleton] at member
    subst member
    show instantiate _ (foD [n] [9] 0) = instantiate _ (Rigid.includeTerm (fam mkeys) (cnum h))
    rw [instantiate_foD, Rigid.instantiate_include]
    rfl⟩

/-- What each alternative answers: its tag and its handle. -/
def tagged (tag : String) (h : ℕ) : Set MClosed := {ctuple [csym tag, cnum h]}

theorem Ka_determines (n h : ℕ) : Determines (Ka n h) (tuple [sym "A", xaAt n]) (ctuple [csym "A", cnum h]) := by
  refine ⟨Ka_live n h, fun target σ solved => ?_⟩
  have handle := solved (xaAt n, Rigid.includeTerm (fam mkeys) (cnum h)) (by simp [Ka])
  rw [Rigid.instantiate_include] at handle
  show tupleAt [symAt "A", instantiate σ (xaAt n)] = _
  rw [handle]
  rfl

theorem Kb_determines (n h : ℕ) : Determines (Kb n h) (tuple [sym "B", xbAt n]) (ctuple [csym "B", cnum h]) := by
  refine ⟨Kb_live n h, fun target σ solved => ?_⟩
  have handle := solved (xbAt n, Rigid.includeTerm (fam mkeys) (cnum h)) (by simp [Kb])
  rw [Rigid.instantiate_include] at handle
  show tupleAt [symAt "B", instantiate σ (xbAt n)] = _
  rw [handle]
  rfl

/-! ## Two schedules, two bags -/

def branchA0 : Branch mkeys [] () MTy := ⟨[], .eval altA, [], []⟩
def branchB0 : Branch mkeys [] () MTy := ⟨[], .eval altB, [], []⟩
def branchA1 (n h : ℕ) : Branch mkeys [] () MTy := ⟨Ka n h, .eval (.ret (tuple [sym "A", xaAt n])), [], []⟩
def branchB1 (n h : ℕ) : Branch mkeys [] () MTy := ⟨Kb n h, .eval (.ret (tuple [sym "B", xbAt n])), [], []⟩
def branchA2 (n h : ℕ) : Branch mkeys [] () MTy := ⟨Ka n h, .value (tuple [sym "A", xaAt n]), [], []⟩
def branchB2 (n h : ℕ) : Branch mkeys [] () MTy := ⟨Kb n h, .value (tuple [sym "B", xbAt n]), [], []⟩

theorem answers_final (a b : ℕ) (w : World mkeys [] ()) (na nb : ℕ) :
    Config.answers (D := D) (⟨w, {branchA2 na a, branchB2 nb b}⟩ : Config mkeys [] () MTy) =
      {tagged "A" a, tagged "B" b} := by
  change Config.answers (D := D) (⟨w, branchA2 na a ::ₘ {branchB2 nb b}⟩ : Config mkeys [] () MTy) = _
  rw [answers_cons_finished (D := D) ⟨rfl, _, rfl⟩ (Ka_live na a), answers_singleton ⟨rfl, _, rfl⟩ (Kb_live nb b),
    answer_of_determines rfl (Ka_determines na a), answer_of_determines rfl (Kb_determines nb b)]
  rfl

theorem final_quiescent (a b : ℕ) (w : World mkeys [] ()) (na nb : ℕ) :
    Config.Quiescent (D := D) program supply (⟨w, {branchA2 na a, branchB2 nb b}⟩ : Config mkeys [] () MTy) :=
  Config.quiescent_of_finished fun c member _ => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at member
    rcases member with rfl | rfl <;> exact ⟨rfl, _, rfl⟩

/-- **The first alternative allocates first**: the run answers `{(A 0), (B 1)}`. -/
theorem schedule_A_first : {tagged "A" 0, tagged "B" 1} ∈ SharedWorld.Outcomes D program supply start := by
  refine ⟨⟨⟨2, 2, sp⟩, {branchA2 0 0, branchB2 1 1}⟩, ?_, final_quiescent 0 1 _ 0 1, answers_final 0 1 _ 0 1⟩
  refine Relation.ReflTransGen.head (Step.of_eq (b := ⟨[], .eval query, [], []⟩) (rest := 0) rfl rfl live_nil
    (.choice _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq (b := branchA0) (rest := {branchB0}) rfl rfl live_nil
    (.new _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq (b := branchB0) (rest := {branchA1 0 0})
    (Multiset.pair_comm _ _) rfl live_nil (.new _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq (b := branchA1 0 0) (rest := {branchB1 1 1})
    (Multiset.pair_comm _ _) rfl (Ka_live 0 0) (.ret _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.single (Step.of_eq (b := branchB1 1 1) (rest := {branchA2 0 0})
    (Multiset.pair_comm _ _) ?_ (Kb_live 1 1) (.ret _ _ _ _ _))
  exact Multiset.pair_comm _ _

/-- **The second alternative allocates first**: the run answers `{(A 1), (B 0)}`. -/
theorem schedule_B_first : {tagged "A" 1, tagged "B" 0} ∈ SharedWorld.Outcomes D program supply start := by
  refine ⟨⟨⟨2, 2, sp⟩, {branchA2 1 1, branchB2 0 0}⟩, ?_, final_quiescent 1 0 _ 1 0, answers_final 1 0 _ 1 0⟩
  refine Relation.ReflTransGen.head (Step.of_eq (b := ⟨[], .eval query, [], []⟩) (rest := 0) rfl rfl live_nil
    (.choice _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq (b := branchB0) (rest := {branchA0})
    (Multiset.pair_comm _ _) rfl live_nil (.new _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq (b := branchA0) (rest := {branchB1 0 0})
    (Multiset.pair_comm _ _) rfl live_nil (.new _ _ _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.head (Step.of_eq (b := branchA1 1 1) (rest := {branchB1 0 0})
    rfl rfl (Ka_live 1 1) (.ret _ _ _ _ _)) ?_
  refine Relation.ReflTransGen.single (Step.of_eq (b := branchB1 0 0) (rest := {branchA2 1 1})
    (Multiset.pair_comm _ _) ?_ (Kb_live 0 0) (.ret _ _ _ _ _))
  exact Multiset.pair_comm _ _

theorem tagged_injective {s t : String} {h k : ℕ} (same : tagged s h = tagged t k) : s = t ∧ h = k := by
  have terms := Set.singleton_eq_singleton_iff.mp same
  simp only [ctuple, csym, cnum, ctupleArgs, List.length] at terms
  injection terms with _ _ _ args
  injection args with _ _ _ _ tagSame rest
  injection rest with _ _ _ _ handleSame _
  injection tagSame with _ _ tagOp _
  injection tagOp with tags
  injection handleSame with _ _ handleOp _
  injection handleOp with handles
  exact ⟨tags, by exact_mod_cast handles⟩

/-- The two schedules give different bags. -/
theorem schedules_differ :
    ({tagged "A" 0, tagged "B" 1} : Multiset (Set MClosed)) ≠ {tagged "A" 1, tagged "B" 0} := by
  intro same
  have member : tagged "A" 0 ∈ ({tagged "A" 1, tagged "B" 0} : Multiset (Set MClosed)) :=
    same ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at member
  rcases member with h | h
  · exact absurd (tagged_injective h).2 (by decide)
  · exact absurd (tagged_injective h).1 (by decide)

/-- **No prediction system exists for the answers**: its outcome set would be one bag. -/
theorem no_answer_prediction :
    ¬ ∃ (sys : PredictionSystem D program supply (answers (D := D))) (G : Multiset (Set MClosed)),
      sys.Predicts G start := by
  rintro ⟨sys, G, inv⟩
  have outcomes := sys.answer_outcomes inv
  have first : ({tagged "A" 0, tagged "B" 1} : Multiset (Set MClosed)) = G := by
    have := schedule_A_first
    rw [outcomes] at this
    exact this
  have second : ({tagged "A" 1, tagged "B" 0} : Multiset (Set MClosed)) = G := by
    have := schedule_B_first
    rw [outcomes] at this
    exact this
  exact schedules_differ (first.trans second.symm)

/-! ## The count of allocations is predicted -/

/-- The number of handles allocated, read from the shared world. -/
def handleCount : Observation D ℕ := ⟨fun w => w.handles, fun _ => 0⟩

/-- The positions, predicting the allocations still to come. -/
inductive CountPos : Branch mkeys [] () MTy → ℕ → ℕ → Prop
  | root : CountPos ⟨[], .eval query, [], []⟩ 2 3
  | a0 : CountPos branchA0 1 2
  | b0 : CountPos branchB0 1 2
  | a1 (n h : ℕ) : CountPos (branchA1 n h) 0 1
  | b1 (n h : ℕ) : CountPos (branchB1 n h) 0 1
  | a2 (n h : ℕ) : CountPos (branchA2 n h) 0 0
  | b2 (n h : ℕ) : CountPos (branchB2 n h) 0 0

section Inversion

variable {w w' : World mkeys [] ()} {K : List (Constraint mkeys [] ())} {fs : List (Frame mkeys [] () MTy)}
  {ps : List (MData × Comp mkeys [] () MTy)} {bs : Multiset (Branch mkeys [] () MTy)}

theorem new_inv {s : List ℕ} {x : MData} {k : Comp mkeys [] () MTy}
    (moved : Move D program supply w ⟨K, .eval (.new s x k), fs, ps⟩ w' bs) :
    w' = ⟨w.scope + 1, w.handles + 1, w.spaces⟩ ∧
      bs = {⟨K ++ [(instantiate (openAt mkeys s w.scope) x, Rigid.includeTerm (fam mkeys) (supply w.handles))],
        .eval (k.inst (openAt mkeys s w.scope)), fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem ret_inv' {t : MData} (moved : Move D program supply w ⟨K, .eval (.ret t), fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .value t, fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem choice_inv' {c d : Comp mkeys [] () MTy}
    (moved : Move D program supply w ⟨K, .eval (.choice c d), fs, ps⟩ w' bs) :
    w' = w ∧ bs = {⟨K, .eval c, fs, ps⟩, ⟨K, .eval d, fs, ps⟩} := by
  cases moved; exact ⟨rfl, rfl⟩

theorem finished_inv' {t : MData} (moved : Move D program supply w ⟨K, .value t, [], ps⟩ w' bs) : False := by
  cases moved

end Inversion

/-- **The allocations are predicted on every interleaving.** -/
def countSystem : PredictionSystem D program supply handleCount where
  Pos := CountPos
  live := fun pos => by
    cases pos with
    | root | a0 | b0 => exact live_nil
    | a1 n h | a2 n h => exact Ka_live n h
    | b1 n h | b2 n h => exact Kb_live n h
  move := fun {b p r w w' bs} pos moved => by
    cases pos with
    | root =>
        obtain ⟨rfl, rfl⟩ := choice_inv' moved
        exact ⟨_, 0, _, _, (add_zero _).symm, Futures.pair .a0 .b0, rfl, by simp, by simp⟩
    | a0 =>
        obtain ⟨rfl, rfl⟩ := new_inv moved
        exact ⟨_, 0, _, _, (add_zero _).symm, Futures.single (.a1 w.scope w.handles), rfl, by simp, by simp⟩
    | b0 =>
        obtain ⟨rfl, rfl⟩ := new_inv moved
        exact ⟨_, 0, _, _, (add_zero _).symm, Futures.single (.b1 w.scope w.handles), rfl, by simp, by simp⟩
    | a1 n h =>
        obtain ⟨rfl, rfl⟩ := ret_inv' moved
        exact ⟨_, 0, _, _, (add_zero _).symm, Futures.single (.a2 n h), rfl, by simp, by simp⟩
    | b1 n h =>
        obtain ⟨rfl, rfl⟩ := ret_inv' moved
        exact ⟨_, 0, _, _, (add_zero _).symm, Futures.single (.b2 n h), rfl, by simp, by simp⟩
    | a2 n h => exact (finished_inv' moved).elim
    | b2 n h => exact (finished_inv' moved).elim
  progress := fun pos unfinished w => by
    cases pos with
    | root => exact ⟨_, _, .choice _ _ _ _ _ _⟩
    | a0 | b0 => exact ⟨_, _, .new _ _ _ _ _ _ _⟩
    | a1 _ _ | b1 _ _ => exact ⟨_, _, .ret _ _ _ _ _⟩
    | a2 _ _ | b2 _ _ => exact (unfinished ⟨rfl, _, rfl⟩).elim
  answer := fun pos finished => by
    obtain ⟨frames, t, focus⟩ := finished
    cases pos <;> first | rfl | simp_all [branchA0, branchB0]

/-- **Every quiescent run has made exactly two allocations**, whichever alternative allocates first. -/
theorem handles_counted : Observed D program supply handleCount start = {2} := by
  have predicted := countSystem.predicts_initial (spaces := sp) CountPos.root
  exact countSystem.outcomes predicted

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleCorrelation
