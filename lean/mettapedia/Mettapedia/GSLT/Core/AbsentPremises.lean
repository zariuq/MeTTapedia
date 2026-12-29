module

public import Mettapedia.GSLT.Core.InferenceAssumptions
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Fintype.Order

/-!
# Premises that say that a judgment has no derivation

An inference can ask that a judgment has no answer: `not J(a)`. What such inferences mean is not clear at once, because
what has no derivation depends on what has one (`TheoryWithNot`).

**A meaning** is a set of judgments that is exactly what the inferences derive when `not` is read as "does not hold"
(`TheoryWithNot.Meaning`). If no way goes through `not` without end (`Layered`), there is exactly one
(`Layered.existsUnique_meaning`). Whether this is so can be seen from numbers (`layered_of_level`) or from the names of
the judgments: no name leads back to itself through `not` (`layered_of_names`).

**What a search finds.** It may use `not J(a)` when the search for `J(a)` has come to its end without an answer. That it
has ended is a finite thing if finitely much was asked: each inference for something that was asked asks one of these
judgments again, or something stands after `not` in it that has been found (`Lacks`). What is found in this way holds in
every meaning, and what has ended without an answer holds in none (`Found.holds`, `Lacks.lacks`). If no way goes through
`not` without end, everything can be decided so (`Layered.decided`).

**With a circle** `p` if not `p` has no meaning, and a search neither finds `p` nor comes to an end
(`Controls.liar_has_none`, `Controls.liar_not_found`, `Controls.liar_not_lacking`). And `p` if not `q`, `q` if not `p`
has two (`Controls.either_has_two`). A circle that does not go through `not` does no harm
(`Controls.circle_before_not`). The names can have a circle where the judgments have none: `w (n + 1)` if not `w n` has
one meaning (`Controls.everyOther_layered`), and the test of the names refuses it.

**Conditions with a judgment of their own.** A rewrite or an equation can ask a condition, `not J(a)` or that two terms
are equal or different, through a new judgment whose only inference has this premise. It is the same as to write the
condition where it is asked (`WithTests.meaning_byName`).

**An assumption.** If `not J(a)` is a judgment of its own, it is an assumption of the inferences without `not`, once it
is given what holds (`Negations.given_theory`). So all that is known of inferences with assumptions can be used.

**Maps.** To carry the inferences is not enough. An answer that rests on `not J(a)` is lost if the image of `J(a)` has a
derivation at the other end (`Controls.lost_answer`). A map of the inferences carries what holds exactly when it carries
the judgments `not J(a)` that hold (`Negations.carries_iff`). This is so where nothing is added to the inferences for
the judgments after `not` and for what they ask, apart from judgments that ask something new again, for instance about
new constants (`Layered.same_inside`, `Negations.lacking_carried`).

**Names and their instances.** Below a binder a premise is asked for a new name. What holds for one new name holds for
every other, also after `not` (`Layered.exchanged`). But it need not hold for a term in the place of the name: each name
goes and the leaf does not (`Controls.name_goes_leaf_does_not`). The same is true of a test that two terms differ. So
a step below a binder that rests on such a premise is a step for the name, and not for all instances of the body. The
statements about binders fall into two kinds.

* Those that say what is derived below a binder speak of the name. They stay right as they are.
* Those that use one open derivation at its instances ask each test again. The derivation keeps its tests as
  assumptions, and it can be used at the instances at which they hold (`Negations.holds_where_tests_hold`). To discharge
  a test once for all instances it has to hold at all of them, as an inequality of two terms without variables does.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT

universe u v

/-- **Inferences with `not`.** An inference has a conclusion, judgments that have to hold, and judgments of which none
may have a derivation. `not J(a)` speaks of all answers of `J` at `a`, so the last are a set and not a list. -/
structure TheoryWithNot where
  Judgment : Type u
  rule : Judgment → List Judgment → Set Judgment → Prop

namespace TheoryWithNot

variable (T : TheoryWithNot.{u})

/-- The inferences without `not` that remain when it is given what holds: those with nothing that holds after `not`. -/
def given (holds : Set T.Judgment) : InferenceTheory.{u} where
  Judgment := T.Judgment
  rule x ps := ∃ absent, T.rule x ps absent ∧ ∀ y ∈ absent, y ∉ holds

/-- **A meaning of the inferences**: what holds is exactly what they derive when `not` is read as "does not hold". -/
def Meaning (holds : Set T.Judgment) : Prop := ∀ x, x ∈ holds ↔ (T.given holds).Holds x

/-- The judgment `x` asks `y`: an inference for `x` has `y` among the judgments that have to hold. -/
def Asks (x y : T.Judgment) : Prop := ∃ ps absent, T.rule x ps absent ∧ y ∈ ps

/-- To decide `x` one has to know that `y` has no derivation: `y` stands after `not` in an inference for something to
which `x` leads. -/
def Below (y x : T.Judgment) : Prop :=
  ∃ z ps absent, Relation.ReflTransGen T.Asks x z ∧ T.rule z ps absent ∧ y ∈ absent

/-- **No way goes through `not` without end.** In particular no judgment leads back to itself through `not`. -/
def Layered : Prop := WellFounded T.Below

variable {T}

/-- Layers with numbers, or with any other order in which nothing goes down for ever: a premise does not lie above its
conclusion, and what stands after `not` lies below it. -/
theorem layered_of_level {α : Type v} [Preorder α] [WellFoundedLT α] (level : T.Judgment → α)
    (falls : ∀ {x ps absent}, T.rule x ps absent →
      (∀ y ∈ ps, level y ≤ level x) ∧ ∀ y ∈ absent, level y < level x) : T.Layered := by
  have reach : ∀ {x z}, Relation.ReflTransGen T.Asks x z → level z ≤ level x := by
    intro x z path
    induction path with
    | refl => exact le_refl _
    | tail _ step ih =>
      obtain ⟨_, _, rule, inside⟩ := step
      exact ((falls rule).1 _ inside).trans ih
  refine Subrelation.wf (r := InvImage (· < ·) level) ?_ (InvImage.wf level wellFounded_lt)
  rintro y x ⟨z, _, _, path, rule, inside⟩
  exact ((falls rule).2 y inside).trans_le (reach path)

/-- What is derived for `x` depends only on what is below `x`. -/
theorem given_below {holds others : Set T.Judgment} {x : T.Judgment}
    (same : ∀ y, T.Below y x → (y ∈ holds ↔ y ∈ others)) (derived : (T.given holds).Holds x) :
    (T.given others).Holds x := by
  have all : ∀ {z}, (T.given holds).Holds z → Relation.ReflTransGen T.Asks x z → (T.given others).Holds z := by
    intro z derived
    induction derived with
    | hyp none => exact fun _ => none.elim
    | infer rule _ earlier =>
      intro path
      obtain ⟨absent, rule, lacking⟩ := rule
      exact .infer ⟨absent, rule, fun y inside there =>
          lacking y inside ((same y ⟨_, _, _, path, rule, inside⟩).mpr there)⟩
        fun y inside => earlier y inside (path.tail ⟨_, _, rule, inside⟩)
  exact all derived .refl

/-- **There is at most one meaning** if no way goes through `not` without end. -/
theorem Layered.unique (layered : T.Layered) {holds others : Set T.Judgment} (one : T.Meaning holds)
    (other : T.Meaning others) : holds = others := by
  ext x
  induction x using layered.induction with
  | _ x earlier =>
    rw [one x, other x]
    exact ⟨given_below earlier, given_below fun y below => (earlier y below).symm⟩

/-- **And there is one.** Each judgment is decided when all below it is. -/
theorem Layered.exists_meaning (layered : T.Layered) : ∃ holds, T.Meaning holds := by
  let decided : T.Judgment → Prop :=
    layered.fix fun x earlier => (T.given {y | ∃ below : T.Below y x, earlier y below}).Holds x
  have step : ∀ x, decided x ↔ (T.given {y | T.Below y x ∧ decided y}).Holds x := by
    intro x
    have unfolded : decided x = (T.given {y | ∃ _ : T.Below y x, decided y}).Holds x := layered.fix_eq _ x
    have same : {y | ∃ _ : T.Below y x, decided y} = {y | T.Below y x ∧ decided y} := by
      ext y
      exact exists_prop
    exact Iff.of_eq (unfolded.trans (congrArg (fun holds => (T.given holds).Holds x) same))
  refine ⟨{x | decided x}, fun x => (step x).trans ?_⟩
  exact ⟨given_below fun y below => and_iff_right below, given_below fun y below => (and_iff_right below).symm⟩

theorem Layered.existsUnique_meaning (layered : T.Layered) : ∃! holds, T.Meaning holds := by
  obtain ⟨holds, meaning⟩ := layered.exists_meaning
  exact ⟨holds, meaning, fun _ other => layered.unique other meaning⟩

/-! ## What a search finds -/

variable (T)

mutual
  /-- **What can be found**: an inference concludes it, what has to hold has been found, and of what stands after `not`
  it is known that it has no derivation. -/
  inductive Found : T.Judgment → Prop where
    | infer {x : T.Judgment} {ps : List T.Judgment} {absent : Set T.Judgment} : T.rule x ps absent →
        (∀ y ∈ ps, Found y) → (∀ y ∈ absent, Lacks y) → Found x

  /-- **What is known to have no derivation**: a search for it has come to its end. All that has been asked is the set
  `asked`. Each inference for one of its judgments has a premise that is one of them again, or something stands after
  `not` in it that has been found (`met`). So nothing in the set can be the first to be derived. -/
  inductive Lacks : T.Judgment → Prop where
    | ended {x : T.Judgment} (asked : Set T.Judgment)
        (met : T.Judgment → List T.Judgment → Set T.Judgment → T.Judgment) : x ∈ asked →
        (∀ y ps absent, y ∈ asked → T.rule y ps absent → (∀ z ∈ ps, z ∉ asked) → met y ps absent ∈ absent) →
        (∀ y ps absent, y ∈ asked → T.rule y ps absent → (∀ z ∈ ps, z ∉ asked) → Found (met y ps absent)) → Lacks x
end

variable {T}

/-- A search has ended when each inference for what was asked fails in one of the two ways. -/
theorem Lacks.of_ended {x : T.Judgment} (asked : Set T.Judgment) (inside : x ∈ asked)
    (fails : ∀ y ∈ asked, ∀ ps absent, T.rule y ps absent → (∃ z ∈ ps, z ∈ asked) ∨ ∃ z ∈ absent, T.Found z) :
    T.Lacks x := by
  classical
  have found : ∀ y ps absent, y ∈ asked → T.rule y ps absent → (∀ z ∈ ps, z ∉ asked) → ∃ z ∈ absent, T.Found z :=
    fun y ps absent there rule none => (fails y there ps absent rule).resolve_left fun ⟨z, mem, again⟩ =>
    none z mem again
  refine .ended asked (fun y ps absent => if h : ∃ z ∈ absent, T.Found z then h.choose else y) inside
    (fun y ps absent there rule none => ?_) fun y ps absent there rule none => ?_
  · have h := found y ps absent there rule none
    simp only [h, dite_true]
    exact h.choose_spec.1
  · have h := found y ps absent there rule none
    simp only [h, dite_true]
    exact h.choose_spec.2

mutual
  /-- **A search is right about every meaning.** What it finds holds, -/
  theorem Found.holds {holds : Set T.Judgment} (meaning : T.Meaning holds) : ∀ {x : T.Judgment}, T.Found x → x ∈ holds
    | x, .infer (absent := absent) rule premises lacking =>
        (meaning x).mpr (.infer ⟨absent, rule, fun y inside => (lacking y inside).lacks meaning⟩
          fun y inside => (meaning y).mp ((premises y inside).holds meaning))

  /-- and where it ends without an answer, nothing holds. -/
  theorem Lacks.lacks {holds : Set T.Judgment} (meaning : T.Meaning holds) : ∀ {x : T.Judgment}, T.Lacks x → x ∉ holds
    | _, .ended asked met inside among found => fun there => by
        have none : ∀ {y}, (T.given holds).Holds y → y ∉ asked := by
          intro y derived
          induction derived with
          | hyp none => exact none.elim
          | infer rule _ earlier =>
            obtain ⟨absent, rule, lacking⟩ := rule
            exact fun y' => lacking _ (among _ _ _ y' rule earlier) ((found _ _ _ y' rule earlier).holds meaning)
        exact none ((meaning _).mp there) inside
end

/-- **If no way goes through `not` without end, a search can decide everything**: it finds what holds, and for all else
it can come to an end. -/
theorem Layered.decided (layered : T.Layered) {holds : Set T.Judgment} (meaning : T.Meaning holds) (x : T.Judgment) :
    (x ∈ holds → T.Found x) ∧ (x ∉ holds → T.Lacks x) := by
  induction x using layered.induction with
  | _ x earlier =>
    have reached : ∀ {z}, (T.given holds).Holds z → Relation.ReflTransGen T.Asks x z → T.Found z := by
      intro z derived
      induction derived with
      | hyp none => exact fun _ => none.elim
      | infer rule _ before =>
        intro path
        obtain ⟨absent, rule, lacking⟩ := rule
        exact .infer rule (fun y inside => before y inside (path.tail ⟨_, _, rule, inside⟩))
          fun y inside => (earlier y ⟨_, _, _, path, rule, inside⟩).2 (lacking y inside)
    refine ⟨fun there => reached ((meaning x).mp there) .refl, fun absent => ?_⟩
    refine .of_ended {z | Relation.ReflTransGen T.Asks x z ∧ z ∉ holds} ⟨.refl, absent⟩ ?_
    rintro y ⟨path, no⟩ ps not rule
    by_cases again : ∃ z ∈ ps, z ∉ holds
    · obtain ⟨z, inside, no⟩ := again
      exact .inl ⟨z, inside, path.tail ⟨_, _, rule, inside⟩, no⟩
    · push Not at again
      by_cases met : ∃ z ∈ not, z ∈ holds
      · obtain ⟨z, inside, there⟩ := met
        exact .inr ⟨z, inside, (earlier z ⟨_, _, _, path, rule, inside⟩).1 there⟩
      · push Not at met
        exact absurd ((meaning y).mpr (.infer ⟨not, rule, met⟩ fun z inside => (meaning z).mp (again z inside))) no

theorem Layered.found_iff (layered : T.Layered) {holds : Set T.Judgment} (meaning : T.Meaning holds) {x : T.Judgment} :
    T.Found x ↔ x ∈ holds := ⟨Found.holds meaning, (layered.decided meaning x).1⟩

theorem Layered.lacks_iff (layered : T.Layered) {holds : Set T.Judgment} (meaning : T.Meaning holds) {x : T.Judgment} :
    T.Lacks x ↔ x ∉ holds := ⟨Lacks.lacks meaning, (layered.decided meaning x).2⟩

/-- So what can be found is the meaning, and of everything it is known whether it holds. -/
theorem Layered.meaning_found (layered : T.Layered) : T.Meaning {x | T.Found x} := by
  obtain ⟨holds, meaning⟩ := layered.exists_meaning
  have same : {x | T.Found x} = holds := Set.ext fun _ => layered.found_iff meaning
  rwa [same]

theorem Layered.found_or_lacks (layered : T.Layered) (x : T.Judgment) : T.Found x ∨ T.Lacks x := by
  obtain ⟨holds, meaning⟩ := layered.exists_meaning
  by_cases there : x ∈ holds
  · exact .inl ((layered.decided meaning x).1 there)
  · exact .inr ((layered.decided meaning x).2 there)

/-! ## A judgment that only asks -/

/-- The last inference of a derivation. -/
theorem last_inference {holds : Set T.Judgment} {x : (T.given holds).Judgment} (derived : (T.given holds).Holds x) :
    ∃ ps absent, T.rule x ps absent ∧ (∀ y ∈ ps, (T.given holds).Holds y) ∧ ∀ y ∈ absent, y ∉ holds := by
  induction derived with
  | hyp none => exact none.elim
  | infer rule premises _ =>
    obtain ⟨absent, rule, lacking⟩ := rule
    exact ⟨_, absent, rule, premises, lacking⟩

/-- **What holds is what an inference gives**: its premises hold, and nothing that stands after `not` does. -/
theorem Meaning.iff_rule {holds : Set T.Judgment} (meaning : T.Meaning holds) {x : T.Judgment} :
    x ∈ holds ↔ ∃ ps absent, T.rule x ps absent ∧ (∀ y ∈ ps, y ∈ holds) ∧ ∀ y ∈ absent, y ∉ holds := by
  constructor
  · intro there
    obtain ⟨ps, absent, rule, premises, lacking⟩ := last_inference ((meaning x).mp there)
    exact ⟨ps, absent, rule, fun y inside => (meaning y).mpr (premises y inside), lacking⟩
  · rintro ⟨ps, absent, rule, premises, lacking⟩
    exact (meaning x).mpr (.infer ⟨absent, rule, lacking⟩ fun y inside => (meaning y).mp (premises y inside))

/-- **A judgment with one inference says what the premises of this inference say.** So a condition can be asked by a
judgment of its own: `not J(a)` by a judgment whose only inference has this premise, and the same for two terms that are
equal or different. -/
theorem Meaning.iff_only {holds : Set T.Judgment} (meaning : T.Meaning holds) {x : T.Judgment} {ps : List T.Judgment}
    {absent : Set T.Judgment} (only : ∀ qs others, T.rule x qs others ↔ qs = ps ∧ others = absent) :
    x ∈ holds ↔ (∀ y ∈ ps, y ∈ holds) ∧ ∀ y ∈ absent, y ∉ holds := by
  rw [meaning.iff_rule]
  constructor
  · rintro ⟨qs, others, rule, premises, lacking⟩
    obtain ⟨rfl, rfl⟩ := (only qs others).mp rule
    exact ⟨premises, lacking⟩
  · rintro ⟨premises, lacking⟩
    exact ⟨ps, absent, (only _ _).mpr ⟨rfl, rfl⟩, premises, lacking⟩

/-! ### Conditions that are asked by judgments of their own -/

/-- Inferences with conditions. A condition is a test with premises and with judgments after `not`;
`rule x ps ns absent` has the premises `ps`, asks the tests `ns`, and has `absent` after `not`. -/
structure WithTests where
  Judgment : Type u
  Test : Type u
  rule : Judgment → List Judgment → List Test → Set Judgment → Prop
  premises : Test → List Judgment
  absent : Test → Set Judgment

namespace WithTests

variable (W : WithTests.{u})

/-- The conditions are written out where they are asked. -/
def inPlace : TheoryWithNot.{u} where
  Judgment := W.Judgment
  rule x qs others := ∃ ps ns absent, W.rule x ps ns absent ∧ qs = ps ++ ns.flatMap W.premises ∧
    others = absent ∪ {y | ∃ n ∈ ns, y ∈ W.absent n}

/-- Each condition is a judgment of its own, with one inference. -/
def byName : TheoryWithNot.{u} where
  Judgment := W.Judgment ⊕ W.Test
  rule
    | .inl x, qs, others => ∃ ps ns absent, W.rule x ps ns absent ∧ qs = ps.map .inl ++ ns.map .inr ∧
        others = .inl '' absent
    | .inr n, qs, others => qs = (W.premises n).map .inl ∧ others = .inl '' W.absent n

variable {W}

/-- Given the same, both derive the same, and a judgment for a condition says what the condition says. -/
theorem holds_byName {holds : Set W.Judgment} {named : Set (W.Judgment ⊕ W.Test)}
    (same : ∀ x, .inl x ∈ named ↔ x ∈ holds) :
    (∀ x, (W.byName.given named).Holds (.inl x) ↔ (W.inPlace.given holds).Holds x) ∧
      ∀ n, (W.byName.given named).Holds (.inr n) ↔
        (∀ y ∈ W.premises n, (W.inPlace.given holds).Holds y) ∧ ∀ y ∈ W.absent n, y ∉ holds := by
  have down : ∀ {z : (W.byName.given named).Judgment}, (W.byName.given named).Holds z →
      Sum.rec (motive := fun _ => Prop) (fun x => (W.inPlace.given holds).Holds x)
        (fun n => (∀ y ∈ W.premises n, (W.inPlace.given holds).Holds y) ∧ ∀ y ∈ W.absent n, y ∉ holds) z := by
    intro z derived
    induction derived with
    | hyp none => exact none.elim
    | @infer z qs rule _ earlier =>
      obtain ⟨others, rule, lacking⟩ := rule
      cases z with
      | inl x =>
        obtain ⟨ps, ns, absent, rule, rfl, rfl⟩ := rule
        have tests : ∀ n ∈ ns, (∀ y ∈ W.premises n, (W.inPlace.given holds).Holds y) ∧ ∀ y ∈ W.absent n, y ∉ holds :=
          fun n asked => earlier (.inr n) (List.mem_append_right _ (List.mem_map_of_mem asked))
        refine .infer ⟨_, ⟨ps, ns, absent, rule, rfl, rfl⟩, ?_⟩ fun y asked => ?_
        · rintro y (inside | ⟨n, asked, inside⟩)
          · exact fun there => lacking _ ⟨y, inside, rfl⟩ ((same y).mpr there)
          · exact (tests n asked).2 y inside
        · rcases List.mem_append.mp asked with asked | asked
          · exact earlier (.inl y) (List.mem_append_left _ (List.mem_map_of_mem asked))
          · obtain ⟨n, inside, asked⟩ := List.mem_flatMap.mp asked
            exact (tests n inside).1 y asked
      | inr n =>
        obtain ⟨rfl, rfl⟩ := rule
        exact ⟨fun y asked => earlier (.inl y) (List.mem_map_of_mem asked),
          fun y inside there => lacking _ ⟨y, inside, rfl⟩ ((same y).mpr there)⟩
  have test : ∀ n, (∀ y ∈ W.premises n, (W.byName.given named).Holds (.inl y)) → (∀ y ∈ W.absent n, y ∉ holds) →
      (W.byName.given named).Holds (.inr n) := by
    intro n premises lacking
    refine .infer ⟨_, ⟨rfl, rfl⟩, ?_⟩ fun z asked => ?_
    · rintro _ ⟨y, inside, rfl⟩ there
      exact lacking y inside ((same y).mp there)
    · obtain ⟨y, member, rfl⟩ := List.mem_map.mp asked
      exact premises y member
  have up : ∀ {x : (W.inPlace.given holds).Judgment}, (W.inPlace.given holds).Holds x →
      (W.byName.given named).Holds (.inl x) := by
    intro x derived
    induction derived with
    | hyp none => exact none.elim
    | infer rule _ earlier =>
      obtain ⟨_, ⟨ps, ns, absent, rule, rfl, rfl⟩, lacking⟩ := rule
      refine .infer ⟨_, ⟨ps, ns, absent, rule, rfl, rfl⟩, ?_⟩ fun z asked => ?_
      · rintro _ ⟨y, inside, rfl⟩ there
        exact lacking y (.inl inside) ((same y).mp there)
      · rcases List.mem_append.mp asked with asked | asked
        · obtain ⟨y, member, rfl⟩ := List.mem_map.mp asked
          exact earlier y (List.mem_append_left _ member)
        · obtain ⟨n, member, rfl⟩ := List.mem_map.mp asked
          exact test n (fun y inside => earlier y (List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, member, inside⟩)))
            fun y inside => lacking y (.inr ⟨n, member, inside⟩)
  exact ⟨fun x => ⟨down, up⟩, fun n => ⟨down, fun ⟨premises, lacking⟩ =>
    test n (fun y asked => up (premises y asked)) lacking⟩⟩

/-- **It is the same whether a condition is written where it is asked or asked by a judgment of its own**: the judgments
that hold are the same, and the judgment for a condition holds exactly when the condition does. -/
theorem meaning_byName {holds : Set W.Judgment} : W.inPlace.Meaning holds ↔
    W.byName.Meaning {z | Sum.rec (motive := fun _ => Prop) (· ∈ holds)
      (fun n => (∀ y ∈ W.premises n, y ∈ holds) ∧ ∀ y ∈ W.absent n, y ∉ holds) z} := by
  have both := holds_byName (W := W) (holds := holds) (named := {z | Sum.rec (motive := fun _ => Prop) (· ∈ holds)
    (fun n => (∀ y ∈ W.premises n, y ∈ holds) ∧ ∀ y ∈ W.absent n, y ∉ holds) z}) fun _ => Iff.rfl
  constructor
  · rintro meaning (x | n)
    · exact (meaning x).trans (both.1 x).symm
    · refine Iff.trans ?_ (both.2 n).symm
      exact and_congr_left fun _ => forall₂_congr fun y _ => meaning y
  · intro meaning x
    exact (meaning (.inl x)).trans (both.1 x)

end WithTests

/-! ## Reading the layers off the names -/

/-- **No circle through `not` among the names.** `asks` and `asksNot` say which names the inferences for a name use,
before and after `not`. If no name leads back to itself through `not`, and there are finitely many names, then no way
goes through `not` without end. -/
theorem layered_of_names {Name : Type v} [Finite Name] (name : T.Judgment → Name) (asks asksNot : Name → Name → Prop)
    (written : ∀ {x ps absent}, T.rule x ps absent →
      (∀ y ∈ ps, asks (name x) (name y)) ∧ ∀ y ∈ absent, asksNot (name x) (name y))
    (noCircle : ∀ a b, asksNot a b → ¬ Relation.ReflTransGen (fun a b => asks a b ∨ asksNot a b) b a) : T.Layered := by
  let falls : Name → Name → Prop := fun b a => ∃ c, Relation.ReflTransGen asks a c ∧ asksNot c b
  have leads : ∀ {a b}, Relation.ReflTransGen asks a b →
      Relation.ReflTransGen (fun a b => asks a b ∨ asksNot a b) a b :=
    fun path => Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ path
  have down : ∀ {b a}, Relation.TransGen falls b a →
      ∃ c d, Relation.ReflTransGen (fun a b => asks a b ∨ asksNot a b) a c ∧ asksNot c d ∧
        Relation.ReflTransGen (fun a b => asks a b ∨ asksNot a b) d b := by
    intro b a path
    induction path with
    | single step =>
      obtain ⟨c, there, not⟩ := step
      exact ⟨c, _, leads there, not, .refl⟩
    | tail _ step ih =>
      obtain ⟨c, there, not⟩ := step
      obtain ⟨c', d, first, not', rest⟩ := ih
      exact ⟨c, _, leads there, not, (first.tail (.inr not')).trans rest⟩
  have irreflexive : Std.Irrefl (Relation.TransGen falls) := ⟨fun a path => by
    obtain ⟨c, d, first, not, rest⟩ := down path
    exact noCircle c d not (rest.trans first)⟩
  have transitive : IsTrans Name (Relation.TransGen falls) := ⟨fun _ _ _ one other => one.trans other⟩
  have ends : WellFounded falls := Subrelation.wf (fun step => Relation.TransGen.single step)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen falls))
  refine Subrelation.wf (r := InvImage falls name) ?_ (InvImage.wf name ends)
  rintro y x ⟨z, _, _, path, rule, inside⟩
  refine ⟨name z, ?_, (written rule).2 y inside⟩
  exact path.lift name fun _ _ ⟨_, _, rule, inside⟩ => (written rule).1 _ inside

/-! ## Judgments that only say `not` -/

/-- **Inferences without `not`, beside judgments `not J(a)`**: which judgments these `denials` are, and which
judgments `J(a, b)` are `denied` by each of them. So a condition after `not` is asked as every other premise is. -/
structure Negations (S : InferenceTheory.{u}) where
  denials : Set S.Judgment
  denied : S.Judgment → Set S.Judgment

namespace Negations

variable {S U : InferenceTheory.{u}} (N : Negations S) (M : Negations U) {holds : Set S.Judgment}
  {images : Set U.Judgment}

/-- Their inferences: those of `S`, and one for each judgment `not J(a)`. -/
def theory : TheoryWithNot.{u} where
  Judgment := S.Judgment
  rule x ps absent := S.rule x ps ∧ absent = ∅ ∨ (ps = [] ∧ x ∈ N.denials) ∧ absent = N.denied x

/-- The judgments `not J(a)` that can be used when it is given what holds. -/
def lacking (holds : Set S.Judgment) (x : S.Judgment) : Prop := x ∈ N.denials ∧ ∀ y ∈ N.denied x, y ∉ holds

private theorem given_rules (holds : Set S.Judgment) :
    (N.theory.given holds).rule = (S.adjoin (N.lacking holds)).rule := by
  refine funext fun x => funext fun ps => propext ⟨?_, ?_⟩
  · rintro ⟨_, ⟨rule, rfl⟩ | ⟨⟨rfl, denial⟩, rfl⟩, lacks⟩
    · exact .inl rule
    · exact .inr ⟨rfl, denial, lacks⟩
  · rintro (rule | ⟨rfl, denial, lacks⟩)
    · exact ⟨∅, .inl ⟨rule, rfl⟩, fun _ none => none.elim⟩
    · exact ⟨_, .inr ⟨⟨rfl, denial⟩, rfl⟩, lacks⟩

/-- **Given what holds, `not` is an assumption.** What remains are the inferences of `S`, and the judgments `not J(a)`
that can be used are assumed. -/
theorem given_theory (holds : Set S.Judgment) : N.theory.given holds = S.adjoin (N.lacking holds) :=
  congrArg (InferenceTheory.mk S.Judgment) (N.given_rules holds)

theorem meaning_iff : N.theory.Meaning holds ↔ ∀ x, x ∈ holds ↔ S.Derives (N.lacking holds) x := by
  have same : ∀ {one other : S.Judgment → List S.Judgment → Prop}, one = other → ∀ x : S.Judgment,
      (InferenceTheory.mk S.Judgment one).Holds x ↔ (InferenceTheory.mk S.Judgment other).Holds x := by
    rintro one _ rfl x
    exact Iff.rfl
  exact forall_congr' fun x => iff_congr Iff.rfl ((same (N.given_rules holds) x).trans (S.adjoin_iff _ x))

/-- **What a judgment `not J(a)` says**: it holds exactly when nothing that it denies does, if there is no other way to
derive it. It may be written in several ways, `alike`, and derived from each of them. Only such inferences are allowed
for it, and all these ways must deny the same. -/
theorem denial_iff (meaning : N.theory.Meaning holds) {x : S.Judgment} (denial : x ∈ N.denials)
    (alike : Set S.Judgment) (self : x ∈ alike)
    (only : ∀ {y ps}, y ∈ alike → S.rule y ps → ∃ z ∈ ps, z ∈ alike)
    (same : ∀ {y}, y ∈ alike → N.lacking holds y → N.lacking holds x) :
    x ∈ holds ↔ ∀ y ∈ N.denied x, y ∉ holds := by
  constructor
  · intro there
    have found : ∀ {y : S.Judgment}, S.Derives (N.lacking holds) y → y ∈ alike → N.lacking holds x := by
      intro y derived
      induction derived with
      | hyp lacks => exact fun inside => same inside lacks
      | infer rule _ earlier =>
        intro inside
        obtain ⟨z, asked, again⟩ := only inside rule
        exact earlier z asked again
    exact (found ((N.meaning_iff.mp meaning x).mp there) self).2
  · exact fun lacks => (N.meaning_iff.mp meaning x).mpr (.hyp ⟨denial, lacks⟩)

/-! ### Maps -/

/-- **A map of the inferences carries what holds exactly when it carries the judgments `not J(a)` that hold.** By
`denial_iff` this asks that nothing holds at the other end of what the image of `not J(a)` denies: the complement has to
be carried. -/
theorem carries_iff (f : S.Translation U) (meaning : N.theory.Meaning holds) (meaning' : M.theory.Meaning images) :
    (∀ x ∈ holds, f.map x ∈ images) ↔ ∀ x, N.lacking holds x → f.map x ∈ images := by
  constructor
  · exact fun carries x lacks => carries x ((N.meaning_iff.mp meaning x).mpr (.hyp lacks))
  · exact fun carries x there => (M.meaning_iff.mp meaning' _).mpr
      (f.derives (fun y lacks => (M.meaning_iff.mp meaning' _).mp (carries y lacks))
      ((N.meaning_iff.mp meaning x).mp there))

/-- **An open derivation can be used where its tests hold.** The judgment `x` is derived from the tests `known`. A
substitution is a map of the inferences. After it `x` holds if the tests do. -/
theorem holds_where_tests_hold (f : S.Translation U) (meaning' : M.theory.Meaning images) {known : List S.Judgment}
    {x : S.Judgment} (derived : S.Derives (· ∈ known) x) (still : ∀ y ∈ known, f.map y ∈ images) : f.map x ∈ images :=
  (M.meaning_iff.mp meaning' _).mpr
  (f.derives (fun y asked => (M.meaning_iff.mp meaning' _).mp (still y asked)) derived)

end Negations

/-! ### Where nothing is added -/

section Regions

variable {S : TheoryWithNot.{u}}

/-- **Nothing is added in a region.** For the judgments of the region both ends have the same inferences. There can be
judgments that are `new` at the other end, for instance those with new constants. They can stand after `not`, but an
inference for one of them asks something new again, and so does an inference that is added for an image. -/
structure SameInside (f : S.Judgment → T.Judgment) (region : Set S.Judgment) (new : Set T.Judgment) : Prop where
  closed : ∀ {x ps absent}, x ∈ region → S.rule x ps absent → (∀ y ∈ ps, y ∈ region) ∧ ∀ y ∈ absent, y ∈ region
  kept : ∀ {x ps absent}, x ∈ region → S.rule x ps absent →
    ∃ others, T.rule (f x) (ps.map f) others ∧ ∀ w ∈ others, w ∈ new ∨ ∃ y ∈ absent, w = f y
  added : ∀ {x qs others}, x ∈ region → T.rule (f x) qs others →
    (∃ w ∈ qs, w ∈ new) ∨ ∃ ps absent, S.rule x ps absent ∧ qs = ps.map f ∧ ∀ y ∈ absent, f y ∈ others
  news : ∀ {w qs others}, w ∈ new → T.rule w qs others → ∃ z ∈ qs, z ∈ new

/-- Nothing new holds. -/
theorem SameInside.new_lacks {f : S.Judgment → T.Judgment} {region : Set S.Judgment} {new : Set T.Judgment}
    (same : SameInside f region new) {images : Set T.Judgment} : ∀ {w}, (T.given images).Holds w → w ∉ new := by
  intro w derived
  induction derived with
  | hyp none => exact none.elim
  | infer rule _ earlier =>
    obtain ⟨_, rule, _⟩ := rule
    intro inside
    obtain ⟨z, asked, again⟩ := same.news inside rule
    exact earlier z asked again

/-- **Where nothing is added, the complement is carried too**: a judgment of the region holds exactly when its image
does. -/
theorem Layered.same_inside (layered : S.Layered) {f : S.Judgment → T.Judgment} {region : Set S.Judgment}
    {new : Set T.Judgment} (same : SameInside f region new) {holds : Set S.Judgment} {images : Set T.Judgment}
    (meaning : S.Meaning holds) (meaning' : T.Meaning images) {x : S.Judgment} (inside : x ∈ region) :
    x ∈ holds ↔ f x ∈ images := by
  induction x using layered.induction with
  | _ x earlier =>
    have stays : ∀ {z}, Relation.ReflTransGen S.Asks x z → z ∈ region := by
      intro z path
      induction path with
      | refl => exact inside
      | tail _ step here =>
        obtain ⟨_, _, rule, mem⟩ := step
        exact (same.closed here rule).1 _ mem
    have below : ∀ {z ps absent}, Relation.ReflTransGen S.Asks x z → S.rule z ps absent → ∀ y ∈ absent,
        (y ∈ holds ↔ f y ∈ images) := fun path rule y mem =>
      earlier y ⟨_, _, _, path, rule, mem⟩ ((same.closed (stays path) rule).2 y mem)
    rw [meaning x, meaning' (f x)]
    constructor
    · have there : ∀ {z}, (S.given holds).Holds z → Relation.ReflTransGen S.Asks x z →
          (T.given images).Holds (f z) := by
        intro z derived
        induction derived with
        | hyp none => exact fun _ => none.elim
        | infer rule _ before =>
          intro path
          obtain ⟨absent, rule, lacking⟩ := rule
          obtain ⟨others, rule', fresh⟩ := same.kept (stays path) rule
          refine .infer ⟨others, rule', fun w other no => ?_⟩ fun w mem => ?_
          · rcases fresh w other with new | ⟨y, mem, rfl⟩
            · exact same.new_lacks ((meaning' w).mp no) new
            · exact lacking y mem ((below path rule y mem).mpr no)
          · obtain ⟨y, asked, rfl⟩ := List.mem_map.mp mem
            exact before y asked (path.tail ⟨_, _, rule, asked⟩)
      exact fun derived => there derived .refl
    · have back : ∀ {w}, (T.given images).Holds w → ∀ z, w = f z → Relation.ReflTransGen S.Asks x z →
          (S.given holds).Holds z := by
        intro w derived
        induction derived with
        | hyp none => exact none.elim
        | infer rule premises before =>
          rintro z rfl path
          obtain ⟨others, rule, lacking⟩ := rule
          rcases same.added (stays path) rule with ⟨w, mem, new⟩ | ⟨ps, absent, own, rfl, images⟩
          · exact absurd new (same.new_lacks (premises w mem))
          refine .infer ⟨absent, own, fun y mem there => ?_⟩ fun y mem => ?_
          · exact lacking (f y) (images y mem) ((below path own y mem).mp there)
          · exact before (f y) (List.mem_map_of_mem mem) y rfl (path.tail ⟨_, _, own, mem⟩)
      exact fun derived => back derived x rfl .refl

/-- **A judgment `not J(a)` that holds is carried**, if the judgments that it denies lie in a region where nothing is
added, and what its image denies are their images and new judgments. -/
theorem Negations.lacking_carried {S' U : InferenceTheory.{u}} (N : Negations S') (M : Negations U)
    (layered : N.theory.Layered) {f : S'.Judgment → U.Judgment} {region : Set S'.Judgment} {new : Set U.Judgment}
    (same : SameInside (S := N.theory) (T := M.theory) f region new) {holds : Set S'.Judgment} {images : Set U.Judgment}
    (meaning : N.theory.Meaning holds) (meaning' : M.theory.Meaning images) {x : S'.Judgment}
    (lacks : N.lacking holds x) (denial : f x ∈ M.denials)
    (denied : ∀ w ∈ M.denied (f x), w ∈ new ∨ ∃ y ∈ N.denied x, y ∈ region ∧ w = f y) : M.lacking images (f x) := by
  refine ⟨denial, fun w inside there => ?_⟩
  rcases denied w inside with fresh | ⟨y, mem, here, rfl⟩
  · exact same.new_lacks ((meaning' w).mp there) fresh
  · exact lacks.2 y mem ((layered.same_inside same meaning meaning' here).mpr there)

/-- **What holds for one new name holds for every other.** A change that can be undone and that keeps the inferences,
such as an exchange of two names, keeps what holds and what does not. So a premise with `not` below a fresh name does
not depend on the name. -/
theorem Layered.exchanged (layered : T.Layered) (change : T.Judgment ≃ T.Judgment)
    (same : ∀ x ps absent, T.rule x ps absent ↔ T.rule (change x) (ps.map change) (change '' absent))
    {holds : Set T.Judgment} (meaning : T.Meaning holds) (x : T.Judgment) : x ∈ holds ↔ change x ∈ holds := by
  refine layered.same_inside (f := change) (region := Set.univ) (new := ∅) ?_ meaning meaning trivial
  refine ⟨fun _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩, fun _ rule => ⟨_, (same _ _ _).mp rule, ?_⟩, ?_,
    fun none => none.elim⟩
  · rintro _ ⟨y, mem, rfl⟩
    exact .inr ⟨y, mem, rfl⟩
  · intro x qs others _ rule
    have back : (qs.map change.symm).map change = qs := by simp [List.map_map]
    have back' : change '' (change.symm '' others) = others := by simp [Set.image_image]
    refine .inr ⟨qs.map change.symm, change.symm '' others, (same _ _ _).mpr (by rwa [back, back']), back.symm, ?_⟩
    rintro _ ⟨y, mem, rfl⟩
    rwa [change.apply_symm_apply]

end Regions

/-! ## Examples -/

/-- The inferences that are written in a list, each as its conclusion, its premises and what stands after `not`. -/
abbrev ofLines {J : Type u} (lines : List (J × List J × List J)) : TheoryWithNot.{u} where
  Judgment := J
  rule x ps absent := ∃ others, (x, ps, others) ∈ lines ∧ absent = {y | y ∈ others}

/-- If no inference has a premise before `not`, one step decides. -/
theorem meaning_of_no_premises (none : ∀ {x ps absent}, T.rule x ps absent → ps = []) {holds : Set T.Judgment} :
    T.Meaning holds ↔ ∀ x, x ∈ holds ↔ ∃ absent, T.rule x [] absent ∧ ∀ y ∈ absent, y ∉ holds := by
  constructor
  · intro meaning x
    rw [meaning.iff_rule]
    constructor
    · rintro ⟨ps, absent, rule, _, lacking⟩
      obtain rfl := none rule
      exact ⟨absent, rule, lacking⟩
    · rintro ⟨absent, rule, lacking⟩
      exact ⟨[], absent, rule, by simp, lacking⟩
  · intro same x
    rw [same x]
    constructor
    · rintro ⟨absent, rule, lacking⟩
      exact .infer ⟨absent, rule, lacking⟩ fun _ inside => nomatch inside
    · intro derived
      obtain ⟨ps, absent, rule, _, lacking⟩ := last_inference derived
      obtain rfl := none rule
      exact ⟨absent, rule, lacking⟩

namespace Controls

inductive Two where
  | p
  | q
  deriving DecidableEq

open Two

/-- `p` if not `p`. -/
abbrev liar : TheoryWithNot := ofLines [(p, [], [p])]

theorem liar_rule {x : Two} {ps : List Two} {absent : Set Two} :
    liar.rule x ps absent ↔ x = p ∧ ps = [] ∧ absent = {p} := by
  constructor
  · rintro ⟨others, inside, rfl⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at inside
    obtain ⟨rfl, rfl, rfl⟩ := inside
    simp
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨[p], by simp, by simp⟩

/-- **With a circle through `not` there may be no meaning**: if `p` holds, nothing derives it, and if it does not hold,
it is derived. -/
theorem liar_has_none : ¬ ∃ holds, liar.Meaning holds := by
  rintro ⟨holds, meaning⟩
  by_cases there : p ∈ holds
  · obtain ⟨_, _, rule, _, lacking⟩ := meaning.iff_rule.mp there
    obtain ⟨_, _, rfl⟩ := liar_rule.mp rule
    exact lacking p rfl there
  · refine there (meaning.iff_rule.mpr ⟨[], {p}, liar_rule.mpr ⟨rfl, rfl, rfl⟩, (fun _ mem => nomatch mem), ?_⟩)
    rintro _ rfl
    exact there

mutual
  /-- A search neither finds `p` -/
  theorem liar_not_found : ∀ {x : Two}, liar.Found x → False
    | _, .infer rule _ lacking => liar_not_lacking (lacking p (by rw [(liar_rule.mp rule).2.2]; rfl)) rfl

  /-- nor comes to an end without it. -/
  theorem liar_not_lacking : ∀ {x : Two}, liar.Lacks x → x = p → False
    | _, .ended _ _ inside _ found, same =>
        liar_not_found (found p [] {p} (same ▸ inside) (liar_rule.mpr ⟨rfl, rfl, rfl⟩) fun _ mem => nomatch mem)
end

/-- `p` if not `q`, and `q` if not `p`. -/
abbrev either : TheoryWithNot := ofLines [(p, [], [q]), (q, [], [p])]

theorem either_rule {x : Two} {ps : List Two} {absent : Set Two} :
    either.rule x ps absent ↔ ps = [] ∧ (x = p ∧ absent = {q} ∨ x = q ∧ absent = {p}) := by
  constructor
  · rintro ⟨others, inside, rfl⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at inside
    rcases inside with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨[q], by simp, by simp⟩
    · exact ⟨[p], by simp, by simp⟩

/-- **Or there may be two**: `p` holds alone, or `q` does, and nothing tells which. -/
theorem either_has_two : either.Meaning {p} ∧ either.Meaning {q} := by
  have empty : ∀ {x ps absent}, either.rule x ps absent → ps = [] := fun rule => (either_rule.mp rule).1
  have no : p ≠ q := by decide
  constructor <;> refine (meaning_of_no_premises empty).mpr fun x =>
      ⟨fun there => ?_, fun ⟨absent, rule, lacking⟩ => ?_⟩
  · exact ⟨{q}, either_rule.mpr ⟨rfl, .inl ⟨there, rfl⟩⟩, by rintro _ rfl same; exact no same.symm⟩
  · obtain ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := either_rule.mp rule
    · rfl
    · exact absurd rfl (lacking p rfl)
  · exact ⟨{p}, either_rule.mpr ⟨rfl, .inr ⟨there, rfl⟩⟩, by rintro _ rfl same; exact no same⟩
  · obtain ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ := either_rule.mp rule
    · exact absurd rfl (lacking q rfl)
    · rfl

/-- **A circle without `not` does no harm**: `p` if `p`. A search for `p` asks it again and comes to its end. -/
theorem circle_before_not : (ofLines [(p, [p], [])]).Lacks p := by
  refine .of_ended {p} rfl ?_
  rintro y rfl ps absent ⟨others, inside, _⟩
  simp only [List.mem_singleton, Prod.mk.injEq, true_and] at inside
  obtain ⟨rfl, _⟩ := inside
  exact .inl ⟨p, by simp, rfl⟩

/-- `w (n + 1)` if not `w n`. -/
abbrev everyOther : TheoryWithNot where
  Judgment := ℕ
  rule x ps absent := ∃ n, x = n + 1 ∧ ps = [] ∧ absent = {n}

/-- **The names say less than the judgments.** Here the name `w` leads back to itself through `not`, but no judgment
does: the meaning is there and is the only one, `w n` for odd `n`. A test of the names alone refuses these inferences.
-/
theorem everyOther_layered : everyOther.Layered ∧ everyOther.Meaning {n | n % 2 = 1} := by
  constructor
  · refine layered_of_level (T := everyOther) (fun n : ℕ => n) ?_
    rintro x ps absent ⟨n, rfl, rfl, rfl⟩
    exact ⟨fun _ inside => (List.not_mem_nil inside).elim, fun y inside => by cases inside; exact Nat.lt_succ_self _⟩
  · refine (meaning_of_no_premises (T := everyOther) fun ⟨_, _, empty, _⟩ => empty).mpr fun (x : ℕ) => ?_
    constructor
    · intro (odd : x % 2 = 1)
      refine ⟨{x - 1}, ⟨x - 1, by omega, rfl, rfl⟩, ?_⟩
      rintro (y : ℕ) (rfl : y = x - 1) (again : (x - 1) % 2 = 1)
      omega
    · rintro ⟨_, ⟨(n : ℕ), (rfl : x = n + 1), _, rfl⟩, lacking⟩
      have even : ¬ n % 2 = 1 := lacking n rfl
      show (n + 1) % 2 = 1
      omega

/-- A constant, and names. -/
inductive Twig where
  | leaf
  | name (n : ℕ)
  deriving DecidableEq

/-- Two judgments about them. -/
inductive Said where
  | built (t : Twig)
  | goes (t : Twig)
  deriving DecidableEq

open Said Twig

/-- The leaf is built, and what is not built goes. -/
abbrev building : TheoryWithNot where
  Judgment := Said
  rule x ps absent := ps = [] ∧ (x = built leaf ∧ absent = ∅ ∨ ∃ t, x = goes t ∧ absent = {built t})

/-- **What holds for every name need not hold for a term in its place.** Each name goes, because no name is built. But
the leaf does not go. So `goes x` below a binder for `x` says something of the name and not of all its instances. -/
theorem name_goes_leaf_does_not : ∃ holds, building.Meaning holds ∧ (∀ n, goes (name n) ∈ holds) ∧
    goes leaf ∉ holds := by
  refine ⟨{x | x = built leaf ∨ ∃ n, x = goes (name n)}, ?_, fun n => .inr ⟨n, rfl⟩, ?_⟩
  · refine (meaning_of_no_premises (T := building) fun rule => rule.1).mpr fun x => ?_
    constructor
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨∅, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, fun _ none => none.elim⟩
      · refine ⟨{built (name n)}, ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩, ?_⟩
        rintro _ rfl (same | ⟨_, same⟩) <;> cases same
    · rintro ⟨_, ⟨_, ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩⟩, lacking⟩
      · exact .inl rfl
      · cases t with
        | leaf => exact absurd (.inl rfl) (lacking (built leaf) rfl)
        | name n => exact .inr ⟨n, rfl⟩
  · rintro (same | ⟨_, same⟩) <;> cases same

/-- Three judgments, the last of which says `not q`. -/
inductive Three where
  | p
  | q
  | notQ
  deriving DecidableEq

/-- `p` if `not q`. -/
abbrev first : InferenceTheory where
  Judgment := Three
  rule x ps := x = .p ∧ ps = [.notQ]

/-- The same, and `q` holds. -/
abbrev second : InferenceTheory where
  Judgment := Three
  rule x ps := x = .p ∧ ps = [.notQ] ∨ x = .q ∧ ps = []

/-- **A map that keeps every inference can lose an answer.** `p` holds in the first language and not in the second,
which has one more inference: that `q` has no derivation was not carried. -/
theorem lost_answer : (∃ f : first.Translation second, f.map = id) ∧
    (Negations.theory (S := first) ⟨{.notQ}, fun _ => {.q}⟩).Meaning {x | x = .p ∨ x = .notQ} ∧
    (Negations.theory (S := second) ⟨{.notQ}, fun _ => {.q}⟩).Meaning {x | x = .q} := by
  refine ⟨⟨⟨id, fun rule _ premises => .infer (.inl rule) premises⟩, rfl⟩, ?_, ?_⟩
  · refine (Negations.meaning_iff _).mpr fun x => ⟨?_, fun derived => ?_⟩
    · have lacks : first.Derives (Negations.lacking (S := first) ⟨{.notQ}, fun _ => {.q}⟩ {x | x = .p ∨ x = .notQ})
          Three.notQ := .hyp ⟨rfl, by rintro _ rfl (same | same) <;> cases same⟩
      rintro (rfl | rfl)
      · refine .infer ⟨rfl, rfl⟩ fun y asked => ?_
        obtain rfl := List.mem_singleton.mp asked
        exact lacks
      · exact lacks
    · cases derived with
      | hyp lacks => exact .inr lacks.1
      | infer rule _ => exact .inl rule.1
  · refine (Negations.meaning_iff _).mpr fun x => ⟨?_, fun derived => ?_⟩
    · rintro rfl
      exact .infer (.inr ⟨rfl, rfl⟩) fun _ none => nomatch none
    · have no : ∀ {y : second.Judgment},
          second.Derives (Negations.lacking (S := second) ⟨{.notQ}, fun _ => {.q}⟩ {x | x = .q}) y → y ≠ .notQ := by
        intro y derived same
        cases derived with
        | hyp lacks => exact lacks.2 .q rfl rfl
        | infer rule _ => rcases rule with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases same
      cases derived with
      | hyp lacks => exact absurd lacks.1 (no (.hyp lacks))
      | infer rule premises =>
        rcases rule with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · exact absurd rfl (no (premises .notQ List.mem_cons_self))
        · rfl

end Controls

end TheoryWithNot

end Mettapedia.GSLT
