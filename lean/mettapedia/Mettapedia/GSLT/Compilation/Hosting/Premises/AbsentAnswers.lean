module

public import Mettapedia.GSLT.Core.AbsentPremises
public import Mettapedia.GSLT.Compilation.Hosting.Premises.KeptAnswers

/-!
# Inferences with `not`, and the tables that answer them

A premise after `not` is asked like any other premise, below fresh variables and under hypotheses, but it must have no
answer of some form (`Absence`). Given what is answered, it is a side condition (`InferenceWithNot.given`), and then the
inferences are run as those without `not` are (`WellModedInferences`).

* As a theory with `not` (`InferencesWithNot.theory`), whose judgments are questions with their answers, the inferences
  have the meaning of `GSLT.Core.AbsentPremises`: exactly one if no way goes through `not` without end.
* **The compiled program finds exactly this meaning** when it is given what holds (`program_iff`).
* **It can find out by itself what does not hold.** Tables are made one after the other. What stands after `not` is
  tested with the answers of the tables before, and it is asked there (`Ended`). When such tables have ended, their
  answers are what holds, and a question without an answer in them has none (`Ended.right`, `Ended.answers_iff`).

`Ended.right` does not ask that there is no circle through `not`. What such tables say is right about every meaning.
That there is no circle is needed for something else: that there is a meaning, and that every question can be decided.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ModedInferences

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open CallReturn

variable {K N : Type}

/-- **A premise after `not`**: a question, asked like a premise, that must have no answer of some form. The unknowns in
`known` have their values in this form, and the others stand for anything. -/
structure Absence (K N : Type) where
  premise : Premise K N
  known : List N := []

/-- An inference with premises after `not`. -/
structure InferenceWithNot (K N : Type) extends Inference K N where
  absent : List (Absence K N) := []

/-- A collection of them, each with its own unknowns. -/
structure InferencesWithNot (K : Type) where
  Site : Type
  Names : Site → Type
  inference : (s : Site) → InferenceWithNot K (Names s)

namespace InferenceWithNot

variable (I : InferenceWithNot K N)

/-- The judgments that must have no derivation, when the inference is used for the question `q` with the values `v`. -/
def forbids (q : Question K) (v : N → Term K) : Set (Question K × Term K) :=
  {j | ∃ x ∈ I.absent, j.1 = x.premise.question v q ∧ ∃ w : N → Term K, (∀ n ∈ x.known, w n = v n) ∧
    j.2 = x.premise.answer w}

/-- **The inference when it is given what is answered**: what stands after `not` is a side condition then. -/
def given (answers : Question K → Term K → Prop) : Inference K N where
  premises := I.premises
  conclusion := I.conclusion
  condition :=
    { needs := I.condition.needs ++ I.absent.flatMap fun x => x.premise.needs ++ x.known
      holds := fun q v => I.condition.holds q v ∧ ∀ j ∈ I.forbids q v, ¬ answers j.1 j.2
      same := by
        intro q v w same holds
        refine ⟨I.condition.same (fun n mem => same n (List.mem_append_left _ mem)) holds.1, ?_⟩
        rintro j ⟨x, inside, question, u, form, answer⟩
        have needs : ∀ n ∈ x.premise.needs ++ x.known, v n = w n := fun n mem =>
          same n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, inside, mem⟩))
        refine holds.2 j ⟨x, inside, question.trans (x.premise.question_same (fun n mem =>
          (needs n (List.mem_append_left _ mem)).symm) q), u, fun n mem => (form n mem).trans
            (needs n (List.mem_append_right _ mem)).symm, answer⟩ }

/-- The side condition is the one of the inference together with `Condition.absent` for each premise after `not`. -/
theorem given_holds_iff {answers : Question K → Term K → Prop} {q : Question K} {v : N → Term K} :
    (I.given answers).condition.holds q v ↔ I.condition.holds q v ∧
      ∀ x ∈ I.absent, (Condition.absent x.premise x.known answers).holds q v := by
  refine and_congr_right fun _ => ⟨fun none x inside => ?_, ?_⟩
  · rintro ⟨w, form, answer⟩
    exact none (x.premise.question v q, x.premise.answer w) ⟨x, inside, rfl, w, form, rfl⟩ answer
  · rintro none ⟨_, _⟩ ⟨x, inside, rfl, w, form, rfl⟩ answer
    exact none x inside ⟨w, form, answer⟩

end InferenceWithNot

namespace InferencesWithNot

variable (F : InferencesWithNot K)

/-- The inferences when they are given what is answered. -/
def given (answers : Question K → Term K → Prop) : Inferences K where
  Site := F.Site
  Names := F.Names
  inference s := (F.inference s).given answers

/-- They are well moded. This does not depend on what is answered. -/
def WellModed : Prop := ∀ s, ((F.inference s).given fun _ _ => False).WellModed

theorem WellModed.given {F : InferencesWithNot K} (moded : F.WellModed) (answers : Question K → Term K → Prop) :
    ∀ s, ((F.given answers).inference s).WellModed := moded

/-- What a judgment follows from in one step. -/
inductive Rule (facts : Question K → Term K → Prop) :
    Question K × Term K → List (Question K × Term K) → Set (Question K × Term K) → Prop where
  | hypothesis {q : Question K} {h : Hypothesis (Term K)} : h ∈ q.hypotheses → h.input = q.input →
      Rule facts (q, h.output) [] ∅
  | fact {q : Question K} {a : Term K} : facts q a → Rule facts (q, a) [] ∅
  | inference {q : Question K} (s : F.Site) (v : F.Names s → Term K) :
      fill id v 0 (F.inference s).conclusion.input = q.input → (F.inference s).condition.holds q v →
        Rule facts (q, fill id v 0 (F.inference s).conclusion.output)
          ((F.inference s).premises.map fun p => (p.question v q, p.answer v)) ((F.inference s).forbids q v)

/-- **The inferences as a theory with `not`**: a judgment is a question with an answer. -/
def theory (facts : Question K → Term K → Prop) : TheoryWithNot where
  Judgment := Question K × Term K
  rule := F.Rule facts

variable {F} {facts : Question K → Term K → Prop}

/-- What is derived when it is given what is answered, said in both ways. -/
theorem holds_iff {answers : Set (Question K × Term K)} {q : Question K} {a : Term K} :
    ((F.theory facts).given answers).Holds (q, a) ↔ Derives (F.given fun q a => (q, a) ∈ answers) facts q a := by
  constructor
  · have all : ∀ {j : ((F.theory facts).given answers).Judgment}, ((F.theory facts).given answers).Holds j →
        Derives (F.given fun q a => (q, a) ∈ answers) facts j.1 j.2 := by
      intro j derived
      induction derived with
      | hyp none => exact none.elim
      | infer rule _ earlier =>
        obtain ⟨absent, rule, lacking⟩ := rule
        cases rule with
        | hypothesis inside same => exact .hypothesis inside same
        | fact there => exact .fact there
        | inference s v input holds =>
          exact .inference (F := F.given fun q a => (q, a) ∈ answers) s v input ⟨holds, fun j mem => lacking j mem⟩
            fun p mem => earlier (p.question v _, p.answer v) (List.mem_map_of_mem mem)
    exact fun derived => all derived
  · intro derived
    induction derived with
    | hypothesis inside same => exact .infer (ps := []) ⟨∅, .hypothesis inside same, fun _ no => no.elim⟩ fun _ mem =>
        nomatch mem
    | fact there => exact .infer (ps := []) ⟨∅, .fact there, fun _ no => no.elim⟩ fun _ mem => nomatch mem
    | inference s v input holds _ earlier =>
      refine .infer ⟨_, .inference s v input holds.1, holds.2⟩ fun y mem => ?_
      obtain ⟨p, asked, rfl⟩ := List.mem_map.mp mem
      exact earlier p asked

/-! ## The program finds the meaning -/

section Program

variable [DecidableEq K] [names : ∀ s, DecidableEq (F.Names s)]

instance (answers : Question K → Term K → Prop) : ∀ s, DecidableEq ((F.given answers).Names s) := names

/-- **The compiled program finds exactly the meaning.** Given what holds, it tests what stands after `not` with it, and
its answers are what holds. If no way goes through `not` without end there is one meaning
(`TheoryWithNot.Layered.existsUnique_meaning`), so this says what the program has to find. -/
theorem program_iff {holds : Set (Question K × Term K)} (moded : F.WellModed) (meaning : (F.theory facts).Meaning holds)
    {q : Question K} {a : Term K} :
    (∃ trace, Evaluation (program (F.given fun q a => (q, a) ∈ holds) facts) (.call q) a trace) ↔ (q, a) ∈ holds :=
  (evaluation_iff (moded.given _)).trans (holds_iff.symm.trans (meaning (q, a)).symm)

/-! ## Tables, one after the other -/

variable [DecidableEq (Question K)] [DecidableEq (Term K)]

variable (F facts)

/-- **Tables that have ended, one after the other.** What stands after `not` is tested in a table with the answers of
the tables before it, and what is asked there is among their questions. So a question after `not` has been searched to
its end before it counts that it has no answer. -/
inductive Ended : (Question K → Term K → Prop) → Set (Question K) → Prop where
  | none : Ended (fun _ _ => False) ∅
  | table {answers : Question K → Term K → Prop} {done : Set (Question K)} (before : Ended answers done)
      (plan : SharedCalls.Effective (program (F.given answers) facts))
      {table : CallTableReplay.Snapshot (Question K) (Term K)} :
      CallTableReplay.Supported (program (F.given answers) facts) table →
      CallTableReplay.checkClosed plan table = true →
      (∀ q ∈ table.requests, ∀ (s : F.Site) (v : F.Names s → Term K),
        fill id v 0 (F.inference s).conclusion.input = q.input → (F.inference s).condition.holds q v →
          (∀ p ∈ (F.inference s).premises, p.answer v ∈ table.read (p.question v q)) →
            ∀ x ∈ (F.inference s).absent, x.premise.question v q ∈ done) →
      Ended (fun q a => answers q a ∨ q ∈ table.requests ∧ a ∈ table.read q) (done ∪ {q | q ∈ table.requests})

variable {F facts}

/-- **Such tables are right about every meaning, and they miss nothing.** An answer in one of them is found, and an
answer that is not there has no derivation. -/
theorem Ended.right (moded : F.WellModed) {answers : Question K → Term K → Prop} {done : Set (Question K)}
    (ended : Ended F facts answers done) : (∀ q a, answers q a → q ∈ done ∧ (F.theory facts).Found (q, a)) ∧
      ∀ q ∈ done, ∀ a, ¬ answers q a → (F.theory facts).Lacks (q, a) := by
  induction ended with
  | none => exact ⟨fun _ _ no => no.elim, fun _ no => no.elim⟩
  | @table answers done before plan table supported closed asked earlier =>
    obtain ⟨found, lacking⟩ := earlier
    have same : ∀ {q}, q ∈ table.requests → ∀ a, a ∈ table.read q ↔ Derives (F.given answers) facts q a :=
      fun inside a => kept_iff_derives (moded.given answers) plan supported closed inside a
    -- What an inference asks, one premise after the other, is in the table.
    have next : ∀ {q}, q ∈ table.requests → ∀ (s : F.Site) (v : F.Names s → Term K),
        fill id v 0 (F.inference s).conclusion.input = q.input →
          ∀ (first : List (Premise K (F.Names s))) (p : Premise K (F.Names s)) (after : List (Premise K (F.Names s))),
            (F.inference s).premises = first ++ p :: after →
              (∀ p' ∈ first, p'.answer v ∈ table.read (p'.question v q)) → p.question v q ∈ table.requests := by
      intro q inside s v input first p after split answered
      have wellModed : ((F.given answers).inference s).WellModed := moded.given answers s
      obtain ⟨known, matched, agrees⟩ := Found.matched_instance (found := []) (ns := []) (v := v) (depth := 0)
        (fun _ _ none => (nomatch none)) (fun _ mem => (List.not_mem_nil mem).elim) wellModed.1
      have rest := wellModed.2
      refine (CallTableReplay.closed_at plan closed inside).1 _ ((CallTableReplay.scan_demand plan _ q _).mpr
        ⟨.inference s, _, ⟨known, input ▸ matched, rfl⟩, ?_⟩)
      rw [show ((F.given answers).inference s).premises = first ++ p :: after from split] at rest ⊢
      exact demands_body (N := F.Names s) (I := (F.given answers).inference s) first agrees
        (Found.covers_matched (ns := []) (fun _ mem => (List.not_mem_nil mem).elim) matched) rest answered
    -- So all premises are asked if those that are asked have their answers.
    have all : ∀ {q}, q ∈ table.requests → ∀ (s : F.Site) (v : F.Names s → Term K),
        fill id v 0 (F.inference s).conclusion.input = q.input →
          (∀ p ∈ (F.inference s).premises, p.question v q ∈ table.requests → p.answer v ∈ table.read (p.question v q)) →
            ∀ p ∈ (F.inference s).premises, p.question v q ∈ table.requests ∧
            p.answer v ∈ table.read (p.question v q) := by
      intro q inside s v input answered
      have there := all_asked (asked := fun p : Premise K (F.Names s) => p.question v q ∈ table.requests)
        (answered := fun p => p.answer v ∈ table.read (p.question v q)) (first := []) (rest := (F.inference s).premises)
        (fun first p after split answers => next inside s v input first p after split answers) answered
        fun _ mem => (List.not_mem_nil mem).elim
      exact fun p mem => ⟨there p mem, answered p mem (there p mem)⟩
    have derived : ∀ {q a}, Derives (F.given answers) facts q a → q ∈ table.requests →
        (F.theory facts).Found (q, a) := by
      intro q a derives
      induction derives with
      | hypothesis inside input =>
        exact fun _ => .infer (.hypothesis inside input) (fun _ mem => nomatch mem) fun _ no => no.elim
      | fact there => exact fun _ => .infer (.fact there) (fun _ mem => nomatch mem) fun _ no => no.elim
      | @inference q s v input holds premises before =>
        intro inside
        have answered := all inside s v input fun p mem here => (same here _).mpr (premises p mem)
        refine .infer (.inference s v input holds.1) (fun y mem => ?_) fun j mem => ?_
        · obtain ⟨p, member, rfl⟩ := List.mem_map.mp mem
          exact before p member (answered p member).1
        · have none := holds.2 j mem
          obtain ⟨q', a'⟩ := j
          obtain ⟨x, member, rfl, _⟩ := mem
          exact lacking _ (asked q inside s v input holds.1 (fun p mem => (answered p mem).2) x member) a' none
    refine ⟨fun q a there => ?_, fun q inside a none => ?_⟩
    · rcases there with there | ⟨inside, there⟩
      · exact ⟨.inl (found q a there).1, (found q a there).2⟩
      · exact ⟨.inr inside, derived ((same inside a).mp there) inside⟩
    · push Not at none
      rcases inside with inside | inside
      · exact lacking q inside a none.1
      · refine TheoryWithNot.Lacks.of_ended {j | j.1 ∈ table.requests ∧ j.2 ∉ table.read j.1} ⟨inside, none.2 inside⟩ ?_
        rintro ⟨q, a⟩ ⟨inside, none⟩ ps absent rule
        cases rule with
        | hypothesis member input => exact absurd ((same inside _).mpr (.hypothesis member input)) none
        | fact there => exact absurd ((same inside _).mpr (.fact there)) none
        | inference s v input holds =>
          by_cases again : ∃ p ∈ (F.inference s).premises, p.question v q ∈ table.requests ∧
              p.answer v ∉ table.read (p.question v q)
          · obtain ⟨p, member, here, no⟩ := again
            exact .inl ⟨_, List.mem_map_of_mem member, here, no⟩
          · push Not at again
            have answered := all inside s v input again
            by_cases met : ∃ j ∈ (F.inference s).forbids q v, answers j.1 j.2
            · obtain ⟨j, member, there⟩ := met
              exact .inr ⟨j, member, (found j.1 j.2 there).2⟩
            · push Not at met
              exact absurd ((same inside _).mpr (.inference (F := F.given answers) s v input ⟨holds, met⟩
                fun p member => (same (answered p member).1 _).mp (answered p member).2)) none

/-- **So their answers are the meaning**, for every question that has been asked. -/
theorem Ended.answers_iff (moded : F.WellModed) {answers : Question K → Term K → Prop} {done : Set (Question K)}
    (ended : Ended F facts answers done) {holds : Set (Question K × Term K)} (meaning : (F.theory facts).Meaning holds)
    {q : Question K} (asked : q ∈ done) {a : Term K} : answers q a ↔ (q, a) ∈ holds := by
  obtain ⟨found, lacking⟩ := ended.right moded
  refine ⟨fun there => (found q a there).2.holds meaning, fun there => ?_⟩
  by_contra none
  exact (lacking q asked a none).lacks meaning there

end Program

end InferencesWithNot

end Mettapedia.GSLT.Compilation.Hosting.Premises.ModedInferences
