module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.WellModedInferences
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

/-!
# Inferences that keep sorts

The question, the answers and the values that an inference finds are trees. A signature says which trees have a sort.
A program that uses inferences could look at the sorts at every step. If the inferences are well moded, it can look
at them once, when it reads the inferences.

An inference is formed if there is a declaration for each of its unknowns, so that its question, its answer, and what
its premises ask and expect are schemes of their sorts. Whether this is so can be seen from the text of the inference.
Then a question with the right sorts has only answers with the right sorts (`Derives.answer_formed`). Everything that is
asked on the way has the right sorts as well (`Derives.premise_formed`), and all values are what is declared for their
unknowns. So the inferences say the same with a check at every step and without one (`derives_iff_checked`), and
matching alone finds what they say with all checks (`evaluation_iff_checked`).

A side condition can be anything, because it only takes answers away. If it says that a question has no answer, then the
text of this question must have the right sorts as well, and other inferences look for the answer. Then all of them say
the same with checks and without (`derives_iff_checked_under`, `absent_iff`).

The sorts of variables are not looked at. If they are formed, then so are the sorts of all variables that are opened on
the way (`Derives.context_formed`).

An evaluator of typed terms is a right example: its text shows that values keep their types. There are three wrong ones.
In the first the answer has the wrong type, in the second the question does not say what the answer is, and in the third
an answer is missed because the question for it is not typed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ModedInferences

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields mapHeads)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open CallReturn

/-! ## Questions, answers and inferences of the right sorts -/

/-- A signature, and the sorts of judgments in it: which operations are kinds of sorts, the sort of a question, and the
sort of an answer. They have no arguments. An answer can contain its question, and then its sort need not say which
question it belongs to. -/
structure JudgmentSignature (K : Type) where
  signature : Signature K
  kind : K → Prop
  question : K
  answer : K

/-- An operation without arguments. -/
def constant {K : Type} (k : K) : Term K := .node k .nil

variable {K N : Type} (S : JudgmentSignature K)

/-- Each variable has a sort that is formed below the variables after it. -/
def FormedContext : List (Term K) → Prop
  | [] => True
  | A :: Γ => (∃ s, S.kind s ∧ HasSort S.signature Γ A (constant s)) ∧ FormedContext Γ

/-- **A question with the right sorts.** The sorts of its variables can be any trees. -/
structure Question.Formed (q : Question K) : Prop where
  hypotheses : ∀ h ∈ q.hypotheses, HasSort S.signature q.context h.input (constant S.question) ∧
    HasSort S.signature q.context h.output (constant S.answer)
  input : HasSort S.signature q.context q.input (constant S.question)

/-- An answer with the right sort. -/
def Question.AnswerFormed (q : Question K) (a : Term K) : Prop :=
  HasSort S.signature q.context a (constant S.answer)

/-- The schemes of the sorts of fresh variables. -/
def FormedScope (D : N → Declaration K N) : List (Term (K ⊕ N)) → Prop
  | [] => True
  | A :: Ξ => (∃ s, S.kind s ∧ SchemeHasSort S.signature D Ξ A (constant (.inl s))) ∧ FormedScope D Ξ

/-- What a premise assumes and asks has the right sorts. -/
structure Premise.Asks (p : Premise K N) (D : N → Declaration K N) : Prop where
  binders : ScopeConforms S.signature D p.binders
  hypotheses : ∀ h ∈ p.hypotheses, SchemeHasSort S.signature D p.binders h.input (constant (.inl S.question)) ∧
    SchemeHasSort S.signature D p.binders h.output (constant (.inl S.answer))
  input : SchemeHasSort S.signature D p.binders p.judgment.input (constant (.inl S.question))

/-- A premise with the right sorts: what it expects of the answer has them too. -/
structure Premise.Formed (p : Premise K N) (D : N → Declaration K N) : Prop extends p.Asks S D where
  output : SchemeHasSort S.signature D p.binders p.judgment.output (constant (.inl S.answer))

/-- **An inference with the right sorts**, for what is declared for its unknowns. -/
structure Inference.Formed (I : Inference K N) (D : N → Declaration K N) : Prop where
  declared : ∀ n, (D n).conforms S.signature (arities D) = true
  input : SchemeHasSort S.signature D [] I.conclusion.input (constant (.inl S.question))
  output : SchemeHasSort S.signature D [] I.conclusion.output (constant (.inl S.answer))
  premises : ∀ p ∈ I.premises, p.Formed S D

/-! ### They are decided from the text -/

section Deciding
variable [DecidableEq K] [DecidableEq N] {S} {D : N → Declaration K N}

/-- The sort is a kind. -/
def isKind (S : JudgmentSignature K) [DecidablePred S.kind] : Term (K ⊕ N) → Bool
  | .node (.inl s) .nil => decide (S.kind s)
  | _ => false

theorem kind_iff [DecidablePred S.kind] {Ξ : List (Term (K ⊕ N))} {A : Term (K ⊕ N)} :
    (sort? S.signature D Ξ A).any (isKind S) = true ↔
      ∃ s, S.kind s ∧ SchemeHasSort S.signature D Ξ A (constant (.inl s)) := by
  constructor
  · intro known
    cases computed : sort? S.signature D Ξ A with
    | none => rw [computed] at known; cases known
    | some B =>
      rw [computed, Option.any_some] at known
      unfold isKind at known
      split at known
      · exact ⟨_, of_decide_eq_true known, sort?_iff.mp computed⟩
      · cases known
  · rintro ⟨s, kind, formed⟩
    rw [sort?_iff.mpr formed, Option.any_some, constant, isKind, decide_eq_true kind]

instance decideScope [DecidablePred S.kind] : ∀ Ξ : List (Term (K ⊕ N)), Decidable (FormedScope S D Ξ)
  | [] => isTrue trivial
  | A :: Ξ =>
      have := decidable_of_iff _ (kind_iff (S := S) (D := D) (Ξ := Ξ) (A := A))
      have := decideScope Ξ
      inferInstanceAs (Decidable
        ((∃ s, S.kind s ∧ SchemeHasSort S.signature D Ξ A (constant (.inl s))) ∧ FormedScope S D Ξ))

instance (Ξ : List (Term (K ⊕ N))) : Decidable (ScopeConforms S.signature D Ξ) :=
  inferInstanceAs (Decidable (∀ A ∈ Ξ, _ = true))

instance (p : Premise K N) : Decidable (p.Asks S D) :=
  decidable_of_iff (ScopeConforms S.signature D p.binders ∧
    (∀ h ∈ p.hypotheses, SchemeHasSort S.signature D p.binders h.input (constant (.inl S.question)) ∧
      SchemeHasSort S.signature D p.binders h.output (constant (.inl S.answer))) ∧
    SchemeHasSort S.signature D p.binders p.judgment.input (constant (.inl S.question)))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

instance (p : Premise K N) : Decidable (p.Formed S D) :=
  decidable_of_iff (p.Asks S D ∧ SchemeHasSort S.signature D p.binders p.judgment.output (constant (.inl S.answer)))
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

instance [Fintype N] (I : Inference K N) : Decidable (I.Formed S D) :=
  decidable_of_iff ((∀ n, (D n).conforms S.signature (arities D) = true) ∧
    SchemeHasSort S.signature D [] I.conclusion.input (constant (.inl S.question)) ∧
    SchemeHasSort S.signature D [] I.conclusion.output (constant (.inl S.answer)) ∧ ∀ p ∈ I.premises, p.Formed S D)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

omit [DecidableEq K] in
/-- The sort of a variable is a kind, for trees. -/
theorem kind_iff_tree [DecidablePred S.kind] {Γ : List (Term K)} {A : Term K} :
    (∃ s, S.kind s ∧ SchemeHasSort S.signature (fun n : Empty => n.elim) (Γ.map (mapHeads Sum.inl)) (mapHeads Sum.inl A)
      (constant (.inl s))) ↔ ∃ s, S.kind s ∧ HasSort S.signature Γ A (constant s) :=
  exists_congr fun s => and_congr_right fun _ =>
    (hasSort_iff_scheme (S := S.signature) (D := fun n : Empty => n.elim) (A := constant s)).symm

instance decideContext [DecidablePred S.kind] : ∀ Γ : List (Term K), Decidable (FormedContext S Γ)
  | [] => isTrue trivial
  | A :: Γ =>
      have := decidable_of_iff _ ((kind_iff (S := S)).trans (kind_iff_tree (S := S) (Γ := Γ) (A := A)))
      have := decideContext Γ
      inferInstanceAs (Decidable ((∃ s, S.kind s ∧ HasSort S.signature Γ A (constant s)) ∧ FormedContext S Γ))

instance (q : Question K) : Decidable (q.Formed S) :=
  decidable_of_iff ((∀ h ∈ q.hypotheses, HasSort S.signature q.context h.input (constant S.question) ∧
      HasSort S.signature q.context h.output (constant S.answer)) ∧
    HasSort S.signature q.context q.input (constant S.question))
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

instance (q : Question K) (a : Term K) : Decidable (q.AnswerFormed S a) :=
  inferInstanceAs (Decidable (HasSort S.signature q.context a (constant S.answer)))

end Deciding

/-! ## What is known has the right sorts -/

variable {S}

theorem FormedScope.conforms {D : N → Declaration K N} : ∀ {Ξ : List (Term (K ⊕ N))}, FormedScope S D Ξ →
    ScopeConforms S.signature D Ξ
  | [], _, _, mem => nomatch mem
  | _ :: _, ⟨⟨_, _, formed⟩, rest⟩, B, mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact formed.conforms
      · exact FormedScope.conforms rest B mem

theorem mem_mentioned {n : N} {scheme : Term (K ⊕ N)} : n ∈ mentioned scheme ↔ .inr n ∈ heads scheme := by
  simp [mentioned, unknowns]

theorem mem_determined {n : N} {depth : Nat} {scheme : Term (K ⊕ N)} :
    n ∈ determined depth scheme ↔ .inr n ∈ rigid depth scheme := by
  simp [determined, unknowns]

section Known
variable {D : N → Declaration K N} {v : N → Term K} {q : Question K}

theorem FormedScope.fill (regular : S.signature.Regular) (declared : ∀ n, (D n).conforms S.signature (arities D) = true)
    (outside : FormedContext S q.context) : ∀ {Ξ : List (Term (K ⊕ N))}, FormedScope S D Ξ →
      (∀ n ∈ Ξ.flatMap mentioned, FormedAs S.signature q.context D v n) → FormedContext S (scope id v Ξ ++ q.context)
  | [], _, _ => outside
  | _ :: _, ⟨⟨s, kind, formed⟩, rest⟩, known =>
      ⟨⟨s, kind, formed.instance_formed regular declared rest.conforms fun n mem =>
        known n (List.mem_append_left _ (mem_mentioned.mpr mem))⟩,
        FormedScope.fill regular declared outside rest fun n mem => known n (List.mem_append_right _ mem)⟩

/-- **A premise asks with the right sorts**, if the values that it needs are what is declared for them. -/
theorem Premise.Asks.question (regular : S.signature.Regular)
    (declared : ∀ n, (D n).conforms S.signature (arities D) = true) (formed : q.Formed S) {p : Premise K N}
    (premise : p.Asks S D) (known : ∀ n ∈ p.needs, FormedAs S.signature q.context D v n) :
    (p.question v q).Formed S where
  hypotheses h mem := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨g, own, rfl⟩ := List.mem_map.mp mem
      have inside (n : N) (part : n ∈ mentioned g.input ++ mentioned g.output) := known n
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, own, part⟩)))
      exact ⟨(premise.hypotheses g own).1.instance_formed regular declared premise.binders fun n part =>
          inside n (List.mem_append_left _ (mem_mentioned.mpr part)),
        (premise.hypotheses g own).2.instance_formed regular declared premise.binders fun n part =>
          inside n (List.mem_append_right _ (mem_mentioned.mpr part))⟩
    · obtain ⟨g, kept, rfl⟩ := List.mem_map.mp mem
      have before := formed.hypotheses g (List.mem_of_mem_filter kept)
      have input := before.1.weaken regular (scope id v p.binders)
      have output := before.2.weaken regular (scope id v p.binders)
      rw [length_scope] at input output
      exact ⟨input, output⟩
  input := premise.input.instance_formed regular declared premise.binders fun n mem =>
    known n (List.mem_append_right _ (mem_mentioned.mpr mem))

/-- What an answer of the right sort tells is what is declared for it. -/
theorem Premise.Formed.tells (regular : S.signature.Regular)
    (declared : ∀ n, (D n).conforms S.signature (arities D) = true) {p : Premise K N} (premise : p.Formed S D)
    (answer : (p.question v q).AnswerFormed S (p.answer v)) :
    ∀ n ∈ p.tells, FormedAs S.signature q.context D v n := fun n mem =>
  premise.output.values_formed regular declared premise.binders answer n (mem_determined.mp mem)

/-- **One premise after the other.** If the values that are known at some point are what is declared for them, then
every later premise asks with the right sorts, and all values that it mentions are what is declared for them. An answer
is used only for the premises after it. -/
theorem formed_after (regular : S.signature.Regular) (declared : ∀ n, (D n).conforms S.signature (arities D) = true)
    (formed : q.Formed S) {last : List N} : ∀ {ps : List (Premise K N)} {known : List N},
      WellModedAfter last known ps → (∀ p ∈ ps, p.Formed S D) →
      (∀ n ∈ known, FormedAs S.signature q.context D v n) →
      (∀ p ∈ ps, (p.question v q).Formed S → (p.question v q).AnswerFormed S (p.answer v)) →
        (∀ p ∈ ps, (p.question v q).Formed S ∧
          ∀ n ∈ p.needs ++ mentioned p.judgment.output, FormedAs S.signature q.context D v n) ∧
        ∀ n ∈ last, FormedAs S.signature q.context D v n
  | [], known, moded, _, values, _ => ⟨fun _ mem => (nomatch mem), fun n mem => values n (moded n mem)⟩
  | p :: ps, known, ⟨needs, tells, rest⟩, premises, values, answers => by
      have premise := premises p (List.mem_cons_self ..)
      have question := premise.question regular declared formed fun n mem => values n (needs n mem)
      have told := premise.tells regular declared (answers p (List.mem_cons_self ..) question)
      have values' : ∀ n ∈ known ++ p.tells, FormedAs S.signature q.context D v n := fun n mem =>
        (List.mem_append.mp mem).elim (values n) (told n)
      obtain ⟨others, final⟩ := formed_after regular declared formed rest
        (fun p mem => premises p (List.mem_cons_of_mem _ mem)) values'
          fun p mem => answers p (List.mem_cons_of_mem _ mem)
      refine ⟨fun p' mem => ?_, final⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨question, fun n mem => (List.mem_append.mp mem).elim (fun mem => values n (needs n mem)) fun mem =>
          values' n (tells n mem)⟩
      · exact others p' mem

/-- **What is known at some point has the right sorts**, as soon as the premises before it are answered. -/
theorem known_until (regular : S.signature.Regular) (declared : ∀ n, (D n).conforms S.signature (arities D) = true)
    (formed : q.Formed S) {last : List N} {after : List (Premise K N)} :
    ∀ {before : List (Premise K N)} {known : List N}, WellModedAfter last known (before ++ after) →
      (∀ p ∈ before, p.Formed S D) → (∀ n ∈ known, FormedAs S.signature q.context D v n) →
      (∀ p ∈ before, (p.question v q).Formed S → (p.question v q).AnswerFormed S (p.answer v)) →
        ∀ n ∈ known ++ before.flatMap Premise.tells, FormedAs S.signature q.context D v n
  | [], _, _, _, values, _ => fun n mem => values n (by simpa using mem)
  | first :: before, known, ⟨needs, _, rest⟩, premises, values, answers => fun n mem => by
      have here := premises first (List.mem_cons_self ..)
      have told := here.tells regular declared (answers first (List.mem_cons_self ..)
        (here.question regular declared formed fun n mem => values n (needs n mem)))
      refine known_until regular declared formed rest (fun p mem => premises p (List.mem_cons_of_mem _ mem))
        (fun n mem => (List.mem_append.mp mem).elim (values n) (told n))
          (fun p mem => answers p (List.mem_cons_of_mem _ mem)) n ?_
      rwa [List.append_assoc, ← List.flatMap_cons]

/-- A question of the right sort tells values that are what is declared for them. -/
theorem Inference.Formed.known (regular : S.signature.Regular) {I : Inference K N} (inference : I.Formed S D)
    (formed : q.Formed S) (same : fill id v 0 I.conclusion.input = q.input) :
    ∀ n ∈ determined 0 I.conclusion.input, FormedAs S.signature q.context D v n := fun n mem =>
  inference.input.values_formed (Γ := q.context) (v := v) regular inference.declared (fun _ mem => nomatch mem)
    (by have := formed.input; rw [← same] at this; exact this) n (mem_determined.mp mem)

end Known

/-! ## One look at the inferences is enough -/

/-- The unknowns that an inference mentions. -/
def Inference.mentions (I : Inference K N) : List N :=
  mentioned I.conclusion.input ++ I.remains ++ I.premises.flatMap fun p => p.needs ++ mentioned p.judgment.output

/-- **What the inferences say with a look at the sorts at every step**: at those of the question, those of the answer,
and those of all values. -/
inductive CheckedDerives (S : JudgmentSignature K) (F : Inferences K)
    (D : (s : F.Site) → F.Names s → Declaration K (F.Names s)) (facts : Question K → Term K → Prop) :
    Question K → Term K → Prop
  | hypothesis {q : Question K} {h : Hypothesis (Term K)} : q.Formed S → h ∈ q.hypotheses → h.input = q.input →
      q.AnswerFormed S h.output → CheckedDerives S F D facts q h.output
  | fact {q : Question K} {a : Term K} : q.Formed S → facts q a → q.AnswerFormed S a → CheckedDerives S F D facts q a
  | inference {q : Question K} (s : F.Site) (v : F.Names s → Term K) : q.Formed S →
      fill id v 0 (F.inference s).conclusion.input = q.input → (F.inference s).condition.holds q v →
      (∀ n ∈ (F.inference s).mentions, FormedAs S.signature q.context (D s) v n) →
      (∀ p ∈ (F.inference s).premises, CheckedDerives S F D facts (p.question v q) (p.answer v)) →
      q.AnswerFormed S (fill id v 0 (F.inference s).conclusion.output) →
        CheckedDerives S F D facts q (fill id v 0 (F.inference s).conclusion.output)

section Theorem
variable {F : Inferences K} {D : (s : F.Site) → F.Names s → Declaration K (F.Names s)}
  {facts : Question K → Term K → Prop}

theorem CheckedDerives.question {q : Question K} {a : Term K} (derived : CheckedDerives S F D facts q a) :
    q.Formed S := by
  cases derived <;> assumption

theorem CheckedDerives.answer {q : Question K} {a : Term K} (derived : CheckedDerives S F D facts q a) :
    q.AnswerFormed S a := by
  cases derived <;> assumption

theorem CheckedDerives.derives {q : Question K} {a : Term K} (derived : CheckedDerives S F D facts q a) :
    Derives F facts q a := by
  induction derived with
  | hypothesis _ mem same _ => exact .hypothesis mem same
  | fact _ known _ => exact .fact known
  | inference s v _ same holds _ _ _ answers => exact .inference s v same holds answers

/-- The inferences are well moded and have the right sorts, and so do the facts. -/
structure Sound (S : JudgmentSignature K) (F : Inferences K) (D : (s : F.Site) → F.Names s → Declaration K (F.Names s))
    (facts : Question K → Term K → Prop) : Prop where
  regular : S.signature.Regular
  moded : ∀ s, (F.inference s).WellModed
  formed : ∀ s, (F.inference s).Formed S (D s)
  facts : ∀ q a, facts q a → q.Formed S → q.AnswerFormed S a

/-- **Every step has the right sorts**, if the question has. -/
theorem Derives.checked (sound : Sound S F D facts) {q : Question K} {a : Term K} (derived : Derives F facts q a) :
    q.Formed S → CheckedDerives S F D facts q a := by
  induction derived with
  | hypothesis mem same => exact fun formed => .hypothesis formed mem same (formed.hypotheses _ mem).2
  | fact known => exact fun formed => .fact formed known (sound.facts _ _ known formed)
  | @inference q s v same holds _ answers =>
      intro formed
      have inference := sound.formed s
      have known := inference.known sound.regular formed same
      obtain ⟨premises, last⟩ := formed_after sound.regular inference.declared formed
        (sound.moded s).2 inference.premises
        known fun p mem question => (answers p mem question).answer
      refine .inference s v formed same holds (fun n mem => ?_) (fun p mem => answers p mem (premises p mem).1) ?_
      · rcases List.mem_append.mp mem with mem | mem
        · exact (List.mem_append.mp mem).elim (fun mem => known n ((sound.moded s).1 n mem)) (last n)
        · obtain ⟨p, own, mem⟩ := List.mem_flatMap.mp mem
          exact (premises p own).2 n mem
      · exact inference.output.instance_formed sound.regular inference.declared (fun _ mem => nomatch mem) fun n mem =>
          last n (List.mem_append_right _ (mem_mentioned.mpr mem))

/-- **The inferences say the same with a look at the sorts at every step and without one**, for a question that has the
right sorts. -/
theorem derives_iff_checked (sound : Sound S F D facts) {q : Question K} (formed : q.Formed S) {a : Term K} :
    Derives F facts q a ↔ CheckedDerives S F D facts q a :=
  ⟨fun derived => derived.checked sound formed, CheckedDerives.derives⟩

/-- **An answer has the right sort**, if the question has. -/
theorem Derives.answer_formed (sound : Sound S F D facts) {q : Question K} (formed : q.Formed S) {a : Term K}
    (derived : Derives F facts q a) : q.AnswerFormed S a := (derived.checked sound formed).answer

/-- **What is known at some point has the right sorts**, as soon as the premises before it are answered. The premises
after it may have no answer. -/
theorem Derives.known_formed (sound : Sound S F D facts) {q : Question K} (formed : q.Formed S) (s : F.Site)
    (v : F.Names s → Term K) (same : fill id v 0 (F.inference s).conclusion.input = q.input)
    {before after : List (Premise K (F.Names s))} (split : (F.inference s).premises = before ++ after)
    (answered : ∀ p ∈ before, Derives F facts (p.question v q) (p.answer v)) :
    ∀ n ∈ determined 0 (F.inference s).conclusion.input ++ before.flatMap Premise.tells,
      FormedAs S.signature q.context (D s) v n := by
  have moded := (sound.moded s).2
  have premises := (sound.formed s).premises
  rw [split] at moded premises
  exact known_until sound.regular (sound.formed s).declared formed moded
    (fun p mem => premises p (List.mem_append_left _ mem)) ((sound.formed s).known sound.regular formed same)
    fun p mem question => (answered p mem).answer_formed sound question

/-- **So everything is asked with the right sorts**: the premise at this point, and also the question of which a side
condition says that it has no answer. -/
theorem Derives.asked_formed (sound : Sound S F D facts) {q : Question K} (formed : q.Formed S) (s : F.Site)
    (v : F.Names s → Term K) (same : fill id v 0 (F.inference s).conclusion.input = q.input)
    {before after : List (Premise K (F.Names s))} (split : (F.inference s).premises = before ++ after)
    (answered : ∀ p ∈ before, Derives F facts (p.question v q) (p.answer v)) {p : Premise K (F.Names s)}
    (asks : p.Asks S (D s))
    (needs : ∀ n ∈ p.needs, n ∈ determined 0 (F.inference s).conclusion.input ++ before.flatMap Premise.tells) :
    (p.question v q).Formed S :=
  asks.question sound.regular (sound.formed s).declared formed fun n mem =>
    Derives.known_formed sound formed s v same split answered n (needs n mem)

/-- The sorts of the variables stay formed as well, if the premise gives a formed sort to each variable that it opens. -/
theorem Derives.context_formed (sound : Sound S F D facts) {q : Question K} (formed : q.Formed S)
    (context : FormedContext S q.context) (s : F.Site) (v : F.Names s → Term K)
    (same : fill id v 0 (F.inference s).conclusion.input = q.input)
    {before after : List (Premise K (F.Names s))} (split : (F.inference s).premises = before ++ after)
    (answered : ∀ p ∈ before, Derives F facts (p.question v q) (p.answer v)) {p : Premise K (F.Names s)}
    (opens : FormedScope S (D s) p.binders)
    (needs : ∀ n ∈ p.needs, n ∈ determined 0 (F.inference s).conclusion.input ++ before.flatMap Premise.tells) :
    FormedContext S (p.question v q).context :=
  opens.fill sound.regular (sound.formed s).declared context fun n mem =>
    Derives.known_formed sound formed s v same split answered n
      (needs n (List.mem_append_left _ (List.mem_append_left _ mem)))

/-- So the program of the inferences finds what the inferences say with all checks. -/
theorem evaluation_iff_checked [DecidableEq K] [∀ s, DecidableEq (F.Names s)] (sound : Sound S F D facts)
    {q : Question K}
    (formed : q.Formed S) {a : Term K} :
    (∃ trace, Evaluation (program F facts) (.call q) a trace) ↔ CheckedDerives S F D facts q a :=
  (evaluation_iff sound.moded).trans (derives_iff_checked sound formed)

end Theorem

/-! ## Side conditions that rest on other inferences

A side condition can say that a question has no answer. Other inferences look for it, with all checks or without them. -/

/-- The same inferences with other side conditions. -/
def Inferences.under (F : Inferences K) (C : (s : F.Site) → Condition K (F.Names s)) : Inferences K where
  Site := F.Site
  Names := F.Names
  inference s := { F.inference s with condition := C s }

section Conditions
variable {F : Inferences K} {C C' : (s : F.Site) → Condition K (F.Names s)}
  {D : (s : F.Site) → F.Names s → Declaration K (F.Names s)} {facts : Question K → Term K → Prop}

/-- Only what a side condition says of formed questions and values matters. -/
theorem CheckedDerives.under (needs : ∀ s, (C' s).needs = (C s).needs)
    (weaker : ∀ s q v, q.Formed S → (∀ n ∈ (C s).needs, FormedAs S.signature q.context (D s) v n) →
      (C s).holds q v → (C' s).holds q v)
    {q : Question K} {a : Term K} (derived : CheckedDerives S (F.under C) D facts q a) :
    CheckedDerives S (F.under C') D facts q a := by
  have mentions (s : F.Site) : ((F.under C').inference s).mentions = ((F.under C).inference s).mentions := by
    simp only [Inference.mentions, Inference.remains, Inferences.under, needs]
    rfl
  induction derived with
  | hypothesis formed mem same answer => exact .hypothesis formed mem same answer
  | fact formed known answer => exact .fact formed known answer
  | @inference q s v formed same holds known _ answer answers =>
      refine .inference (F := F.under C') s v formed same (weaker s q v formed (fun n mem => known n ?_) holds)
        (mentions s ▸ known) answers answer
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem))

theorem Sound.under (sound : Sound S F D facts) (moded : ∀ s, ((F.under C).inference s).WellModed) :
    Sound S (F.under C) D facts where
  regular := sound.regular
  moded := moded
  formed s := ⟨(sound.formed s).declared, (sound.formed s).input, (sound.formed s).output, (sound.formed s).premises⟩
  facts := sound.facts

/-- **The checks can go below the side conditions as well.** If two families of conditions say the same of questions and
values with the right sorts, then the inferences with one of them say without checks what they say with the other one
and with all checks. -/
theorem derives_iff_checked_under (sound : Sound S (F.under C) D facts) (needs : ∀ s, (C' s).needs = (C s).needs)
    (agree : ∀ s q v, q.Formed S → (∀ n ∈ (C s).needs, FormedAs S.signature q.context (D s) v n) →
      ((C s).holds q v ↔ (C' s).holds q v))
    {q : Question K} (formed : q.Formed S) {a : Term K} :
    Derives (F.under C) facts q a ↔ CheckedDerives S (F.under C') D facts q a :=
  (derives_iff_checked sound formed).trans
    ⟨CheckedDerives.under needs fun s q v formed known => (agree s q v formed known).mp,
      CheckedDerives.under (fun s => (needs s).symm) fun s q v formed known =>
        (agree s q v formed (needs s ▸ known)).mpr⟩

/-- **That a question has no answer** is such a condition, if its text has the right sorts: the answers that are looked
for with checks and without are the same, by `derives_iff_checked`, or by the theorem before this one if the inferences
below have such conditions themselves. -/
theorem absent_iff {answers answers' : Question K → Term K → Prop}
    (agree : ∀ q a, q.Formed S → (answers q a ↔ answers' q a)) (regular : S.signature.Regular)
    {D : N → Declaration K N} (declared : ∀ n, (D n).conforms S.signature (arities D) = true) {p : Premise K N}
    (asks : p.Asks S D) {form : List N} {q : Question K} (formed : q.Formed S) {v : N → Term K}
    (known : ∀ n ∈ p.needs, FormedAs S.signature q.context D v n) :
    (Condition.absent p form answers).holds q v ↔ (Condition.absent p form answers').holds q v :=
  not_congr (exists_congr fun w => and_congr_right fun _ =>
    agree _ (p.answer w) (asks.question regular declared formed known))

end Conditions

/-! ## Examples -/

namespace TypedTerms

/-- Types, terms of a type, and their judgments. -/
inductive Op where
  | type | term | asked | told
  | base | arrow | app | lam | asks | tells
  deriving DecidableEq

instance : Fintype Op :=
  Fintype.ofList [.type, .term, .asked, .told, .base, .arrow, .app, .lam, .asks, .tells] (by rintro (_ | _) <;> decide)

variable {X : Type}

/-- An operation at arguments that bind nothing. -/
def at0 (k : Op) : Term (Op ⊕ X) := .node (.inl k) .nil
def at1 (k : Op) (a : Term (Op ⊕ X)) : Term (Op ⊕ X) := .node (.inl k) (.cons 0 a .nil)
def at2 (k : Op) (a b : Term (Op ⊕ X)) : Term (Op ⊕ X) := .node (.inl k) (.cons 0 a (.cons 0 b .nil))
def at3 (k : Op) (a b c : Term (Op ⊕ X)) : Term (Op ⊕ X) := .node (.inl k) (.cons 0 a (.cons 0 b (.cons 0 c .nil)))
def at4 (k : Op) (a b c d : Term (Op ⊕ X)) : Term (Op ⊕ X) :=
  .node (.inl k) (.cons 0 a (.cons 0 b (.cons 0 c (.cons 0 d .nil))))

/-- `λ x : A. b x`, a term of the type `A → B`. -/
def lambda (A B b : Term (Op ⊕ X)) : Term (Op ⊕ X) := .node (.inl .lam) (.cons 0 A (.cons 0 B (.cons 1 b .nil)))

/-- An unknown, and an unknown at a tree. -/
def var (n : X) : Term (Op ⊕ X) := .node (.inr n) .nil
def varAt (n : X) (a : Term (Op ⊕ X)) : Term (Op ⊕ X) := .node (.inr n) (.cons 0 a .nil)

/-- How many arguments an operation has. -/
def places : Op → Nat
  | .type | .asked | .told | .base => 0
  | .term => 1
  | .arrow | .asks => 2
  | .lam | .tells => 3
  | .app => 4

/-- The argument at a place, as an unknown. -/
def the {n : Nat} (i : Nat) (inside : i < n := by decide) : Term (Op ⊕ Fin n) := var ⟨i, inside⟩

/-- A tree of a sort that binds nothing. -/
def plain (sort : Term (Op ⊕ X)) : Declaration Op X := ⟨[], sort⟩

/-- `app` takes two types `A` and `B`, a term of the type `A → B` and one of the type `A`. The body of `lam` is a term
of the type `B` below a variable of the type `A`. -/
def argument : (k : Op) → Fin (places k) → Declaration Op (Fin (places k))
  | .type | .asked | .told | .base => Fin.elim0
  | .term => ![plain (at0 .type)]
  | .arrow => ![plain (at0 .type), plain (at0 .type)]
  | .asks => ![plain (at0 .type), plain (at1 .term (the 0))]
  | .tells => ![plain (at0 .type), plain (at1 .term (the 0)), plain (at1 .term (the 0))]
  | .lam => ![plain (at0 .type), plain (at0 .type), ⟨[at1 .term (the 0)], at1 .term (the 1)⟩]
  | .app => ![plain (at0 .type), plain (at0 .type), plain (at1 .term (at2 .arrow (the 0) (the 1))),
      plain (at1 .term (the 0))]

def result : (k : Op) → Term (Op ⊕ Fin (places k))
  | .type | .term | .asked | .told => at0 .type
  | .base | .arrow => at0 .type
  | .asks => at0 .asked
  | .tells => at0 .told
  | .lam => at1 .term (at2 .arrow (the 0) (the 1))
  | .app => at1 .term (the 1)

/-- The language of typed terms. The judgment `asks A t` asks for the value of the term `t` of the type `A`, and
`tells A t u` says that it is `u`. -/
def language : JudgmentSignature Op where
  signature := ⟨places, argument, result⟩
  kind s := s = .type
  question := .asked
  answer := .told

instance : DecidablePred language.kind := fun s => inferInstanceAs (Decidable (s = .type))

theorem language_regular : language.signature.Regular where
  arguments := by decide
  result := by decide

/-- The unknowns of the inferences: two types, a function and its argument, the body of a function, and a value. -/
inductive Name where
  | A | B | f | a | b | u
  deriving DecidableEq

instance : Fintype Name := Fintype.ofList [.A, .B, .f, .a, .b, .u] (by rintro (_ | _) <;> decide)

/-- What is declared for them. The body stands below a variable of the type `A`. -/
def declared : Name → Declaration Op Name
  | .A | .B => plain (at0 .type)
  | .f => plain (at1 .term (at2 .arrow (var .A) (var .B)))
  | .a => plain (at1 .term (var .A))
  | .b => ⟨[at1 .term (var .A)], at1 .term (var .B)⟩
  | .u => plain (at1 .term (var .B))

/-! ### An evaluator that keeps types -/

/-- A function is its own value. -/
def ofLam : Inference Op Name where
  premises := []
  conclusion := ⟨at2 .asks (at2 .arrow (var .A) (var .B)) (lambda (var .A) (var .B) (varAt .b (.idx 0))),
    at3 .tells (at2 .arrow (var .A) (var .B)) (lambda (var .A) (var .B) (varAt .b (.idx 0)))
      (lambda (var .A) (var .B) (varAt .b (.idx 0)))⟩

/-- If the value of `f` is `λ x. b x` and the value of `b a` is `u`, then the value of `f a` is `u`. -/
def ofApp : Inference Op Name where
  premises := [
    .plain ⟨at2 .asks (at2 .arrow (var .A) (var .B)) (var .f),
      at3 .tells (at2 .arrow (var .A) (var .B)) (var .f) (lambda (var .A) (var .B) (varAt .b (.idx 0)))⟩,
    .plain ⟨at2 .asks (var .B) (varAt .b (var .a)), at3 .tells (var .B) (varAt .b (var .a)) (var .u)⟩]
  conclusion := ⟨at2 .asks (var .B) (at4 .app (var .A) (var .B) (var .f) (var .a)),
    at3 .tells (var .B) (at4 .app (var .A) (var .B) (var .f) (var .a)) (var .u)⟩

/-- The evaluator has these two inferences. -/
def evaluator : Inferences Op where
  Site := Bool
  Names _ := Name
  inference s := bif s then ofLam else ofApp

/-- **Right**: the text of the two inferences shows that the evaluator keeps types. -/
theorem evaluator_sound : Sound language evaluator (fun _ => declared) (fun _ _ => False) where
  regular := language_regular
  moded
    | true => (by decide : ofLam.WellModed)
    | false => (by decide : ofApp.WellModed)
  formed
    | true => (by decide : ofLam.Formed language declared)
    | false => (by decide : ofApp.Formed language declared)
  facts _ _ none := none.elim

/-- The sort of the terms of a type. -/
def termOf (A : Term Op) : Term Op := .node .term (.cons 0 A .nil)

theorem fill_termOf {n : Nat} (v : Fin n → Term Op) (i : Fin n) : fill id v 0 (at1 .term (var i)) = termOf (v i) := by
  rw [at1, var, fill, fillFields, fillFields, fill_unknown, Nat.add_zero, lift_nothing]
  rfl

/-- The question for the value of a term. -/
def valueOf (A t : Term Op) : Question Op := ⟨[], [], .node .asks (.cons 0 A (.cons 0 t .nil))⟩

/-- Its answer. -/
def isValue (A t u : Term Op) : Term Op := .node .tells (.cons 0 A (.cons 0 t (.cons 0 u .nil)))

theorem valueOf_formed {A t : Term Op} (type : HasSort language.signature [] A (constant .type))
    (term : HasSort language.signature [] t (termOf A)) : (valueOf A t).Formed language := by
  refine ⟨fun _ mem => (nomatch mem), HasSort.node (S := language.signature) Op.asks rfl fun (i : Fin 2) => ?_⟩
  match i with
  | 0 => exact type
  | 1 => exact (fill_termOf (fun j : Fin 2 => child (.cons 0 A (.cons 0 t .nil)) j) 0).symm ▸ term

/-- **The value of a term of the type `A` is a term of the type `A`.** Nobody has looked at the types on the way. -/
theorem value_typed {A t u : Term Op} (type : HasSort language.signature [] A (constant .type))
    (term : HasSort language.signature [] t (termOf A))
    (value : Derives evaluator (fun _ _ => False) (valueOf A t) (isValue A t u)) :
    HasSort language.signature [] u (termOf A) := by
  have answer := (value.answer_formed evaluator_sound (valueOf_formed type term)).arguments.2 (2 : Fin 3)
  exact fill_termOf (fun j : Fin 3 => child (.cons 0 A (.cons 0 t (.cons 0 u .nil))) j) 0 ▸ answer

/-! ### Two inferences that do not -/

/-- A collection with one inference. -/
def only (I : Inference Op Name) : Inferences Op where
  Site := Unit
  Names _ := Name
  inference _ := I

/-- **Wrong**: the value of `f a` is `a`. -/
def argumentOf : Inference Op Name where
  premises := []
  conclusion := ⟨at2 .asks (var .B) (at4 .app (var .A) (var .B) (var .f) (var .a)),
    at3 .tells (var .B) (at4 .app (var .A) (var .B) (var .f) (var .a)) (var .a)⟩

/-- It is well moded, but its answer has not the sort of an answer: the argument has the type `A`, and it stands where a
term of the type `B` has to stand. -/
theorem argumentOf_wrong : argumentOf.WellModed ∧ ¬ argumentOf.Formed language declared := by decide

/-- **Wrong**: every term has every value. -/
def anything : Inference Op Name where
  premises := []
  conclusion := ⟨at2 .asks (var .B) (var .u), at3 .tells (var .B) (var .u) (var .a)⟩

/-- The types are right if `a` is a term of the type `B`. But the question does not say what `a` is. -/
theorem anything_wrong : anything.Formed language (fun n => if n = .a then plain (at1 .term (var .B)) else declared n) ∧
    ¬ anything.WellModed := by decide

/-- The type `o`, and the type of functions. -/
def o : Term Op := .node .base .nil
def arrow (A B : Term Op) : Term Op := .node .arrow (.cons 0 A (.cons 0 B .nil))

/-- The question for the value of `f a`, where `f` is a variable of the type `(o → o) → o` and `a` is one of the type
`o → o`. -/
def question : Question Op where
  context := [termOf (arrow (arrow o o) o), termOf (arrow o o)]
  hypotheses := []
  input := .node .asks (.cons 0 o (.cons 0
    (.node .app (.cons 0 (arrow o o) (.cons 0 o (.cons 0 (.idx 0) (.cons 0 (.idx 1) .nil))))) .nil))

/-- Types and terms for the unknowns. -/
def values : Name → Term Op
  | .A => arrow o o
  | .B => o
  | .f => .idx 0
  | .a => .idx 1
  | .b => .node .app (.cons 0 (arrow o o) (.cons 0 o (.cons 0 (.idx 1) (.cons 0 (.idx 0) .nil))))
  | .u => .node .app (.cons 0 (arrow o o) (.cons 0 o (.cons 0 (.idx 0) (.cons 0 (.idx 1) .nil))))

/-- They have the sorts that are declared. -/
theorem values_formed (n : Name) : FormedAs language.signature question.context declared values n := by
  unfold FormedAs
  revert n
  decide

/-- The answer that its value is `a`. -/
def answer : Term Op := .node .tells (.cons 0 o (.cons 0
  (.node .app (.cons 0 (arrow o o) (.cons 0 o (.cons 0 (.idx 0) (.cons 0 (.idx 1) .nil))))) (.cons 0 (.idx 1) .nil)))

/-- And the wrong inference does give a wrong answer: the question has the right sorts, and the answer has not. -/
theorem argumentOf_answers : question.Formed language ∧ Derives (only argumentOf) (fun _ _ => False) question answer ∧
    ¬ question.AnswerFormed language answer := by
  refine ⟨by decide, ?_, by decide⟩
  exact .inference (F := only argumentOf) () values (by decide) trivial fun _ mem => nomatch mem

/-! ### A question without an answer -/

/-- The answers of the evaluator without checks, and with all checks. -/
def evaluates : Question Op → Term Op → Prop := Derives evaluator fun _ _ => False
def evaluatesChecked : Question Op → Term Op → Prop :=
  CheckedDerives language evaluator (fun _ => declared) fun _ _ => False

/-- The question for the value of `u`, which is `a` if there is one. -/
def valueOfU : Premise Op Name :=
  .plain ⟨at2 .asks (var .B) (var .u), at3 .tells (var .B) (var .u) (var .a)⟩

/-- A term is its own value. -/
def itself : Inference Op Name where
  premises := []
  conclusion := ⟨at2 .asks (var .B) (var .u), at3 .tells (var .B) (var .u) (var .u)⟩

/-- **Right**: this holds if the evaluator finds no value for the term. -/
def ofOther (answers : Question Op → Term Op → Prop) : Inferences Op :=
  (only itself).under fun _ => .absent valueOfU [.B, .u] answers

/-- With this inference, too, the types need no look on the way, neither here nor below the condition. -/
theorem ofOther_iff {q : Question Op} (formed : q.Formed language) {a : Term Op} :
    Derives (ofOther evaluates) (fun _ _ => False) q a ↔
      CheckedDerives language (ofOther evaluatesChecked) (fun _ => declared) (fun _ _ => False) q a := by
  have asks : valueOfU.Asks language declared := by decide
  have sound : Sound language (only itself) (fun _ => declared) fun _ _ => False :=
    ⟨language_regular, fun _ => (by decide : itself.WellModed), fun _ => (by decide : itself.Formed language declared),
      fun _ _ none => none.elim⟩
  exact derives_iff_checked_under (F := only itself) (C := fun _ => .absent valueOfU [.B, .u] evaluates)
    (C' := fun _ => .absent valueOfU [.B, .u] evaluatesChecked)
    (sound.under fun _ =>
      (by decide : { itself with condition := .absent valueOfU [.B, .u] evaluates : Inference Op Name }.WellModed))
    (fun _ => rfl) (fun _ _ _ formed known => absent_iff (answers := evaluates) (answers' := evaluatesChecked)
      (fun _ _ formed => derives_iff_checked evaluator_sound formed) language_regular
        (evaluator_sound.formed true).declared asks formed fun n mem => known n (List.mem_append_left _ mem)) formed

/-- **Wrong**: the question for the value of `λ x : A. a` as a term of the type `A → B`. The body has the type `A`. -/
def valueOfConstant : Premise Op Name :=
  .plain ⟨at2 .asks (at2 .arrow (var .A) (var .B)) (lambda (var .A) (var .B) (var .a)),
    at3 .tells (at2 .arrow (var .A) (var .B)) (lambda (var .A) (var .B) (var .a)) (var .f)⟩

/-- The evaluator finds a value for it, but not if it looks at the types. So the condition that there is none holds with
checks and fails without them, although all values have their types. -/
theorem valueOfConstant_wrong : ¬ valueOfConstant.Asks language declared ∧
    ¬ (Condition.absent valueOfConstant [.A, .B, .a] evaluates).holds question values ∧
    (Condition.absent valueOfConstant [.A, .B, .a] evaluatesChecked).holds question values := by
  let term : Term Op := .node .lam (.cons 0 (arrow o o) (.cons 0 o (.cons 1 (.idx 2) .nil)))
  let found : Name → Term Op := fun | .f => term | n => values n
  have answer : evaluates (valueOfConstant.question values question) (valueOfConstant.answer found) :=
    .inference (F := evaluator) true (fun | .b => .idx 2 | n => values n) (by decide) trivial fun _ mem => nomatch mem
  exact ⟨by decide, fun none => none ⟨found, by decide, answer⟩,
    fun ⟨_, _, derived⟩ => absurd derived.question (by decide)⟩

end TypedTerms

end Mettapedia.GSLT.Compilation.Hosting.Premises.ModedInferences
