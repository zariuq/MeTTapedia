module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ClosedQueries
public import Mettapedia.OSLF.Syntax.SchemeMatching
public import Mettapedia.GSLT.LanguageDef.SchemeFormation

/-!
# Inferences that are used by matching alone

A mode divides a judgment into an input and an output. A question gives the context, the hypotheses and the input. An
answer tells the output.

`Derives` is what the inferences say. An inference may be used with any values for its unknowns, and nothing says where
the values come from. `program` computes them. It matches the input of the conclusion with the question. It fills the
first premise with the values that this gives, asks it, matches its output with the answer, and goes on in the same way.
At the end it fills the output of the conclusion. No question contains an unknown, and at most one body belongs to a
question and an inference (`entry_unique`).

An inference can have a side condition: two terms are different, say, or there is no hypothesis of some kind, or a
question has no answer. The program tests it with the values that it has found.

If the inferences are well moded, then both are the same (`evaluation_iff`). An inference is well moded if every premise
asks only with unknowns that are known before it, if its answer determines the others in its output, and if the side
condition is about unknowns that are known at the end. This can be decided from the inference alone.

If moreover at most one thing can answer each question, then each question has at most one answer
(`Derives.answer_unique`).

An evaluation keeps the questions that it has answered, each with its answers. If it has tried every inference for each
of them, with all answers that it has kept, then no answer is missing (`kept_iff_derives`). So it can take the questions
in any order. It can go through the premises of one inference to their end before it begins the next one, and what it
finds is what the inferences say.

## References

* P. Dembiński, J. Małuszyński, *AND-parallelism with intelligent backtracking for annotated logic programs*, 1985
* K. R. Apt, S. Etalle, *On the unification free Prolog programs*, 1993
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises

/-! ## Programs that never choose -/

namespace CallReturn

universe u
variable {Request Value Test RuleId : Type u} {P : Program Request Value Test RuleId}
  {focus : Control Request Value Test} {v v' : Value} {trace trace' : List (Event Request Value Test RuleId)}

/-- **If a request never has two bodies, then it has at most one answer.** -/
theorem Evaluation.answer_unique
    (once : ∀ {q r r' b b'}, P.entry q r b → P.entry q r' b' → b = b')
    (first : Evaluation P focus v trace) (second : Evaluation P focus v' trace') : v = v' := by
  induction first generalizing v' trace' with
  | enter entry _ ih =>
      cases second with
      | enter entry' run => exact ih (once entry entry' ▸ run)
  | check _ _ ih =>
      cases second with
      | check _ run => exact ih run
  | invoke _ _ child rest =>
      cases second with
      | invoke child' rest' =>
          obtain rfl := child child'
          exact rest rest'
  | fresh _ _ _ _ _ ih =>
      cases second with
      | fresh _ _ _ run => exact ih run
  | yield => cases second; rfl
  | returned => cases second; rfl

/-- The same for a set of requests that contains whatever its members ask. -/
theorem Evaluation.answer_unique_within {region : Set Request} (closed : P.ClosedUnderCalls region)
    (once : ∀ {q r r' b b'}, q ∈ region → P.entry q r b → P.entry q r' b' → b = b') (inside : focus.CallsIn region)
    (first : Evaluation P focus v trace) (second : Evaluation P focus v' trace') : v = v' :=
  Evaluation.answer_unique (P := P.restrict region) (fun entry entry' => once entry.1 entry.2 entry'.2)
    (first.restrict closed inside) (second.restrict closed inside)

end CallReturn

namespace ModedInferences

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open CallReturn

/-! ## Inferences with modes -/

/-- A judgment, divided by its mode. -/
structure Moded (X : Type) where
  input : X
  output : X

/-- A judgment that is assumed. The hypotheses are divided into families. -/
structure Hypothesis (X : Type) extends Moded X where
  family : Nat := 0

def Hypothesis.map {X Y : Type} (f : X → Y) (h : Hypothesis X) : Hypothesis Y := ⟨⟨f h.input, f h.output⟩, h.family⟩

/-- A question: a context, hypotheses in it, and the input of a judgment. -/
structure Question (K : Type) where
  context : List (Term K)
  hypotheses : List (Hypothesis (Term K))
  input : Term K

/-- A premise asks for a judgment, below fresh variables and under hypotheses about them. The innermost variable comes
first, and its sort may contain the variables after it. The hypotheses of the question remain, or only those of some
families. -/
structure Premise (K N : Type) where
  binders : List (Term (K ⊕ N))
  hypotheses : List (Hypothesis (Term (K ⊕ N)))
  judgment : Moded (Term (K ⊕ N))
  keeps : Nat → Bool := fun _ => true

/-- A side condition on the question and on the values of some unknowns. -/
structure Condition (K N : Type) where
  needs : List N
  holds : Question K → (N → Term K) → Prop
  same : ∀ {q : Question K} {v w : N → Term K}, (∀ n ∈ needs, v n = w n) → holds q v → holds q w

variable {K N : Type}

/-- The condition that always holds. -/
def Condition.none : Condition K N := ⟨[], fun _ _ => True, fun _ => id⟩

/-- An inference over operations `K` with unknowns `N`. -/
structure Inference (K N : Type) where
  premises : List (Premise K N)
  conclusion : Moded (Term (K ⊕ N))
  condition : Condition K N := .none

/-- A collection of inferences, each with its own unknowns. -/
structure Inferences (K : Type) where
  Site : Type
  Names : Site → Type
  inference : (s : Site) → Inference K (Names s)

namespace Premise

/-- A premise that is asked where the question stands. -/
def plain (judgment : Moded (Term (K ⊕ N))) : Premise K N where
  binders := []
  hypotheses := []
  judgment := judgment

/-- What a premise asks, when its inference is used for the question `q` with the values `v`. -/
def question (p : Premise K N) (v : N → Term K) (q : Question K) : Question K where
  context := scope id v p.binders ++ q.context
  hypotheses := p.hypotheses.map (Hypothesis.map (fill id v p.binders.length)) ++
    (q.hypotheses.filter fun h => p.keeps h.family).map (Hypothesis.map (Term.lift 0 p.binders.length))
  input := fill id v p.binders.length p.judgment.input

/-- The answer that it expects. -/
def answer (p : Premise K N) (v : N → Term K) : Term K := fill id v p.binders.length p.judgment.output

end Premise

/-- **What the inferences say**: an answer is a hypothesis, or it is a fact, or an inference concludes it with some
values for its unknowns that satisfy its condition. -/
inductive Derives (F : Inferences K) (facts : Question K → Term K → Prop) : Question K → Term K → Prop
  | hypothesis {q : Question K} {h : Hypothesis (Term K)} : h ∈ q.hypotheses → h.input = q.input → Derives F facts q h.output
  | fact {q : Question K} {a : Term K} : facts q a → Derives F facts q a
  | inference {q : Question K} (s : F.Site) (v : F.Names s → Term K) :
      fill id v 0 (F.inference s).conclusion.input = q.input → (F.inference s).condition.holds q v →
      (∀ p ∈ (F.inference s).premises, Derives F facts (p.question v q) (p.answer v)) →
        Derives F facts q (fill id v 0 (F.inference s).conclusion.output)

/-! ## Well moded inferences -/

/-- The unknowns of a scheme. -/
def mentioned (scheme : Term (K ⊕ N)) : List N := unknowns (heads scheme)

/-- The unknowns that an instance of the scheme determines. -/
def determined (depth : Nat) (scheme : Term (K ⊕ N)) : List N := unknowns (rigid depth scheme)

namespace Premise

/-- What a premise needs before it can be asked. -/
def needs (p : Premise K N) : List N :=
  p.binders.flatMap mentioned ++ p.hypotheses.flatMap (fun h => mentioned h.input ++ mentioned h.output) ++
    mentioned p.judgment.input

/-- What its answer tells. -/
def tells (p : Premise K N) : List N := determined p.binders.length p.judgment.output

end Premise

/-- What has to be known after the premises: the unknowns of the side condition and of the output. -/
def Inference.remains (I : Inference K N) : List N := I.condition.needs ++ mentioned I.conclusion.output

/-- When some unknowns are known, the premises can be asked one after the other, and at the end everything is known that
is needed then. -/
def WellModedAfter (last : List N) : List N → List (Premise K N) → Prop
  | known, [] => ∀ n ∈ last, n ∈ known
  | known, p :: ps => (∀ n ∈ p.needs, n ∈ known) ∧ (∀ n ∈ mentioned p.judgment.output, n ∈ known ++ p.tells) ∧
      WellModedAfter last (known ++ p.tells) ps

/-- **An inference is well moded** if the question determines the unknowns in the input of its conclusion, and if from
then on the unknowns become known in the order of the premises. -/
def Inference.WellModed (I : Inference K N) : Prop :=
  (∀ n ∈ mentioned I.conclusion.input, n ∈ determined 0 I.conclusion.input) ∧
    WellModedAfter I.remains (determined 0 I.conclusion.input) I.premises

instance [DecidableEq N] (last : List N) : ∀ known (ps : List (Premise K N)), Decidable (WellModedAfter last known ps)
  | _, [] => inferInstanceAs (Decidable (∀ n ∈ _, _))
  | known, p :: ps =>
      have := instDecidableWellModedAfterOfDecidableEq last (known ++ p.tells) ps
      inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance [DecidableEq N] (I : Inference K N) : Decidable I.WellModed := inferInstanceAs (Decidable (_ ∧ _))

/-! ### Only the values of the unknowns that are mentioned matter -/

section Same
variable {v w : N → Term K}

theorem fill_same {depth : Nat} {scheme : Term (K ⊕ N)} (same : ∀ n ∈ mentioned scheme, v n = w n) :
    fill id v depth scheme = fill id w depth scheme :=
  fill_congr depth scheme ⟨fun _ _ => rfl, fun n mem => same n (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)⟩

theorem scope_same : ∀ bs : List (Term (K ⊕ N)), (∀ n ∈ bs.flatMap mentioned, v n = w n) →
    scope id v bs = scope id w bs
  | [], _ => rfl
  | b :: bs, same => by
      rw [scope, scope, fill_same fun n mem => same n (List.mem_append_left _ mem),
        scope_same bs fun n mem => same n (List.mem_append_right _ mem)]

/-- What a premise asks depends only on what it needs. -/
theorem Premise.question_same (p : Premise K N) (same : ∀ n ∈ p.needs, v n = w n) (q : Question K) :
    p.question v q = p.question w q := by
  have binders := scope_same p.binders fun n mem => same n (List.mem_append_left _ (List.mem_append_left _ mem))
  have input : fill id v p.binders.length p.judgment.input = fill id w p.binders.length p.judgment.input :=
    fill_same fun n mem => same n (List.mem_append_right _ mem)
  have hypotheses : p.hypotheses.map (Hypothesis.map (fill id v p.binders.length)) =
      p.hypotheses.map (Hypothesis.map (fill id w p.binders.length)) := by
    refine List.map_congr_left fun h mem => ?_
    have inside : ∀ n, n ∈ mentioned h.input ++ mentioned h.output → v n = w n := fun n part =>
      same n (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, mem, part⟩)))
    exact congrArg (Hypothesis.mk · h.family) (congrArg₂ Moded.mk
      (fill_same fun n part => inside n (List.mem_append_left _ part))
      (fill_same fun n part => inside n (List.mem_append_right _ part)))
  simp only [Premise.question, binders, input, hypotheses]

/-- The condition that a question has no answer of some form. It is asked like a premise. The form is what the premise
expects, where only some unknowns have their values, and the others stand for anything. -/
def Condition.absent (p : Premise K N) (known : List N) (answers : Question K → Term K → Prop) : Condition K N where
  needs := p.needs ++ known
  holds q v := ¬ ∃ w : N → Term K, (∀ n ∈ known, w n = v n) ∧ answers (p.question v q) (p.answer w)
  same same none := by
    rintro ⟨w, form, answer⟩
    exact none ⟨w, fun n mem => (form n mem).trans (same n (List.mem_append_right _ mem)).symm,
      p.question_same (fun n mem => same n (List.mem_append_left _ mem)) _ ▸ answer⟩

end Same

/-! ## Values that are found -/

/-- Values for some unknowns. The first value of an unknown counts. -/
abbrev Found (K N : Type) := List (N × Term K)

namespace Found
variable [DecidableEq N]

/-- The value of an unknown. If there is none, the tree means nothing. -/
def value (found : Found K N) (n : N) : Term K := (found.lookup n).getD (.idx 0)

/-- **Matching.** The tree proposes values for the unknowns that have none. With these the scheme has to give the
tree. -/
def matched [DecidableEq K] (found : Found K N) (depth : Nat) (scheme : Term (K ⊕ N)) (tree : Term K) :
    Option (Found K N) :=
  if fill id (found ++ proposals depth scheme tree).value depth scheme = tree then
    some (found ++ proposals depth scheme tree)
  else none

/-- The values `v` are those that are found. -/
def Agrees (found : Found K N) (v : N → Term K) : Prop := ∀ n t, found.lookup n = some t → v n = t

/-- There is a value for each of the given unknowns. -/
def Covers (found : Found K N) (ns : List N) : Prop := ∀ n ∈ ns, ∃ t, found.lookup n = some t

variable {found more : Found K N} {v : N → Term K} {ns : List N} {depth : Nat} {scheme : Term (K ⊕ N)} {tree : Term K}

theorem value_eq {n : N} {t : Term K} (known : found.lookup n = some t) : found.value n = t := by
  rw [value, known, Option.getD_some]

theorem Agrees.first (agrees : Agrees (found ++ more) v) : Agrees found v := fun n t known =>
  agrees n t (by rw [List.lookup_append, known, Option.some_or])

/-- The values that are found are the only ones that agree. -/
theorem Agrees.same (agrees : Agrees found v) (covers : Covers found ns) : ∀ n ∈ ns, found.value n = v n := by
  intro n mem
  obtain ⟨t, known⟩ := covers n mem
  rw [value_eq known, agrees n t known]

section Matching
variable [DecidableEq K]

theorem matched_eq_some : found.matched depth scheme tree = some more ↔
    more = found ++ proposals depth scheme tree ∧ fill id more.value depth scheme = tree := by
  unfold matched
  split
  case isTrue same =>
    constructor
    · intro equal
      cases equal
      exact ⟨rfl, same⟩
    · rintro ⟨rfl, _⟩
      rfl
  case isFalse other => exact ⟨fun none => (nomatch none), fun h => (other (h.1 ▸ h.2)).elim⟩

/-- After a match everything is known that the scheme determines. -/
theorem covers_matched (covers : Covers found ns) (same : found.matched depth scheme tree = some more) :
    Covers more (ns ++ determined depth scheme) := by
  obtain ⟨rfl, instance_⟩ := matched_eq_some.mp same
  intro n mem
  rw [List.lookup_append]
  cases known : found.lookup n with
  | some t => exact ⟨t, rfl⟩
  | none =>
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨t, some⟩ := covers n mem
        rw [known] at some
        cases some
      · have found' : (proposals depth scheme tree).lookup n =
            some ((found ++ proposals depth scheme tree).value n) := by
          conv_lhs => rw [← instance_]
          rw [proposals_fill]
          exact List.lookup_graph _ mem
        exact ⟨_, by rw [Option.none_or, found']⟩

/-- **Every instance is matched**, and what is found are the values of the instance. -/
theorem matched_instance (agrees : Agrees found v) (covers : Covers found ns)
    (known : ∀ n ∈ mentioned scheme, n ∈ ns ++ determined depth scheme) :
    ∃ more, found.matched depth scheme (fill id v depth scheme) = some more ∧ Agrees more v := by
  have right : Agrees (found ++ proposals depth scheme (fill id v depth scheme)) v := by
    intro n t some
    rw [List.lookup_append, Option.or_eq_some_iff] at some
    rcases some with some | ⟨_, some⟩
    · exact agrees n t some
    · rw [proposals_fill] at some
      obtain ⟨_, mem, equal⟩ := List.mem_map.mp (List.lookup_eq_some_iff.mp some |> fun ⟨_, _, split, _⟩ =>
        split ▸ List.mem_append_right _ (List.mem_cons_self ..))
      cases equal
      rfl
  have all : Covers (found ++ proposals depth scheme (fill id v depth scheme)) (mentioned scheme) := by
    intro n mem
    rw [List.lookup_append]
    cases found? : found.lookup n with
    | some t => exact ⟨t, rfl⟩
    | none =>
        rcases List.mem_append.mp (known n mem) with mem | mem
        · obtain ⟨t, some⟩ := covers n mem
          rw [found?] at some
          cases some
        · rw [Option.none_or, proposals_fill]
          exact ⟨_, List.lookup_graph _ mem⟩
  exact ⟨_, matched_eq_some.mpr ⟨rfl, fill_same (right.same all)⟩, right⟩

end Matching
end Found

/-! ## The program -/

section Program
variable [DecidableEq K]

section Body
variable [DecidableEq N]

/-- The premises from some point on, with the values that are found by then, and the side condition after them. -/
def body (I : Inference K N) (q : Question K) : List (Premise K N) → Found K N → Body (Question K) (Term K) Prop
  | [], found => .check (I.condition.holds q found.value) (.yield (fill id found.value 0 I.conclusion.output))
  | p :: ps, found => .invoke (p.question found.value q) fun answer =>
      match found.matched p.binders.length p.judgment.output answer with
      | some more => body I q ps more
      | none => .refuse

end Body

/-- What answers a question: the hypothesis at a place, a fact, or an inference. -/
inductive Citation (F : Inferences K) where
  | hypothesis (place : Nat)
  | fact (answer : Term K)
  | inference (s : F.Site)

/-- **The program of a collection of inferences.** An inference is used if the input of its conclusion matches. The only
choice is what answers a question. -/
def program (F : Inferences K) [∀ s, DecidableEq (F.Names s)] (facts : Question K → Term K → Prop) :
    Program (Question K) (Term K) Prop (Citation F) where
  entry q c b := match c with
    | .hypothesis i => ∃ h, q.hypotheses[i]? = some h ∧ h.input = q.input ∧ b = .yield h.output
    | .fact a => facts q a ∧ b = .yield a
    | .inference s => ∃ found, Found.matched [] 0 (F.inference s).conclusion.input q.input = some found ∧
        b = body (F.inference s) q (F.inference s).premises found
  holds := id

variable {F : Inferences K} [∀ s, DecidableEq (F.Names s)] {facts : Question K → Term K → Prop}

/-- **At most one body belongs to a question and to what answers it.** -/
theorem entry_unique {q : Question K} {c : Citation F} {b b' : Body (Question K) (Term K) Prop}
    (first : (program F facts).entry q c b) (second : (program F facts).entry q c b') : b = b' := by
  cases c with
  | hypothesis i =>
      obtain ⟨h, place, _, rfl⟩ := first
      obtain ⟨h', place', _, rfl⟩ := second
      rw [Option.some.inj (place.symm.trans place')]
  | fact a => exact first.2.trans second.2.symm
  | inference s =>
      obtain ⟨found, matched, rfl⟩ := first
      obtain ⟨found', matched', rfl⟩ := second
      rw [Option.some.inj (matched.symm.trans matched')]

/-! ### Every derivation is found -/

section Body
variable [DecidableEq N] {I : Inference K N} {q : Question K} {v : N → Term K}

theorem evaluation_body (holds : I.condition.holds q v) : ∀ (ps : List (Premise K N)) {found : Found K N}
    {known : List N}, found.Agrees v → found.Covers known → WellModedAfter I.remains known ps →
    (∀ p ∈ ps, ∃ trace, Evaluation (program F facts) (.call (p.question v q)) (p.answer v) trace) →
      ∃ trace, Evaluation (program F facts) (.run (body I q ps found)) (fill id v 0 I.conclusion.output) trace
  | [], found, known, agrees, covers, moded, _ => by
      have same := agrees.same fun n mem => covers n (moded n mem)
      rw [body, fill_same fun n mem => same n (List.mem_append_right _ mem)]
      exact ⟨_, .check (I.condition.same (fun n mem => (same n (List.mem_append_left _ mem)).symm) holds) (.yield _)⟩
  | p :: ps, found, known, agrees, covers, moded, answers => by
      obtain ⟨needs, tells, rest⟩ := moded
      obtain ⟨_, child⟩ := answers p (List.mem_cons_self ..)
      obtain ⟨more, matched, agrees'⟩ := Found.matched_instance (depth := p.binders.length) agrees covers tells
      obtain ⟨_, run⟩ := evaluation_body holds ps agrees' (Found.covers_matched covers matched) rest
        fun p mem => answers p (List.mem_cons_of_mem _ mem)
      rw [body, p.question_same (agrees.same fun n mem => covers n (needs n mem)) q]
      exact ⟨_, .invoke child (by rw [Premise.answer, matched]; exact run)⟩

/-- What a body finds is an instance of the inference. -/
theorem instance_of_body {D : Question K → Term K → Prop} {a : Term K} :
    ∀ (ps : List (Premise K N)) {found : Found K N} {known : List N},
      found.Covers known → WellModedAfter I.remains known ps →
      (body I q ps found).holdsIn (program F facts).holds D a →
        ∃ v : N → Term K, found.Agrees v ∧ I.condition.holds q v ∧ fill id v 0 I.conclusion.output = a ∧
          ∀ p ∈ ps, D (p.question v q) (p.answer v)
  | [], found, known, _, _, ⟨holds, done⟩ =>
      ⟨found.value, fun _ _ known => Found.value_eq known, holds, done, fun _ mem => (List.not_mem_nil mem).elim⟩
  | p :: ps, found, known, covers, moded, ⟨answer, asked, later⟩ => by
      obtain ⟨needs, tells, rest⟩ := moded
      cases matched : found.matched p.binders.length p.judgment.output answer with
      | none => simp only [matched] at later; exact later.elim
      | some more =>
        simp only [matched] at later
        have covers' := Found.covers_matched covers matched
        obtain ⟨v, agrees, holds, result, others⟩ := instance_of_body ps covers' rest later
        obtain ⟨rfl, instance_⟩ := Found.matched_eq_some.mp matched
        refine ⟨v, agrees.first, holds, result, fun p' mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [← p'.question_same (agrees.first.same fun n mem => covers n (needs n mem)) q, Premise.answer,
            ← fill_same (agrees.same fun n mem => covers' n (tells n mem)), instance_]
          exact asked
        · exact others p' mem

end Body

/-- **The program answers exactly what the inferences say**, if they are well moded: the values that an inference needs
are found by matching, in the order of its premises. -/
theorem evaluation_iff (moded : ∀ s, (F.inference s).WellModed) {q : Question K} {a : Term K} :
    (∃ trace, Evaluation (program F facts) (.call q) a trace) ↔ Derives F facts q a := by
  constructor
  · rintro ⟨_, run⟩
    refine Evaluation.sound (program F facts) (answers := Derives F facts) (fun q c b a entry holds => ?_) run
    cases c with
    | hypothesis i =>
        obtain ⟨h, place, same, rfl⟩ := entry
        obtain rfl : h.output = a := holds
        exact .hypothesis (List.mem_of_getElem? place) same
    | fact a' =>
        obtain ⟨known, rfl⟩ := entry
        obtain rfl : a' = a := holds
        exact .fact known
    | inference s =>
        obtain ⟨found, matched, rfl⟩ := entry
        have covers := Found.covers_matched (ns := []) (fun _ mem => (List.not_mem_nil mem).elim) matched
        obtain ⟨v, agrees, condition, rfl, premises⟩ := instance_of_body _ covers (moded s).2 holds
        refine .inference s v ?_ condition premises
        rw [← fill_same (agrees.same fun n mem => covers n ((moded s).1 n mem))]
        exact (Found.matched_eq_some.mp matched).2
  · intro derived
    induction derived with
    | hypothesis mem same =>
        obtain ⟨i, place⟩ := List.getElem?_of_mem mem
        exact ⟨_, .enter (r := Citation.hypothesis i) (b := .yield _) ⟨_, place, same, rfl⟩ (.yield _)⟩
    | fact known => exact ⟨_, .enter (r := Citation.fact _) (b := .yield _) ⟨known, rfl⟩ (.yield _)⟩
    | @inference q s v same holds _ answers =>
        obtain ⟨found, matched, agrees⟩ := Found.matched_instance (found := []) (ns := []) (v := v) (depth := 0)
          (fun _ _ none => (nomatch none)) (fun _ mem => (List.not_mem_nil mem).elim) (moded s).1
        have covers := Found.covers_matched (ns := []) (fun _ mem => (List.not_mem_nil mem).elim) matched
        obtain ⟨_, run⟩ := evaluation_body holds _ agrees covers (moded s).2 answers
        exact ⟨_, .enter (r := Citation.inference s) ⟨found, same ▸ matched, rfl⟩ run⟩

/-- **Nothing is missing when an evaluation has ended.** A table keeps questions with answers that are found
(`supported`). It is closed: whatever the inferences ask for one of its questions, with the answers in the table, is a
question of the table, and whatever they conclude is an answer there. Then the answers of each of its questions are
exactly those that the inferences give. In particular a question without an answer in the table has none. -/
theorem kept_iff_derives [DecidableEq (Question K)] [DecidableEq (Term K)] (moded : ∀ s, (F.inference s).WellModed)
    (plan : SharedCalls.Effective (program F facts)) {table : CallTableReplay.Snapshot (Question K) (Term K)}
    (supported : CallTableReplay.Supported (program F facts) table)
    (closed : CallTableReplay.checkClosed plan table = true) {q : Question K} (asked : q ∈ table.requests) (a : Term K) :
    a ∈ table.read q ↔ Derives F facts q a :=
  (CallTableReplay.exact_at_supported plan supported closed asked a).trans
    ((exists_congr fun _ => walk_iff _).trans (evaluation_iff moded))

/-- **A question has at most one answer**, if at most one thing can answer it, and the same holds for every question
that is asked on the way. -/
theorem Derives.answer_unique (moded : ∀ s, (F.inference s).WellModed) {region : Set (Question K)}
    (closed : (program F facts).ClosedUnderCalls region)
    (once : ∀ {q} {c c' : Citation F} {b b'}, q ∈ region →
      (program F facts).entry q c b → (program F facts).entry q c' b' → c = c')
    {q : Question K} {a a' : Term K} (inside : q ∈ region)
    (first : Derives F facts q a) (second : Derives F facts q a') :
    a = a' := by
  obtain ⟨_, first⟩ := (evaluation_iff moded).mpr first
  obtain ⟨_, second⟩ := (evaluation_iff moded).mpr second
  refine Evaluation.answer_unique_within (focus := .call q) closed (fun inside entry entry' => ?_) inside first second
  obtain rfl := once inside entry entry'
  exact entry_unique entry entry'

end Program

/-! ## Examples -/

namespace Examples
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

/-- The operations of the simply typed λ-calculus, and a relation between three points. -/
inductive Op where
  | base | arrow | app | lam | same | zero | one | two | done
  deriving DecidableEq

/-- The unknowns of the inferences. -/
inductive Name where
  | f | a | A | B
  deriving DecidableEq

local notation "?" n => Term.node (Sum.inr n) Fields.nil
local notation "?" n "[x]" => Term.node (Sum.inr n) (Fields.cons 0 (Term.idx 0) Fields.nil)

/-! ### A type is found -/

/-- `f : A → B` and `a : A` give `f a : B`. -/
def app : Inference Op Name where
  premises := [.plain ⟨? .f, .node (.inl .arrow) (.cons 0 (? .A) (.cons 0 (? .B) .nil))⟩, .plain ⟨? .a, ? .A⟩]
  conclusion := ⟨.node (.inl .app) (.cons 0 (? .f) (.cons 0 (? .a) .nil)), ? .B⟩

/-- If `f x : B` for a fresh `x : A`, then `(λ x : A. f x) : A → B`. -/
def lam : Inference Op Name where
  premises := [{ binders := [? .A], hypotheses := [⟨⟨.idx 0, ? .A⟩, 0⟩], judgment := ⟨? .f [x], ? .B⟩ }]
  conclusion := ⟨.node (.inl .lam) (.cons 0 (? .A) (.cons 1 (? .f [x]) .nil)),
    .node (.inl .arrow) (.cons 0 (? .A) (.cons 0 (? .B) .nil))⟩

/-- The types of the simply typed λ-calculus. -/
def typing : Inferences Op where
  Site := Bool
  Names _ := Name
  inference s := bif s then app else lam

instance (s : typing.Site) : DecidableEq (typing.Names s) := inferInstanceAs (DecidableEq Name)

theorem typing_wellModed : ∀ s, (typing.inference s).WellModed
  | true => (by decide : app.WellModed)
  | false => (by decide : lam.WellModed)

/-- The type `o → o`. -/
def endo : Term Op := .node .arrow (.cons 0 (.node .base .nil) (.cons 0 (.node .base .nil) .nil))

/-- **Right**: the program finds the type `o → o` of `λ x : o. x`. -/
theorem identity_typed : ∃ trace, Evaluation (program typing fun _ _ => False)
    (.call ⟨[], [], .node .lam (.cons 0 (.node .base .nil) (.cons 1 (.idx 0) .nil))⟩) endo trace := by
  rw [evaluation_iff typing_wellModed]
  let v : Name → Term Op := fun n => match n with
    | .f => .idx 0
    | _ => .node .base .nil
  refine .inference (F := typing) false v rfl trivial fun p mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  exact .hypothesis (h := (⟨⟨.idx 0, .node .base .nil⟩, 0⟩ : Hypothesis (Term Op))) (List.mem_cons_self ..) rfl

/-! ### An unknown that no answer tells -/

/-- A relation with one inference. -/
def closing (I : Inference Op Name) : Inferences Op where
  Site := Unit
  Names _ := Name
  inference _ := I

instance (I : Inference Op Name) (s : (closing I).Site) : DecidableEq ((closing I).Names s) :=
  inferInstanceAs (DecidableEq Name)

/-- The three points. -/
def point (o : Op) : Term Op := .node o .nil

/-- The question whether two points are the same. -/
def same (t u : Term Op) : Term Op := .node .same (.cons 0 t (.cons 0 u .nil))

theorem same_right {t u t' u' : Term Op} (equal : same t u = same t' u') : u = u' := by
  injection equal with _ fields
  injection fields with _ _ fields
  injection fields

/-- **Wrong**: if `f` and `A` are the same, and `A` and `B`, then `f` and `B`. The point `A` is asked, and nothing tells
it. -/
def asked : Inference Op Name where
  premises := [.plain ⟨.node (.inl .same) (.cons 0 (? .f) (.cons 0 (? .A) .nil)), .node (.inl .done) .nil⟩,
    .plain ⟨.node (.inl .same) (.cons 0 (? .A) (.cons 0 (? .B) .nil)), .node (.inl .done) .nil⟩]
  conclusion := ⟨.node (.inl .same) (.cons 0 (? .f) (.cons 0 (? .B) .nil)), .node (.inl .done) .nil⟩

theorem asked_not_wellModed : ¬ asked.WellModed := by decide

/-- Two facts: zero and one are the same, and one and two. -/
def links (q : Question Op) (a : Term Op) : Prop :=
  a = point .done ∧ (q.input = same (point .zero) (point .one) ∨ q.input = same (point .one) (point .two))

/-- The inference gives a third one. -/
theorem asked_derives : Derives (closing asked) links ⟨[], [], same (point .zero) (point .two)⟩ (point .done) := by
  let v : Name → Term Op := fun n => match n with
    | .f => point .zero
    | .A => point .one
    | _ => point .two
  refine .inference (F := closing asked) () v rfl trivial fun p mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .fact ⟨rfl, .inl rfl⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact .fact ⟨rfl, .inr rfl⟩

/-- The question tells nothing about the point between the two. -/
theorem second_point {found : Found Op Name} {tree : Term Op}
    (matched : Found.matched [] 0 asked.conclusion.input tree = some found) : found.value .A = .idx 0 := by
  obtain ⟨equal, instance_⟩ := Found.matched_eq_some.mp matched
  have told : found = (determined 0 asked.conclusion.input).map fun n => (n, found.value n) := by
    conv_lhs => rw [equal, List.nil_append, ← instance_, proposals_fill]
    rfl
  rw [Found.value, told]
  rfl

/-- Matching does not find it. -/
theorem asked_not_found (a : Term Op) :
    ¬ ∃ trace, Evaluation (program (closing asked) links)
        (.call ⟨[], [], same (point .zero) (point .two)⟩) a trace := by
  rintro ⟨_, run⟩
  have sound := Evaluation.sound (program (closing asked) links)
    (answers := fun q _ => q.hypotheses = [] →
      q.input = same (point .zero) (point .one) ∨ q.input = same (point .one) (point .two))
    (fun q c b a entry holds none => by
      cases c with
      | hypothesis i =>
          obtain ⟨h, place, _⟩ := entry
          rw [none] at place
          cases place
      | fact _ => exact entry.1.2
      | inference _ =>
          obtain ⟨found, matched, rfl⟩ := entry
          obtain ⟨_, first, _⟩ := holds
          have between : found.value .A = .idx 0 := second_point matched
          have here : (q.hypotheses.filter fun _ => true).map (Hypothesis.map (Term.lift 0 0)) = [] := by rw [none]; rfl
          have wrong := first here
          change same _ (Term.substituteMany _ (found.value .A)) = _ ∨
              same _ (Term.substituteMany _ (found.value .A)) = _
            at wrong
          rw [between] at wrong
          rcases wrong with wrong | wrong <;> exact nomatch (show Term.idx _ = point _ from same_right wrong))
    run
  exact absurd (sound rfl) (by decide)

/-- **Right**: the same inference, where the answer to the first premise tells the second point. -/
def told : Inference Op Name where
  premises := [.plain ⟨? .f, ? .A⟩, .plain ⟨? .A, ? .B⟩]
  conclusion := ⟨? .f, ? .B⟩

theorem told_wellModed : told.WellModed := by decide

/-- One is the answer to zero, and two is the answer to one. -/
def next (q : Question Op) (a : Term Op) : Prop :=
  (q.input = point .zero ∧ a = point .one) ∨ (q.input = point .one ∧ a = point .two)

theorem told_found : ∃ trace, Evaluation (program (closing told) next)
    (.call ⟨[], [], point .zero⟩) (point .two) trace := by
  rw [evaluation_iff fun _ => told_wellModed]
  let v : Name → Term Op := fun n => match n with
    | .f => point .zero
    | .A => point .one
    | _ => point .two
  refine .inference (F := closing told) () v rfl trivial fun p mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .fact (.inl ⟨rfl, rfl⟩)
  · obtain rfl := List.mem_singleton.mp mem
    exact .fact (.inr ⟨rfl, rfl⟩)

/-! ### A side condition -/

/-- **Right**: the question gives two points, and the condition says that they are different. -/
def different : Inference Op Name where
  premises := []
  conclusion := ⟨.node (.inl .same) (.cons 0 (? .f) (.cons 0 (? .A) .nil)), .node (.inl .done) .nil⟩
  condition := ⟨[.f, .A], fun _ v => v .f ≠ v .A, fun same => by
    rw [same .f (by decide), same .A (by decide)]
    exact id⟩

theorem different_wellModed : different.WellModed := by decide

theorem fill_points {v : Name → Term Op} (m n : Name) :
    fill id v 0 (.node (.inl .same) (.cons 0 (.node (.inr m) .nil) (.cons 0 (.node (.inr n) .nil) .nil))) =
      same (v m) (v n) := by
  rw [fill, fillFields, fillFields, fillFields, fill_unknown, fill_unknown, lift_nothing, lift_nothing]
  rfl

/-- Two points have an answer if they are different, and only then. -/
theorem different_iff {t u : Term Op} :
    Derives (closing different) (fun _ _ => False) ⟨[], [], same t u⟩ (point .done) ↔ t ≠ u := by
  constructor
  · generalize asked : (⟨[], [], same t u⟩ : Question Op) = q
    generalize point .done = a
    intro derived
    cases derived with
    | hypothesis mem _ => subst asked; cases mem
    | fact none => exact none.elim
    | inference _ v input apart _ =>
        subst asked
        injection (fill_points .f .A).symm.trans input with _ fields
        injection fields with _ left fields
        injection fields with _ right _
        exact left ▸ right ▸ apart
  · intro apart
    exact .inference (F := closing different) () (fun | .f => t | _ => u) (fill_points .f .A) apart
      fun _ mem => nomatch mem

/-! ### A premise without some hypotheses -/

/-- The answer for a pair of equal points is the answer for the point. The premise sees all hypotheses or none. -/
def once (keep : Bool) : Inference Op Name where
  premises := [{ Premise.plain ⟨? .f, ? .A⟩ with keeps := fun _ => keep }]
  conclusion := ⟨.node (.inl .same) (.cons 0 (? .f) (.cons 0 (? .f) .nil)), ? .A⟩

/-- Suppose that the answer for zero is one. Then the pair of zeros has it too, if the premise sees the hypothesis, and
only then. -/
theorem once_iff {keep : Bool} : Derives (closing (once keep)) (fun _ _ => False)
    ⟨[], [⟨⟨point .zero, point .one⟩, 0⟩], same (point .zero) (point .zero)⟩ (point .one) ↔ keep = true := by
  constructor
  · intro derived
    by_contra none
    obtain rfl := Bool.eq_false_of_not_eq_true none
    have nothing : ∀ {q : Question Op} {a : Term Op}, Derives (closing (once false)) (fun _ _ => False) q a →
        q.hypotheses = [] → False := by
      intro q a derived
      induction derived with
      | hypothesis mem _ => intro empty; rw [empty] at mem; cases mem
      | fact none => exact none.elim
      | inference _ _ _ _ _ answers =>
          exact fun _ => answers _ (List.mem_singleton.mpr rfl)
            (by simp [once, Premise.plain, Premise.question, closing])
    generalize asked : (⟨[], [⟨⟨point .zero, point .one⟩, 0⟩], same (point .zero) (point .zero)⟩ : Question Op) = q
      at derived
    generalize point .one = a at derived
    cases derived with
    | hypothesis mem equal =>
        subst asked
        obtain rfl := List.mem_singleton.mp mem
        cases equal
    | fact none => exact none
    | inference _ _ _ _ answers =>
        exact nothing (answers _ (List.mem_singleton.mpr rfl)) (by simp [once, Premise.plain, Premise.question, closing])
  · rintro rfl
    refine .inference (F := closing (once true)) () (fun | .A => point .one | _ => point .zero)
      (fill_points .f .f) trivial fun p mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact .hypothesis (h := (⟨⟨point .zero, point .one⟩, 0⟩ : Hypothesis (Term Op))) (List.mem_cons_self ..) rfl

end Examples

end ModedInferences

end Mettapedia.GSLT.Compilation.Hosting.Premises
