module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Words
public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.NextWord

/-!
# The parser of a page of syntax

A page of syntax has kinds of words, productions, and the category of a whole text. Its parser has three groups of
inferences: some cut a text into words, some read trees from the words with a choice by the next word, and a few say
what a whole text is.

What is derived for a text of characters are exactly the trees of its parse trees, after it was cut into longest words
(`tree_iff`). This holds for every page of syntax, for every automaton that belongs to its kinds of words, and for all
tables that have the words that can come next, for example those of finite sets that are closed under the productions
(`Tables.ofSets_cover`). The translated program of the parser finds these trees (`execution_agreement`).

A program in MeTTa writes the parser of a page. That the MeTTa program computes such sets and such an automaton is not
said.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReadingTexts

open JudgmentsWithProofs (plain)
open JudgmentsWithProofs.PagesAboutTrees
open FamilyFormation (programWith)
open Mettapedia.GSLT.Compilation.Hosting.Premises (CallReturn.Evaluation)
open Mettapedia.GSLT.Parsing.CanonicalGrammar
open Mettapedia.Computability.RegularLanguages

/-- **A page of syntax**: the kinds of words, of which an earlier one is preferred, the productions, and the category of
a whole text. -/
structure SyntaxPage where
  kinds : List Kind
  productions : List Production
  root : String

/-- The productions, and the words of the tokens. -/
def SyntaxPage.grammar (P : SyntaxPage) : Grammar :=
  ⟨P.productions, fun k s => ∃ kind ∈ P.kinds, kind.name = .token k ∧ s.toList ∈ kind.words.language⟩

inductive StartSite
  | tree | endAt | wholeEnd | wholeUnfinished

/-- `(tree P T)`: the text at the place `P` has the tree `T`. The words have to go on to the end of the text, and so
does the tree. -/
def startInference (S K : Type) (root : String) : StartSite → TextInference S K
  | .tree => ⟨[say .words [un .p, un .w, un .z], say .whole [un .z], say .reads [quoted root, un .w, un .e, un .t],
      say .endAt [un .e]], [], say .tree [un .p, un .t]⟩
  | .endAt => ⟨[], [], say .endAt [theEnd]⟩
  | .wholeEnd => ⟨[], [], say .whole [theEnd]⟩
  | .wholeUnfinished => ⟨[], [], say .whole [make .unfinished []]⟩

section Parser
variable (P : SyntaxPage) (A : LexerAutomaton Char) (t : Tables)

def parserInference : WordSite A ⊕ ChosenSite P.productions t ⊕ StartSite → TextInference A.State A.Class :=
  Sum.elim (wordInference P.kinds A)
    (Sum.elim (chosenInference A.State A.Class P.productions t) (startInference A.State A.Class P.root))

/-- **The parser of a page.** -/
def parser : TextPage A.State A.Class := page (parserInference P A t)

/-! ## The three groups -/

def JudgmentName.IsWords : JudgmentName → Prop
  | .words | .taken | .between | .cut | .step | .classOf => True
  | _ => False

def JudgmentName.IsTrees : JudgmentName → Prop
  | .reads | .wordAt | .tokenAt | .follows => True
  | _ => False

variable {P A t}

theorem words_conclusion (i : WordSite A) : (nameOf (wordInference P.kinds A i).conclusion).IsWords := by
  cases i with
  | step a k => rw [wordInference]; split <;> trivial
  | _ => trivial

theorem words_ask (i : WordSite A) : ∀ a ∈ (wordInference P.kinds A i).asks, (nameOf a).IsWords := by
  intro a mem
  cases i with
  | step s k =>
    rw [wordInference] at mem
    split at mem
    · exact (List.not_mem_nil mem).elim
    · obtain rfl := List.mem_singleton.mp mem
      trivial
  | wordsEnd | wordsUnfinished | takenNothing | betweenNothing | cutEnd | cutUnfinished | classOf =>
    exact (List.not_mem_nil mem).elim
  | words | takenSpace | takenWord | takenToken | between | cut =>
    simp only [wordInference, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial

theorem trees_conclusion {S K : Type} (i : ChosenSite P.productions t) :
    (nameOf (chosenInference S K P.productions t i).conclusion).IsTrees := by
  cases i with
  | production p _ n _ =>
    obtain ⟨first, conclusion, _⟩ := chosenProduction_among (S := S) (K := K) p n (t.checked p)
    rw [chosenInference, conclusion]
    trivial
  | wordAt | tokenAt | follows => trivial

theorem premises_ask {S K : Type} : ∀ (rhs : List Sym) (p : Pattern S K) (i : Nat),
    ∀ a ∈ premises p i rhs, (nameOf a).IsTrees
  | [], _, _, _, mem => (List.not_mem_nil mem).elim
  | s :: rest, p, i, a, mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · cases s <;> trivial
      · exact premises_ask rest _ _ a mem

theorem trees_ask {S K : Type} (i : ChosenSite P.productions t) :
    ∀ a ∈ (chosenInference S K P.productions t i).asks, (nameOf a).IsTrees := by
  intro a mem
  cases i with
  | production p _ n _ =>
    obtain ⟨first, _, among⟩ := chosenProduction_among (S := S) (K := K) p n (t.checked p)
    rcases List.mem_append.mp (among a mem) with mem | mem
    · exact premises_ask _ _ _ a mem
    · split at mem
      · obtain rfl := List.mem_singleton.mp mem
        trivial
      · exact (List.not_mem_nil mem).elim
  | wordAt | tokenAt | follows => exact (List.not_mem_nil mem).elim

theorem JudgmentName.IsWords.not_trees : ∀ {name : JudgmentName}, name.IsWords → ¬ name.IsTrees
  | .words, _, wrong | .taken, _, wrong | .between, _, wrong | .cut, _, wrong | .step, _, wrong
  | .classOf, _, wrong => wrong

/-- The judgments about words are derived by the first group. -/
theorem of_words {j : TextJudgment A.State A.Class} (derived : Derived (parserInference P A t) j)
    (mine : (nameOf j).IsWords) : Derived (wordInference P.kinds A) j :=
  derived.of_own JudgmentName.IsWords
    (fun
      | .inl i, _ => ⟨i, rfl⟩
      | .inr (.inl i), wrong => (wrong.not_trees (trees_conclusion i)).elim
      | .inr (.inr i), wrong => by cases i <;> exact wrong.elim)
    words_ask mine

/-- The judgments about trees are derived by the second group. -/
theorem of_trees {j : TextJudgment A.State A.Class} (derived : Derived (parserInference P A t) j)
    (mine : (nameOf j).IsTrees) : Derived (chosenInference A.State A.Class P.productions t) j :=
  derived.of_own JudgmentName.IsTrees
    (fun
      | .inl i, wrong => ((words_conclusion i).not_trees wrong).elim
      | .inr (.inl i), _ => ⟨i, rfl⟩
      | .inr (.inr i), wrong => by cases i <;> exact wrong.elim)
    trees_ask mine

/-- The other judgments are concluded by the third group. -/
theorem of_start {j : TextJudgment A.State A.Class} (derived : Derived (parserInference P A t) j)
    (words : ¬ (nameOf j).IsWords) (trees : ¬ (nameOf j).IsTrees) :
    ∃ (i : StartSite) (v : Unknown → TextTree A.State A.Class),
      fillIn v (startInference A.State A.Class P.root i).conclusion = j ∧
        ∀ a ∈ (startInference A.State A.Class P.root i).asks, Derived (parserInference P A t) (fillIn v a) := by
  obtain ⟨i, v, rfl, asks, _⟩ := derived.last
  match i with
  | .inl i => exact (words (words_conclusion i)).elim
  | .inr (.inl i) => exact (trees (trees_conclusion i)).elim
  | .inr (.inr i) => exact ⟨i, v, rfl, asks⟩

theorem tree_last {p T : TextTree A.State A.Class} (derived : Derived (parserInference P A t) (say .tree [p, T])) :
    ∃ w z e, Derived (parserInference P A t) (say .words [p, w, z]) ∧
      Derived (parserInference P A t) (say .whole [z]) ∧
        Derived (parserInference P A t) (say .reads [quoted P.root, w, e, T]) ∧
          Derived (parserInference P A t) (say .endAt [e]) := by
  obtain ⟨i, v, same, asks⟩ := of_start derived id id
  cases i with
  | tree =>
    simp only [startInference, List.forall_mem_cons, fillIn_say, List.map_cons, List.map_nil, fill_un, fill_leaf,
      say_inj, List.cons.injEq, and_true, true_and] at same asks
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨_, _, _, asks.1, asks.2.1, asks.2.2.1, asks.2.2.2.1⟩
  | endAt | wholeEnd | wholeUnfinished => exact nomatch (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1

theorem whole_last {z : TextTree A.State A.Class} (derived : Derived (parserInference P A t) (say .whole [z])) :
    z = theEnd ∨ z = make .unfinished [] := by
  obtain ⟨i, v, same, _⟩ := of_start derived id id
  cases i with
  | wholeEnd =>
    simp only [startInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, say_inj, List.cons.injEq, and_true,
      true_and] at same
    exact .inl same.symm
  | wholeUnfinished =>
    simp only [startInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, say_inj, List.cons.injEq, and_true,
      true_and] at same
    exact .inr same.symm
  | endAt | tree => exact nomatch (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1

theorem endAt_last {e : TextTree A.State A.Class} (derived : Derived (parserInference P A t) (say .endAt [e])) :
    e = theEnd := by
  obtain ⟨i, v, same, _⟩ := of_start derived id id
  cases i with
  | endAt =>
    simp only [startInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, say_inj, List.cons.injEq, and_true,
      true_and] at same
    exact same.symm
  | wholeEnd | wholeUnfinished | tree => exact nomatch (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1

/-! ## From the characters to the trees -/

/-- The words that were cut are words of the grammar. -/
theorem itemsOf_stand (e : TextTree A.State A.Class) (remaining : List Char) {tokens : List (LexerToken Char)}
    (valid : ∀ token ∈ tokens, token.Valid (P.kinds.map (·.words.rule))) :
    ∀ i ∈ itemsOf P.kinds e remaining tokens, Stands P.grammar i.1 := by
  intro i mem
  have word : i.1 ∈ tokens.filterMap (wordOf P.kinds) :=
    itemsOf_words P.kinds e remaining tokens ▸ List.mem_map_of_mem mem
  obtain ⟨token, inside, same⟩ := List.mem_filterMap.mp word
  obtain ⟨kind, here, named⟩ := Option.bind_eq_some_iff.mp same
  obtain ⟨_, rule, there, member⟩ := valid token inside
  rw [List.getElem?_map, here] at there
  obtain rfl := Option.some.inj there
  cases name : kind.name with
  | space => rw [name] at named; exact nomatch named
  | word w =>
    rw [name] at named
    rw [← (Option.some.inj named : Tok.fixed w = i.1)]
    trivial
  | token k =>
    rw [name] at named
    rw [← (Option.some.inj named : Tok.lexeme k (String.ofList token.text) = i.1)]
    refine ⟨kind, List.mem_of_getElem? here, name, ?_⟩
    rw [String.toList_ofList]
    exact member

theorem refusedAt_iff {rules : List (LexerRule Char)} {text : List Char} {offset : Nat}
    {result : TokenizationResult Char} (derivation : TokenizationDerivation rules offset text result) :
    result.refusedAt = none ↔ result.remaining = [] := by
  rw [← (tokenizeFrom_eq_iff rules offset text result).mpr derivation]
  exact tokenizeFrom_complete_iff rules offset text

/-- **What is derived for a text of characters**: exactly the trees of its parse trees, after it was cut into longest
words. A text that is not finished has no tree yet. -/
theorem tree_iff (correct : A.Recognizes (P.kinds.map (·.words.language))) (cover : t.Cover P.productions P.root)
    (z : Ending) (text : List Char) (T : TextTree A.State A.Class) :
    Derivable (parser P A t) (say .tree [letters z.place text, T]) ↔
      z = .finished ∧ ∃ result parsed, TokenizationDerivation (P.kinds.map (·.words.rule)) 0 text result ∧
        result.refusedAt = none ∧
          Derives P.grammar P.root (result.tokens.filterMap (wordOf P.kinds)) parsed ∧ T = value parsed := by
  refine (derivable_iff _ _).trans ⟨fun derived => ?_, ?_⟩
  · obtain ⟨w, y, e, words, whole, reads, last⟩ := tree_last derived
    obtain ⟨result, derivation, rfl, rfl⟩ :=
      (words_iff correct z text w y).mp ((derivable_iff _ _).mpr (of_words words trivial))
    obtain rfl := endAt_last last
    have complete : result.remaining = [] :=
      (whole_last whole).elim
        (fun same => ending_inj (d := theEnd) (fun _ wrong => nomatch (make_inj.mp wrong).1) same.symm)
        fun same => ending_inj (d := make .unfinished []) (fun _ wrong => nomatch (make_inj.mp wrong).1) same.symm
    have accepted := (refusedAt_iff derivation).mpr complete
    have plain := (plain_of_chosen (of_trees reads trivial)).resolve_left fun ⟨_, same⟩ => nomatch (say_inj.mp same).1
    rw [ite_eq_left accepted] at plain
    obtain ⟨first, rest, parsed, same, here, sound, rfl⟩ := trees_mean (G := P.grammar) z plain _ _ rfl P.root _ rfl rfl
      (itemsOf_stand z.place result.remaining derivation.tokens_valid)
    match rest, z, here with
    | [], .finished, _ =>
      refine ⟨rfl, result, parsed, derivation, accepted, ?_, rfl⟩
      rw [← itemsOf_words P.kinds (Ending.finished.place : TextTree A.State A.Class) result.remaining, same,
        List.append_nil]
      exact sound
    | [], .unfinished, here => exact nomatch (make_inj.mp here).1
    | (w, b) :: rest, z, here => exact (ending_ne_wordPlace .finished b _ w here).elim
  · rintro ⟨rfl, result, parsed, derivation, accepted, sound, rfl⟩
    have complete := (refusedAt_iff derivation).mp accepted
    have words := (derivable_iff _ _).mp ((words_iff correct .finished text _ _).mpr ⟨result, derivation, rfl, rfl⟩)
    have reads := chosen_of_derives (S := A.State) (K := A.Class) (G := P.grammar) cover .finished sound
      (itemsOf P.kinds Ending.finished.place result.remaining result.tokens) [] (itemsOf_words ..) .root
    rw [ite_eq_left accepted, complete] at words
    rw [List.append_nil, complete] at reads
    have whole : Derived (parserInference P A t) (say .whole [theEnd]) :=
      .of (.inr (.inr .wholeEnd)) (fun _ => theEnd) (by simp [parserInference, startInference])
        (by simp [parserInference, startInference]) (by simp [parserInference, startInference])
    have last : Derived (parserInference P A t) (say .endAt [theEnd]) :=
      .of (.inr (.inr .endAt)) (fun _ => theEnd) (by simp [parserInference, startInference])
        (by simp [parserInference, startInference]) (by simp [parserInference, startInference])
    refine .of (.inr (.inr .tree)) (fun
        | .p => letters theEnd text
        | .w => place theEnd (itemsOf P.kinds theEnd [] result.tokens)
        | .t => value parsed
        | _ => theEnd) (by simp [parserInference, startInference, Ending.place]) ?_
      (by simp [parserInference, startInference])
    have first := words.along (more := parserInference P A t) .inl fun _ => rfl
    have second := reads.along (more := parserInference P A t) (fun i => .inr (.inl i)) fun _ => rfl
    simpa [parserInference, startInference] using ⟨first, whole, second, last⟩

/-- **The translated parser is the grammar.** The program that the general translation gives for the parser of a page
answers `(tree P T)` exactly if `T` is the tree of a parse tree of the text. -/
theorem execution_agreement (correct : A.Recognizes (P.kinds.map (·.words.language)))
    (cover : t.Cover P.productions P.root) (C : GuardedPremises.Interpretation (alone (Head A.State A.Class)))
    (z : Ending) (text : List Char) (T : TextTree A.State A.Class) :
    (∃ run, CallReturn.Evaluation (programWith (parser P A t).logic (alone (Head A.State A.Class)) C Different)
        (.call ⟨[], [], plain (say .tree [letters z.place text, T])⟩) () run) ↔
      z = .finished ∧ ∃ result parsed, TokenizationDerivation (P.kinds.map (·.words.rule)) 0 text result ∧
        result.refusedAt = none ∧
          Derives P.grammar P.root (result.tokens.filterMap (wordOf P.kinds)) parsed ∧ T = value parsed :=
  (execution_iff _ C _).trans (tree_iff correct cover z text T)
end Parser

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
