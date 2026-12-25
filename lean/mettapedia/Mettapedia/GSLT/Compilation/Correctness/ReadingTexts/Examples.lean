module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Parser

/-!
# A small page of syntax

```
Sum   . Exp   ::= Num "+" Exp ;
_     . Exp   ::= Num ;
Lit   . Num   ::= Digits ;
Not   . Num   ::= "not" Num ;
Call  . Num   ::= Name "(" [Exp] ")" ;
[]    . [Exp] ::= ;
(:[]) . [Exp] ::= Exp ;
(:)   . [Exp] ::= Exp "," [Exp] ;
```

It has a coercion, a list that can be empty, and a fixed word that is spelled like a name. Each condition of the
theorems is needed: beside a text for which it holds stands one for which it does not hold, with another answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Examples

open JudgmentsWithProofs.PagesAboutTrees
open Mettapedia.GSLT.Parsing.CanonicalGrammar
open Mettapedia.Computability.RegularLanguages

def spelling (s : String) : GeneralizedRegex Char :=
  s.toList.foldr (fun c x => .comp (.letters (· == c)) x) .epsilon

def oneOrMore (set : Char → Bool) : GeneralizedRegex Char := .comp (.letters set) (.star (.letters set))

def sums : SyntaxPage where
  kinds := [⟨.space, .letters (· == ' ')⟩, ⟨.word "+", spelling "+"⟩, ⟨.word "not", spelling "not"⟩,
    ⟨.word "(", spelling "("⟩, ⟨.word ")", spelling ")"⟩, ⟨.word ",", spelling ","⟩,
    ⟨.token "Digits", oneOrMore Char.isDigit⟩, ⟨.token "Name", oneOrMore Char.isAlpha⟩]
  productions := [
    ⟨"Sum", "Exp", [.rule "Num", .fixed "+", .rule "Exp"]⟩,
    ⟨"_", "Exp", [.rule "Num"]⟩,
    ⟨"Lit", "Num", [.token "Digits"]⟩,
    ⟨"Not", "Num", [.fixed "not", .rule "Num"]⟩,
    ⟨"Call", "Num", [.token "Name", .fixed "(", .rule "[Exp]", .fixed ")"]⟩,
    ⟨"[]", "[Exp]", []⟩,
    ⟨"(:[])", "[Exp]", [.rule "Exp"]⟩,
    ⟨"(:)", "[Exp]", [.rule "Exp", .fixed ",", .rule "[Exp]"]⟩]
  root := "Exp"

def automaton : LexerAutomaton Char := .ofLetters (sums.kinds.map (·.words))

theorem automaton_recognizes : automaton.Recognizes (sums.kinds.map (·.words.language)) := by
  have recognizes := LexerAutomaton.ofLetters_recognizes (sums.kinds.map (·.words))
  rwa [List.map_map] at recognizes

/-! ## Words -/

/-- The kinds of words are found at once: `not` is the kind 2, a space the kind 0, and a name the kind 7. -/
theorem cut_not_nota : TokenizationDerivation (sums.kinds.map (·.words.rule)) 0 "not nota".toList
    ⟨[⟨2, "not".toList⟩, ⟨0, " ".toList⟩, ⟨7, "nota".toList⟩], [], none⟩ :=
  .next 0 _ ⟨2, 3⟩ ⟨[⟨0, " ".toList⟩, ⟨7, "nota".toList⟩], [], none⟩ ((lexOne_some_iff _ _ _).mp (by decide +kernel))
    (.next 3 _ ⟨0, 1⟩ ⟨[⟨7, "nota".toList⟩], [], none⟩ ((lexOne_some_iff _ _ _).mp (by decide +kernel))
      (.next 4 _ ⟨7, 4⟩ ⟨[], [], none⟩ ((lexOne_some_iff _ _ _).mp (by decide +kernel)) (.eof 8)))

theorem cut_nota : TokenizationDerivation (sums.kinds.map (·.words.rule)) 0 "nota".toList
    ⟨[⟨7, "nota".toList⟩], [], none⟩ :=
  .next 0 _ ⟨7, 4⟩ ⟨[], [], none⟩ ((lexOne_some_iff _ _ _).mp (by decide +kernel)) (.eof 4)

/-- Right: the text `not nota` has the fixed word `not` and the token `nota`. -/
theorem not_nota : Derivable (wordInferences sums.kinds automaton) (say .words [spelled "not nota",
    place theEnd [(.fixed "not", spelled "not nota"), (.lexeme "Name" "nota", spelled "nota")], theEnd]) :=
  (words_iff automaton_recognizes .finished _ _ _).mpr ⟨_, cut_not_nota, rfl, rfl⟩

/-- A text that is cut to its end has only these words. -/
theorem words_of_cut {text : List Char} {result : TokenizationResult Char}
    (cut : TokenizationDerivation (sums.kinds.map (·.words.rule)) 0 text result) (accepted : result.refusedAt = none)
    {items : List (Tok × TextTree automaton.State automaton.Class)} {E : TextTree automaton.State automaton.Class}
    (derived : Derivable (wordInferences sums.kinds automaton)
      (say .words [letters theEnd text, place theEnd items, E])) :
    items.map (·.1) = result.tokens.filterMap (wordOf sums.kinds) := by
  obtain ⟨other, derivation, same, _⟩ := (words_iff automaton_recognizes .finished _ _ _).mp derived
  obtain rfl := cut.deterministic derivation
  rw [ite_eq_left accepted] at same
  rw [(place_inj (z := .finished)).mp same, itemsOf_words]

/-- Wrong: the first word is not a token, although it is spelled like one. The kind that is written first is taken. -/
theorem not_is_no_name (E b b' : TextTree automaton.State automaton.Class) :
    ¬ Derivable (wordInferences sums.kinds automaton) (say .words [spelled "not nota",
      place theEnd [(.lexeme "Name" "not", b), (.lexeme "Name" "nota", b')], E]) := fun derived =>
  absurd (words_of_cut cut_not_nota rfl derived)
    (show ¬ [Tok.lexeme "Name" "not", .lexeme "Name" "nota"] = _ by decide +kernel)

/-- Wrong: `nota` is not cut into `not` and `a`. The longest word is taken. -/
theorem nota_is_one_word (E b b' : TextTree automaton.State automaton.Class) :
    ¬ Derivable (wordInferences sums.kinds automaton) (say .words [spelled "nota",
      place theEnd [(.fixed "not", b), (.lexeme "Name" "a", b')], E]) := fun derived =>
  absurd (words_of_cut cut_nota rfl derived) (show ¬ [Tok.fixed "not", .lexeme "Name" "a"] = _ by decide +kernel)

/-! ## Trees -/

section Trees
variable {S K : Type}

def number (s : String) : Tree := .node "Lit" [.leaf "Digits" s]

/-- The parse tree of `f(1, 2)`. -/
def call : Tree := .node "_" [.node "Call" [.leaf "Name" "f",
  .node "(:)" [.node "_" [number "1"], .node "(:[])" [.node "_" [number "2"]]]]]

/-- The coercions have left nothing in its tree, and the list is made of its members. -/
theorem value_call : (value call : TextTree S K) = make (.node "Call") [make .tokenText [quoted "Name", spelled "f"],
    make .listCons [value (number "1"), make .listCons [value (number "2"), make .listNil []]]] := rfl

theorem digits_1 : sums.grammar.lexeme "Digits" "1" :=
  ⟨⟨.token "Digits", oneOrMore Char.isDigit⟩, by simp [sums], rfl,
    (GeneralizedRegex.fullMatch_correct _ _).mp (by decide +kernel)⟩

theorem digits_2 : sums.grammar.lexeme "Digits" "2" :=
  ⟨⟨.token "Digits", oneOrMore Char.isDigit⟩, by simp [sums], rfl,
    (GeneralizedRegex.fullMatch_correct _ _).mp (by decide +kernel)⟩

theorem name_f : sums.grammar.lexeme "Name" "f" :=
  ⟨⟨.token "Name", oneOrMore Char.isAlpha⟩, by simp [sums], rfl,
    (GeneralizedRegex.fullMatch_correct _ _).mp (by decide +kernel)⟩

theorem number_derives {s : String} (word : sums.grammar.lexeme "Digits" s) :
    Derives sums.grammar "Exp" [.lexeme "Digits" s] (.node "_" [number s]) :=
  .node ⟨"_", "Exp", [.rule "Num"]⟩ (by decide +kernel) _ _ (.rule "Num" [.lexeme "Digits" s] _
    (.node ⟨"Lit", "Num", [.token "Digits"]⟩ (by decide +kernel) _ _ (.token "Digits" s word _ _ _ .nil)) _ [] _ .nil)

theorem call_derives : Derives sums.grammar "Exp" [.lexeme "Name" "f", .fixed "(", .lexeme "Digits" "1", .fixed ",",
    .lexeme "Digits" "2", .fixed ")"] call := by
  refine .node ⟨"_", "Exp", [.rule "Num"]⟩ (by decide +kernel) _ _ (.rule "Num" [.lexeme "Name" "f", .fixed "(",
    .lexeme "Digits" "1", .fixed ",", .lexeme "Digits" "2", .fixed ")"] _ ?_ _ [] _ .nil)
  refine .node ⟨"Call", "Num", [.token "Name", .fixed "(", .rule "[Exp]", .fixed ")"]⟩ (by decide +kernel) _ _
    (.token "Name" "f" name_f _ _ _ (.fixed "(" _ _ _ ?_))
  refine .rule "[Exp]" [.lexeme "Digits" "1", .fixed ",", .lexeme "Digits" "2"] _ ?_ _ [.fixed ")"] _
    (.fixed ")" _ _ _ .nil)
  refine .node ⟨"(:)", "[Exp]", [.rule "Exp", .fixed ",", .rule "[Exp]"]⟩ (by decide +kernel) _ _ ?_
  refine .rule "Exp" [.lexeme "Digits" "1"] _ (number_derives digits_1) _ _ _ (.fixed "," _ _ _ ?_)
  refine .rule "[Exp]" [.lexeme "Digits" "2"] _ ?_ _ [] _ .nil
  exact .node ⟨"(:[])", "[Exp]", [.rule "Exp"]⟩ (by decide +kernel) _ _
    (.rule "Exp" [.lexeme "Digits" "2"] _ (number_derives digits_2) _ [] _ .nil)

/-- The words `1`, `+` and `2`, each with a place. -/
def onePlusTwo (b : TextTree S K) : List (Tok × TextTree S K) :=
  [(.lexeme "Digits" "1", b), (.fixed "+", b), (.lexeme "Digits" "2", b)]

/-- Right: `1` is an expression in front of `+ 2`. With one inference for each production this is derived. -/
theorem one_before_plus (b : TextTree S K) : Derivable (plainInferences S K sums.productions) (say .reads
    [quoted "Exp", place theEnd (onePlusTwo b), place theEnd ((onePlusTwo b).drop 1), value (number "1")]) := by
  refine (reads_iff (G := sums.grammar) .finished (onePlusTwo b) ?_ _ _ _).mpr
    ⟨[(.lexeme "Digits" "1", b)], _, _, rfl, rfl, number_derives digits_1, rfl⟩
  simp only [onePlusTwo, List.forall_mem_cons]
  exact ⟨digits_1, trivial, digits_2, fun _ mem => (List.not_mem_nil mem).elim⟩

/-- The inferences do not look at the characters of a token again. So they have a tree for a word that the cut into
words never gives, and it is not a parse tree. For the words of a text `reads_iff` has its condition on them. -/
theorem word_not_checked (b : TextTree S K) :
    Derivable (plainInferences S K sums.productions)
        (say .reads [quoted "Num", place theEnd [(.lexeme "Digits" "x", b)], theEnd, value (number "x")]) ∧
      ¬ ∃ tree, Derives sums.grammar "Num" [.lexeme "Digits" "x"] tree := by
  constructor
  · exact (reads_iff (G := ⟨sums.productions, fun _ _ => True⟩) .finished _ (by simp [Stands]) _ _ _).mpr
      ⟨[(.lexeme "Digits" "x", b)], [], _, rfl, rfl, .node ⟨"Lit", "Num", [.token "Digits"]⟩ (by decide +kernel) _ _
        (.token "Digits" "x" trivial _ _ _ .nil), rfl⟩
  · rintro ⟨tree, sound⟩
    have no_word : ¬ sums.grammar.lexeme "Digits" "x" := by
      rintro ⟨kind, mem, name, member⟩
      simp only [sums, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at name
      exact absurd ((GeneralizedRegex.fullMatch_correct _ _).mpr member) (by decide +kernel)
    refine Derives.induction_with (G := sums.grammar)
      (fun c toks _ => c = "Num" → toks = [.lexeme "Digits" "x"] → False)
      (fun p mem toks kids _ items category same => ?_) sound rfl rfl
    simp only [SyntaxPage.grammar, sums, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try exact absurd category (by decide +kernel)
    · cases items with
      | token _ _ word => exact no_word ((Tok.lexeme.inj (List.cons.inj same).1).2 ▸ word)
    · cases items with
      | fixed => exact nomatch (List.cons.inj same).1
    · cases items with
      | token => exact absurd (Tok.lexeme.inj (List.cons.inj same).1).1 (by decide +kernel)
end Trees

/-! ## The next word -/

/-- What can come next in this page. -/
def sets : LookaheadSets where
  nullable := ["[Exp]"]
  first _ := [.token "Digits", .fixed "not", .token "Name"]
  follow c := if c = "Num" then [.fixed "+", .fixed ",", .fixed ")", .theEnd] else [.fixed ",", .fixed ")", .theEnd]

theorem closed : sets.Closed sums.productions sums.root := by decide +kernel

/-- The end of a coercion is checked. -/
def tables : Tables := .ofSets sets fun p => p.label == "_"

theorem cover : tables.Cover sums.productions sums.root := Tables.ofSets_cover closed _

theorem cut_call : TokenizationDerivation (sums.kinds.map (·.words.rule)) 0 "f(1, 2)".toList
    ⟨[⟨7, "f".toList⟩, ⟨3, "(".toList⟩, ⟨6, "1".toList⟩, ⟨5, ",".toList⟩, ⟨0, " ".toList⟩, ⟨6, "2".toList⟩,
      ⟨4, ")".toList⟩], [], none⟩ := by
  refine (tokenizeFrom_eq_iff _ _ _ _).mp ?_
  decide +kernel

/-- Right: `f(1, 2)` has the tree `(Call f (1 2))`. -/
theorem call_tree : Derivable (parser sums automaton tables) (say .tree [spelled "f(1, 2)", value call]) :=
  (tree_iff automaton_recognizes cover .finished _ _).mpr ⟨rfl, _, call, cut_call, rfl, call_derives, rfl⟩

/-- Wrong: a text that begins with `+` has words, but no tree. -/
theorem plus_has_no_tree (T : TextTree automaton.State automaton.Class) :
    ¬ Derivable (parser sums automaton tables) (say .tree [spelled "+1", T]) := by
  intro derived
  obtain ⟨_, result, tree, derivation, _, sound, _⟩ := (tree_iff automaton_recognizes cover .finished _ _).mp derived
  have cut : TokenizationDerivation (sums.kinds.map (·.words.rule)) 0 "+1".toList
      ⟨[⟨1, "+".toList⟩, ⟨6, "1".toList⟩], [], none⟩ := (tokenizeFrom_eq_iff _ _ _ _).mp (by decide +kernel)
  obtain rfl := cut.deterministic derivation
  rcases sound.first .theEnd with first | ⟨_, empty⟩
  · exact absurd (LookaheadSets.mem_begins closed first) (by decide +kernel)
  · exact absurd empty (by decide +kernel)

/-- Wrong: a text that is not finished has no tree yet, although `f(1, 2)` has one when it is finished. -/
theorem no_tree_yet (T : TextTree automaton.State automaton.Class) : ¬ Derivable (parser sums automaton tables)
    (say .tree [letters Ending.unfinished.place "f(1, 2)".toList, T]) := by
  intro derived
  cases ((tree_iff automaton_recognizes cover .unfinished _ _).mp derived).1

section Next
variable {S K : Type}

/-- Wrong: in front of `+` the category `Exp` has not all its trees with choices. The tree of `one_before_plus` is
missing, since `+` cannot come behind `Exp`, and this is checked at the end of the coercion. So `chosen_iff` needs its
condition on what comes behind. -/
theorem not_before_plus (b : TextTree S K) : ¬ Derivable (chosenInferences S K sums.productions tables) (say .reads
    [quoted "Exp", place theEnd (onePlusTwo b), place theEnd ((onePlusTwo b).drop 1), value (number "1")]) := by
  intro derived
  obtain ⟨p, mem, category, _, check, ts, _, same⟩ := chosen_last (z := .finished) ((derivable_iff _ _).mp derived)
  simp only [sums, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (Head.node.inj (make_inj.mp same).1) (by decide +kernel)
  · have follows : Lookahead.fixed "+" = .unfinished ∨ Lookahead.fixed "+" ∈ sets.follow "Exp" :=
      follows_last (z := .finished) (check (by decide +kernel))
    exact absurd follows (by decide +kernel)
  all_goals exact absurd category (by decide +kernel)

/-- Right: in front of `)` it has them. -/
theorem before_bracket (b : TextTree S K) : Derivable (chosenInferences S K sums.productions tables) (say .reads
    [quoted "Exp", place theEnd [(.lexeme "Digits" "1", b), (.fixed ")", b)], place theEnd [(.fixed ")", b)],
      value (number "1")]) := by
  have behind : Follow sums.productions sums.root "Exp" (.fixed ")") :=
    .last (p := ⟨"(:[])", "[Exp]", [.rule "Exp"]⟩) (before := []) (by decide +kernel) rfl
      (fun _ mem => (List.not_mem_nil mem).elim)
      (.within (p := ⟨"Call", "Num", [.token "Name", .fixed "(", .rule "[Exp]", .fixed ")"]⟩)
        (before := [.token "Name", .fixed "("]) (by decide +kernel) rfl (.fixed ")" []))
  exact (derivable_iff _ _).mpr (chosen_of_derives (G := sums.grammar) cover .finished (number_derives digits_1)
    [(.lexeme "Digits" "1", b)] [(.fixed ")", b)] rfl behind)

/-- Right and wrong: the empty list in `f()` is derived with one inference for each production. If the inferences are
written only for the first words of the productions, then it is lost, since the text of its production is empty. So
`Predicts` has a second case. -/
theorem empty_list_lost (b : TextTree S K) :
    Derivable (plainInferences S K sums.productions)
        (say .reads [quoted "[Exp]", place theEnd [(.fixed ")", b)], place theEnd [(.fixed ")", b)],
          make .listNil []]) ∧
      ¬ Derivable (chosenInferences S K sums.productions { tables with starts := fun p n => n ∈ sets.begins p.rhs })
        (say .reads [quoted "[Exp]", place theEnd [(.fixed ")", b)], place theEnd [(.fixed ")", b)],
          make .listNil []]) := by
  constructor
  · exact (reads_iff (G := sums.grammar) .finished _ (by simp [Stands]) _ _ _).mpr
      ⟨[], _, .node "[]" [], rfl, rfl, .node ⟨"[]", "[Exp]", []⟩ (by decide +kernel) _ _ .nil, rfl⟩
  · intro derived
    obtain ⟨p, mem, category, starts, _⟩ := chosen_last (z := .finished) ((derivable_iff _ _).mp derived)
    replace starts : Lookahead.fixed ")" ∈ sets.begins p.rhs := starts
    simp only [sums, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert category starts <;> decide +kernel
end Next

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Examples
