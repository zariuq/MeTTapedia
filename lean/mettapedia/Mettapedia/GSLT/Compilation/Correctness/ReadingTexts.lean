module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Parser
public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Examples

/-!
# Parsers as inferences

A page of syntax says how the texts of a language are written: with which kinds of words, and with which productions.
Here such a page becomes a page of inferences. What they derive about a text of characters are its words and its trees.
So a machine that derives judgments also reads texts, and what is proved about the machine holds for its parsers.

* `PagesAboutTrees.derivable_iff` (`JudgmentsWithProofs`): if the judgments of a page are about trees, then it derives
  exactly what can be made with its inferences. The other theorems go through the inferences one by one.
* `words_iff` (`Words`): the words of a text are derived. They are the longest ones, and of two kinds with the same word
  the earlier one is preferred. This is the meaning of `TokenizationDerivation`, and nothing else is derived. One
  automaton reads the text for all kinds. It has to recognize their languages (`LexerAutomaton.Recognizes`). Every page
  has such an automaton (`LexerAutomaton.ofLetters_recognizes`), and its states can be made simpler as long as they
  still stand for the same languages (`LexerAutomaton.recognizes_of_states`).
* `reads_iff` (`Trees`): with one inference for each production exactly the parse trees are derived, for every text
  between two places. If a text has two trees, then both are derived.
* `chosen_iff` (`NextWord`): the inferences can be written once for each word that comes next, so that the word chooses
  among the productions of a category. This takes tables of words. If they have the words that can come next, then no
  tree of a whole text is lost. `Tables.ofSets_cover`: this is so for all finite sets that are closed under the
  productions, and a computation decides whether they are.
* `tree_iff` (`Parser`): the parser of a page derives for a text of characters exactly the trees of its parse trees. A
  text that is not finished has no tree yet. `execution_agreement`: so the translated program answers with these trees.
* `Examples`: a page with a coercion, a list and a word that is spelled like a name. Each condition of the theorems is
  needed: without it a tree is missing, or one is too many.
-/
