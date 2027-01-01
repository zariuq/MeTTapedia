module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.FiniteReading
public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Examples

/-!
# Distinguishing lexical policies at the level of derived trees

The word "if" is both a keyword and a name and can be split as
"i" followed by "f". The grammar accepts the latter two readings
only. A single longest ordered choice prevents both parses. Marking
all accepting definitions restores both without accepting a keyword
as a name or weakening the grammar.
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
open Mettapedia.Computability.RegularLanguages.Lexical

namespace Alternatives.Controls

open Examples (oneOrMore spelling)

def split : Production := ⟨"Pair","Expr",[.fixed "i",.fixed "f"]⟩
def name : Production := ⟨"Identifier","Expr",[.token "Name"]⟩

def page : SyntaxPage where
  kinds := [⟨.word "if",spelling "if"⟩,⟨.word "i",spelling "i"⟩,⟨.word "f",spelling "f"⟩,
    ⟨.token "Name",oneOrMore Char.isAlpha⟩]
  productions := [split,name]
  root := "Expr"

def sets : LookaheadSets where
  nullable := []
  first _ := [.fixed "i",.token "Name"]
  follow _ := [.theEnd]

theorem closed : sets.Closed page.productions page.root := by decide +kernel

def tables : Tables := .ofSets sets fun p => p.label == "Pair"

theorem cover : tables.Cover page.productions page.root := Tables.ofSets_cover closed _

def scanner := marksOf page.kinds

theorem correct : scanner.Recognizes (rulesOf page.kinds) := marksOf_correct _

abbrev Output := TextTree scanner.project.State scanner.project.Class

theorem keyword_blocks (T : Output) :
    ¬ Derivable (parser page scanner.project tables)
      (say .tree [letters Ending.finished.place "if".toList,T]) := by
  intro h
  obtain ⟨_,r,occurs,_,parsed,parse,_⟩ := (fused_tree_iff correct cover .finished _ T).mp h
  have keyword : scanner.enumerate (fun _ => ()) 0 "if".toList =
      [⟨[⟨0,"if".toList⟩],[],none⟩] := by
    rw [Recognizer.enumerate,correct.ordered_singleton]
    decide +kernel
  rw [keyword] at occurs
  obtain rfl := List.mem_singleton.mp occurs
  rcases parse.first .theEnd with first | ⟨_,empty⟩
  · exact absurd (LookaheadSets.mem_begins closed first) (by decide +kernel)
  · exact absurd empty (by decide +kernel)

def pairTree : Tree := .node "Pair" []
def idTree : Tree := .node "Identifier" [.leaf "Name" "if"]

theorem split_path :
    Path (rulesOf page.kinds) id 0 "if".toList
      ⟨[⟨1,"i".toList⟩,⟨2,"f".toList⟩],[],none⟩ := by
  exact .step (m := ⟨1,1⟩) (r := ⟨[⟨2,"f".toList⟩],[],none⟩)
    ((correct.decision id _ _).mp (by decide +kernel))
    (.step (m := ⟨2,1⟩) (r := ⟨[],[],none⟩)
      ((correct.decision id _ _).mp (by decide +kernel)) (.endOfText _))

theorem name_path :
    Path (rulesOf page.kinds) id 0 "if".toList ⟨[⟨3,"if".toList⟩],[],none⟩ :=
  .step (m := ⟨3,2⟩) (r := ⟨[],[],none⟩)
    ((correct.decision id _ _).mp (by decide +kernel)) (.endOfText _)

theorem split_tree :
    Accepts page tables scanner id unchanged none .finished "if".toList (value pairTree : Output) := by
  rw [accepts_iff correct cover id (unchanged_valid page)]
  exact ⟨rfl,_,split_path,rfl,pairTree,
    .node split (by simp [SyntaxPage.grammar,page]) _ _ (.fixed _ _ _ _ (.fixed _ _ _ _ .nil)),rfl⟩

theorem name_tree :
    Accepts page tables scanner id unchanged none .finished "if".toList (value idTree : Output) := by
  have word : page.grammar.lexeme "Name" "if" :=
    ⟨⟨.token "Name",oneOrMore Char.isAlpha⟩,by simp [page],rfl,
      (GeneralizedRegex.fullMatch_correct _ _).mp (by decide +kernel)⟩
  rw [accepts_iff correct cover id (unchanged_valid page)]
  exact ⟨rfl,_,name_path,rfl,idTree,
    .node name (by simp [SyntaxPage.grammar,page]) _ _ (.token _ _ word _ _ _ .nil),rfl⟩

theorem unfinished (T : Output) :
    ¬ Accepts page tables scanner id unchanged none .unfinished "if".toList T := by
  intro h
  cases h.1

theorem distinct : (value pairTree : Output) ≠ value idTree := by
  intro same
  have wrong : "Pair" = "Identifier" := Head.node.inj (make_inj.mp same).1
  exact absurd wrong (by decide +kernel)

end Alternatives.Controls

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
