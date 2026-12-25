module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.PagesAboutTrees
public import Mettapedia.GSLT.Parsing.FirstAndFollow

/-!
# Texts as trees

The inferences of a parser speak of places in a text. A place is the text from there on, as a tree: `letters` for a text
of characters, `place` for a text of words. In a text of words each word also has the place where it begins, so the
characters of a token can be found again.

`value` is the tree of a parse tree. A coercion has the tree of its category, and a list is made of its members.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReadingTexts

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open JudgmentsWithProofs (Page)
open JudgmentsWithProofs.PagesAboutTrees
open Mettapedia.GSLT.Parsing.CanonicalGrammar (Tok Tree Lookahead lookahead)

/-! ## Names -/

/-- The heads of the trees. `S` has the states of the automaton for the words, and `K` the classes of characters. -/
inductive Head (S K : Type)
  /-- The end of a text. -/
  | theEnd
  /-- The end of a text that is not finished. -/
  | unfinished
  | letter
  | word
  | token
  /-- No word was found. -/
  | nothing
  | found
  | space
  | listNil
  | listCons
  | tokenText
  | node (label : String)
  | quoted (text : String)
  | character (c : Char)
  | state (s : S)
  | characterClass (k : K)

/-- The names of the judgments. -/
inductive JudgmentName
  | words | taken | between | cut | step | classOf
  | reads | wordAt | tokenAt | follows
  | whole | endAt | tree

/-- The unknowns of the inferences. -/
inductive Unknown
  | b | c | d | e | f | k | p | q | r | s | t | w | x | z
  /-- The place in front of the symbol `i` of a production. -/
  | here (i : Nat)
  /-- The tree of the symbol `i`. -/
  | tree (i : Nat)
  /-- The place where the token `i` begins. -/
  | begins (i : Nat)
  /-- The characters of the token `i`. -/
  | text (i : Nat)
  deriving DecidableEq

/-- A tree without unknowns. -/
abbrev TextTree (S K : Type) := Closed (Head S K)

/-- A tree in an inference. -/
abbrev Pattern (S K : Type) := Tm (unknowns (Head S K) Unknown) []

/-- A judgment in an inference. -/
abbrev PatternJudgment (S K : Type) := Judgment JudgmentName (unknowns (Head S K) Unknown) []

/-- A judgment without unknowns. -/
abbrev TextJudgment (S K : Type) := Judgment JudgmentName (alone (Head S K)) []

abbrev TextInference (S K : Type) := Inference (Head S K) JudgmentName Unknown

abbrev TextPage (S K : Type) := Page (operations (Head S K)) (judgments JudgmentName) tests

section Texts
variable {S K V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend (operations (Head S K))) V)}
  {Γ : List (Ty sorts V)}

abbrev quoted (s : String) : Tm B Γ := make (.quoted s) []

abbrev theEnd : Tm B Γ := make .theEnd []

/-! ## Places in a text -/

/-- A text of characters from a place on. -/
def letters (z : Tm B Γ) : List Char → Tm B Γ
  | [] => z
  | c :: cs => make .letter [make (.character c) [], letters z cs]

/-- The characters of a token. -/
def spelled (s : String) : Tm B Γ := letters theEnd s.toList

/-- A word in front of the place `r`. It begins at the place `b` of the text of characters. -/
def wordPlace (b r : Tm B Γ) : Tok → Tm B Γ
  | .fixed w => make .word [quoted w, b, r]
  | .lexeme k s => make .token [quoted k, b, spelled s, r]

/-- **A text of words from a place on.** Each word has the place where it begins. -/
def place (z : Tm B Γ) (items : List (Tok × Tm B Γ)) : Tm B Γ :=
  items.foldr (fun i r => wordPlace i.2 r i.1) z

/-- A text can be finished or not. -/
inductive Ending
  | finished | unfinished

def Ending.place : Ending → Tm B Γ
  | .finished => theEnd
  | .unfinished => make .unfinished []

def Ending.next : Ending → Lookahead
  | .finished => .theEnd
  | .unfinished => .unfinished

/-- What comes next in a text of words. -/
def next (z : Ending) (items : List (Tok × Tm B Γ)) : Lookahead := lookahead z.next (items.map (·.1))

/-! ### The text of a place -/

theorem letters_append (z : Tm B Γ) : ∀ first rest : List Char,
    letters z (first ++ rest) = letters (letters z rest) first
  | [], _ => rfl
  | c :: cs, rest =>
      congrArg (fun t : Tm B Γ => (make .letter [make (.character c) [], t] : Tm B Γ)) (letters_append z cs rest)

theorem ending_ne_letter (z : Ending) (ts : List (Tm B Γ)) : (z.place : Tm B Γ) ≠ make .letter ts := by
  cases z <;> exact fun same => nomatch (make_inj.mp same).1

/-- **A place of a text of characters has one text.** -/
theorem letters_inj (z : Ending) : ∀ {cs ds : List Char}, letters (z.place : Tm B Γ) cs = letters z.place ds ↔ cs = ds
  | [], [] => iff_of_true rfl rfl
  | [], _ :: _ => iff_of_false (ending_ne_letter z _) nofun
  | _ :: _, [] => iff_of_false (fun same => ending_ne_letter z _ same.symm) nofun
  | c :: cs, d :: ds => by
      simp only [letters, make_inj, letters_inj z (cs := cs) (ds := ds), List.cons.injEq, Head.character.injEq,
        true_and, and_true]

theorem spelled_inj {s t : String} : (spelled s : Tm B Γ) = spelled t ↔ s = t :=
  (letters_inj .finished).trans String.toList_inj

theorem quoted_inj {s t : String} : (quoted s : Tm B Γ) = quoted t ↔ s = t := by
  simp only [make_inj, Head.quoted.injEq, and_true]

/-- A place in front of a fixed word. -/
theorem place_eq_word {z : Ending} {items : List (Tok × Tm B Γ)} {w : String} {b r : Tm B Γ}
    (same : place z.place items = make .word [quoted w, b, r]) :
    ∃ rest, items = (.fixed w, b) :: rest ∧ r = place z.place rest := by
  match items, same with
  | [], same => cases z <;> exact nomatch (make_inj.mp same).1
  | (.fixed w', b') :: rest, same =>
    have inside := (make_inj.mp same).2
    simp only [List.cons.injEq, quoted_inj, and_true] at inside
    obtain ⟨rfl, rfl, rfl⟩ := inside
    exact ⟨rest, rfl, rfl⟩
  | (.lexeme _ _, _) :: _, same => exact nomatch (make_inj.mp same).1

/-- A place in front of a token. -/
theorem place_eq_token {z : Ending} {items : List (Tok × Tm B Γ)} {k : String} {b x r : Tm B Γ}
    (same : place z.place items = make .token [quoted k, b, x, r]) :
    ∃ s rest, items = (.lexeme k s, b) :: rest ∧ x = spelled s ∧ r = place z.place rest := by
  match items, same with
  | [], same => cases z <;> exact nomatch (make_inj.mp same).1
  | (.lexeme k' s, b') :: rest, same =>
    have inside := (make_inj.mp same).2
    simp only [List.cons.injEq, quoted_inj, and_true] at inside
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inside
    exact ⟨s, rest, rfl, rfl, rfl⟩
  | (.fixed _, _) :: _, same => exact nomatch (make_inj.mp same).1

theorem wordPlace_inj {b b' r r' : Tm B Γ} {w w' : Tok} :
    wordPlace b r w = wordPlace b' r' w' ↔ w = w' ∧ b = b' ∧ r = r' := by
  cases w <;> cases w' <;>
    simp only [wordPlace, make_inj, List.cons.injEq, Head.quoted.injEq, spelled_inj, Tok.fixed.injEq, Tok.lexeme.injEq,
      reduceCtorEq, and_true, true_and, false_and, and_assoc]
  tauto

theorem ending_ne_wordPlace (z : Ending) (b r : Tm B Γ) (w : Tok) : (z.place : Tm B Γ) ≠ wordPlace b r w := by
  cases z <;> cases w <;> exact fun same => nomatch (make_inj.mp same).1

/-- **A place of a text of words has one text.** -/
theorem place_inj {z : Ending} : ∀ {items others : List (Tok × Tm B Γ)},
    place z.place items = place z.place others ↔ items = others
  | [], [] => iff_of_true rfl rfl
  | [], _ :: _ => iff_of_false (ending_ne_wordPlace z _ _ _) nofun
  | _ :: _, [] => iff_of_false (fun same => ending_ne_wordPlace z _ _ _ same.symm) nofun
  | (w, b) :: items, (w', b') :: others => by
      refine wordPlace_inj.trans ?_
      rw [← place, ← place, place_inj (items := items), List.cons.injEq, Prod.mk.injEq, and_assoc]

/-! ## The trees of a page -/

/-- **The tree that a production makes**: a coercion has the tree of its category, and a list is made of its members. -/
def made (label : String) (ts : List (Tm B Γ)) : Tm B Γ :=
  match label, ts with
  | "_", [t] => t
  | "[]", [] => make .listNil []
  | "(:[])", [t] => make .listCons [t, make .listNil []]
  | "(:)", [t, u] => make .listCons [t, u]
  | l, ts => make (.node l) ts

mutual
/-- **The tree of a parse tree.** -/
def value : Tree → Tm B Γ
  | .leaf k s => make .tokenText [quoted k, spelled s]
  | .node label ts => made label (values ts)
def values : List Tree → List (Tm B Γ)
  | [] => []
  | t :: ts => value t :: values ts
end
end Texts

/-! ## Trees for the unknowns -/

section Fill
variable {S K : Type} (v : Unknown → TextTree S K)

theorem fill_leaf (f : Head S K) : fill v (make f []) = make f [] := fill_make v f []

theorem fill_letters (z : Pattern S K) : ∀ cs, fill v (letters z cs) = letters (fill v z) cs
  | [] => rfl
  | c :: cs => (fill_make v .letter _).trans (congrArg (make .letter)
      (congrArg₂ (fun a b => [a, b]) (fill_leaf v (.character c)) (fill_letters z cs)))

theorem fill_made (label : String) (ts : List (Pattern S K)) :
    fill v (made label ts) = made label (ts.map (fill v)) := by
  unfold made
  split
  · rfl
  · exact fill_leaf v .listNil
  · exact (fill_make v .listCons _).trans (congrArg (make .listCons)
      (congrArg (fun u => [_, u]) (fill_leaf v .listNil)))
  · exact fill_make v .listCons _
  · rename_i coercion empty one more
    refine (fill_make v (.node label) ts).trans ?_
    split
    · rename_i t same
      obtain ⟨t', rfl, _⟩ := List.map_eq_singleton_iff.mp same
      exact (coercion t' rfl rfl).elim
    · rename_i same
      exact (empty rfl (List.map_eq_nil_iff.mp same)).elim
    · rename_i t same
      obtain ⟨t', rfl, _⟩ := List.map_eq_singleton_iff.mp same
      exact (one t' rfl rfl).elim
    · rename_i t u same
      obtain ⟨t', rest, rfl, _, others⟩ := List.map_eq_cons_iff.mp same
      obtain ⟨u', rfl, _⟩ := List.map_eq_singleton_iff.mp others
      exact (more t' u' rfl rfl).elim
    · rfl
end Fill

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
