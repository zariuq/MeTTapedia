module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Texts
public import Mettapedia.Computability.RegularLanguages.LexerAutomaton
public import Mettapedia.Computability.RegularLanguages.LexerSemantics

/-!
# Cutting a text into words

The inferences read a text letter by letter with one automaton for all kinds of words, and they remember the longest
word that was found:

* `(words P W E)`: the text at the place `P` has the words `W` up to the place `E`.
* `(cut S P D F)`: in the state `S`, `F` is the longest word that ends at the place `P` or behind it, and `D` if there
  is none.
* `(taken F P W E)`: `W` are the words if `F` was found at the place `P`.
* `(between P Q X)`: `X` are the characters between the places `P` and `Q`.

If the automaton belongs to the kinds of words, then exactly the cut into longest words is derived, where of two kinds
the earlier one is preferred (`words_iff`). The words end where the text ends, or at the place where no word begins.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReadingTexts

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open JudgmentsWithProofs.PagesAboutTrees
open Mettapedia.GSLT.Parsing.CanonicalGrammar (Tok)
open Mettapedia.Computability.RegularLanguages

/-! ## The inferences -/

/-- What the words of a kind are: left out, a fixed word, or a token. -/
inductive KindName
  | space | word (w : String) | token (k : String)

/-- A kind of words. -/
structure Kind where
  name : KindName
  words : GeneralizedRegex Char

/-- What a text of words has for the word `text` of this kind. -/
def KindName.wordOf (text : List Char) : KindName → Option Tok
  | .space => none
  | .word w => some (.fixed w)
  | .token k => some (.lexeme k (String.ofList text))

/-- What a text of words has for a token of the lexer. -/
def wordOf (kinds : List Kind) (token : LexerToken Char) : Option Tok :=
  (kinds[token.ruleIndex]?).bind fun k => k.name.wordOf token.text

inductive WordSite (A : LexerAutomaton Char)
  | wordsEnd | wordsUnfinished | words
  | takenNothing | takenSpace | takenWord | takenToken
  | betweenNothing | between
  | cutEnd | cutUnfinished | cut
  | classOf (c : Char)
  | step (s : A.State) (k : A.Class)

section Words
variable {S K V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend (operations (Head S K))) V)}
  {Γ : List (Ty sorts V)}

/-- The name of a kind of words in the inferences. -/
def KindName.term : KindName → Tm B Γ
  | .space => make .space []
  | .word w => make .word [quoted w]
  | .token k => make .token [quoted k]

/-- What was found if the kind `i` ends at the place `p`. -/
def foundAt (kinds : List Kind) (p d : Tm B Γ) (i : Option Nat) : Tm B Γ :=
  match i.bind (kinds[·]?) with
  | some k => make .found [k.name.term, p]
  | none => d

/-- The word `text` of this kind at the place `p`, in front of the words `W`. What is left out has no word. -/
def KindName.before (p : Tm B Γ) (text : List Char) (W : Tm B Γ) (k : KindName) : Tm B Γ :=
  match k.wordOf text with
  | none => W
  | some w => wordPlace p W w

/-- The words of a text that was cut, each with the place where it begins. What is left out has none. -/
def itemsOf (kinds : List Kind) (z : Tm B Γ) (remaining : List Char) : List (LexerToken Char) → List (Tok × Tm B Γ)
  | [] => []
  | token :: rest => match wordOf kinds token with
    | none => itemsOf kinds z remaining rest
    | some w => (w, letters z (token.text ++ rest.flatMap (·.text) ++ remaining)) :: itemsOf kinds z remaining rest

theorem itemsOf_words (kinds : List Kind) (z : Tm B Γ) (remaining : List Char) : ∀ tokens : List (LexerToken Char),
    (itemsOf kinds z remaining tokens).map (·.1) = tokens.filterMap (wordOf kinds)
  | [] => rfl
  | token :: rest => by
      rw [itemsOf, List.filterMap_cons]
      cases wordOf kinds token with
      | none => exact itemsOf_words kinds z remaining rest
      | some w => exact congrArg (w :: ·) (itemsOf_words kinds z remaining rest)
end Words

def wordInference (kinds : List Kind) (A : LexerAutomaton Char) : WordSite A → TextInference A.State A.Class
  | .wordsEnd => ⟨[], [], say .words [theEnd, theEnd, theEnd]⟩
  | .wordsUnfinished => ⟨[], [], say .words [make .unfinished [], make .unfinished [], make .unfinished []]⟩
  | .words =>
    ⟨[say .cut [make (.state A.start) [], make .letter [un .c, un .p], make .nothing [], un .f],
        say .taken [un .f, make .letter [un .c, un .p], un .w, un .e]], [],
      say .words [make .letter [un .c, un .p], un .w, un .e]⟩
  | .takenNothing => ⟨[], [], say .taken [make .nothing [], un .p, theEnd, un .p]⟩
  | .takenSpace => ⟨[say .words [un .q, un .w, un .e]], [],
      say .taken [make .found [make .space [], un .q], un .p, un .w, un .e]⟩
  | .takenWord => ⟨[say .words [un .q, un .w, un .e]], [],
      say .taken [make .found [make .word [un .k], un .q], un .p, make .word [un .k, un .p, un .w], un .e]⟩
  | .takenToken => ⟨[say .between [un .p, un .q, un .x], say .words [un .q, un .w, un .e]], [],
      say .taken [make .found [make .token [un .k], un .q], un .p, make .token [un .k, un .p, un .x, un .w], un .e]⟩
  | .betweenNothing => ⟨[], [], say .between [un .q, un .q, theEnd]⟩
  | .between => ⟨[say .between [un .p, un .q, un .x]], [apart (make .letter [un .c, un .p]) (un .q)],
      say .between [make .letter [un .c, un .p], un .q, make .letter [un .c, un .x]]⟩
  | .cutEnd => ⟨[], [], say .cut [un .s, theEnd, un .d, un .d]⟩
  | .cutUnfinished => ⟨[], [], say .cut [un .s, make .unfinished [], un .d, un .d]⟩
  | .cut => ⟨[say .classOf [un .c, un .k], say .step [un .s, un .k, un .p, un .d, un .f]], [],
      say .cut [un .s, make .letter [un .c, un .p], un .d, un .f]⟩
  | .classOf a => ⟨[], [], say .classOf [make (.character a) [], make (.characterClass (A.classOf a)) []]⟩
  | .step a k => match A.step a k with
    | none => ⟨[], [], say .step [make (.state a) [], make (.characterClass k) [], un .p, un .d, un .d]⟩
    | some a' => ⟨[say .cut [make (.state a') [], un .p, foundAt kinds (un .p) (un .d) (A.first a'), un .f]], [],
        say .step [make (.state a) [], make (.characterClass k) [], un .p, un .d, un .f]⟩

/-- **The inferences that cut a text into words.** -/
def wordInferences (kinds : List Kind) (A : LexerAutomaton Char) : TextPage A.State A.Class :=
  page (wordInference kinds A)

/-! ## The longest word -/

section Cut
variable {kinds : List Kind} {A : LexerAutomaton Char} {z : TextTree A.State A.Class}

/-- The rules of the kinds. -/
abbrev rulesOf (kinds : List Kind) : List (LexerRule Char) := kinds.map (·.words.rule)

/-- What `cut` answers in the state `s`. -/
def cutFrom (kinds : List Kind) (z : TextTree A.State A.Class) :
    A.State → List Char → TextTree A.State A.Class → TextTree A.State A.Class
  | _, [], d => d
  | s, c :: rest, d => match A.step s (A.classOf c) with
    | none => d
    | some s' => cutFrom kinds z s' rest (foundAt kinds (letters z rest) d (A.first s'))

/-- What `step` answers in the state `s`. -/
def stepFrom (kinds : List Kind) (z : TextTree A.State A.Class) (s : A.State) (k : A.Class) (rest : List Char)
    (d : TextTree A.State A.Class) : TextTree A.State A.Class :=
  match A.step s k with
  | none => d
  | some s' => cutFrom kinds z s' rest (foundAt kinds (letters z rest) d (A.first s'))

/-- The word that was found in the text. -/
def seen (kinds : List Kind) (z : TextTree A.State A.Class) (text : List Char) (d : TextTree A.State A.Class) :
    Option LexerMatch → TextTree A.State A.Class
  | none => d
  | some m => foundAt kinds (letters z (text.drop m.length)) d (some m.ruleIndex)

theorem cutFrom_scan (correct : A.Recognizes ((rulesOf kinds).map (·.language))) (text : List Char)
    (d : TextTree A.State A.Class) : ∀ (rest word : List Char) (s : A.State) (best : Option LexerMatch),
      text = word ++ rest → A.behind A.start word = some s →
        cutFrom kinds z s rest (seen kinds z text d best) = seen kinds z text d (A.scan s word.length best rest)
  | [], _, _, _, _, _ => rfl
  | c :: rest, word, s, best, same, state => by
      have further : text = (word ++ [c]) ++ rest := by rw [same, List.append_assoc]; rfl
      have length : (word ++ [c]).length = word.length + 1 := List.length_append
      have behind : A.behind A.start (word ++ [c]) = A.step s (A.classOf c) := by
        have one : A.behind A.start (word ++ [c]) = (A.behind A.start word).bind (A.behind · [c]) := List.foldlM_append
        rw [one, state, Option.bind_some]
        exact bind_pure _
      rw [cutFrom, LexerAutomaton.scan]
      cases next : A.step s (A.classOf c) with
      | none => rfl
      | some s' =>
        refine Eq.trans ?_ (length ▸ cutFrom_scan correct text d rest (word ++ [c]) s'
          (((A.first s').map (LexerMatch.mk · (word.length + 1))).or best) further (behind.trans next))
        refine congrArg (cutFrom kinds z s' rest) ?_
        cases found : A.first s' with
        | none => rfl
        | some i =>
          have member := ((correct.first _ s' (behind.trans next) i).mp found).1
          have bound : i < kinds.length := by
            by_contra outside
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using outside)] at member
            exact Language.notMem_zero _ member
          have drop : text.drop (word.length + 1) = rest := by rw [further, ← length, List.drop_left]
          change foundAt kinds (letters z rest) _ (some i) =
            foundAt kinds (letters z (text.drop (word.length + 1))) d (some i)
          rw [drop]
          simp only [foundAt, Option.bind_some, List.getElem?_eq_getElem bound]

/-- **`cut` finds the longest word, and the earliest kind for it.** -/
theorem cutFrom_start (correct : A.Recognizes ((rulesOf kinds).map (·.language))) (text : List Char)
    (d : TextTree A.State A.Class) :
    cutFrom kinds z A.start text d = seen kinds z text d (lexOne (rulesOf kinds) text) := by
  rw [← A.scan_eq_lexOne correct text]
  exact cutFrom_scan correct text d text [] A.start none rfl rfl
end Cut

/-! ## The words of a text -/

section Tokens
variable {kinds : List Kind} {A : LexerAutomaton Char}

/-- `W` are the words of the text from this place on, and the words end at the place `E`. -/
def CutInto (kinds : List Kind) (z : Ending) (text : List Char) (offset : Nat) (W E : TextTree A.State A.Class) :
    Prop :=
  ∃ result, TokenizationDerivation (rulesOf kinds) offset text result ∧
    W = place (if result.refusedAt = none then z.place else theEnd)
      (itemsOf kinds z.place result.remaining result.tokens) ∧ E = letters z.place result.remaining

theorem CutInto.finished (z : Ending) (offset : Nat) :
    CutInto (A := A) kinds z [] offset z.place z.place := ⟨_, .eof offset, rfl, rfl⟩

theorem CutInto.refused (z : Ending) (offset : Nat) {text : List Char} (some : text ≠ [])
    (none : lexOne (rulesOf kinds) text = none) :
    CutInto (A := A) kinds z text offset theEnd (letters z.place text) :=
  ⟨_, .refusal offset text some ((lexOne_none_iff _ _).mp none), rfl, rfl⟩

theorem place_itemsOf (z e : TextTree A.State A.Class) (remaining word : List Char) (tokens : List (LexerToken Char))
    {i : Nat} {k : Kind} (kind : kinds[i]? = some k) : place e (itemsOf kinds z remaining (⟨i, word⟩ :: tokens)) =
      k.name.before (letters z (word ++ tokens.flatMap (·.text) ++ remaining)) word
        (place e (itemsOf kinds z remaining tokens)) := by
  simp only [itemsOf, wordOf, kind, Option.bind_some, KindName.before]
  cases k.name.wordOf word <;> rfl

theorem kind_of_found {text : List Char} {m : LexerMatch} (found : lexOne (rulesOf kinds) text = some m) :
    ∃ k, kinds[m.ruleIndex]? = some k :=
  ⟨_, List.getElem?_eq_getElem (List.length_map (as := kinds) _ ▸ lexOne_ruleIndex_bound found)⟩

theorem CutInto.next (z : Ending) (offset : Nat) {text : List Char} {m : LexerMatch} {k : Kind}
    {W E : TextTree A.State A.Class} (found : lexOne (rulesOf kinds) text = some m)
    (kind : kinds[m.ruleIndex]? = some k)
    (later : CutInto kinds z (text.drop m.length) (offset + m.length) W E) :
    CutInto kinds z text offset (k.name.before (letters z.place text) (text.take m.length) W) E := by
  obtain ⟨tail, derivation, rfl, rfl⟩ := later
  refine ⟨_, .next offset text m tail ((lexOne_some_iff _ _ _).mp found) derivation, ?_, rfl⟩
  have whole : text.take m.length ++ tail.tokens.flatMap (·.text) ++ tail.remaining = text := by
    rw [List.append_assoc, derivation.reconstruct, List.take_append_drop]
  rw [place_itemsOf _ _ _ _ _ kind, whole]

/-- What the judgments say about texts with this end. -/
def WordsMean (kinds : List Kind) (z : Ending) : JudgmentName → List (TextTree A.State A.Class) → Prop
  | .classOf, [c', k] => ∀ c, c' = make (.character c) [] → k = make (.characterClass (A.classOf c)) []
  | .cut, [s', p, d, f] => ∀ s rest, s' = make (.state s) [] → p = letters z.place rest →
      f = cutFrom kinds z.place s rest d
  | .step, [s', k', p, d, f] => ∀ s k rest, s' = make (.state s) [] → k' = make (.characterClass k) [] →
      p = letters z.place rest → f = stepFrom kinds z.place s k rest d
  | .between, [p, q, x] => ∀ first rest, p = letters z.place (first ++ rest) → q = letters z.place rest →
      x = letters theEnd first
  | .words, [p, W, E] => ∀ text, p = letters z.place text → ∀ offset, CutInto kinds z text offset W E
  | .taken, [f, p, W, E] => (f = make .nothing [] → W = theEnd ∧ E = p) ∧
      ∀ (k : KindName) first rest, p = letters z.place (first ++ rest) →
        f = make .found [k.term, letters z.place rest] →
          ∀ offset, ∃ W', CutInto kinds z rest offset W' E ∧ W = k.before p first W'
  | _, _ => True

theorem fill_foundAt (v : Unknown → TextTree A.State A.Class) (p d : Pattern A.State A.Class) (i : Option Nat) :
    fill v (foundAt kinds p d i) = foundAt kinds (fill v p) (fill v d) i := by
  have term : ∀ k : KindName, fill v k.term = k.term := fun k => by cases k <;> simp [KindName.term]
  unfold foundAt
  split <;> simp [term]

theorem ending_inj {z : Ending} {rest : List Char} {d : TextTree A.State A.Class} (leaf : ∀ ts, d ≠ make .letter ts)
    (here : d = letters z.place rest) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons c rest => exact (leaf _ here).elim

theorem letter_inj {z : Ending} {c p : TextTree A.State A.Class} {text : List Char}
    (here : make .letter [c, p] = letters z.place text) :
    ∃ c' rest, text = c' :: rest ∧ c = make (.character c') [] ∧ p = letters z.place rest := by
  cases text with
  | nil => exact (ending_ne_letter z _ here.symm).elim
  | cons c' rest =>
    have inside := (make_inj.mp here).2
    simp only [List.cons.injEq, and_true] at inside
    exact ⟨c', rest, rfl, inside.1, inside.2⟩

/-- What is derived is meant. -/
theorem words_mean (correct : A.Recognizes ((rulesOf kinds).map (·.language))) (z : Ending)
    {j : TextJudgment A.State A.Class} (derived : Derived (wordInference kinds A) j) :
    ∀ name ts, j = say name ts → WordsMean kinds z name ts := by
  induction derived with
  | infer i v _ checks ih =>
    intro name ts same
    have told := fun (n : JudgmentName) (us : List (Pattern A.State A.Class))
      (mem : say n us ∈ (wordInference kinds A i).asks) => ih _ mem _ _ (fillIn_say v n us)
    have leaf : ∀ (f : Head A.State A.Class), f ≠ .letter → ∀ ts,
        make (B := alone _) (Γ := []) f [] ≠ make .letter ts := fun _ other _ wrong => other (make_inj.mp wrong).1
    cases i with
    | wordsEnd =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_leaf, WordsMean]
      intro text here offset
      obtain rfl := ending_inj (leaf .theEnd nofun) here
      cases z with
      | finished => exact .finished .finished offset
      | unfinished => exact nomatch (make_inj.mp here).1
    | wordsUnfinished =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_leaf, WordsMean]
      intro text here offset
      obtain rfl := ending_inj (leaf .unfinished nofun) here
      cases z with
      | finished => exact nomatch (make_inj.mp here).1
      | unfinished => exact .finished .unfinished offset
    | words =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      have cut := told _ _ (List.mem_cons_self ..)
      have taken := told _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean] at cut taken ⊢
      intro text here offset
      have found := cut _ _ rfl here
      rw [cutFrom_start correct] at found
      cases best : lexOne (rulesOf kinds) text with
      | none =>
        rw [best] at found
        obtain ⟨words, last⟩ := taken.1 found
        obtain ⟨_, _, some, _⟩ := letter_inj here
        rw [words, last, here]
        exact .refused z offset (some ▸ nofun) best
      | some m =>
        obtain ⟨k, kind⟩ := kind_of_found best
        rw [best] at found
        simp only [seen, foundAt, Option.bind_some, kind] at found
        obtain ⟨W, later, words⟩ := taken.2 k.name (text.take m.length) (text.drop m.length)
          (by rw [List.take_append_drop, here]) found (offset + m.length)
        rw [words, here]
        exact .next z offset best kind later
    | takenNothing =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean]
      exact ⟨fun _ => by simp, fun _ _ _ _ wrong => nomatch (make_inj.mp wrong).1⟩
    | takenSpace =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      have words := told _ _ (List.mem_cons_self ..)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean] at words ⊢
      refine ⟨fun wrong => (nomatch (make_inj.mp wrong).1), fun k first rest _ found offset => ?_⟩
      have inside := (make_inj.mp found).2
      simp only [List.cons.injEq, and_true] at inside
      cases k with
      | space => exact ⟨_, words rest inside.2 offset, rfl⟩
      | word | token => exact nomatch (make_inj.mp inside.1).1
    | takenWord =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      have words := told _ _ (List.mem_cons_self ..)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean] at words ⊢
      refine ⟨fun wrong => (nomatch (make_inj.mp wrong).1), fun k first rest _ found offset => ?_⟩
      have inside := (make_inj.mp found).2
      simp only [List.cons.injEq, and_true] at inside
      cases k with
      | word w =>
        have spelling := (make_inj.mp inside.1).2
        simp only [List.cons.injEq, and_true] at spelling
        exact ⟨_, words rest inside.2 offset, by rw [spelling]; rfl⟩
      | space | token => exact nomatch (make_inj.mp inside.1).1
    | takenToken =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      have between := told _ _ (List.mem_cons_self ..)
      have words := told _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean] at between words ⊢
      refine ⟨fun wrong => (nomatch (make_inj.mp wrong).1), fun k first rest here found offset => ?_⟩
      have inside := (make_inj.mp found).2
      simp only [List.cons.injEq, and_true] at inside
      cases k with
      | token k =>
        have spelling := (make_inj.mp inside.1).2
        simp only [List.cons.injEq, and_true] at spelling
        refine ⟨_, words rest inside.2 offset, ?_⟩
        rw [spelling, between first rest here inside.2]
        simp only [KindName.before, KindName.wordOf, wordPlace, spelled, String.toList_ofList]
      | space | word => exact nomatch (make_inj.mp inside.1).1
    | betweenNothing =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean]
      intro first rest one two
      obtain rfl : first = [] := List.append_cancel_right (bs := rest) ((letters_inj z).mp (one.symm.trans two))
      rfl
    | between =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      have between := told _ _ (List.mem_cons_self ..)
      obtain ⟨x, y, different, both⟩ := checks _ (List.mem_cons_self ..)
      rw [fillTest_apart] at both
      obtain ⟨rfl, rfl⟩ := apart_inj.mp both
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean] at between different ⊢
      intro first rest one two
      cases first with
      | nil => exact (different (one.trans two.symm)).elim
      | cons c first =>
        obtain ⟨c', rest', parts, letter, here⟩ := letter_inj one
        obtain ⟨rfl, rfl⟩ := List.cons.inj parts
        rw [letter, between first rest here two]
        rfl
    | cutEnd =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean]
      intro s rest _ here
      obtain rfl := ending_inj (leaf .theEnd nofun) here
      rfl
    | cutUnfinished =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean]
      intro s rest _ here
      obtain rfl := ending_inj (leaf .unfinished nofun) here
      rfl
    | cut =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      have classOf := told _ _ (List.mem_cons_self ..)
      have step := told _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean] at classOf step ⊢
      intro s rest state here
      obtain ⟨c, rest, rfl, letter, here⟩ := letter_inj here
      exact step s _ rest state (classOf c letter) here
    | classOf a =>
      obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
      simp only [List.map_cons, List.map_nil, fill_make, WordsMean]
      intro c here
      obtain rfl := Head.character.inj (make_inj.mp here).1
      rfl
    | step a k =>
      cases next : A.step a k with
      | none =>
        simp only [wordInference, next] at same
        obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
        simp only [List.map_cons, List.map_nil, fill_make, fill_un, WordsMean]
        intro s k' rest state kind _
        obtain rfl := Head.state.inj (make_inj.mp state).1
        obtain rfl := Head.characterClass.inj (make_inj.mp kind).1
        simp only [stepFrom, next]
      | some a' =>
        simp only [wordInference, next] at same told
        obtain ⟨rfl, rfl⟩ := say_inj.mp ((fillIn_say v _ _).symm.trans same)
        have cut := told _ _ (List.mem_cons_self ..)
        simp only [List.map_cons, List.map_nil, fill_make, fill_un, fill_foundAt, WordsMean] at cut ⊢
        intro s k' rest state kind here
        obtain rfl := Head.state.inj (make_inj.mp state).1
        obtain rfl := Head.characterClass.inj (make_inj.mp kind).1
        simp only [stepFrom, next]
        rw [cut a' rest rfl here, here]

/-! ## Every text is cut -/

theorem derived_cut (z : Ending) : ∀ (rest : List Char) (s : A.State) (d : TextTree A.State A.Class),
    Derived (wordInference kinds A)
      (say .cut [make (.state s) [], letters z.place rest, d, cutFrom kinds z.place s rest d])
  | [], s, d => by
      cases z with
      | finished =>
        exact .of .cutEnd (fun | .s => make (.state s) [] | _ => d)
          (by simp [wordInference, letters, Ending.place, cutFrom]) (by simp [wordInference]) (by simp [wordInference])
      | unfinished =>
        exact .of .cutUnfinished (fun | .s => make (.state s) [] | _ => d)
          (by simp [wordInference, letters, Ending.place, cutFrom]) (by simp [wordInference]) (by simp [wordInference])
  | c :: rest, s, d => by
      have kind : Derived (wordInference kinds A)
          (say .classOf [make (.character c) [], make (.characterClass (A.classOf c)) []]) :=
        .of (.classOf c) (fun _ => d) (by simp [wordInference]) (by simp [wordInference]) (by simp [wordInference])
      have step : Derived (wordInference kinds A) (say .step [make (.state s) [],
          make (.characterClass (A.classOf c)) [], letters z.place rest, d,
            cutFrom kinds z.place s (c :: rest) d]) := by
        cases next : A.step s (A.classOf c) with
        | none =>
          exact .of (.step s (A.classOf c)) (fun | .p => letters z.place rest | _ => d)
            (by simp [wordInference, next, cutFrom]) (by simp [wordInference, next]) (by simp [wordInference, next])
        | some s' =>
          have later := derived_cut z rest s' (foundAt kinds (letters z.place rest) d (A.first s'))
          exact .of (.step s (A.classOf c))
            (fun | .p => letters z.place rest | .f => cutFrom kinds z.place s (c :: rest) d | _ => d)
            (by simp [wordInference, next]) (by simpa [wordInference, next, fill_foundAt, cutFrom] using later)
            (by simp [wordInference, next])
      exact .of .cut (fun
          | .s => make (.state s) [] | .c => make (.character c) [] | .p => letters z.place rest
          | .k => make (.characterClass (A.classOf c)) [] | .f => cutFrom kinds z.place s (c :: rest) d | _ => d)
        (by simp [wordInference, letters]) (by simpa [wordInference] using ⟨kind, step⟩) (by simp [wordInference])

theorem derived_between (z : Ending) : ∀ first rest : List Char, Derived (wordInference kinds A)
    (say .between [letters z.place (first ++ rest), letters z.place rest, letters theEnd first])
  | [], rest => .of .betweenNothing (fun _ => letters z.place rest) (by simp [wordInference, letters])
      (by simp [wordInference]) (by simp [wordInference])
  | c :: first, rest => by
      refine .of .between (fun
          | .p => letters z.place (first ++ rest) | .q => letters z.place rest | .x => letters theEnd first
          | _ => make (.character c) [])
        (by simp [wordInference, letters]) (by simpa [wordInference] using derived_between z first rest) ?_
      intro t mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨_, _, fun same => ?_, fillTest_apart _ _ _⟩
      simp only [fill_make, List.map_cons, List.map_nil, fill_un] at same
      have length := congrArg List.length ((letters_inj z (cs := c :: (first ++ rest))).mp same)
      simp only [List.length_cons, List.length_append] at length
      omega

theorem derived_taken (z : Ending) (k : KindName) (first rest : List Char) {W E : TextTree A.State A.Class}
    (words : Derived (wordInference kinds A) (say .words [letters z.place rest, W, E])) :
    Derived (wordInference kinds A) (say .taken [make .found [k.term, letters z.place rest],
      letters z.place (first ++ rest), k.before (letters z.place (first ++ rest)) first W, E]) := by
  cases k with
  | space =>
    exact .of .takenSpace (fun | .q => letters z.place rest | .p => letters z.place (first ++ rest) | .w => W | _ => E)
      (by simp [wordInference, KindName.term, KindName.before, KindName.wordOf]) (by simpa [wordInference] using words)
      (by simp [wordInference])
  | word w =>
    exact .of .takenWord (fun
        | .q => letters z.place rest | .p => letters z.place (first ++ rest) | .w => W | .k => quoted w | _ => E)
      (by simp [wordInference, KindName.term, KindName.before, KindName.wordOf, wordPlace])
      (by simpa [wordInference] using words)
      (by simp [wordInference])
  | token k =>
    exact .of .takenToken (fun
        | .q => letters z.place rest | .p => letters z.place (first ++ rest) | .w => W | .k => quoted k
        | .x => letters theEnd first | _ => E)
      (by simp [wordInference, KindName.term, KindName.before, KindName.wordOf, wordPlace, spelled])
      (by simpa [wordInference] using ⟨derived_between z first rest, words⟩) (by simp [wordInference])

theorem derived_words (correct : A.Recognizes ((rulesOf kinds).map (·.language))) (z : Ending) {offset : Nat}
    {text : List Char} {result : TokenizationResult Char}
    (derivation : TokenizationDerivation (rulesOf kinds) offset text result) :
    Derived (wordInference kinds A) (say .words [letters z.place text,
      place (if result.refusedAt = none then z.place else theEnd)
        (itemsOf kinds z.place result.remaining result.tokens), letters z.place result.remaining]) := by
  have first : ∀ (c : Char) (rest : List Char) (W E : TextTree A.State A.Class), Derived (wordInference kinds A)
      (say .taken [seen kinds z.place (c :: rest) (make .nothing []) (lexOne (rulesOf kinds) (c :: rest)),
        letters z.place (c :: rest), W, E]) →
      Derived (wordInference kinds A) (say .words [letters z.place (c :: rest), W, E]) := fun c rest W E taken => by
    have cut := derived_cut (kinds := kinds) z (c :: rest) A.start (make .nothing [])
    rw [cutFrom_start correct] at cut
    exact .of .words (fun
        | .c => make (.character c) [] | .p => letters z.place rest | .w => W | .e => E
        | _ => seen kinds z.place (c :: rest) (make .nothing []) (lexOne (rulesOf kinds) (c :: rest)))
      (by simp [wordInference, letters]) (by simpa [wordInference, letters] using ⟨cut, taken⟩)
      (by simp [wordInference])
  induction derivation with
  | eof offset =>
    cases z with
    | finished =>
      exact .of .wordsEnd (fun _ => theEnd) (by simp [wordInference, letters, Ending.place, place, itemsOf])
        (by simp [wordInference]) (by simp [wordInference])
    | unfinished =>
      exact .of .wordsUnfinished (fun _ => theEnd)
        (by simp [wordInference, letters, Ending.place, place, itemsOf]) (by simp [wordInference])
        (by simp [wordInference])
  | refusal offset text some none =>
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil some
    refine first c rest _ _ ?_
    rw [(lexOne_none_iff _ _).mpr none]
    exact .of .takenNothing (fun _ => letters z.place (c :: rest))
      (by simp [wordInference, seen, place, itemsOf]) (by simp [wordInference]) (by simp [wordInference])
  | next offset text m tail selection later ih =>
    obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil selection.input_nonempty
    have found := (lexOne_some_iff _ _ _).mpr selection
    obtain ⟨k, kind⟩ := kind_of_found found
    refine first c rest _ _ ?_
    have taken := derived_taken z k.name ((c :: rest).take m.length) _ ih
    have whole : (c :: rest).take m.length ++ tail.tokens.flatMap (·.text) ++ tail.remaining = c :: rest := by
      rw [List.append_assoc, later.reconstruct, List.take_append_drop]
    rw [List.take_append_drop] at taken
    simp only [found, seen, foundAt, Option.bind_some, kind]
    rw [place_itemsOf _ _ _ _ _ kind, whole]
    exact taken
end Tokens

/-- **What is derived about the words of a text**: exactly its cut into longest words, where of two kinds the earlier
one is preferred. The words end where the text ends, or at the place where no word begins. -/
theorem words_iff {kinds : List Kind} {A : LexerAutomaton Char}
    (correct : A.Recognizes (kinds.map (·.words.language))) (z : Ending) (text : List Char)
    (W E : TextTree A.State A.Class) :
    Derivable (wordInferences kinds A) (say .words [letters z.place text, W, E]) ↔
      ∃ result, TokenizationDerivation (kinds.map (·.words.rule)) 0 text result ∧
        W = place (if result.refusedAt = none then z.place else theEnd)
          (itemsOf kinds z.place result.remaining result.tokens) ∧ E = letters z.place result.remaining := by
  have correct : A.Recognizes ((rulesOf kinds).map (·.language)) := by
    rw [List.map_map]
    exact correct
  refine (derivable_iff _ _).trans ⟨fun derived => words_mean correct z derived _ _ rfl text rfl 0, ?_⟩
  rintro ⟨result, derivation, rfl, rfl⟩
  exact derived_words correct z derivation

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
