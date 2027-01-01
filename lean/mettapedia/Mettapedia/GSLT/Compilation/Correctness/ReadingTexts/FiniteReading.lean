module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Parser
public import Mettapedia.Computability.RegularLanguages.LexicalAgreement

/-!
# Finite and alternative lexical readings of a syntax page

The word inferences of an arbitrary page can use the scalar projection
of an all-marks recognizer. The projection forgets alternatives only at
the point where the page requests its ordered policy. This identifies
both the inference semantics and the translated parser's relation with
the fused ordered scanner, including when input arrives in chunks.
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

section WordPage

/-- A default all-marks derivative presentation exists for every page. -/
def marksOf (kinds : List Kind) : Recognizer Char :=
  Recognizer.letters (kinds.map Kind.words)

theorem marksOf_correct (kinds : List Kind) : (marksOf kinds).Recognizes (rulesOf kinds) := by
  simpa only [marksOf,rulesOf,List.map_map,Function.comp_def] using
    Recognizer.letters_correct (kinds.map Kind.words)

variable {R : Recognizer Char} {kinds : List Kind} {P : SyntaxPage} {t : Tables}

theorem projection_correct (ok : R.Recognizes (rulesOf kinds)) :
    R.project.Recognizes (kinds.map (·.words.language)) := by
  have h := ok.project
  rw [rulesOf,List.map_map] at h
  exact h

theorem fused_words_iff (ok : R.Recognizes (rulesOf kinds))
    (z : Ending) (text : List Char) (W E : TextTree R.project.State R.project.Class) :
    Derivable (wordInferences kinds R.project) (say .words [letters z.place text,W,E]) ↔
      ∃ result ∈ R.enumerate (fun _ => ()) 0 text,
        W = place (if result.refusedAt = none then z.place else theEnd)
          (itemsOf kinds z.place result.remaining result.tokens) ∧ E = letters z.place result.remaining := by
  rw [words_iff (projection_correct ok)]
  simp only [Recognizer.enumerate,ok.ordered_paths_iff,tokenizeFrom_eq_iff,rulesOf]

theorem fused_tree_iff (ok : R.Recognizes (rulesOf P.kinds))
    (cover : t.Cover P.productions P.root)
    (z : Ending) (text : List Char) (T : TextTree R.project.State R.project.Class) :
    Derivable (parser P R.project t) (say .tree [letters z.place text,T]) ↔
      z = .finished ∧ ∃ result ∈ R.enumerate (fun _ => ()) 0 text,
        result.refusedAt = none ∧
        ∃ parsed, Derives P.grammar P.root (result.tokens.filterMap (wordOf P.kinds)) parsed ∧
          T = value parsed := by
  rw [tree_iff (projection_correct ok) cover]
  simp only [Recognizer.enumerate,ok.ordered_paths_iff,tokenizeFrom_eq_iff,rulesOf]
  constructor
  · rintro ⟨finish,r,parsed,path,whole,sound,eq⟩
    exact ⟨finish,r,path,whole,parsed,sound,eq⟩
  · rintro ⟨finish,r,path,whole,parsed,sound,eq⟩
    exact ⟨finish,r,parsed,path,whole,sound,eq⟩

theorem stream_words_iff (ok : R.Recognizes (rulesOf kinds)) (live : R.Liveness) (z : Ending)
    (chunks : List (List Char)) (W E : TextTree R.project.State R.project.Class) :
    let result := Recognizer.finish (rulesOf kinds)
      (chunks.foldl (R.resume ok live) (R.drain ok live 0 []))
    Derivable (wordInferences kinds R.project) (say .words [letters z.place chunks.flatten,W,E]) ↔
      W = place (if result.refusedAt = none then z.place else theEnd)
        (itemsOf kinds z.place result.remaining result.tokens) ∧ E = letters z.place result.remaining := by
  rw [Recognizer.finish_chunks]
  simp only [fused_words_iff ok,Recognizer.enumerate,ok.ordered_singleton,List.mem_singleton,
    exists_eq_left]

/-- At end of input the accumulated stream gives exactly the words
consumed by the derived parser's translated program. -/
theorem stream_execution_iff (ok : R.Recognizes (rulesOf P.kinds)) (live : R.Liveness)
    (cover : t.Cover P.productions P.root)
    (C : GuardedPremises.Interpretation (alone (Head R.project.State R.project.Class)))
    (z : Ending) (chunks : List (List Char)) (T : TextTree R.project.State R.project.Class) :
    let result := Recognizer.finish (rulesOf P.kinds)
      (chunks.foldl (R.resume ok live) (R.drain ok live 0 []))
    (∃ run, CallReturn.Evaluation
      (programWith (parser P R.project t).logic (alone (Head R.project.State R.project.Class)) C Different)
      (.call ⟨[],[],plain (say .tree [letters z.place chunks.flatten,T])⟩) () run) ↔
    z = .finished ∧ result.refusedAt = none ∧
      ∃ parsed, Derives P.grammar P.root (result.tokens.filterMap (wordOf P.kinds)) parsed ∧
        T = value parsed := by
  rw [Recognizer.finish_chunks]
  refine (execution_iff (parser P R.project t) C
    (say .tree [letters z.place chunks.flatten,T])).trans ?_
  simp only [fused_tree_iff ok cover,Recognizer.enumerate,ok.ordered_singleton,
    List.mem_singleton,exists_eq_left]

end WordPage

/-!
## Reading alternatives through the chosen syntax inferences

The parser need not invent a single tokenization before invoking the
syntax inferences. Each complete lexical path supplies an input to
those same inferences. An optional contextual phase may change or
suppress tokens, or insert several tokens at one source address.
It must preserve lexical validity for the target grammar. The theorem
compares this composition with the independent language of paths and
parse trees. The ordinary page is recovered for the ordered policy.
-/

section SyntaxAlternatives

namespace Alternatives

variable {S K : Type} {P : SyntaxPage} {t : Tables}
    {R : Recognizer Char} {κ ν ι : Type}

/-- Reuse the original character place for every token contributed by
one contextual action. -/
def contextual (phase : Context Tok ι Tok) (p : Option ι) :
    List (Tok × TextTree S K) → List (Tok × TextTree S K)
  | [] => []
  | (x,b) :: xs =>
    (phase.rewrite p x).map (fun y => (y,b)) ++ contextual phase (some (phase.physical x)) xs

theorem contextual_words (phase : Context Tok ι Tok) (p : Option ι)
    (xs : List (Tok × TextTree S K)) :
    (contextual phase p xs).map Prod.fst = phase.render p (xs.map Prod.fst) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨x,b⟩ := x
    simp [contextual,Context.render,ih,Function.comp_def]

/-- Fixed symbols stand unconditionally. Lexeme outputs must have a
witness in the page for the new lexical class and the given spelling. -/
def Preserves (P : SyntaxPage) (phase : Context Tok ι Tok) :=
  ∀ p x, Stands P.grammar x → ∀ y ∈ phase.rewrite p x, Stands P.grammar y

theorem contextual_stands {phase : Context Tok ι Tok} (valid : Preserves P phase)
    (p : Option ι) {xs : List (Tok × TextTree S K)}
    (stands : ∀ i ∈ xs, Stands P.grammar i.1) :
    ∀ i ∈ contextual phase p xs, Stands P.grammar i.1 := by
  induction xs generalizing p with
  | nil => simp [contextual]
  | cons x xs ih =>
    obtain ⟨x,b⟩ := x
    intro i mem
    rw [contextual] at mem
    rcases List.mem_append.mp mem with e | e
    · obtain ⟨y,inside,rfl⟩ := List.mem_map.mp e
      exact valid p x (stands _ (.head _)) y inside
    · exact ih _ (fun j hj => stands j (.tail _ hj)) i e

/-- The actual next-word inferences for this syntax page. -/
def Reads (P : SyntaxPage) (t : Tables) (items : List (Tok × TextTree S K)) (T : TextTree S K) :=
  Derivable (chosenInferences S K P.productions t)
    (say .reads [quoted P.root,place Ending.finished.place items,Ending.finished.place,T])

theorem reads_whole (cover : t.Cover P.productions P.root)
    (items : List (Tok × TextTree S K)) (stands : ∀ i ∈ items, Stands P.grammar i.1)
    (T : TextTree S K) :
    Reads P t items T ↔ ∃ parsed, Derives P.grammar P.root (items.map Prod.fst) parsed ∧
      T = value parsed := by
  have chosen := chosen_iff cover .finished items [] P.root .root T
  rw [List.append_nil] at chosen
  unfold Reads
  refine chosen.trans ?_
  refine (reads_iff (G := P.grammar) .finished items stands P.root
    (place Ending.finished.place []) T).trans ?_
  constructor
  · rintro ⟨first,rest,parsed,split,here,sound,eq⟩
    have empty : [] = rest := place_inj.mp here
    subst rest
    rw [List.append_nil] at split
    exact ⟨parsed,split.symm ▸ sound,eq⟩
  · rintro ⟨parsed,sound,eq⟩
    exact ⟨items,[],parsed,(List.append_nil _).symm,rfl,sound,eq⟩

def input (P : SyntaxPage) (phase : Context Tok ι Tok) (prev : Option ι)
    (r : TokenizationResult Char) : List (Tok × TextTree S K) :=
  contextual phase prev (itemsOf P.kinds Ending.finished.place r.remaining r.tokens)

def Accepts [DecidableEq κ] (P : SyntaxPage) (t : Tables) (R : Recognizer Char)
    (group : ℕ → κ) (phase : Context Tok ι Tok) (prev : Option ι)
    (z : Ending) (text : List Char) (T : TextTree S K) :=
  z = .finished ∧ ∃ r ∈ R.enumerate group 0 text, r.refusedAt = none ∧
    Reads P t (input P phase prev r) T

/-- The specification has neither an automaton, an enumeration bound
nor a choice of tables. It quantifies over complete paths and parses. -/
def Meaning (P : SyntaxPage) (group : ℕ → κ) (phase : Context Tok ι Tok) (prev : Option ι)
    (z : Ending) (text : List Char) (T : TextTree S K) :=
  z = .finished ∧ ∃ r, Path (rulesOf P.kinds) group 0 text r ∧ r.refusedAt = none ∧
    ∃ parsed, Derives P.grammar P.root (phase.tokens (wordOf P.kinds) prev r.tokens) parsed ∧
      T = value parsed

theorem accepts_iff [DecidableEq κ] (ok : R.Recognizes (rulesOf P.kinds))
    (cover : t.Cover P.productions P.root) (group : ℕ → κ)
    {phase : Context Tok ι Tok} (valid : Preserves P phase) (prev : Option ι)
    (z : Ending) (text : List Char) (T : TextTree S K) :
    Accepts P t R group phase prev z text T ↔ Meaning P group phase prev z text T := by
  unfold Accepts Meaning Recognizer.enumerate
  simp only [ok.paths_iff le_rfl]
  refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun path => ?_
  have stands : ∀ i ∈ input (S := S) (K := K) P phase prev r, Stands P.grammar i.1 :=
    contextual_stands valid prev <| by
      intro i mem
      have word : i.1 ∈ r.tokens.filterMap (wordOf P.kinds) :=
        itemsOf_words P.kinds Ending.finished.place r.remaining r.tokens ▸ List.mem_map_of_mem mem
      rw [← itemsOf_words P.kinds (Ending.finished.place : TextTree R.project.State R.project.Class)
        r.remaining] at word
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp word
      rw [← eq]
      exact itemsOf_stand (A := R.project) _ _ path.tokens_valid _ hj
  rw [reads_whole cover _ stands T,input,contextual_words,itemsOf_words]
  rfl

/-- Run the common translated production page on the actual word
places of a complete lexical alternative. -/
def Runs [DecidableEq κ] (P : SyntaxPage) (t : Tables) (R : Recognizer Char)
    (group : ℕ → κ) (phase : Context Tok ι Tok) (prev : Option ι)
    (C : GuardedPremises.Interpretation (alone (Head S K)))
    (z : Ending) (text : List Char) (T : TextTree S K) :=
  z = .finished ∧ ∃ r ∈ R.enumerate group 0 text, r.refusedAt = none ∧
    ∃ run, CallReturn.Evaluation
      (programWith (chosenInferences S K P.productions t).logic (alone (Head S K)) C Different)
      (.call ⟨[],[],plain (say .reads [quoted P.root,place Ending.finished.place
        (input P phase prev r),Ending.finished.place,T])⟩) () run

theorem runs_iff [DecidableEq κ] (ok : R.Recognizes (rulesOf P.kinds))
    (cover : t.Cover P.productions P.root) (group : ℕ → κ)
    {phase : Context Tok ι Tok} (valid : Preserves P phase) (prev : Option ι)
    (C : GuardedPremises.Interpretation (alone (Head S K)))
    (z : Ending) (text : List Char) (T : TextTree S K) :
    Runs P t R group phase prev C z text T ↔ Meaning P group phase prev z text T := by
  rw [← accepts_iff ok cover group valid]
  refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  exact execution_iff (chosenInferences S K P.productions t) C
    (say .reads [quoted P.root,place Ending.finished.place
      (input P phase prev r),Ending.finished.place,T])

theorem refine_path {fine : ℕ → κ} {coarse : ℕ → ν}
    (refines : ∀ i j, fine i = fine j → coarse i = coarse j)
    {rules : List (LexerRule Char)} {text : List Char} {p : ℕ} {r : TokenizationResult Char}
    (path : Path rules coarse p text r) : Path rules fine p text r := by
  induction path with
  | endOfText => exact .endOfText _
  | refused _ ne no => exact .refused _ ne no
  | step win _ ih =>
    exact .step ⟨win.1,fun x hit eq => win.2 x hit (refines _ _ eq)⟩ ih

theorem refine_meaning {fine : ℕ → κ} {coarse : ℕ → ν}
    (refines : ∀ i j, fine i = fine j → coarse i = coarse j)
    {phase : Context Tok ι Tok} {prev : Option ι} {z : Ending} {text : List Char}
    {T : TextTree S K} (old : Meaning P coarse phase prev z text T) :
    Meaning P fine phase prev z text T := by
  obtain ⟨z,r,path,whole,sound⟩ := old
  exact ⟨z,r,refine_path refines path,whole,sound⟩

/-- Bypass reclassification for the ordinary ordered page. -/
def unchanged : Context Tok Tok Tok := ⟨id,fun _ x => [x]⟩

theorem unchanged_valid (P : SyntaxPage) : Preserves P unchanged := by
  intro _ x h y hy
  obtain rfl := List.mem_singleton.mp hy
  exact h

theorem unchanged_words (xs : List Tok) (p : Option Tok) : unchanged.render p xs = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [Context.render,ih]
    rfl

theorem ordered_iff (ok : R.Recognizes (rulesOf P.kinds))
    (cover : t.Cover P.productions P.root) (z : Ending)
    (text : List Char) (T : TextTree R.project.State R.project.Class) :
    Derivable (parser P R.project t) (say .tree [letters z.place text,T]) ↔
      Meaning P (fun _ => ()) unchanged none z text T := by
  rw [fused_tree_iff ok cover]
  simp only [Meaning,Recognizer.enumerate,ok.paths_iff le_rfl,Context.tokens,unchanged_words]

theorem retain_ordered (ok : R.Recognizes (rulesOf P.kinds))
    (cover : t.Cover P.productions P.root) {z : Ending}
    {text : List Char} {T : TextTree R.project.State R.project.Class}
    (old : Derivable (parser P R.project t) (say .tree [letters z.place text,T])) :
    Accepts P t R id unchanged none z text T :=
  (accepts_iff ok cover id (unchanged_valid P) none z text T).mpr
    (refine_meaning (fun _ _ _ => rfl) ((ordered_iff ok cover z text T).mp old))

end Alternatives

end SyntaxAlternatives

/-!
## Finite lexical compilation for a page of syntax

A compiled scan with any choice of representatives has the same ordered
histories and paths as the derivative scanner. A covering alphabet
also permits exact streaming. For the translated parser, the ordered
tokenization can be obtained by memoization or by splitting at a safe
boundary. All conclusions concern the mathematical parser relation.
-/

section FiniteParser

namespace FiniteReading

def scanner (kinds : List Kind) (letters : List Char) :=
  Alphabet.machine (kinds.map Kind.words) letters

instance states (kinds : List Kind) (letters : List Char) :
    Fintype (scanner kinds letters).State :=
  inferInstanceAs (Fintype (Option (ULift.{0} (Family.compile (kinds.map Kind.words)).State)))

instance equality (kinds : List Kind) (letters : List Char) :
    DecidableEq (scanner kinds letters).State :=
  inferInstanceAs (DecidableEq (Option (ULift.{0} (Family.compile (kinds.map Kind.words)).State)))

theorem correct (kinds : List Kind) (letters : List Char) :
    (scanner kinds letters).Recognizes (rulesOf kinds) := by
  simpa only [scanner,rulesOf,List.map_map,Function.comp_def] using
    Alphabet.correct (kinds.map Kind.words) letters

theorem paths {κ : Type} [DecidableEq κ] (kinds : List Kind) (letters : List Char)
    (group : ℕ → κ) (p : ℕ) (text : List Char) :
    (scanner kinds letters).enumerate group p text =
      (marksOf kinds).enumerate group p text :=
  Recognizer.same_paths (correct _ _) (marksOf_correct _) group text.length p text

theorem streaming_available (kinds : List Kind) :
    ∃ letters : List Char, letters.length ≤ 2 ^ ((kinds.map Kind.words).flatMap Alphabet.tests).length ∧
      Alphabet.Covers (kinds.map Kind.words) letters ∧
      Nonempty (scanner kinds letters).Liveness := by
  obtain ⟨letters,enough,bound⟩ := Alphabet.representatives (kinds.map Kind.words)
  exact ⟨letters,bound,enough,⟨Alphabet.live _ _ enough⟩⟩

variable {P : SyntaxPage} {t : Tables} {A : LexerAutomaton Char}

def Answers (P : SyntaxPage) (A : LexerAutomaton Char) (t : Tables)
    (C : GuardedPremises.Interpretation (alone (Head A.State A.Class)))
    (z : Ending) (text : List Char) (T : TextTree A.State A.Class) :=
  ∃ run, CallReturn.Evaluation (programWith (parser P A t).logic (alone (Head A.State A.Class)) C Different)
    (.call ⟨[],[],plain (say .tree [letters z.place text,T])⟩) () run

def Parsed {S K : Type} (P : SyntaxPage) (z : Ending) (r : TokenizationResult Char) (T : TextTree S K) :=
  z = .finished ∧ r.refusedAt = none ∧
    ∃ parsed, Derives P.grammar P.root (r.tokens.filterMap (wordOf P.kinds)) parsed ∧
      T = value parsed

theorem answers_iff (ok : A.Recognizes (P.kinds.map (·.words.language)))
    (cover : t.Cover P.productions P.root)
    (C : GuardedPremises.Interpretation (alone (Head A.State A.Class)))
    (z : Ending) (text : List Char) (T : TextTree A.State A.Class)
    {r : TokenizationResult Char} (cut : TokenizationDerivation (rulesOf P.kinds) 0 text r) :
    Answers P A t C z text T ↔ Parsed P z r T := by
  unfold Answers
  rw [execution_agreement ok cover]
  constructor
  · rintro ⟨endOfText,r',parsed,path,whole,sound,eq⟩
    obtain rfl := cut.deterministic path
    exact ⟨endOfText,whole,parsed,sound,eq⟩
  · rintro ⟨endOfText,whole,parsed,sound,eq⟩
    exact ⟨endOfText,r,parsed,cut,whole,sound,eq⟩

/-- The word page and the finite compiler may use different state
representations. One lexical result works for *every* requested tree. -/
theorem memo_program (ok : A.Recognizes (P.kinds.map (·.words.language)))
    (cover : t.Cover P.productions P.root)
    (C : GuardedPremises.Interpretation (alone (Head A.State A.Class)))
    (sample text : List Char) :
    let R := scanner P.kinds sample
    ∃ r, R.tokenizeMemo ∅ 0 text.length text = some r ∧
      r.expanded ≤ text.length + Fintype.card R.State * text.length ∧
      ∀ z T, Answers P A t C z text T ↔ Parsed P z r.result T := by
  obtain ⟨r,found,path,_,cost⟩ := Recognizer.memo_linear (correct P.kinds sample) text
  exact ⟨r,found,cost,fun z T => answers_iff ok cover C z text T path⟩

theorem parallel_program (ok : A.Recognizes (P.kinds.map (·.words.language)))
    (cover : t.Cover P.productions P.root)
    (C : GuardedPremises.Interpretation (alone (Head A.State A.Class)))
    {xs ys : List Char} (safe : SafeCut (rulesOf P.kinds) xs ys) (z : Ending) (T : TextTree A.State A.Class) :
    Answers P A t C z (xs ++ ys) T ↔
      Parsed P z (concatenate ys (tokenizeFrom (rulesOf P.kinds) 0 xs)
        (tokenizeFrom (rulesOf P.kinds) xs.length ys)) T := by
  apply answers_iff ok cover
  exact (tokenizeFrom_eq_iff _ _ _ _).mp (by simpa using safe.tokenize 0)

/-- Using the ordered policy, running just the translated production
inferences after finite recognition has exactly the answers of the
full translated character parser. -/
theorem chosen_program (cover : t.Cover P.productions P.root)
    (sample : List Char)
    (C : GuardedPremises.Interpretation (alone
      (Head (marksOf P.kinds).project.State (marksOf P.kinds).project.Class)))
    (z : Ending) (text : List Char)
    (T : TextTree (marksOf P.kinds).project.State (marksOf P.kinds).project.Class) :
    Answers P (marksOf P.kinds).project t C z text T ↔
      Alternatives.Runs P t (scanner P.kinds sample) (fun _ => ())
        Alternatives.unchanged none C z text T := by
  refine (execution_iff (parser P (marksOf P.kinds).project t) C
    (say .tree [letters z.place text,T])).trans ?_
  rw [Alternatives.runs_iff (correct _ _) cover _ (Alternatives.unchanged_valid _)]
  exact Alternatives.ordered_iff (marksOf_correct _) cover z text T

end FiniteReading

end FiniteParser

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
