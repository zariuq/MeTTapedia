module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer.ValidItems
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Words of a grammar as names

A lexer that gives each word of a grammar its own token leaves nothing that
can be named by such a word. Here a word is a name wherever the grammar
cannot go on with the word. The choice is made from left to right and
depends only on what has been read, so a text has exactly one reading as
tokens.

A sentence written with the words of the grammar keeps all of them.
Therefore a reader that makes this choice reads everything that the plain
reader reads, with the same derivation, and it reads further texts.

Where the grammar can go on with a word, it is the word. This holds even if
the text is refused later and a name in this place would have been accepted.

## Reference

* E. Van Wyk and A. C. Schwerdfeger, Context-aware scanning for parsing
  extensible languages, 2007.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer

open Mettapedia.GSLT.Parsing
open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
open ClassAwareParserPackCorrespondence ParserProfileSemantics PresentationExprSemantics

section Choice

variable (profile : ParserProfileLayer) (plan : CompiledParserPackPlan) (name? : Token → Option Token)

/-- `ys` are the tokens `xs`, read after the codes `u`, in which a word is a
name exactly where the grammar cannot go on with the word. The function
`name?` gives the name that is spelled like a word. -/
inductive Named : List Nat → Input → Input → Prop
  | nil {u : List Nat} : Named u [] []
  | keep {u : List Nat} {x : Token} {xs ys : Input} :
      name? x = none ∨ GoesOn profile plan u x.code → Named (x.code :: u) xs ys →
      Named u (x :: xs) (x :: ys)
  | name {u : List Nat} {x y : Token} {xs ys : Input} :
      name? x = some y → ¬ GoesOn profile plan u x.code → Named (y.code :: u) xs ys →
      Named u (x :: xs) (y :: ys)

variable {profile plan name?}

theorem Named.unique {u : List Nat} {xs ys zs : Input} (h : Named profile plan name? u xs ys)
    (k : Named profile plan name? u xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k; rfl
  | keep may _ ih =>
    cases k with
    | keep _ k => rw [ih k]
    | name named not _ => rcases may with h | h <;> simp_all
  | name named not _ ih =>
    cases k with
    | keep may _ => rcases may with h | h <;> simp_all
    | name named' _ k =>
      obtain rfl := Option.some.inj (named.symm.trans named')
      rw [ih k]

/-- A sentence keeps its words. -/
theorem named_of_sentence (endless : Endless plan) {xs : Input} {tree : CST}
    (d : Nonempty (ParserPackRootDerives profile plan (codes xs) tree)) :
    Named profile plan name? [] xs xs := by
  suffices all : ∀ done rest, xs = done ++ rest →
      Named profile plan name? (codes done).reverse rest rest from all [] xs rfl
  intro done rest
  induction rest generalizing done with
  | nil => exact fun _ => .nil
  | cons x rest ih =>
    intro split
    refine .keep (.inr (goesOn_of_sentence endless d (v := codes rest) (by simp [split, codes]))) ?_
    simpa [codes] using ih (done ++ [x]) (by simp [split])

variable (profile plan name?)

/-- Choose the tokens from left to right. `earlier` has the valid items of
the positions before, `column` those of the present one. -/
def choose (rules : Std.HashMap String (List CompiledStructuralProduction)) (fuel : Nat) :
    Array (List Item) → List Item → Input → Input → Option Input
  | _, _, [], done => some done.reverse
  | earlier, column, x :: xs, done =>
    let y := match name? x with
      | some y => if goesOn profile plan column x.code then x else y
      | none => x
    let earlier := earlier.push column
    match close (consequences rules earlier) fuel ∅ []
        (column.filterMap (·.after profile plan y.code)) with
    | some next => choose rules fuel earlier next xs (y :: done)
    | none => none

/-- The tokens in which a word is a name wherever the grammar cannot go on
with it. The search for valid items at one position has a budget. -/
def nameWords (fuel : Nat) (xs : Input) : Option Input :=
  let rules := index plan.structural
  match close (consequences rules #[]) fuel ∅ [] [entry plan] with
  | some first => choose profile plan name? rules fuel #[] first xs []
  | none => none

variable {profile plan name?}

theorem choose_named {fuel : Nat} {u : List Nat} {earlier : Array (List Item)} {column : List Item}
    {xs done zs : Input} (columns : Columns profile plan earlier u)
    (here : ∀ x, x ∈ column ↔ Valid profile plan u x)
    (h : choose profile plan name? (index plan.structural) fuel earlier column xs done = some zs) :
    ∃ ys, zs = done.reverse ++ ys ∧ Named profile plan name? u xs ys := by
  induction xs generalizing u earlier column done with
  | nil => exact ⟨[], by simpa [choose] using h.symm, .nil⟩
  | cons x xs ih =>
    simp only [choose] at h
    split at h
    · rename_i next closed
      have push := columns.push here
      generalize chosen : (match name? x with
        | some y => if goesOn profile plan column x.code then x else y
        | none => x) = y at h closed
      have after := mem_column (push y.code) (fun z => by simp [Begins, here]) closed
      obtain ⟨ys, rfl, rest⟩ := ih (push y.code) after h
      refine ⟨y :: ys, by simp, ?_⟩
      split at chosen
      · rename_i z named
        split at chosen
        · rename_i goes
          subst chosen
          exact .keep (.inr ((goesOn_eq_true here).mp goes)) rest
        · rename_i stops
          subst chosen
          exact .name named (fun goes => stops ((goesOn_eq_true here).mpr goes)) rest
      · rename_i plain
        subst chosen
        exact .keep (.inl plain) rest
    · contradiction

theorem nameWords_named {fuel : Nat} {xs ys : Input}
    (h : nameWords profile plan name? fuel xs = some ys) : Named profile plan name? [] xs ys := by
  simp only [nameWords] at h
  split at h
  · rename_i first closed
    have columns : Columns profile plan #[] [] := ⟨rfl, fun v _ shorter => absurd shorter (by simp)⟩
    obtain ⟨_, rfl, named⟩ :=
      choose_named columns (mem_column columns (fun x => by simp [Begins]) closed) h
    simpa using named
  · contradiction

theorem choose_finishes {u : List Nat} {earlier : Array (List Item)} {column : List Item}
    {xs done : Input} (columns : Columns profile plan earlier u)
    (here : ∀ x, x ∈ column ↔ Valid profile plan u x) :
    ∃ n, ∀ fuel ≥ n,
      (choose profile plan name? (index plan.structural) fuel earlier column xs done).isSome := by
  induction xs generalizing u earlier column done with
  | nil => exact ⟨0, fun _ _ => by simp [choose]⟩
  | cons x xs ih =>
    generalize chosen : (match name? x with
      | some y => if goesOn profile plan column x.code then x else y
      | none => x) = y
    have push := columns.push here y.code
    have begins : ∀ z, z ∈ column.filterMap (·.after profile plan y.code) ↔
        Begins profile plan (y.code :: u) z := fun z => by simp [Begins, here]
    obtain ⟨n, h⟩ := column_finishes push begins
    obtain ⟨next, closed⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨m, rest⟩ := ih (done := y :: done) push (mem_column push begins closed)
    refine ⟨max n m, fun fuel enough => ?_⟩
    simp only [choose, chosen, close_mono closed (by omega : n ≤ fuel)]
    exact rest fuel (by omega)

theorem nameWords_finishes (xs : Input) :
    ∃ n, ∀ fuel ≥ n, (nameWords profile plan name? fuel xs).isSome := by
  have columns : Columns profile plan #[] [] := ⟨rfl, fun v _ shorter => absurd shorter (by simp)⟩
  have begins : ∀ x, x ∈ [entry plan] ↔ Begins profile plan [] x := fun x => by simp [Begins]
  obtain ⟨n, h⟩ := column_finishes columns begins
  obtain ⟨first, closed⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨m, rest⟩ := choose_finishes (name? := name?) (xs := xs) (done := []) columns
    (mem_column columns begins closed)
  refine ⟨max n m, fun fuel enough => ?_⟩
  simp only [nameWords, close_mono closed (by omega : n ≤ fuel)]
  exact rest fuel (by omega)

end Choice

/-- The name spelled like a word of the grammar. Marks begin with another
character, and no name is spelled like them. -/
def wordAsName (t : Token) : Option Token :=
  if t.category = "literal" ∧ t.value.toList.head?.any Identifier.initial then
    some (Notation.scalar "Ident" t.value t.value)
  else none

/-- The reader in which a word of the grammar is a name wherever the grammar
cannot go on with the word. If the budget of the search is too small, the
words stay. -/
def withNames (R : Reader) (fuel : Nat := 2 ^ 40) : Reader :=
  { R with scan := fun text => (R.scan text).map fun xs =>
      (nameWords R.grammar.profile R.plan.machine wordAsName fuel xs).getD xs }

variable {R : Reader} {fuel : Nat} {text : String}

/-- A text that is a sentence with the words of the grammar has the same
tokens as before. -/
theorem withNames_scan {xs : Input} {t : CST} (scanned : R.scan text = some xs)
    (parsed : Nonempty (R.plan.Recognizes xs t)) : (withNames R fuel).scan text = some xs := by
  have keeps : Named R.grammar.profile R.plan.machine wordAsName [] xs xs :=
    named_of_sentence (endless_of_compilation R.plan.compiled)
      (parsed.map (sourcePlanRootDerivationEquiv
        (ParserPackPlanAgreement.of_compilation R.plan.compiled) t))
  simp only [withNames, scanned, Option.map_some, Option.some.injEq]
  cases h : nameWords R.grammar.profile R.plan.machine wordAsName fuel xs with
  | none => rfl
  | some ys => exact (nameWords_named h).unique keeps

/-- The same derivation gives the same document as before. -/
theorem withNames_check {c : ClassAwareParserPackCertificate.Certificate} {d : Document}
    (h : R.check text c = some d) : (withNames R fuel).check text c = some d := by
  simp only [Reader.check, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨xs, scanned, t, parsed, decoded⟩ := h
  exact ⟨xs, withNames_scan scanned ((R.plan.recognizes_iff xs t).mpr ⟨c, parsed⟩), t, parsed, decoded⟩

theorem withNames_reads {d : Document} (h : R.Reads text d) : (withNames R fuel).Reads text d := by
  obtain ⟨xs, scanned, t, parsed, decoded⟩ := h
  exact ⟨xs, withNames_scan scanned parsed, t, parsed, decoded⟩

/-- Whatever is read is a sentence in which each word was chosen as said. -/
theorem withNames_sound {d : Document} (h : (withNames R fuel).Reads text d) :
    ∃ xs ys, R.scan text = some xs ∧
      Named R.grammar.profile R.plan.machine wordAsName [] xs ys ∧
      ∃ t, Nonempty (R.plan.Recognizes ys t) ∧ R.decode ys t = some d := by
  obtain ⟨ys, scanned, t, parsed, decoded⟩ := h
  obtain ⟨xs, plain, rfl⟩ := Option.map_eq_some_iff.mp scanned
  refine ⟨xs, _, plain, ?_, t, parsed, decoded⟩
  cases found : nameWords R.grammar.profile R.plan.machine wordAsName fuel xs with
  | some ys => simpa [found] using nameWords_named found
  | none =>
    simp only [found, Option.getD_none] at parsed ⊢
    exact named_of_sentence (endless_of_compilation R.plan.compiled)
      (parsed.map (sourcePlanRootDerivationEquiv
        (ParserPackPlanAgreement.of_compilation R.plan.compiled) t))

/-- With a sufficient budget exactly the texts are read that are sentences
once each word is chosen as said. -/
theorem withNames_iff (d : Document) :
    ∃ n, ∀ fuel ≥ n, ((withNames R fuel).Reads text d ↔
      ∃ xs ys, R.scan text = some xs ∧
        Named R.grammar.profile R.plan.machine wordAsName [] xs ys ∧
        ∃ t, Nonempty (R.plan.Recognizes ys t) ∧ R.decode ys t = some d) := by
  cases scanned : R.scan text with
  | none => exact ⟨0, fun fuel _ => ⟨fun h => scanned ▸ withNames_sound h, by simp⟩⟩
  | some xs =>
    obtain ⟨n, enough⟩ := nameWords_finishes (profile := R.grammar.profile)
      (plan := R.plan.machine) (name? := wordAsName) xs
    refine ⟨n, fun fuel le => ⟨fun h => scanned ▸ withNames_sound h, ?_⟩⟩
    rintro ⟨_, ys, eq, named, t, parsed, decoded⟩
    obtain rfl := Option.some.inj eq
    obtain ⟨zs, found⟩ := Option.isSome_iff_exists.mp (enough fuel le)
    obtain rfl := (nameWords_named found).unique named
    exact ⟨zs, by simp [withNames, scanned, found], t, parsed, decoded⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
