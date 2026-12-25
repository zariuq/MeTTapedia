module

public import Mettapedia.GSLT.Parsing.CanonicalGrammar

/-!
# The word that comes next

A reader that sees the next word of a text can leave out many productions. The usual relations say which of them are
left. They are the least relations that agree with the productions:

* `Nullable`: the symbol has the empty text.
* `First`: a text of these symbols can begin with this word.
* `Follow`: this word can come behind a text of this category.
* `Predicts`: a text of this production can begin so. If the text is empty, then this is what comes behind it.

No tree is lost by such a choice. If a production is used in a tree, then it is predicted by the word that comes next
(`Predicts.of_items`), and every category in it is followed by a word that can follow it (`Follow.of_items`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.CanonicalGrammar

/-! ## What comes next -/

/-- What can come next in a text: a fixed word, a token of a class, the end, or the end of a text that is not
finished. -/
inductive Lookahead where
  | fixed (text : String)
  | token (cls : String)
  | theEnd
  | unfinished
  deriving DecidableEq

/-- What is seen of a word when it comes next. -/
def Tok.lookahead : Tok → Lookahead
  | .fixed text => .fixed text
  | .lexeme cls _ => .token cls

/-- What comes next in a list of words that is followed by `n`. -/
def lookahead (n : Lookahead) : List Tok → Lookahead
  | [] => n
  | t :: _ => t.lookahead

theorem lookahead_append (n : Lookahead) (first rest : List Tok) :
    lookahead n (first ++ rest) = lookahead (lookahead n rest) first := by
  cases first <;> rfl

/-! ## The relations -/

section Relations
variable (productions : List Production)

/-- **The symbol has the empty text.** -/
inductive Nullable : Sym → Prop where
  | rule {p : Production} (mem : p ∈ productions) (all : ∀ s ∈ p.rhs, Nullable s) : Nullable (.rule p.lhs)

/-- **A text of these symbols can begin with this word.** -/
inductive First : List Sym → Lookahead → Prop where
  | fixed (text : String) (rest : List Sym) : First (.fixed text :: rest) (.fixed text)
  | token (cls : String) (rest : List Sym) : First (.token cls :: rest) (.token cls)
  | rule {p : Production} {n : Lookahead} (mem : p ∈ productions) (first : First p.rhs n) (rest : List Sym) :
      First (.rule p.lhs :: rest) n
  | behind {s : Sym} {rest : List Sym} {n : Lookahead} (empty : Nullable productions s) (first : First rest n) :
      First (s :: rest) n

/-- **This can come behind a text of the category** in a text of the category `root`. The end of a text that is not
finished can come everywhere. -/
inductive Follow (root : String) : String → Lookahead → Prop where
  | root : Follow root root .theEnd
  | unfinished (c : String) : Follow root c .unfinished
  | within {p : Production} {before after : List Sym} {c : String} {n : Lookahead} (mem : p ∈ productions)
      (here : p.rhs = before ++ .rule c :: after) (first : First productions after n) : Follow root c n
  | last {p : Production} {before after : List Sym} {c : String} {n : Lookahead} (mem : p ∈ productions)
      (here : p.rhs = before ++ .rule c :: after) (empty : ∀ s ∈ after, Nullable productions s)
      (behind : Follow root p.lhs n) : Follow root c n

/-- **The next word predicts the production**: a text of the production can begin with it, or the text is empty and the
word can come behind it. -/
def Predicts (root : String) (p : Production) (n : Lookahead) : Prop :=
  First productions p.rhs n ∨ (∀ s ∈ p.rhs, Nullable productions s) ∧ Follow productions root p.lhs n
end Relations

/-! ## No tree is lost -/

variable {G : Grammar}

/-- What begins a text of one category begins a text with more symbols behind it. -/
theorem First.of_one {productions : List Production} {s : Sym} {n : Lookahead} (first : First productions [s] n)
    (rest : List Sym) : First productions (s :: rest) n := by
  cases first with
  | fixed text => exact .fixed text rest
  | token cls => exact .token cls rest
  | rule mem first => exact .rule mem first rest
  | behind _ none => cases none

private theorem begins {P : String → List Tok → Tree → Prop}
    (each : ∀ {c toks t}, P c toks t → ∀ n, First G.productions [.rule c] (lookahead n toks) ∨
      Nullable G.productions (.rule c) ∧ toks = [])
    {rhs : List Sym} {toks : List Tok} {kids : List Tree} (items : ItemsWith G P rhs toks kids) (n : Lookahead) :
    First G.productions rhs (lookahead n toks) ∨ (∀ s ∈ rhs, Nullable G.productions s) ∧ toks = [] := by
  induction items with
  | nil => exact .inr ⟨fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
  | fixed text rest toks kids _ _ => exact .inl (.fixed text rest)
  | token cls s _ rest toks kids _ _ => exact .inl (.token cls rest)
  | rule c sub t _ known rest toks kids _ ih =>
    rw [lookahead_append]
    rcases each known (lookahead n toks) with first | ⟨empty, rfl⟩
    · exact .inl (first.of_one rest)
    · rcases ih with first | ⟨all, rfl⟩
      · exact .inl (.behind empty first)
      · exact .inr ⟨List.forall_mem_cons.mpr ⟨empty, all⟩, rfl⟩

/-- **A text of a category begins with one of its first words, or it is empty.** -/
theorem Derives.first {c : String} {toks : List Tok} {t : Tree} (h : Derives G c toks t) (n : Lookahead) :
    First G.productions [.rule c] (lookahead n toks) ∨ Nullable G.productions (.rule c) ∧ toks = [] := by
  refine Derives.induction_with (fun c toks _ => ∀ n, First G.productions [.rule c] (lookahead n toks) ∨
    Nullable G.productions (.rule c) ∧ toks = []) (fun p mem toks kids _ items n => ?_) h n
  rcases begins (fun known => known) items n with first | ⟨all, empty⟩
  · exact .inl (.rule mem first [])
  · exact .inr ⟨.rule mem all, empty⟩

/-- The items of a derivation with the derivations of their parts. -/
theorem DerivesItems.itemsWith {rhs : List Sym} {toks : List Tok} {kids : List Tree}
    (h : DerivesItems G rhs toks kids) :
    ItemsWith G (fun c toks t => Derives G c toks t) rhs toks kids := by
  induction h using DerivesItems.rec (motive_1 := fun _ _ _ _ => True) with
  | node => trivial
  | nil => exact .nil
  | fixed text rest toks kids _ ih => exact .fixed text rest toks kids ih
  | token cls s lexeme rest toks kids _ ih => exact .token cls s lexeme rest toks kids ih
  | rule c sub t sound rest toks kids _ _ ih => exact .rule c sub t sound sound rest toks kids ih

/-- The items without the facts about their parts. -/
theorem ItemsWith.derives {P : String → List Tok → Tree → Prop} {rhs : List Sym} {toks : List Tok} {kids : List Tree}
    (items : ItemsWith G P rhs toks kids) : DerivesItems G rhs toks kids := by
  induction items with
  | nil => exact .nil
  | fixed text rest toks kids _ ih => exact .fixed text rest toks kids ih
  | token cls s lexeme rest toks kids _ ih => exact .token cls s lexeme rest toks kids ih
  | rule n sub t sound _ rest toks kids _ ih => exact .rule n sub t sound rest toks kids ih

/-- The same for a list of symbols. -/
theorem DerivesItems.first {rhs : List Sym} {toks : List Tok} {kids : List Tree} (h : DerivesItems G rhs toks kids)
    (n : Lookahead) :
    First G.productions rhs (lookahead n toks) ∨ (∀ s ∈ rhs, Nullable G.productions s) ∧ toks = [] :=
  begins (fun known => known.first) h.itemsWith n

/-- **A production that is used is predicted by what comes next**, if what comes behind its text can follow its
category. -/
theorem Predicts.of_items {root : String} {p : Production} {toks : List Tok} {kids : List Tree}
    (items : DerivesItems G p.rhs toks kids) {n : Lookahead} (behind : Follow G.productions root p.lhs n) :
    Predicts G.productions root p (lookahead n toks) := by
  rcases items.first n with first | ⟨all, rfl⟩
  · exact .inl first
  · exact .inr ⟨all, behind⟩

/-- **A category in a production is followed by what can follow it.** -/
theorem Follow.of_items {root : String} {p : Production} (mem : p ∈ G.productions) {before after : List Sym}
    {c : String} (here : p.rhs = before ++ .rule c :: after) {toks : List Tok} {kids : List Tree}
    (items : DerivesItems G after toks kids) {n : Lookahead} (behind : Follow G.productions root p.lhs n) :
    Follow G.productions root c (lookahead n toks) := by
  rcases items.first n with first | ⟨all, rfl⟩
  · exact .within mem here first
  · exact .last mem here all behind

/-! ## Finite sets that are closed

The relations are the least ones. So sets that are closed under the productions have all that can come, and whether they
are closed can be checked. -/

/-- The categories with the empty text, the words that a text of a category can begin with, and the words that can come
behind it. -/
structure LookaheadSets where
  nullable : List String
  first : String → List Lookahead
  follow : String → List Lookahead

namespace LookaheadSets
variable (t : LookaheadSets)

def empty : Sym → Bool
  | .rule c => decide (c ∈ t.nullable)
  | _ => false

/-- The words that a text of these symbols can begin with. -/
def begins : List Sym → List Lookahead
  | [] => []
  | .fixed text :: _ => [.fixed text]
  | .token cls :: _ => [.token cls]
  | .rule c :: rest => t.first c ++ if c ∈ t.nullable then begins rest else []

/-- The categories in a list of symbols, each with the symbols behind it. -/
def behind : List Sym → List (String × List Sym)
  | [] => []
  | .rule c :: rest => (c, rest) :: behind rest
  | .fixed _ :: rest | .token _ :: rest => behind rest

/-- **The sets are closed under the productions.** -/
def Closed (productions : List Production) (root : String) : Prop :=
  (∀ p ∈ productions, (∀ s ∈ p.rhs, t.empty s = true) → p.lhs ∈ t.nullable) ∧
    (∀ p ∈ productions, ∀ n ∈ t.begins p.rhs, n ∈ t.first p.lhs) ∧ Lookahead.theEnd ∈ t.follow root ∧
      ∀ p ∈ productions, ∀ x ∈ behind p.rhs, (∀ n ∈ t.begins x.2, n ∈ t.follow x.1) ∧
        ((∀ s ∈ x.2, t.empty s = true) → ∀ n ∈ t.follow p.lhs, n ∈ t.follow x.1)

instance (productions : List Production) (root : String) : Decidable (t.Closed productions root) := by
  unfold Closed
  infer_instance

variable {t} {productions : List Production} {root : String} (closed : t.Closed productions root)
include closed

theorem empty_of_nullable {s : Sym} (empty : Nullable productions s) : t.empty s = true := by
  induction empty with
  | rule mem _ ih => exact decide_eq_true (closed.1 _ mem ih)

theorem mem_begins {rhs : List Sym} {n : Lookahead} (first : First productions rhs n) : n ∈ t.begins rhs := by
  induction first with
  | fixed | token => exact List.mem_singleton_self _
  | rule mem _ rest ih => exact List.mem_append_left _ (closed.2.1 _ mem _ ih)
  | @behind s rest n empty _ ih =>
    have inside := empty_of_nullable closed empty
    cases s with
    | rule c => exact List.mem_append_right _ (by rwa [ite_eq_left (of_decide_eq_true inside)])
    | fixed | token => exact nomatch inside

omit closed in
theorem mem_behind {c : String} {after : List Sym} : ∀ before : List Sym,
    (c, after) ∈ behind (before ++ .rule c :: after)
  | [] => List.mem_cons_self ..
  | .rule _ :: before => List.mem_cons_of_mem _ (mem_behind before)
  | .fixed _ :: before | .token _ :: before => mem_behind before

theorem mem_follow {c : String} {n : Lookahead} (follow : Follow productions root c n) :
    n = .unfinished ∨ n ∈ t.follow c := by
  induction follow with
  | root => exact .inr closed.2.2.1
  | unfinished => exact .inl rfl
  | within mem here first => exact .inr ((closed.2.2.2 _ mem _ (here ▸ mem_behind _)).1 _ (mem_begins closed first))
  | last mem here empty _ ih =>
    exact ih.imp_right ((closed.2.2.2 _ mem _ (here ▸ mem_behind _)).2 (fun s inside => empty_of_nullable closed
      (empty s inside)) _)

/-- **A production that is predicted is found with the sets.** -/
theorem mem_of_predicts {p : Production} {n : Lookahead} (predicts : Predicts productions root p n) :
    n ∈ t.begins p.rhs ∨ (∀ s ∈ p.rhs, t.empty s = true) ∧ (n = .unfinished ∨ n ∈ t.follow p.lhs) :=
  predicts.imp (mem_begins closed) fun ⟨all, behind⟩ =>
    ⟨fun s mem => empty_of_nullable closed (all s mem), mem_follow closed behind⟩
end LookaheadSets

/-! ## An example

`S ::= A "b"`, `A ::= "a"`, and `A` can be empty. -/

namespace NextWordExample

def productions : List Production :=
  [⟨"Pair", "S", [.rule "A", .fixed "b"]⟩, ⟨"Some", "A", [.fixed "a"]⟩, ⟨"None", "A", []⟩]

def sets : LookaheadSets where
  nullable := ["A"]
  first c := if c = "S" then [.fixed "a", .fixed "b"] else [.fixed "a"]
  follow c := if c = "S" then [.theEnd] else [.fixed "b"]

theorem closed : sets.Closed productions "S" := by decide +kernel

/-- Without `b` among the first words of `S` the sets are not closed, since `A` can be empty. -/
theorem not_closed : ¬ LookaheadSets.Closed { sets with first := fun _ => [.fixed "a"] } productions "S" := by
  decide +kernel

/-- The empty production of `A` is predicted by `b`, which comes behind it. -/
theorem none_predicted : Predicts productions "S" ⟨"None", "A", []⟩ (.fixed "b") :=
  .inr ⟨fun _ mem => (List.not_mem_nil mem).elim,
    .within (p := ⟨"Pair", "S", [.rule "A", .fixed "b"]⟩) (before := []) (List.mem_cons_self ..) rfl (.fixed "b" [])⟩

/-- It is not predicted by `a`, and the production of `S` is not predicted by the end. -/
theorem not_predicted : ¬ Predicts productions "S" ⟨"None", "A", []⟩ (.fixed "a") ∧
    ¬ Predicts productions "S" ⟨"Pair", "S", [.rule "A", .fixed "b"]⟩ .theEnd :=
  ⟨fun predicts => absurd (LookaheadSets.mem_of_predicts closed predicts) (by decide +kernel),
    fun predicts => absurd (LookaheadSets.mem_of_predicts closed predicts) (by decide +kernel)⟩
end NextWordExample

end Mettapedia.GSLT.Parsing.CanonicalGrammar
