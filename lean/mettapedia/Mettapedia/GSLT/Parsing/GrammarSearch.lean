module

public import Mettapedia.GSLT.Parsing.FirstAndFollow

/-!
# A grammar as a search

In Prolog a grammar is a program. Each production is a clause, the clauses of a category are tried in the order in which
they are written, and the symbols of a clause are read from left to right. An answer is a tree together with the words
behind its text. A clause that ends with a cut keeps the first answer of its body and leaves out the clauses behind it.

* `search_iff`: without cuts the answers are exactly the trees of the grammar. So a Prolog grammar that only reads means
  the same as the grammar that it spells out.
* `search_skip`: a clause that cannot begin with the next word may be skipped. The answers stay the same, also their
  number and their order, with cuts and without.
* `one_reading`: if the next word never leaves two clauses, then a whole text has at most one answer, and a reader that
  never comes back to a choice finds it. Whether this holds can be decided (`LookaheadSets.OneChoice`).
* `one_reading_with_cuts`: this holds for clauses with cuts, too, if a clause that can be empty is the last one of its
  category (`LookaheadSets.EmptyLast`). In the other order a cut can lose the reading (`cut_loses`).

The theorems speak of searches that end. A clause that calls its own category first never ends (`never_ends`).

The two lists of a Prolog grammar, a text and what is left of it, are two places in one text. With places instead of
lists the clauses are the inferences of `Compilation/Correctness/ReadingTexts/Trees`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.CanonicalGrammar

/-! ## Answers one after the other -/

section Answers
variable {α β : Type}

/-- The answers of one goal after the other. There is no list if a goal does not end. -/
def inOrder (goal : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: rest => (goal a).bind fun now => (inOrder goal rest).map (now ++ ·)

/-- The same for the clauses of a category. A clause with a cut keeps its first answer and leaves out what is behind. -/
def clauses (goal : α → Option (List β)) (cut : α → Bool) : List α → Option (List β)
  | [] => some []
  | a :: rest => (goal a).bind fun now =>
      if cut a && !now.isEmpty then some (now.take 1) else (clauses goal cut rest).map (now ++ ·)

theorem inOrder_cons {goal : α → Option (List β)} {a : α} {rest : List α} {all : List β} :
    inOrder goal (a :: rest) = some all ↔
      ∃ now later, goal a = some now ∧ inOrder goal rest = some later ∧ all = now ++ later := by
  simp only [inOrder, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨now, here, later, behind, rfl⟩
    exact ⟨now, later, here, behind, rfl⟩
  · rintro ⟨now, later, here, behind, rfl⟩
    exact ⟨now, here, later, behind, rfl⟩

theorem mem_inOrder {goal : α → Option (List β)} {b : β} : ∀ {l : List α} {all : List β}, inOrder goal l = some all →
    (b ∈ all ↔ ∃ a ∈ l, ∃ now, goal a = some now ∧ b ∈ now)
  | [], all, h => by
    cases h
    simp
  | a :: rest, all, h => by
    obtain ⟨now, later, here, behind, rfl⟩ := inOrder_cons.mp h
    rw [List.mem_append, mem_inOrder behind]
    constructor
    · rintro (mem | ⟨x, inside, found, eq, mem⟩)
      · exact ⟨a, List.mem_cons_self .., now, here, mem⟩
      · exact ⟨x, List.mem_cons_of_mem _ inside, found, eq, mem⟩
    · rintro ⟨x, inside, found, eq, mem⟩
      rcases List.mem_cons.mp inside with rfl | inside
      · exact .inl (by rw [here] at eq; exact Option.some.inj eq ▸ mem)
      · exact .inr ⟨x, inside, found, eq, mem⟩

theorem ends_of_inOrder {goal : α → Option (List β)} : ∀ {l : List α} {all : List β}, inOrder goal l = some all →
    ∀ a ∈ l, ∃ now, goal a = some now
  | a :: rest, all, h, x, mem => by
    obtain ⟨now, later, here, behind, -⟩ := inOrder_cons.mp h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨now, here⟩
    · exact ends_of_inOrder behind x mem

theorem clauses_without_cut {goal : α → Option (List β)} {cut : α → Bool} : ∀ {l : List α},
    (∀ a ∈ l, cut a = false) → clauses goal cut l = inOrder goal l
  | [], _ => rfl
  | a :: rest, uncut => by
    simp only [clauses, inOrder, uncut a (List.mem_cons_self ..), Bool.false_and, Bool.false_eq_true, ite_false,
      clauses_without_cut fun x mem => uncut x (List.mem_cons_of_mem _ mem)]

/-- What a goal answers in one search it may answer in the other. -/
theorem inOrder_mono {goal other : α → Option (List β)} : ∀ {l : List α} {all : List β},
    (∀ a ∈ l, ∀ now, goal a = some now → other a = some now) → inOrder goal l = some all → inOrder other l = some all
  | [], _, _, h => h
  | a :: rest, all, same, h => by
    obtain ⟨now, later, here, behind, rfl⟩ := inOrder_cons.mp h
    exact inOrder_cons.mpr ⟨now, later, same a (List.mem_cons_self ..) _ here,
      inOrder_mono (fun x mem => same x (List.mem_cons_of_mem _ mem)) behind, rfl⟩

theorem clauses_mono {goal other : α → Option (List β)} {cut : α → Bool} : ∀ {l : List α} {all : List β},
    (∀ a ∈ l, ∀ now, goal a = some now → other a = some now) → clauses goal cut l = some all →
      clauses other cut l = some all
  | [], _, _, h => h
  | a :: rest, all, same, h => by
    simp only [clauses, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨now, here, h⟩ := h
    refine ⟨now, same a (List.mem_cons_self ..) _ here, ?_⟩
    split at h
    · rwa [ite_eq_left ‹_›]
    · rw [ite_eq_right ‹_›]
      obtain ⟨later, behind, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [clauses_mono (fun x mem => same x (List.mem_cons_of_mem _ mem)) behind]
      rfl

/-- An answer of the clauses is an answer of one of them. -/
theorem mem_of_clauses {goal : α → Option (List β)} {cut : α → Bool} {b : β} : ∀ {l : List α} {all : List β},
    clauses goal cut l = some all → b ∈ all → ∃ a ∈ l, ∃ now, goal a = some now ∧ b ∈ now
  | [], _, h, mem => by
    cases h
    exact (List.not_mem_nil mem).elim
  | a :: rest, all, h, mem => by
    simp only [clauses, Option.bind_eq_some_iff] at h
    obtain ⟨now, here, h⟩ := h
    split at h
    · cases h
      exact ⟨a, List.mem_cons_self .., now, here, List.mem_of_mem_take mem⟩
    · obtain ⟨later, behind, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨a, List.mem_cons_self .., now, here, mem⟩
      · obtain ⟨x, inside, found⟩ := mem_of_clauses behind mem
        exact ⟨x, List.mem_cons_of_mem _ inside, found⟩
theorem inOrder_one {goal : α → Option (List β)} : ∀ {l : List α} {all : List β}, l.length ≤ 1 →
    (∀ a ∈ l, ∀ now, goal a = some now → now.length ≤ 1) → inOrder goal l = some all → all.length ≤ 1
  | [], _, _, _, h => by
    cases h
    exact Nat.zero_le _
  | [a], all, _, one, h => by
    obtain ⟨now, later, here, behind, rfl⟩ := inOrder_cons.mp h
    cases behind
    simpa using one a (List.mem_cons_self ..) now here

theorem clauses_none {goal : α → Option (List β)} {cut : α → Bool} : ∀ {l : List α},
    (∀ a ∈ l, goal a = some []) → clauses goal cut l = some []
  | [], _ => rfl
  | a :: rest, idle => by
    simp [clauses, idle a (List.mem_cons_self ..), clauses_none fun x mem => idle x (List.mem_cons_of_mem _ mem)]

theorem clauses_one {goal : α → Option (List β)} {cut : α → Bool} {active : α → Prop} :
    ∀ {l : List α} {all : List β}, l.Pairwise (fun a b => active a → ¬ active b) →
      (∀ a ∈ l, ¬ active a → goal a = some []) → (∀ a ∈ l, ∀ now, goal a = some now → now.length ≤ 1) →
        clauses goal cut l = some all → all.length ≤ 1
  | [], _, _, _, _, h => by
    cases h
    exact Nat.zero_le _
  | a :: rest, all, alone, idle, one, h => by
    simp only [clauses, Option.bind_eq_some_iff] at h
    obtain ⟨now, here, h⟩ := h
    split at h
    · cases h
      exact (List.length_take_le ..)
    · obtain ⟨later, behind, rfl⟩ := Option.map_eq_some_iff.mp h
      have alone := List.pairwise_cons.mp alone
      by_cases busy : active a
      · rw [clauses_none fun x mem => idle x (List.mem_cons_of_mem _ mem) (alone.1 x mem busy)] at behind
        cases behind
        simpa using one a (List.mem_cons_self ..) now here
      · rw [idle a (List.mem_cons_self ..) busy] at here
        cases here
        exact clauses_one alone.2 (fun x mem => idle x (List.mem_cons_of_mem _ mem))
          (fun x mem => one x (List.mem_cons_of_mem _ mem)) behind
end Answers

/-! ## The search -/

/-- A Prolog grammar that only reads: its clauses in order, the words of each token class, and the clauses that end with
a cut. -/
structure ReadingProgram where
  productions : List Production
  lexeme : String → String → Bool
  cut : Production → Bool := fun _ => false

namespace ReadingProgram

/-- **The grammar that the program spells out.** -/
def grammar (P : ReadingProgram) : Grammar := ⟨P.productions, fun cls word => P.lexeme cls word = true⟩

/-- The symbols of a clause from left to right. `category` answers for the categories. -/
def items (P : ReadingProgram) (category : String → List Tok → Option (List (Tree × List Tok))) :
    List Sym → List Tok → Option (List (List Tree × List Tok))
  | [], s => some [([], s)]
  | .fixed text :: rest, .fixed word :: s => if text = word then P.items category rest s else some []
  | .fixed _ :: _, _ => some []
  | .token cls :: rest, .lexeme kind word :: s =>
      if cls = kind ∧ P.lexeme cls word = true then
        (P.items category rest s).map (·.map fun a => (.leaf cls word :: a.1, a.2))
      else some []
  | .token _ :: _, _ => some []
  | .rule c :: rest, s =>
      (category c s).bind (inOrder fun t => (P.items category rest t.2).map (·.map fun a => (t.1 :: a.1, a.2)))

/-- **The search**, `n` calls deep. A clause is tried at a text if `may` says so. -/
def search (P : ReadingProgram) (may : Production → List Tok → Bool) :
    Nat → String → List Tok → Option (List (Tree × List Tok))
  | 0, _, _ => none
  | n + 1, c, s => clauses (fun p =>
      if p.lhs = c ∧ may p s = true then
        (P.items (P.search may n) p.rhs s).map (·.map fun a => (.node p.label a.1, a.2))
      else some []) P.cut P.productions

/-- Prolog tries every clause. -/
def everyClause : Production → List Tok → Bool := fun _ _ => true

variable {P : ReadingProgram}

/-! ## The answers are the trees -/

/-- What the search answers for the symbols of a clause is a derivation of the words that it has read. -/
theorem items_sound {category : String → List Tok → Option (List (Tree × List Tok))}
    (sound : ∀ {c s all t r}, category c s = some all → (t, r) ∈ all → ∃ w, s = w ++ r ∧ Derives P.grammar c w t) :
    ∀ {rhs : List Sym} {s : List Tok} {all : List (List Tree × List Tok)} {kids : List Tree} {r : List Tok},
      P.items category rhs s = some all → (kids, r) ∈ all → ∃ w, s = w ++ r ∧ DerivesItems P.grammar rhs w kids
  | [], s, all, kids, r, h, mem => by
    cases h
    cases List.mem_singleton.mp mem
    exact ⟨[], rfl, .nil⟩
  | .fixed text :: rest, .fixed word :: s, all, kids, r, h, mem => by
    simp only [items] at h
    split at h
    · subst text
      obtain ⟨w, rfl, d⟩ := items_sound sound h mem
      exact ⟨.fixed word :: w, rfl, .fixed word rest w kids d⟩
    · cases h
      exact (List.not_mem_nil mem).elim
  | .fixed _ :: _, [], _, _, _, h, mem | .fixed _ :: _, .lexeme .. :: _, _, _, _, h, mem
  | .token _ :: _, [], _, _, _, h, mem | .token _ :: _, .fixed _ :: _, _, _, _, h, mem => by
    cases h
    exact (List.not_mem_nil mem).elim
  | .token cls :: rest, .lexeme kind word :: s, all, kids, r, h, mem => by
    simp only [items] at h
    split at h
    · rename_i fits
      obtain ⟨rfl, stands⟩ := fits
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨⟨kids', r'⟩, among, eq⟩ := List.mem_map.mp mem
      cases eq
      obtain ⟨w, rfl, d⟩ := items_sound sound found among
      exact ⟨.lexeme cls word :: w, rfl, .token cls word stands rest w kids' d⟩
    · cases h
      exact (List.not_mem_nil mem).elim
  | .rule c :: rest, s, all, kids, r, h, mem => by
    simp only [items, Option.bind_eq_some_iff] at h
    obtain ⟨heads, first, h⟩ := h
    obtain ⟨⟨t, s'⟩, inside, now, here, mem⟩ := (mem_inOrder h).mp mem
    obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨⟨kids', r'⟩, among, eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨u, rfl, sub⟩ := sound first inside
    obtain ⟨w, rfl, d⟩ := items_sound sound found among
    exact ⟨u ++ w, (List.append_assoc ..).symm, .rule c u t sub rest w kids' d⟩

/-- **Every answer is a tree of the grammar**, with cuts and without, whichever clauses are skipped. -/
theorem search_sound {may : Production → List Tok → Bool} : ∀ {n : Nat} {c : String} {s r : List Tok}
    {all : List (Tree × List Tok)} {t : Tree}, P.search may n c s = some all → (t, r) ∈ all →
      ∃ w, s = w ++ r ∧ Derives P.grammar c w t
  | n + 1, c, s, r, all, t, h, mem => by
    obtain ⟨p, inside, now, here, mem⟩ := mem_of_clauses h mem
    split at here
    · rename_i fits
      obtain ⟨rfl, -⟩ := fits
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
      obtain ⟨⟨kids, r'⟩, among, eq⟩ := List.mem_map.mp mem
      cases eq
      obtain ⟨w, rfl, d⟩ := items_sound (fun first inside => search_sound first inside) found among
      exact ⟨w, rfl, .node p inside w kids d⟩
    · cases here
      exact (List.not_mem_nil mem).elim

theorem items_complete {category : String → List Tok → Option (List (Tree × List Tok))}
    (complete : ∀ {c w r all t}, category c (w ++ r) = some all → Derives P.grammar c w t → (t, r) ∈ all)
    {rhs : List Sym} {w : List Tok} {kids : List Tree} (d : DerivesItems P.grammar rhs w kids) {r : List Tok} :
    ∀ {all : List (List Tree × List Tok)}, P.items category rhs (w ++ r) = some all → (kids, r) ∈ all := by
  induction d.itemsWith with
  | nil =>
    intro all h
    cases h
    exact List.mem_singleton_self _
  | fixed text rest toks kids h ih =>
    intro all h
    simp only [List.cons_append, items, ite_true] at h
    exact ih (by cases d; assumption) h
  | token cls word stands rest toks kids h ih =>
    intro all h
    simp only [List.cons_append, items, true_and, show P.lexeme cls word = true from stands, ite_true] at h
    obtain ⟨inner, here, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.mem_map.mpr ⟨(kids, r), ih (by cases d; assumption) here, rfl⟩
  | rule c u t sub _ rest toks kids items ih =>
    intro all h
    simp only [List.append_assoc, ReadingProgram.items, Option.bind_eq_some_iff] at h
    obtain ⟨heads, first, h⟩ := h
    have inside := complete first sub
    obtain ⟨now, here⟩ := ends_of_inOrder h _ inside
    refine (mem_inOrder h).mpr ⟨(t, toks ++ r), inside, now, here, ?_⟩
    obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
    exact List.mem_map.mpr ⟨(kids, r), ih items.derives found, rfl⟩

/-- **Without cuts no tree is missing.** -/
theorem search_complete (uncut : ∀ p ∈ P.productions, P.cut p = false) : ∀ {n : Nat} {c : String} {w r : List Tok}
    {all : List (Tree × List Tok)} {t : Tree}, P.search everyClause n c (w ++ r) = some all →
      Derives P.grammar c w t → (t, r) ∈ all
  | n + 1, c, w, r, all, t, h, tree => by
    obtain ⟨p, inside, _, kids, d⟩ := tree
    rw [search, clauses_without_cut uncut] at h
    obtain ⟨now, here⟩ := ends_of_inOrder h p inside
    refine (mem_inOrder h).mpr ⟨p, inside, now, here, ?_⟩
    simp only [everyClause, and_self, ite_true] at here
    obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
    exact List.mem_map.mpr ⟨(kids, r), items_complete (fun first d => search_complete uncut first d) d found, rfl⟩

/-- **A Prolog grammar that only reads means the grammar that it spells out.** If the search ends, its answers are the
trees of the grammar for a front part of the text, each with the words behind that part. -/
theorem search_iff (uncut : ∀ p ∈ P.productions, P.cut p = false) {n : Nat} {c : String} {s r : List Tok}
    {all : List (Tree × List Tok)} {t : Tree} (ends : P.search everyClause n c s = some all) :
    (t, r) ∈ all ↔ ∃ w, s = w ++ r ∧ Derives P.grammar c w t :=
  ⟨search_sound ends, fun ⟨_, eq, d⟩ => search_complete uncut (eq ▸ ends) d⟩

/-! ## Skipping clauses -/

theorem items_mono {category other : String → List Tok → Option (List (Tree × List Tok))}
    (same : ∀ {c s all}, category c s = some all → other c s = some all) :
    ∀ {rhs : List Sym} {s : List Tok} {all : List (List Tree × List Tok)},
      P.items category rhs s = some all → P.items other rhs s = some all
  | [], _, _, h => h
  | .fixed text :: rest, .fixed word :: s, all, h => by
    simp only [items] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]
      exact items_mono same h
    · rwa [ite_eq_right ‹_›]
  | .fixed _ :: _, [], _, h | .fixed _ :: _, .lexeme .. :: _, _, h
  | .token _ :: _, [], _, h | .token _ :: _, .fixed _ :: _, _, h => h
  | .token cls :: rest, .lexeme kind word :: s, all, h => by
    simp only [items] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]
      obtain ⟨inner, here, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [items_mono same here]
      rfl
    · rwa [ite_eq_right ‹_›]
  | .rule c :: rest, s, all, h => by
    simp only [items, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨heads, first, h⟩ := h
    refine ⟨heads, same first, inOrder_mono (fun a _ now here => ?_) h⟩
    obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
    rw [items_mono same found]
    rfl

/-- What a search has answered a deeper search answers, too. -/
theorem search_deeper {may : Production → List Tok → Bool} : ∀ {n : Nat} {c : String} {s : List Tok}
    {all : List (Tree × List Tok)}, P.search may n c s = some all → P.search may (n + 1) c s = some all
  | n + 1, c, s, all, h => by
    refine clauses_mono (fun p _ now here => ?_) h
    split at here
    · rw [ite_eq_left ‹_›]
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
      rw [items_mono (fun h => search_deeper h) found]
      rfl
    · rwa [ite_eq_right ‹_›]

/-- `may` refuses only clauses that have no answer at this text. -/
def Harmless (P : ReadingProgram) (may : Production → List Tok → Bool) : Prop :=
  ∀ p ∈ P.productions, ∀ w r kids, may p (w ++ r) = false → ¬ DerivesItems P.grammar p.rhs w kids

/-- **Clauses that have no answer may be skipped.** The list of answers is the same, also with cuts. -/
theorem search_skip {may : Production → List Tok → Bool} (harmless : P.Harmless may) : ∀ {n : Nat} {c : String}
    {s : List Tok} {all : List (Tree × List Tok)}, P.search everyClause n c s = some all → P.search may n c s = some all
  | n + 1, c, s, all, h => by
    refine clauses_mono (fun p inside now here => ?_) h
    by_cases own : p.lhs = c
    · simp only [own, everyClause, and_self, ite_true, true_and] at here ⊢
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
      split
      · rw [items_mono (fun h => search_skip harmless h) found]
        rfl
      · rename_i refused
        match inner, found with
        | [], _ => rfl
        | (kids, r) :: _, found =>
          obtain ⟨w, rfl, d⟩ := items_sound (fun first inside => search_sound first inside) found
            (List.mem_cons_self ..)
          exact (harmless p inside w r kids (Bool.eq_false_iff.mpr refused) d).elim
    · simpa only [own, false_and, ite_false] using here

end ReadingProgram

/-! ## The next word -/

namespace LookaheadSets
variable (t : LookaheadSets)

/-- The clause can begin with the next word, or it can be empty. -/
def canBegin (p : Production) (s : List Tok) : Bool :=
  decide (lookahead .theEnd s ∈ t.begins p.rhs) || p.rhs.all t.empty

/-- The words at which a clause is chosen: those that it begins with and, if it can be empty, those that can come behind
it. -/
def choices (p : Production) : List Lookahead :=
  t.begins p.rhs ++ if p.rhs.all t.empty then t.follow p.lhs else []

def chosen (p : Production) (s : List Tok) : Bool := decide (lookahead .theEnd s ∈ t.choices p)

/-- **The next word never leaves two clauses of a category.** -/
def OneChoice (productions : List Production) : Prop :=
  productions.Pairwise fun p q => p.lhs = q.lhs → ∀ n ∈ t.choices p, n ∉ t.choices q

instance (productions : List Production) : Decidable (t.OneChoice productions) := by
  unfold OneChoice
  infer_instance

/-- **A clause that can be empty is the last one of its category.** -/
def EmptyLast (productions : List Production) : Prop :=
  productions.Pairwise fun p q => p.lhs = q.lhs → p.rhs.all t.empty = false

instance (productions : List Production) : Decidable (t.EmptyLast productions) := by
  unfold EmptyLast
  infer_instance

/-- What is left of a text can come behind the category. -/
def settled (c : String) (left : List Tok) : Bool := decide (lookahead .theEnd left ∈ t.follow c)
end LookaheadSets

namespace ReadingProgram
variable {P : ReadingProgram} {t : LookaheadSets} {root : String}

/-- **A clause that cannot begin with the next word may be skipped.** -/
theorem canBegin_harmless (closed : t.Closed P.productions root) : P.Harmless t.canBegin := by
  intro p _ w r kids refused d
  simp only [LookaheadSets.canBegin, Bool.or_eq_false_iff, decide_eq_false_iff_not] at refused
  rcases d.first (lookahead .theEnd r) with first | ⟨all, rfl⟩
  · rw [← lookahead_append] at first
    exact refused.1 (LookaheadSets.mem_begins closed first)
  · exact Bool.false_ne_true (refused.2.symm.trans (List.all_eq_true.mpr fun s mem =>
      LookaheadSets.empty_of_nullable closed (all s mem)))

/-! ## Answers with which a text can go on

An answer is settled if the words behind it can come behind its category. Only such an answer can become a part of a
whole text. If the choice is made by the next word, the settled answers stay, in number and order. -/

theorem inOrder_settled {α β : Type} {goal other : α → Option (List β)} {keep : α → Bool} {last : β → Bool}
    {l l' : List α} (fewer : l'.Sublist l) : ∀ {all : List β}, l.filter keep = l'.filter keep →
    (∀ a ∈ l, ∀ now, goal a = some now →
      ∃ less, other a = some less ∧ less.Sublist now ∧ now.filter last = less.filter last) →
    (∀ a ∈ l, keep a = false → ∀ now, goal a = some now → now.filter last = []) → inOrder goal l = some all →
      ∃ less, inOrder other l' = some less ∧ less.Sublist all ∧ all.filter last = less.filter last := by
  induction fewer with
  | slnil =>
    intro all _ _ _ h
    cases h
    exact ⟨[], rfl, .slnil, rfl⟩
  | @cons l' l a fewer ih =>
    intro all kept same only h
    obtain ⟨now, later, here, behind, rfl⟩ := inOrder_cons.mp h
    cases dropped : keep a with
    | true =>
      rw [List.filter_cons_of_pos dropped] at kept
      have := (fewer.filter keep).length_le
      rw [← kept, List.length_cons] at this
      omega
    | false =>
      rw [List.filter_cons_of_neg (by simp [dropped])] at kept
      obtain ⟨less, found, sub, eq⟩ := ih kept (fun x mem => same x (List.mem_cons_of_mem _ mem))
        (fun x mem => only x (List.mem_cons_of_mem _ mem)) behind
      refine ⟨less, found, sub.trans (List.sublist_append_right ..), ?_⟩
      rw [List.filter_append, only a (List.mem_cons_self ..) dropped now here, List.nil_append, eq]
  | @cons_cons l' l a fewer ih =>
    intro all kept same only h
    obtain ⟨now, later, here, behind, rfl⟩ := inOrder_cons.mp h
    have kept : l.filter keep = l'.filter keep := by
      cases stays : keep a with
      | true => simpa [List.filter_cons, stays] using kept
      | false => simpa [List.filter_cons, stays] using kept
    obtain ⟨first, found, sub, eq⟩ := same a (List.mem_cons_self ..) now here
    obtain ⟨less, found', sub', eq'⟩ := ih kept (fun x mem => same x (List.mem_cons_of_mem _ mem))
      (fun x mem => only x (List.mem_cons_of_mem _ mem)) behind
    exact ⟨first ++ less, inOrder_cons.mpr ⟨first, less, found, found', rfl⟩, sub.append sub',
      by rw [List.filter_append, List.filter_append, eq, eq']⟩

private theorem filter_map_same {α β : Type} {f : α → β} {p : α → Bool} {q : β → Bool} (eq : ∀ a, q (f a) = p a)
    {l l' : List α} (h : l.filter p = l'.filter p) : (l.map f).filter q = (l'.map f).filter q := by
  have comp : q ∘ f = p := funext eq
  rw [List.filter_map, List.filter_map, comp, h]

section Settled
variable (closed : t.Closed P.productions root)
include closed

/-- If the words behind the clause can come behind its category, then the words behind each category in it can come
behind that. -/
theorem settled_within {p : Production} (mem : p ∈ P.productions) {before after : List Sym} {c : String}
    (here : p.rhs = before ++ .rule c :: after) {w r : List Tok} {kids : List Tree}
    (d : DerivesItems P.grammar after w kids) (last : t.settled p.lhs r = true) : t.settled c (w ++ r) = true := by
  have found := closed.2.2.2 p mem (c, after) (here ▸ LookaheadSets.mem_behind before)
  refine decide_eq_true ?_
  rcases d.first (lookahead .theEnd r) with first | ⟨all, rfl⟩
  · rw [← lookahead_append] at first
    exact found.1 _ (LookaheadSets.mem_begins closed first)
  · exact found.2 (fun s inside => LookaheadSets.empty_of_nullable closed (all s inside)) _ (of_decide_eq_true last)

theorem items_settled {category quicker : String → List Tok → Option (List (Tree × List Tok))}
    (sound : ∀ {c s all tree r}, category c s = some all → (tree, r) ∈ all →
      ∃ w, s = w ++ r ∧ Derives P.grammar c w tree)
    (same : ∀ {c s all}, category c s = some all → ∃ less, quicker c s = some less ∧ less.Sublist all ∧
      all.filter (t.settled c ·.2) = less.filter (t.settled c ·.2))
    {p : Production} (mem : p ∈ P.productions) : ∀ {after before : List Sym} {s : List Tok}
      {all : List (List Tree × List Tok)}, p.rhs = before ++ after → P.items category after s = some all →
        ∃ less, P.items quicker after s = some less ∧ less.Sublist all ∧
          all.filter (t.settled p.lhs ·.2) = less.filter (t.settled p.lhs ·.2)
  | [], _, s, all, _, h => ⟨all, h, .refl _, rfl⟩
  | .fixed text :: rest, before, .fixed word :: s, all, eq, h => by
    simp only [items] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]
      exact items_settled sound same mem (before := before ++ [.fixed text]) (by simp [eq]) h
    · rw [ite_eq_right ‹_›]
      exact ⟨all, h, .refl _, rfl⟩
  | .fixed _ :: _, _, [], all, _, h | .fixed _ :: _, _, .lexeme .. :: _, all, _, h
  | .token _ :: _, _, [], all, _, h | .token _ :: _, _, .fixed _ :: _, all, _, h => ⟨all, h, .refl _, rfl⟩
  | .token cls :: rest, before, .lexeme kind word :: s, all, eq, h => by
    simp only [items] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨less, other, sub, kept⟩ :=
        items_settled sound same mem (before := before ++ [.token cls]) (by simp [eq]) found
      exact ⟨_, by rw [other]; rfl, sub.map _, filter_map_same (fun _ => rfl) kept⟩
    · rw [ite_eq_right ‹_›]
      exact ⟨all, h, .refl _, rfl⟩
  | .rule c :: rest, before, s, all, eq, h => by
    simp only [items, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨heads, first, h⟩ := h
    obtain ⟨fewer, other, sub, kept⟩ := same first
    obtain ⟨less, found, sub', kept'⟩ := inOrder_settled (keep := (t.settled c ·.2)) (last := (t.settled p.lhs ·.2))
      (other := fun a => (P.items quicker rest a.2).map (·.map fun b => (a.1 :: b.1, b.2)))
      sub kept (fun a _ now here => by
        obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
        obtain ⟨less, other, sub, kept⟩ :=
          items_settled sound same mem (before := before ++ [.rule c]) (by simp [eq]) found
        exact ⟨_, by rw [other]; rfl, sub.map _, filter_map_same (fun _ => rfl) kept⟩)
      (fun a _ open_ now here => by
        obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
        refine List.filter_eq_nil_iff.mpr fun x among last => ?_
        obtain ⟨⟨kids, r⟩, inside, rfl⟩ := List.mem_map.mp among
        obtain ⟨w, behind, d⟩ := items_sound sound found inside
        have := settled_within closed mem eq d last
        rw [← behind, open_] at this
        exact Bool.false_ne_true this) h
    exact ⟨less, ⟨fewer, other, found⟩, sub', kept'⟩

/-- A clause with an answer with which the text can go on is chosen by the next word. -/
theorem chosen_of_settled {p : Production} {w r : List Tok} {kids : List Tree} (d : DerivesItems P.grammar p.rhs w kids)
    (last : t.settled p.lhs r = true) : t.chosen p (w ++ r) = true := by
  refine decide_eq_true (List.mem_append.mpr ?_)
  rcases d.first (lookahead .theEnd r) with first | ⟨empty, rfl⟩
  · rw [← lookahead_append] at first
    exact .inl (LookaheadSets.mem_begins closed first)
  · refine .inr ?_
    rw [ite_eq_left (List.all_eq_true.mpr fun s inside => LookaheadSets.empty_of_nullable closed (empty s inside))]
    exact of_decide_eq_true last

/-- Nothing is left of a whole text, and that can come behind the category of the text. -/
theorem whole_text (l : List (Tree × List Tok)) :
    l.filter (·.2.isEmpty) = (l.filter (t.settled root ·.2)).filter (·.2.isEmpty) := by
  rw [List.filter_filter]
  refine List.filter_congr fun a _ => ?_
  cases left : a.2 with
  | nil => simp [LookaheadSets.settled, lookahead, closed.2.2.1]
  | cons => simp

/-- **The choice by the next word keeps every answer with which a text can go on**, in number and order. -/
theorem search_settled (uncut : ∀ p ∈ P.productions, P.cut p = false) : ∀ {n : Nat} {c : String} {s : List Tok}
    {all : List (Tree × List Tok)}, P.search everyClause n c s = some all →
      ∃ less, P.search t.chosen n c s = some less ∧ less.Sublist all ∧
        all.filter (t.settled c ·.2) = less.filter (t.settled c ·.2)
  | n + 1, c, s, all, h => by
    rw [search, clauses_without_cut uncut] at h ⊢
    refine inOrder_settled (keep := fun _ => true) (.refl _) rfl (fun p mem now here => ?_)
      (fun _ _ no => nomatch no) h
    by_cases own : p.lhs = c
    · subst own
      simp only [everyClause, and_self, ite_true, true_and] at here ⊢
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
      split
      · obtain ⟨less, other, sub, kept⟩ := items_settled closed (fun first inside => search_sound first inside)
          (fun h => search_settled uncut h) mem (before := []) rfl found
        exact ⟨_, by rw [other]; rfl, sub.map _, filter_map_same (fun _ => rfl) kept⟩
      · rename_i refused
        refine ⟨[], rfl, List.nil_sublist _, List.filter_eq_nil_iff.mpr fun x among last => refused ?_⟩
        obtain ⟨⟨kids, r⟩, answer, rfl⟩ := List.mem_map.mp among
        obtain ⟨w, rfl, d⟩ := items_sound (fun first inside => search_sound first inside) found answer
        exact chosen_of_settled closed d last
    · simp only [own, false_and, ite_false] at here ⊢
      cases here
      exact ⟨[], rfl, .slnil, rfl⟩
end Settled

/-! ## One reading -/

theorem items_one {category : String → List Tok → Option (List (Tree × List Tok))}
    (one : ∀ {c s all}, category c s = some all → all.length ≤ 1) : ∀ {rhs : List Sym} {s : List Tok}
      {all : List (List Tree × List Tok)}, P.items category rhs s = some all → all.length ≤ 1
  | [], _, _, h => by
    cases h
    exact Nat.le_refl _
  | .fixed text :: rest, .fixed word :: s, all, h => by
    simp only [items] at h
    split at h
    · exact items_one one h
    · cases h
      exact Nat.zero_le _
  | .fixed _ :: _, [], _, h | .fixed _ :: _, .lexeme .. :: _, _, h
  | .token _ :: _, [], _, h | .token _ :: _, .fixed _ :: _, _, h => by
    cases h
    exact Nat.zero_le _
  | .token cls :: rest, .lexeme kind word :: s, all, h => by
    simp only [items] at h
    split at h
    · obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using items_one one found
    · cases h
      exact Nat.zero_le _
  | .rule c :: rest, s, all, h => by
    simp only [items, Option.bind_eq_some_iff] at h
    obtain ⟨heads, first, h⟩ := h
    refine inOrder_one (one first) (fun a _ now here => ?_) h
    obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
    simpa using items_one one found

/-- **The reader never comes back to a choice**: each category has at most one answer. -/
theorem chosen_one (one : t.OneChoice P.productions) : ∀ {n : Nat} {c : String} {s : List Tok}
    {all : List (Tree × List Tok)}, P.search t.chosen n c s = some all → all.length ≤ 1
  | n + 1, c, s, all, h => by
    refine clauses_one (active := fun p => p.lhs = c ∧ t.chosen p s = true) (one.imp ?_) (fun p _ idle => ?_)
      (fun p _ now here => ?_) h
    · rintro p q apart ⟨rfl, first⟩ ⟨own, second⟩
      exact apart own.symm _ (of_decide_eq_true first) (of_decide_eq_true second)
    · exact ite_eq_right idle
    · split at here
      · obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
        simpa using items_one (fun h => chosen_one one h) found
      · cases here
        exact Nat.zero_le _

/-- **One reading.** If the next word never leaves two clauses, then the reader that chooses by the next word has the
same answers for the whole text as the search through all clauses, and it has at most one. -/
theorem one_reading (closed : t.Closed P.productions root) (one : t.OneChoice P.productions)
    (uncut : ∀ p ∈ P.productions, P.cut p = false) {n : Nat} {s : List Tok} {all : List (Tree × List Tok)}
    (ends : P.search everyClause n root s = some all) :
    ∃ found, P.search t.chosen n root s = some found ∧ found.length ≤ 1 ∧
      all.filter (·.2.isEmpty) = found.filter (·.2.isEmpty) := by
  obtain ⟨found, h, -, kept⟩ := search_settled closed uncut ends
  exact ⟨found, h, chosen_one one h, by rw [whole_text closed all, whole_text closed found, kept]⟩

private theorem same_of_short {α : Type} : ∀ {l : List α}, l.length ≤ 1 → ∀ {x y : α}, x ∈ l → y ∈ l → x = y
  | [], _, _, _, first, _ => (List.not_mem_nil first).elim
  | [_], _, _, _, first, second => (List.mem_singleton.mp first).trans (List.mem_singleton.mp second).symm
  | _ :: _ :: _, short, _, _, _, _ => absurd short (by simp)

/-- A whole text has at most one tree. -/
theorem at_most_one_tree (closed : t.Closed P.productions root) (one : t.OneChoice P.productions)
    (uncut : ∀ p ∈ P.productions, P.cut p = false) {n : Nat} {s : List Tok} {all : List (Tree × List Tok)}
    (ends : P.search everyClause n root s = some all) {x y : Tree} (first : Derives P.grammar root s x)
    (second : Derives P.grammar root s y) : x = y := by
  obtain ⟨found, -, short, kept⟩ := one_reading closed one uncut ends
  have among : ∀ {z : Tree}, Derives P.grammar root s z → (z, []) ∈ found.filter (·.2.isEmpty) := fun d =>
    kept ▸ List.mem_filter.mpr ⟨search_complete uncut (by rwa [List.append_nil]) d, rfl⟩
  exact congrArg Prod.fst (same_of_short (Nat.le_trans (List.length_filter_le ..) short) (among first) (among second))
end ReadingProgram

/-! ## One reading with cuts

A cut keeps the first answer. So it does no harm if the answer with which the text can go on is the first one, and that
is so if a clause that can be empty stands behind the others. -/

section Cuts
variable {α β : Type} {goal other : α → Option (List β)} {cut : α → Bool} {active : α → Prop} {last : β → Bool}

private theorem idle_filter : ∀ {l : List α} {all : List β},
    (∀ a ∈ l, ∀ now, goal a = some now → now.filter last = []) → clauses goal cut l = some all → all.filter last = []
  | [], _, _, h => by
    cases h
    rfl
  | a :: rest, all, idle, h => by
    simp only [clauses, Option.bind_eq_some_iff] at h
    obtain ⟨now, here, h⟩ := h
    have none := idle a (List.mem_cons_self ..) now here
    split at h
    · cases h
      exact List.sublist_nil.mp (none ▸ (List.take_sublist 1 now).filter last)
    · obtain ⟨later, behind, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.filter_append, none, List.nil_append]
      exact idle_filter (fun x mem => idle x (List.mem_cons_of_mem _ mem)) behind

private theorem take_one_filter {now less : List β} (short : less.length ≤ 1) (first : ∀ b ∈ less, now.head? = some b)
    (kept : now.filter last = less.filter last) : (now.take 1).filter last = less.filter last := by
  match less, short, first with
  | [], _, _ =>
    have none : now.filter last = [] := kept
    exact List.sublist_nil.mp (none ▸ (List.take_sublist 1 now).filter last)
  | [b], _, first =>
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp (first b (List.mem_singleton_self _))
    rfl
  | _ :: _ :: _, short, _ => exact absurd short (by simp)

/-- Of the clauses one is active, and those before it have no answer. Then a cut takes nothing away from it. -/
theorem clauses_first : ∀ {l : List α} {all : List β}, l.Pairwise (fun a b => active a → ¬ active b) →
    l.Pairwise (fun a b => active b → ∀ now, goal a = some now → now = []) →
    (∀ a ∈ l, active a → ∀ now, goal a = some now → ∃ less, other a = some less ∧ less.length ≤ 1 ∧
      (∀ b ∈ less, now.head? = some b) ∧ now.filter last = less.filter last) →
    (∀ a ∈ l, ¬ active a → other a = some [] ∧ ∀ now, goal a = some now → now.filter last = []) →
    clauses goal cut l = some all →
      ∃ less, clauses other cut l = some less ∧ (∀ b ∈ less, all.head? = some b) ∧ all.filter last = less.filter last
  | [], _, _, _, _, _, h => by
    cases h
    exact ⟨[], rfl, fun _ mem => (List.not_mem_nil mem).elim, rfl⟩
  | a :: rest, all, apart, before, same, idle, h => by
    have apart := List.pairwise_cons.mp apart
    have before := List.pairwise_cons.mp before
    simp only [clauses, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨now, here, h⟩ := h
    by_cases busy : active a
    · obtain ⟨less, found, short, first, kept⟩ := same a (List.mem_cons_self ..) busy now here
      have quiet := fun x mem => idle x (List.mem_cons_of_mem _ mem) (apart.1 x mem busy)
      have nothing : clauses other cut rest = some [] := clauses_none fun x mem => (quiet x mem).1
      refine ⟨less, ⟨less, found, ?_⟩, ?_⟩
      · split
        · rw [List.take_of_length_le short]
        · rw [nothing]
          simp
      · split at h
        · cases h
          refine ⟨fun b mem => ?_, take_one_filter short first kept⟩
          rw [List.head?_take, ite_eq_right Nat.one_ne_zero]
          exact first b mem
        · obtain ⟨later, behind, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨fun b mem => ?_, ?_⟩
          · rw [List.head?_append, first b mem]
            rfl
          · rw [List.filter_append, kept, idle_filter (fun x mem => (quiet x mem).2) behind, List.append_nil]
    · obtain ⟨found, none⟩ := idle a (List.mem_cons_self ..) busy
      have none := none now here
      split at h
      · rename_i cuts
        cases h
        have some_now : now ≠ [] := by
          rintro rfl
          simp at cuts
        have quiet : clauses other cut rest = some [] := clauses_none fun x mem =>
          (idle x (List.mem_cons_of_mem _ mem) fun busy => some_now (before.1 x mem busy now here)).1
        refine ⟨[], ⟨[], found, by simp [quiet]⟩, fun _ mem => (List.not_mem_nil mem).elim, ?_⟩
        exact List.sublist_nil.mp (none ▸ (List.take_sublist 1 now).filter last)
      · obtain ⟨later, behind, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨less, rest_found, first, kept⟩ := clauses_first apart.2 before.2
          (fun x mem => same x (List.mem_cons_of_mem _ mem)) (fun x mem => idle x (List.mem_cons_of_mem _ mem)) behind
        refine ⟨less, ⟨[], found, by simp [rest_found]⟩, fun b mem => ?_, ?_⟩
        · obtain ⟨x, inside, now', here', mem'⟩ := mem_of_clauses rest_found mem
          have busy : active x := Classical.byContradiction fun calm => by
            rw [(idle x (List.mem_cons_of_mem _ inside) calm).1] at here'
            cases here'
            exact List.not_mem_nil mem'
          rw [before.1 x inside busy now here, List.nil_append]
          exact first b mem
        · rw [List.filter_append, none, List.nil_append, kept]
end Cuts

namespace ReadingProgram
variable {P : ReadingProgram} {t : LookaheadSets} {root : String}

private theorem sublist_of_first {α : Type} {less all : List α} (short : less.length ≤ 1)
    (first : ∀ a ∈ less, all.head? = some a) : less.Sublist all := by
  match less, short, first with
  | [], _, _ => exact List.nil_sublist _
  | [a], _, first =>
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp (first a (List.mem_singleton_self _))
    exact List.singleton_sublist.mpr (List.mem_cons_self ..)
  | _ :: _ :: _, short, _ => exact absurd short (by simp)

private theorem head_map {α β : Type} {f : α → β} {less all : List α} (first : ∀ a ∈ less, all.head? = some a) :
    ∀ b ∈ less.map f, (all.map f).head? = some b := by
  intro b mem
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
  rw [List.head?_map, first a inside]
  rfl

/-- If the reader's answers for the categories are the first ones, then so is its answer for a clause. -/
theorem items_first {category quicker : String → List Tok → Option (List (Tree × List Tok))}
    (same : ∀ {c s all}, category c s = some all → ∃ less, quicker c s = some less ∧ less.length ≤ 1 ∧
      ∀ a ∈ less, all.head? = some a) : ∀ {rhs : List Sym} {s : List Tok} {all : List (List Tree × List Tok)},
      P.items category rhs s = some all → ∃ less, P.items quicker rhs s = some less ∧ ∀ a ∈ less, all.head? = some a
  | [], _, _, h => by
    cases h
    exact ⟨_, rfl, fun a mem => by rw [List.mem_singleton.mp mem]; rfl⟩
  | .fixed text :: rest, .fixed word :: s, all, h => by
    simp only [items] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]
      exact items_first same h
    · rw [ite_eq_right ‹_›]
      exact ⟨[], rfl, fun _ mem => (List.not_mem_nil mem).elim⟩
  | .fixed _ :: _, [], _, _ | .fixed _ :: _, .lexeme .. :: _, _, _
  | .token _ :: _, [], _, _ | .token _ :: _, .fixed _ :: _, _, _ =>
    ⟨[], rfl, fun _ mem => (List.not_mem_nil mem).elim⟩
  | .token cls :: rest, .lexeme kind word :: s, all, h => by
    simp only [items] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨less, quick, first⟩ := items_first same found
      exact ⟨_, by rw [quick]; rfl, head_map first⟩
    · rw [ite_eq_right ‹_›]
      exact ⟨[], rfl, fun _ mem => (List.not_mem_nil mem).elim⟩
  | .rule c :: rest, s, all, h => by
    simp only [items, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨heads, begin_, h⟩ := h
    obtain ⟨fewer, quick, short, first⟩ := same begin_
    match fewer, short, first with
    | [], _, _ => exact ⟨[], ⟨[], quick, rfl⟩, fun _ mem => (List.not_mem_nil mem).elim⟩
    | [a], _, first =>
      obtain ⟨more, rfl⟩ := List.head?_eq_some_iff.mp (first a (List.mem_singleton_self _))
      obtain ⟨now, later, here, -, rfl⟩ := inOrder_cons.mp h
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
      obtain ⟨less, quick', first'⟩ := items_first same found
      refine ⟨_, ⟨[a], quick, inOrder_cons.mpr ⟨_, [], by rw [quick']; rfl, rfl, rfl⟩⟩, fun b mem => ?_⟩
      rw [List.append_nil] at mem
      rw [List.head?_append, head_map first' b mem]
      rfl
    | _ :: _ :: _, short, _ => exact absurd short (by simp)

/-- **The reader's answer is Prolog's first answer, and no other answer lets the text go on.** Clauses may end with
cuts, if a clause that can be empty is the last one of its category. -/
theorem search_first (closed : t.Closed P.productions root) (one : t.OneChoice P.productions)
    (last : t.EmptyLast P.productions) : ∀ {n : Nat} {c : String} {s : List Tok} {all : List (Tree × List Tok)},
      P.search everyClause n c s = some all → ∃ less, P.search t.chosen n c s = some less ∧
        (∀ a ∈ less, all.head? = some a) ∧ all.filter (t.settled c ·.2) = less.filter (t.settled c ·.2)
  | n + 1, c, s, all, h => by
    have deeper : ∀ {c s all}, P.search everyClause n c s = some all → ∃ less, P.search t.chosen n c s = some less ∧
        less.length ≤ 1 ∧ ∀ a ∈ less, all.head? = some a := fun h =>
      let ⟨less, quick, first, _⟩ := search_first closed one last h
      ⟨less, quick, chosen_one one quick, first⟩
    refine clauses_first (active := fun p => p.lhs = c ∧ t.chosen p s = true) (one.imp ?_) ?_
      (fun p mem busy now here => ?_) (fun p mem calm => ⟨ite_eq_right calm, fun now here => ?_⟩) h
    · rintro p q apart ⟨rfl, first⟩ ⟨own, second⟩
      exact apart own.symm _ (of_decide_eq_true first) (of_decide_eq_true second)
    · refine (List.Pairwise.and one last).imp_of_mem ?_
      rintro p q mem - ⟨apart, filled⟩ ⟨rfl, busy⟩ now here
      split at here
      · rename_i fits
        obtain ⟨own, -⟩ := fits
        obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
        match inner, found with
        | [], _ => rfl
        | (kids, r) :: _, found =>
          obtain ⟨w, rfl, d⟩ := items_sound (fun first inside => search_sound first inside) found
            (List.mem_cons_self ..)
          rcases d.first (lookahead .theEnd r) with first | ⟨empty, -⟩
          · rw [← lookahead_append] at first
            exact (apart own _ (List.mem_append_left _ (LookaheadSets.mem_begins closed first))
              (of_decide_eq_true busy)).elim
          · exact (Bool.false_ne_true ((filled own).symm.trans (List.all_eq_true.mpr fun s inside =>
              LookaheadSets.empty_of_nullable closed (empty s inside)))).elim
      · cases here
        rfl
    · obtain ⟨rfl, busy⟩ := busy
      simp only [everyClause, and_self, ite_true] at here
      simp only [busy, and_self, ite_true]
      obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
      obtain ⟨less, quick, first⟩ := items_first deeper found
      obtain ⟨less', quick', -, kept⟩ := items_settled closed (fun first inside => search_sound first inside)
        (fun h =>
          let ⟨less, quick, first, kept⟩ := search_first closed one last h
          ⟨less, quick, sublist_of_first (chosen_one one quick) first, kept⟩) mem (before := []) rfl found
      cases quick.symm.trans quick'
      exact ⟨_, by rw [quick]; rfl, by simpa using items_one (fun h => chosen_one one h) quick, head_map first,
        filter_map_same (fun _ => rfl) kept⟩
    · split at here
      · rename_i fits
        obtain ⟨rfl, -⟩ := fits
        obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp here
        refine List.filter_eq_nil_iff.mpr fun x among settled => calm ⟨rfl, ?_⟩
        obtain ⟨⟨kids, r⟩, answer, rfl⟩ := List.mem_map.mp among
        obtain ⟨w, rfl, d⟩ := items_sound (fun first inside => search_sound first inside) found answer
        exact chosen_of_settled closed d settled
      · cases here
        rfl

/-- **One reading, also with cuts.** -/
theorem one_reading_with_cuts (closed : t.Closed P.productions root) (one : t.OneChoice P.productions)
    (last : t.EmptyLast P.productions) {n : Nat} {s : List Tok} {all : List (Tree × List Tok)}
    (ends : P.search everyClause n root s = some all) :
    ∃ found, P.search t.chosen n root s = some found ∧ found.length ≤ 1 ∧ (∀ a ∈ found, all.head? = some a) ∧
      all.filter (·.2.isEmpty) = found.filter (·.2.isEmpty) := by
  obtain ⟨found, h, first, kept⟩ := search_first closed one last ends
  exact ⟨found, h, chosen_one one h, first, by rw [whole_text closed all, whole_text closed found, kept]⟩
end ReadingProgram

/-! ## Examples

Four programs: one with one choice at every word, with cuts and without, one with two readings, one in which a cut
loses the reading, and one that never ends. -/

namespace GrammarSearchExample

/-- `expr --> "(", seq, ")", !.  expr --> name, !.  seq --> expr, seq, !.  seq --> [].`, with the cuts or without. -/
def expressions (cut : Bool) : ReadingProgram where
  productions := [⟨"List", "expr", [.fixed "(", .rule "seq", .fixed ")"]⟩, ⟨"Name", "expr", [.token "name"]⟩,
    ⟨"More", "seq", [.rule "expr", .rule "seq"]⟩, ⟨"Done", "seq", []⟩]
  lexeme _ _ := true
  cut p := cut && p.label != "Done"

def sets : LookaheadSets where
  nullable := ["seq"]
  first _ := [.fixed "(", .token "name"]
  follow c := if c = "seq" then [.fixed ")"] else [.theEnd, .fixed "(", .token "name", .fixed ")"]

theorem closed (cut : Bool) : sets.Closed (expressions cut).productions "expr" := by
  cases cut <;> decide +kernel

theorem one (cut : Bool) :
    sets.OneChoice (expressions cut).productions ∧ sets.EmptyLast (expressions cut).productions := by
  cases cut <;> decide +kernel

/-- `(a (b))` -/
def text : List Tok := [.fixed "(", .lexeme "name" "a", .fixed "(", .lexeme "name" "b", .fixed ")", .fixed ")"]

/-- Both searches read the whole text once, with the cuts and without. -/
theorem reads_text (cut : Bool) :
    ((expressions cut).search ReadingProgram.everyClause 9 "expr" text).map (·.map (·.2)) = some [[]] ∧
      ((expressions cut).search sets.chosen 9 "expr" text).map (·.map (·.2)) = some [[]] := by
  cases cut <;> decide +kernel

/-- For a front part of a text there can be several answers: without cuts the search for `seq` can stop behind each
name. With cuts it reads as much as it can. The reader has no answer here, since `seq` is not followed by the end. -/
theorem front_parts : let names : List Tok := [.lexeme "name" "a", .lexeme "name" "b"]
    ((expressions false).search ReadingProgram.everyClause 9 "seq" names).map (·.map (·.2.length)) = some [0, 1, 2] ∧
      ((expressions true).search ReadingProgram.everyClause 9 "seq" names).map (·.map (·.2.length)) = some [0] ∧
        ((expressions false).search sets.chosen 9 "seq" names).map List.length = some 0 := by decide +kernel

/-- `pair --> some, some.  some --> "a".  some --> [].` The text `a` has two readings. -/
def pairs : ReadingProgram where
  productions := [⟨"Pair", "pair", [.rule "some", .rule "some"]⟩, ⟨"One", "some", [.fixed "a"]⟩,
    ⟨"None", "some", []⟩]
  lexeme _ _ := true

theorem two_readings : (pairs.search ReadingProgram.everyClause 3 "pair" [.fixed "a"]).map
    (fun all => (all.filter (·.2.isEmpty)).length) = some 2 := by decide +kernel

/-- Whichever closed sets are taken, `a` leaves two clauses of `some`. -/
theorem no_one_choice {t : LookaheadSets} (closed : t.Closed pairs.productions "pair") :
    ¬ t.OneChoice pairs.productions := by
  intro one
  obtain ⟨found, -, short, kept⟩ := ReadingProgram.one_reading closed one (fun _ _ => rfl)
    (Option.eq_some_of_isSome (o := pairs.search ReadingProgram.everyClause 3 "pair" [.fixed "a"]) (by decide +kernel))
  have two : ((pairs.search ReadingProgram.everyClause 3 "pair" [.fixed "a"]).get (by decide +kernel) |>.filter
      (·.2.isEmpty)).length = 2 := by decide +kernel
  rw [kept] at two
  have := List.length_filter_le (·.2.isEmpty) found
  omega

/-- `digits --> [], !.  digits --> "d", digits.` -/
def shortest (cut : Bool) : ReadingProgram where
  productions := [⟨"None", "digits", []⟩, ⟨"More", "digits", [.fixed "d", .rule "digits"]⟩]
  lexeme _ _ := true
  cut p := cut && p.label == "None"

/-- **A cut behind an empty clause that stands first loses the reading of the whole text.** So a program with cuts can
mean less than the grammar that it spells out: `uncut` cannot be left out in `search_iff`, nor `EmptyLast` in
`one_reading_with_cuts`. Skipping clauses is still right (`search_skip`). -/
theorem cut_loses : ((shortest true).search ReadingProgram.everyClause 3 "digits" [.fixed "d"]).map (·.map (·.2)) =
      some [[.fixed "d"]] ∧
    ((shortest false).search ReadingProgram.everyClause 3 "digits" [.fixed "d"]).map (·.map (·.2)) =
      some [[.fixed "d"], []] := by decide +kernel

/-- The next word leaves one clause here, only the order is wrong. -/
theorem order_matters : let sets : LookaheadSets := ⟨["digits"], fun _ => [.fixed "d"], fun _ => [.theEnd]⟩
    sets.Closed (shortest true).productions "digits" ∧ sets.OneChoice (shortest true).productions ∧
      ¬ sets.EmptyLast (shortest true).productions := by decide +kernel

/-- `sum --> sum, "+", number.  sum --> number.` -/
def sums : ReadingProgram where
  productions := [⟨"Plus", "sum", [.rule "sum", .fixed "+", .token "number"]⟩,
    ⟨"Number", "sum", [.token "number"]⟩]
  lexeme _ _ := true

/-- **A clause that calls its own category first never ends**, although the grammar gives a tree to every sum. -/
theorem never_ends (n : Nat) (s : List Tok) : sums.search ReadingProgram.everyClause n "sum" s = none := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have first : sums.items (sums.search ReadingProgram.everyClause n)
        [.rule "sum", .fixed "+", .token "number"] s = none := by
      rw [ReadingProgram.items, ih s]
      rfl
    change Option.bind (if "sum" = "sum" ∧ true = true then (sums.items (sums.search ReadingProgram.everyClause n)
      [.rule "sum", .fixed "+", .token "number"] s).map _ else some []) _ = none
    rw [ite_eq_left ⟨rfl, rfl⟩, first]
    rfl

theorem sum_has_tree : Derives sums.grammar "sum" [.lexeme "number" "1"] (.node "Number" [.leaf "number" "1"]) :=
  .node ⟨"Number", "sum", [.token "number"]⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ _
    (.token "number" "1" rfl [] [] [] .nil)
end GrammarSearchExample

end Mettapedia.GSLT.Parsing.CanonicalGrammar
