module

public import Mettapedia.GSLT.Compilation.Correctness.ReadingTexts.Trees

/-!
# The choice by the next word

With one inference for each production, all productions of a category have to be tried. So the inference of a production
is written once for each word that can come next where it is used. The word then stands in the place of the conclusion,
and only the inferences with this word fit:

    (reads "Num" (token "Digits" $b $x $r) $p1 $t0) --- (reads "Exp" (token "Digits" $b $x $r) $p1 $t0)
    (reads "Num" $p1 $p2 $t1) --- (reads "Num" (word "not" $b0 $p1) $p2 (Not $t1))

The first one is written for a coercion `Exp ::= Num` and the next word `Digits`. In the second one the production
`Num ::= "not" Num` begins with the word itself, so nothing is asked about it.

Which words these are is given by tables. If they have all that `Predicts` and `Follow` say, then no tree is lost
(`chosen_iff`): the same trees are derived for every text of a category that ends where it can be followed. At the end
of a production the next word may be checked, too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReadingTexts

open JudgmentsWithProofs.PagesAboutTrees
open Mettapedia.GSLT.Parsing.CanonicalGrammar

/-- The place where this comes next. -/
def nextPlace {S K : Type} : Lookahead → Pattern S K
  | .fixed w => make .word [quoted w, un .b, un .r]
  | .token k => make .token [quoted k, un .b, un .x, un .r]
  | .theEnd => theEnd
  | .unfinished => make .unfinished []

/-- Tables of words: with which of them the inference of a production is written, and which of them can come behind a
category. At the end of some productions the next word is checked. -/
structure Tables where
  starts : Production → Lookahead → Prop
  follows : String → Lookahead → Prop
  checked : Production → Bool

/-- **The tables have all that can come.** They may have more. -/
structure Tables.Cover (t : Tables) (productions : List Production) (root : String) : Prop where
  starts : ∀ p ∈ productions, ∀ n, Predicts productions root p n → t.starts p n
  follows : ∀ c n, Follow productions root c n → t.follows c n

/-- The smallest tables. -/
def Tables.least (productions : List Production) (root : String) (checked : Production → Bool) : Tables :=
  ⟨Predicts productions root, Follow productions root, checked⟩

theorem Tables.least_cover (productions : List Production) (root : String) (checked : Production → Bool) :
    (Tables.least productions root checked).Cover productions root :=
  ⟨fun _ _ _ can => can, fun _ _ can => can⟩

/-- The tables of finite sets. -/
def Tables.ofSets (sets : LookaheadSets) (checked : Production → Bool) : Tables where
  starts p n := n ∈ sets.begins p.rhs ∨ (∀ s ∈ p.rhs, sets.empty s = true) ∧ (n = .unfinished ∨ n ∈ sets.follow p.lhs)
  follows c n := n = .unfinished ∨ n ∈ sets.follow c
  checked := checked

/-- **Sets that are closed under the productions give tables with all that can come.** -/
theorem Tables.ofSets_cover {sets : LookaheadSets} {productions : List Production} {root : String}
    (closed : sets.Closed productions root) (checked : Production → Bool) :
    (Tables.ofSets sets checked).Cover productions root :=
  ⟨fun _ _ _ => LookaheadSets.mem_of_predicts closed, fun _ _ => LookaheadSets.mem_follow closed⟩

/-- The inferences for the trees, one for each word that can come next. -/
inductive ChosenSite (productions : List Production) (t : Tables)
  | wordAt | tokenAt
  | production (p : Production) (mem : p ∈ productions) (n : Lookahead) (can : t.starts p n)
  | follows (c : String) (n : Lookahead) (can : t.follows c n)

/-- The place in front of a production that begins with the word that comes next. The unknowns are those of the premise
for this word. -/
def wordInFront {S K : Type} : List Sym → Lookahead → Option (Pattern S K)
  | .fixed w :: _, .fixed w' => if w = w' then some (make .word [quoted w, un (.begins 0), un (.here 1)]) else none
  | .token k :: _, .token k' =>
    if k = k' then some (make .token [quoted k, un (.begins 0), un (.text 0), un (.here 1)]) else none
  | _, _ => none

/-- **The inference of a production for the word that comes next.** If the production begins with this word, then the
premise for it is left out. -/
def chosenProduction {S K : Type} (p : Production) (n : Lookahead) (check : Bool) : TextInference S K :=
  match wordInFront p.rhs n with
  | some first => { productionInference p first check with asks := (productionInference p first check).asks.tail }
  | none => productionInference p (nextPlace n) check

def followsInference {S K : Type} (c : String) (n : Lookahead) : TextInference S K :=
  ⟨[], [], say .follows [quoted c, nextPlace n]⟩

def chosenInference (S K : Type) (productions : List Production) (t : Tables) :
    ChosenSite productions t → TextInference S K
  | .wordAt => wordAtInference
  | .tokenAt => tokenAtInference
  | .production p _ n _ => chosenProduction p n (t.checked p)
  | .follows c n _ => followsInference c n

/-- **One inference for each word that can come next in a production.** -/
def chosenInferences (S K : Type) (productions : List Production) (t : Tables) : TextPage S K :=
  page (chosenInference S K productions t)

section Next
variable {S K : Type} {productions : List Production} {t : Tables}

/-- Every place fits what comes next there. -/
theorem fill_nextPlace (z : Ending) (items : List (Tok × TextTree S K)) :
    ∃ given : Unknown → TextTree S K, ∀ v : Unknown → TextTree S K, (∀ u : Unknown, ¬ u.From 0 → v u = given u) →
      fill v (nextPlace (next z items)) = place z.place items := by
  match items with
  | [] => exact ⟨fun _ => theEnd, fun v _ => by cases z <;> exact fill_leaf v _⟩
  | (.fixed w, b) :: rest =>
    refine ⟨fun | .b => b | _ => place z.place rest, fun v same => ?_⟩
    refine (fill_make v Head.word _).trans (congrArg (make Head.word) ?_)
    simp only [List.map_cons, List.map_nil, fill_leaf, fill_un, same .b id, same .r id]
    rfl
  | (.lexeme k s, b) :: rest =>
    refine ⟨fun | .b => b | .x => spelled s | _ => place z.place rest, fun v same => ?_⟩
    refine (fill_make v Head.token _).trans (congrArg (make Head.token) ?_)
    simp only [List.map_cons, List.map_nil, fill_leaf, fill_un, same .b id, same .x id, same .r id]
    rfl

/-- A place fits only what comes next there. -/
theorem next_of_fits {v : Unknown → TextTree S K} {n : Lookahead} {z : Ending} {items : List (Tok × TextTree S K)}
    (here : fill v (nextPlace n) = place z.place items) : n = next z items := by
  cases n with
  | fixed w =>
    have word : make .word [quoted w, v .b, v .r] = place z.place items := by
      simpa only [nextPlace, fill_make, List.map_cons, List.map_nil, fill_leaf, fill_un] using here
    obtain ⟨rest, rfl, _⟩ := place_eq_word word.symm
    rfl
  | token k =>
    have token : make .token [quoted k, v .b, v .x, v .r] = place z.place items := by
      simpa only [nextPlace, fill_make, List.map_cons, List.map_nil, fill_leaf, fill_un] using here
    obtain ⟨s, rest, rfl, _⟩ := place_eq_token token.symm
    rfl
  | theEnd | unfinished =>
    replace here := (fill_leaf v _).symm.trans here
    match items, z with
    | [], .finished | [], .unfinished => first | rfl | exact nomatch (make_inj.mp here).1
    | (.fixed _, _) :: _, _ | (.lexeme _ _, _) :: _, _ => exact nomatch (make_inj.mp here).1

theorem wordInFront_some {rhs : List Sym} {n : Lookahead} {first : Pattern S K}
    (front : wordInFront rhs n = some first) :
    (∃ w rest, rhs = .fixed w :: rest ∧ n = .fixed w ∧
        first = make .word [quoted w, un (.begins 0), un (.here 1)]) ∨
      ∃ k rest, rhs = .token k :: rest ∧ n = .token k ∧
        first = make .token [quoted k, un (.begins 0), un (.text 0), un (.here 1)] := by
  unfold wordInFront at front
  split at front
  · split at front
    · next same => exact .inl ⟨_, _, rfl, congrArg _ same.symm, (Option.some.inj front).symm⟩
    · exact nomatch front
  · split at front
    · next same => exact .inr ⟨_, _, rfl, congrArg _ same.symm, (Option.some.inj front).symm⟩
    · exact nomatch front
  · exact nomatch front

theorem chosenProduction_among (p : Production) (n : Lookahead) (check : Bool) : ∃ first : Pattern S K,
    (chosenProduction p n check).conclusion = (productionInference p first check).conclusion ∧
      ∀ j ∈ (chosenProduction p n check).asks, j ∈ (productionInference p first check).asks := by
  unfold chosenProduction
  split
  · exact ⟨_, rfl, fun _ => List.mem_of_mem_tail⟩
  · exact ⟨_, rfl, fun _ mem => mem⟩

theorem chosenProduction_reads {p : Production} {n : Lookahead} {check : Bool} {v : Unknown → TextTree S K}
    {name : JudgmentName} {us : List (TextTree S K)}
    (same : fillIn v (chosenProduction p n check : TextInference S K).conclusion = say name us) : name = .reads := by
  obtain ⟨first, conclusion, _⟩ := chosenProduction_among (S := S) (K := K) p n check
  rw [conclusion] at same
  exact (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1.symm

/-- An inference with a choice is the inference of its production from a place that fits only the chosen word. -/
theorem chosenProduction_asks {D : TextJudgment S K → Prop}
    (word : ∀ w b r, D (say .wordAt [quoted w, wordPlace b r (.fixed w), r]))
    (token : ∀ k b characters r,
      D (say .tokenAt [quoted k, make .token [quoted k, b, characters, r], b, characters, r]))
    {p : Production} {n : Lookahead} {check : Bool} {v : Unknown → TextTree S K}
    (all : ∀ j ∈ (chosenProduction p n check : TextInference S K).asks, D (fillIn v j)) :
    ∃ first : Pattern S K,
      (chosenProduction p n check : TextInference S K).conclusion = (productionInference p first check).conclusion ∧
        (∀ j ∈ (productionInference p first check).asks, D (fillIn v j)) ∧
          ∀ (z : Ending) (items : List (Tok × TextTree S K)), fill v first = place z.place items →
            n = next z items := by
  cases front : wordInFront (S := S) (K := K) p.rhs n with
  | none =>
    simp only [chosenProduction, front] at all ⊢
    exact ⟨_, rfl, all, fun _ _ => next_of_fits⟩
  | some first =>
    simp only [chosenProduction, front] at all ⊢
    refine ⟨first, rfl, ?_⟩
    obtain ⟨label, category, rhs⟩ := p
    rcases wordInFront_some front with ⟨w, rest, rfl, rfl, rfl⟩ | ⟨k, rest, rfl, rfl, rfl⟩
    · refine ⟨fun j inside => ?_, fun z items here => ?_⟩
      · rcases List.mem_cons.mp inside with rfl | others
        · rw [fill_premise]
          simp only [fill_make, List.map_cons, List.map_nil, fill_un]
          exact word w _ _
        · exact all j others
      · simp only [fill_make, List.map_cons, List.map_nil, fill_un] at here
        obtain ⟨rest, rfl, _⟩ := place_eq_word here.symm
        rfl
    · refine ⟨fun j inside => ?_, fun z items here => ?_⟩
      · rcases List.mem_cons.mp inside with rfl | others
        · rw [fill_premise]
          simp only [fill_make, List.map_cons, List.map_nil, fill_un]
          exact token k _ _ _
        · exact all j others
      · simp only [fill_make, List.map_cons, List.map_nil, fill_un] at here
        obtain ⟨s, rest, rfl, _⟩ := place_eq_token here.symm
        rfl

/-- What a page with choices derives is derived with one inference for each production. -/
theorem plain_of_chosen {j : TextJudgment S K} (derived : Derived (chosenInference S K productions t) j) :
    (∃ us, j = say .follows us) ∨ Derived (plainInference S K productions) j := by
  induction derived with
  | infer i v _ _ ih =>
    cases i with
    | wordAt =>
      exact .inr (.infer (inference := plainInference S K productions) .wordAt v
        (by simp [plainInference, wordAtInference]) (by simp [plainInference, wordAtInference]))
    | tokenAt =>
      exact .inr (.infer (inference := plainInference S K productions) .tokenAt v
        (by simp [plainInference, tokenAtInference]) (by simp [plainInference, tokenAtInference]))
    | follows c n can => exact .inl ⟨_, fillIn_say v _ _⟩
    | production p mem n can =>
      obtain ⟨first, conclusion, all, _⟩ := chosenProduction_asks
        (D := fun j => (∃ us, j = say .follows us) ∨ Derived (plainInference S K productions) j)
        (fun w b r => .inr (derived_wordAt .wordAt rfl w b r))
        (fun k b characters r => .inr (derived_tokenAt .tokenAt rfl k b characters r)) ih
      have between := Between.of_premises
        (D := fun j => (∃ us, j = say .follows us) ∨ Derived (plainInference S K productions) j) v p.rhs first 0
        fun j inside => all j (List.mem_append_left _ inside)
      have plain := between.mono (D' := Derived (plainInference S K productions))
        (fun us either => either.resolve_left fun ⟨_, same⟩ => JudgmentName.noConfusion (say_inj.mp same).1)
        (fun us either => either.resolve_left fun ⟨_, same⟩ => JudgmentName.noConfusion (say_inj.mp same).1)
        fun us either => either.resolve_left fun ⟨_, same⟩ => JudgmentName.noConfusion (say_inj.mp same).1
      obtain ⟨w, given, choice⟩ := plain.premises 0 fun _ => fill v first
      have here : fill w (un (.here 0)) = fill v first := (fill_un w _).trans (given (.here 0) (Nat.lt_irrefl 0))
      obtain ⟨asks, last, trees⟩ := choice _ here
      have made := Derived.infer (inference := plainInference S K productions) (.production p mem) w
        (fun j inside => asks j (by simpa [plainInference, productionInference] using inside))
        (by simp [plainInference, productionInference])
      refine .inr (cast (congrArg (Derived _) ?_) made)
      change _ = fillIn v (chosenProduction p n (t.checked p)).conclusion
      rw [conclusion]
      simp only [plainInference, productionInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, fill_made,
        last, trees, here]

/-- **Only the productions for the next word are taken**, and at the end of a production that is checked something
comes that can follow. -/
theorem chosen_last {z : Ending} {items : List (Tok × TextTree S K)} {C : String} {E T : TextTree S K}
    (derived : Derived (chosenInference S K productions t) (say .reads [quoted C, place z.place items, E, T])) :
    ∃ p ∈ productions, p.lhs = C ∧ t.starts p (next z items) ∧
      (t.checked p = true → Derived (chosenInference S K productions t) (say .follows [quoted C, E])) ∧
        ∃ ts, Between (Derived (chosenInference S K productions t)) p.rhs (place z.place items) E ts ∧
          T = made p.label ts := by
  obtain ⟨i, v, same, asks, _⟩ := derived.last
  cases i with
  | wordAt | tokenAt | follows =>
    exact JudgmentName.noConfusion (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1
  | production p mem n can =>
    obtain ⟨first, conclusion, all, fits⟩ := chosenProduction_asks
      (D := Derived (chosenInference S K productions t)) (derived_wordAt .wordAt rfl) (derived_tokenAt .tokenAt rfl)
      asks
    replace same := (congrArg (fillIn v) conclusion).symm.trans same
    simp only [productionInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, fill_made, say_inj,
      List.cons.injEq, and_true, true_and] at same
    obtain ⟨category, here, rfl, rfl⟩ := same
    obtain rfl := quoted_inj.mp category
    obtain rfl := fits z items here
    refine ⟨p, mem, rfl, can, fun checked => ?_, _,
      here ▸ Between.of_premises v p.rhs _ 0 fun j inside => all j (List.mem_append_left _ inside), rfl⟩
    have follows := all _ (List.mem_append_right _ (by rw [ite_eq_left checked]; exact List.mem_singleton_self _))
    simpa only [fillIn_say, List.map_cons, List.map_nil, fill_leaf] using follows

/-- Where the end is checked, the next word can follow. -/
theorem follows_last {z : Ending} {items : List (Tok × TextTree S K)} {C : String}
    (derived : Derived (chosenInference S K productions t) (say .follows [quoted C, place z.place items])) :
    t.follows C (next z items) := by
  obtain ⟨i, v, same, _⟩ := derived.last
  cases i with
  | wordAt | tokenAt => exact JudgmentName.noConfusion (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1
  | production => exact JudgmentName.noConfusion (chosenProduction_reads same)
  | follows c n can =>
    simp only [chosenInference, followsInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, say_inj,
      List.cons.injEq, and_true, true_and] at same
    obtain rfl := quoted_inj.mp same.1
    obtain rfl := next_of_fits same.2
    exact can

theorem wordAt_last {w : String} {a b : TextTree S K}
    (derived : Derived (chosenInference S K productions t) (say .wordAt [quoted w, a, b])) :
    ∃ begins, a = make .word [quoted w, begins, b] := by
  obtain ⟨i, v, same, _⟩ := derived.last
  cases i with
  | wordAt =>
    simp only [chosenInference, wordAtInference, fillIn_say, List.map_cons, List.map_nil, fill_make, fill_un, say_inj,
      List.cons.injEq, and_true, true_and] at same
    obtain ⟨word, rfl, rfl⟩ := same
    exact ⟨_, by rw [word]⟩
  | tokenAt | follows => exact JudgmentName.noConfusion (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1
  | production => exact JudgmentName.noConfusion (chosenProduction_reads same)

theorem tokenAt_last {k : String} {a s characters b : TextTree S K}
    (derived : Derived (chosenInference S K productions t) (say .tokenAt [quoted k, a, s, characters, b])) :
    a = make .token [quoted k, s, characters, b] := by
  obtain ⟨i, v, same, _⟩ := derived.last
  cases i with
  | tokenAt =>
    simp only [chosenInference, tokenAtInference, fillIn_say, List.map_cons, List.map_nil, fill_make, fill_un, say_inj,
      List.cons.injEq, and_true, true_and] at same
    obtain ⟨kind, rfl, rfl, rfl, rfl⟩ := same
    rw [kind]
  | wordAt | follows => exact JudgmentName.noConfusion (say_inj.mp ((fillIn_say v _ _).symm.trans same)).1
  | production => exact JudgmentName.noConfusion (chosenProduction_reads same)

/-- The inference that is chosen for the next word applies where the symbols of its production are. -/
theorem Between.chosen {p : Production} (mem : p ∈ productions) {z : Ending} {items : List (Tok × TextTree S K)}
    (can : t.starts p (next z items)) {e : TextTree S K} {ts : List (TextTree S K)}
    (between : Between (Derived (chosenInference S K productions t)) p.rhs (place z.place items) e ts)
    (follows : t.checked p = true → Derived (chosenInference S K productions t) (say .follows [quoted p.lhs, e])) :
    Derived (chosenInference S K productions t)
      (say .reads [quoted p.lhs, place z.place items, e, made p.label ts]) := by
  have made := Derived.infer (inference := chosenInference S K productions t) (.production p mem _ can)
  have checked : ∀ (v : Unknown → TextTree S K) (last : Pattern S K), fill v last = e →
      ∀ j ∈ (if t.checked p then [say .follows [quoted p.lhs, last]] else [] : List (PatternJudgment S K)),
        Derived (chosenInference S K productions t) (fillIn v j) := by
    intro v last same j inside
    split at inside
    · next checked =>
      obtain rfl := List.mem_singleton.mp inside
      simpa only [fillIn_say, List.map_cons, List.map_nil, fill_leaf, same] using follows checked
    · exact (List.not_mem_nil inside).elim
  obtain ⟨label, category, rhs⟩ := p
  cases front : wordInFront (S := S) (K := K) rhs (next z items) with
  | none =>
    simp only [chosenInference, chosenProduction, front] at made
    obtain ⟨given, fits⟩ := fill_nextPlace z items
    obtain ⟨v, same, all⟩ := between.premises 0 given
    obtain ⟨asks, last, trees⟩ := all _ (fits v same)
    have derived := made v (fun j inside => (List.mem_append.mp inside).elim (asks j) (checked v _ last j))
      fun _ none => (List.not_mem_nil none).elim
    simpa only [productionInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf, fill_made, last, trees,
      fits v same] using derived
  | some first =>
    simp only [chosenInference, chosenProduction, front] at made
    generalize place z.place items = a at between ⊢
    rcases wordInFront_some front with ⟨w, rest, rfl, _, rfl⟩ | ⟨k, rest, rfl, _, rfl⟩
    · cases between with
      | @fixed _ _ _ b _ _ word others =>
        obtain ⟨begins, rfl⟩ := wordAt_last word
        obtain ⟨v, same, all⟩ := others.premises 1 fun | .begins _ => begins | _ => b
        have here : v (.here 1) = b := same (.here 1) (Nat.lt_irrefl 1)
        have start : v (.begins 0) = begins := same (.begins 0) (Nat.not_succ_le_self 0)
        obtain ⟨asks, last, trees⟩ := all (un (.here 1)) ((fill_un v _).trans here)
        have derived := made v (fun j inside => (List.mem_append.mp inside).elim (asks j) (checked v _ last j))
          fun _ none => (List.not_mem_nil none).elim
        simpa only [productionInference, lastPlace, ReadingTexts.trees, fillIn_say, List.map_cons, List.map_nil,
          fill_leaf, fill_make, fill_un, fill_made, last, trees, here, start] using derived
    · cases between with
      | @token _ _ _ begins characters b _ _ word others =>
        obtain rfl := tokenAt_last word
        obtain ⟨v, same, all⟩ := others.premises 1
          fun | .begins _ => begins | .text _ => characters | _ => b
        have here : v (.here 1) = b := same (.here 1) (Nat.lt_irrefl 1)
        have start : v (.begins 0) = begins := same (.begins 0) (Nat.not_succ_le_self 0)
        have text : v (.text 0) = characters := same (.text 0) (Nat.not_succ_le_self 0)
        obtain ⟨asks, last, trees⟩ := all (un (.here 1)) ((fill_un v _).trans here)
        have derived := made v (fun j inside => (List.mem_append.mp inside).elim (asks j) (checked v _ last j))
          fun _ none => (List.not_mem_nil none).elim
        simpa only [productionInference, lastPlace, ReadingTexts.trees, fillIn_say, List.map_cons, List.map_nil,
          fill_leaf, fill_make, fill_un, fill_made, last, trees, here, start, text] using derived

/-- A text of a category has its trees with choices, too, if what comes behind it can follow the category. -/
theorem chosen_of_derives {G : Grammar} {root : String} (cover : t.Cover G.productions root) (z : Ending) {c : String}
    {toks : List Tok} {tree : Tree} (sound : Derives G c toks tree) (first rest : List (Tok × TextTree S K))
    (here : first.map (·.1) = toks) (behind : Follow G.productions root c (next z rest)) :
    Derived (chosenInference S K G.productions t)
      (say .reads [quoted c, place z.place (first ++ rest), place z.place rest, value tree]) := by
  refine Derives.induction_with (G := G) (fun c toks tree => ∀ first rest : List (Tok × TextTree S K),
    first.map (·.1) = toks → Follow G.productions root c (next z rest) → Derived (chosenInference S K G.productions t)
      (say .reads [quoted c, place z.place (first ++ rest), place z.place rest, value tree]))
    ?_ sound first rest here behind
  intro p mem toks kids sound items first rest here behind
  have next_append : ∀ one two : List (Tok × TextTree S K),
      next z (one ++ two) = lookahead (next z two) (one.map (·.1)) := fun one two => by
    rw [next, List.map_append, lookahead_append, next]
  have between := Between.of_items (derived_wordAt .wordAt rfl)
    (fun k s b r => derived_tokenAt .tokenAt rfl k b (spelled s) r)
    (Ok := fun c rest => Follow G.productions root c (next z rest)) items rest
    (fun before c after first kids same later => next_append first rest ▸ Follow.of_items mem same later behind)
    first here
  have can : t.starts p (next z (first ++ rest)) :=
    cover.starts p mem _ (next_append first rest ▸ here ▸ Predicts.of_items sound behind)
  refine between.chosen mem can fun _ => ?_
  obtain ⟨given, fits⟩ := fill_nextPlace z rest
  have made := Derived.infer (inference := chosenInference S K G.productions t)
    (.follows p.lhs (next z rest) (cover.follows _ _ behind)) given (by simp [chosenInference, followsInference])
    (by simp [chosenInference, followsInference])
  simpa only [chosenInference, followsInference, fillIn_say, List.map_cons, List.map_nil, fill_leaf,
    fits given fun _ _ => rfl] using made

/-- **No tree is lost by the choice.** If what comes at the end `place z.place rest` can come behind the category, then
the same trees are derived. For the category `root` and the end of a finished text this is so (`Follow.root`). So a
whole text has the same trees. -/
theorem chosen_iff {root : String} (cover : t.Cover productions root) (z : Ending)
    (first rest : List (Tok × TextTree S K)) (C : String) (behind : Follow productions root C (next z rest))
    (T : TextTree S K) :
    Derivable (chosenInferences S K productions t)
        (say .reads [quoted C, place z.place (first ++ rest), place z.place rest, T]) ↔
      Derivable (plainInferences S K productions)
        (say .reads [quoted C, place z.place (first ++ rest), place z.place rest, T]) := by
  constructor
  · intro derived
    refine (derivable_iff _ _).mpr (((plain_of_chosen ((derivable_iff _ _).mp derived))).resolve_left ?_)
    exact fun ⟨_, same⟩ => JudgmentName.noConfusion (say_inj.mp same).1
  · intro derived
    have stand : ∀ i ∈ first ++ rest, Stands ⟨productions, fun _ _ => True⟩ i.1 := fun i _ => by
      cases i.1 <;> trivial
    obtain ⟨one, two, tree, same, last, sound, rfl⟩ :=
      (reads_iff (G := ⟨productions, fun _ _ => True⟩) z _ stand C _ T).mp derived
    obtain rfl : rest = two := place_inj.mp last
    obtain rfl := List.append_cancel_right same
    exact (derivable_iff _ _).mpr
      (chosen_of_derives (G := ⟨productions, fun _ _ => True⟩) cover z sound first rest rfl behind)
end Next

end Mettapedia.GSLT.Compilation.Correctness.ReadingTexts
