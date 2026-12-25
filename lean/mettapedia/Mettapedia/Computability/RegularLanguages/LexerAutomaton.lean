module

public import Mettapedia.Computability.RegularLanguages.GeneralizedRegex
public import Mettapedia.Computability.RegularLanguages.Lexer

/-!
# One automaton for all rules of a lexer

The automaton reads classes of letters. In each state it says which rule is the first one that has the word that was
read, and it stops where no rule has a word that goes on so. Reading once from left to right, it finds the longest word
and the earliest rule for it (`scan_eq_lexOne`).

A state stands for what every rule still needs (`recognizes_of_states`). It does not matter how this is written down. So
the states can be derivatives of the expressions (`ofExpressions`), and an expression can be replaced by a simpler one
with the same language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages

universe u

structure LexerAutomaton (α : Type u) where
  State : Type u
  Class : Type u
  classOf : α → Class
  start : State
  /-- There is no next state if no rule has a word that goes on so. -/
  step : State → Class → Option State
  /-- The first rule that has the word that was read. -/
  first : State → Option Nat

namespace LexerAutomaton
variable {α : Type u} (A : LexerAutomaton α)

/-- The state behind a word that begins in the state `s`. -/
def behind (s : A.State) (word : List α) : Option A.State := word.foldlM (fun s a => A.step s (A.classOf a)) s

/-- **The automaton belongs to these languages.** Behind a word it says which language is the first one that has it. If
there is no state, then no word of the languages begins so. -/
structure Recognizes (Ls : List (Language α)) : Prop where
  first : ∀ word s, A.behind A.start word = some s →
    ∀ i, A.first s = some i ↔ word ∈ Ls.getD i 0 ∧ ∀ j < i, word ∉ Ls.getD j 0
  stop : ∀ word, A.behind A.start word = none → ∀ L ∈ Ls, ∀ rest, word ++ rest ∉ L

/-! ## What the states stand for -/

section States
variable {A}

private theorem behind_languages (of : A.State → List (Language α))
    (step : ∀ s a s', A.step s (A.classOf a) = some s' → of s' = (of s).map (leftDerivative a))
    (stop : ∀ s a, A.step s (A.classOf a) = none → ∀ L ∈ of s, ∀ rest, a :: rest ∉ L) :
    ∀ (word : List α) (s : A.State), match A.behind s word with
      | some s' => of s' = (of s).map (·.leftQuotient word)
      | none => ∀ L ∈ of s, ∀ rest, word ++ rest ∉ L
  | [], s => by
      change of s = (of s).map (·.leftQuotient [])
      simp
  | a :: word, s => by
      have cons : A.behind s (a :: word) = (A.step s (A.classOf a)).bind (A.behind · word) := rfl
      rw [cons]
      cases next : A.step s (A.classOf a) with
      | none => exact fun L mem rest => stop s a next L mem (word ++ rest)
      | some s' =>
        have later := behind_languages of step stop word s'
        rw [Option.bind_some]
        split at later
        · refine later.trans ?_
          rw [step s a s' next, List.map_map]
          exact List.map_congr_left fun L _ => (leftQuotient_cons a word L).symm
        · intro L mem rest member
          exact later (leftDerivative a L) (step s a s' next ▸ List.mem_map_of_mem mem) rest member

/-- **An automaton belongs to the languages if its states stand for what they still need.** -/
theorem recognizes_of_states {Ls : List (Language α)} (of : A.State → List (Language α)) (start : of A.start = Ls)
    (step : ∀ s a s', A.step s (A.classOf a) = some s' → of s' = (of s).map (leftDerivative a))
    (stop : ∀ s a, A.step s (A.classOf a) = none → ∀ L ∈ of s, ∀ rest, a :: rest ∉ L)
    (first : ∀ s i, A.first s = some i ↔ [] ∈ (of s).getD i 0 ∧ ∀ j < i, [] ∉ (of s).getD j 0) :
    A.Recognizes Ls := by
  have all := fun word => behind_languages of step stop word A.start
  rw [start] at all
  constructor
  · intro word s here i
    have languages := all word
    rw [here] at languages
    have member : ∀ j, [] ∈ (of s).getD j 0 ↔ word ∈ Ls.getD j 0 := fun j => by
      rw [show of s = _ from languages, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases Ls[j]? with
      | none => exact Iff.rfl
      | some L => simp
    simp only [first, member]
  · intro word none
    have languages := all word
    rw [none] at languages
    exact languages
end States

/-! ## The derivatives of expressions -/

/-- The automaton of some expressions. A state is what each of them still needs. `one k` is a letter of the class `k`,
and no expression tells it from the others of this class. -/
def ofExpressions (xs : List (GeneralizedRegex α)) {Class : Type u} (classOf : α → Class) (one : Class → α)
    (alike : ∀ x ∈ xs, ∀ a, x.Alike (one (classOf a)) a) : LexerAutomaton α where
  State := {s : List (GeneralizedRegex α) // ∀ x ∈ s, ∀ a, x.Alike (one (classOf a)) a}
  Class := Class
  classOf := classOf
  start := ⟨xs, alike⟩
  step s k := some ⟨s.1.map (·.derivative (one k)), fun x mem a => by
    obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
    exact (s.2 y inside a).derivative _⟩
  first s := s.1.findIdx? (·.nullable)

theorem ofExpressions_recognizes (xs : List (GeneralizedRegex α)) {Class : Type u} (classOf : α → Class)
    (one : Class → α) (alike : ∀ x ∈ xs, ∀ a, x.Alike (one (classOf a)) a) :
    (ofExpressions xs classOf one alike).Recognizes (xs.map (·.language)) := by
  refine recognizes_of_states (fun s => s.1.map (·.language)) rfl ?_ (fun _ _ none => nomatch none) ?_
  · intro s a s' next
    obtain rfl := Option.some.inj next
    change (s.1.map _).map _ = (s.1.map _).map _
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x mem => ?_
    exact (congrArg _ (GeneralizedRegex.derivative_alike (s.2 x mem a))).trans (x.derivative_language a)
  · intro s i
    have member : ∀ j, [] ∈ (s.1.map (·.language)).getD j 0 ↔ ∃ x, s.1[j]? = some x ∧ x.nullable = true := fun j => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases s.1[j]? with
      | none => exact iff_of_false (Language.notMem_zero _) nofun
      | some x => simp [GeneralizedRegex.nullable_correct]
    simp only [member]
    change s.1.findIdx? _ = some i ↔ _
    rw [List.findIdx?_eq_some_iff_getElem]
    constructor
    · rintro ⟨bound, here, before⟩
      refine ⟨⟨_, List.getElem?_eq_getElem bound, here⟩, ?_⟩
      rintro j less ⟨x, same, nullable⟩
      rw [List.getElem?_eq_getElem (less.trans bound)] at same
      obtain rfl := Option.some.inj same
      exact before j less nullable
    · rintro ⟨⟨x, same, nullable⟩, before⟩
      obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp same
      exact ⟨bound, nullable, fun j less here => before j less ⟨_, List.getElem?_eq_getElem (less.trans bound), here⟩⟩

/-- The automaton with a class for each letter. -/
def ofLetters (xs : List (GeneralizedRegex α)) : LexerAutomaton α :=
  .ofExpressions xs id id fun x _ a => .refl a x

/-- **All expressions have an automaton.** -/
theorem ofLetters_recognizes (xs : List (GeneralizedRegex α)) : (ofLetters xs).Recognizes (xs.map (·.language)) :=
  ofExpressions_recognizes xs id id fun x _ a => .refl a x

/-! ## The longest word -/

/-- Read on from the state `s` behind `n` letters. `best` is the longest word until now. -/
def scan (s : A.State) (n : Nat) (best : Option LexerMatch) : List α → Option LexerMatch
  | [] => best
  | a :: rest => match A.step s (A.classOf a) with
    | none => best
    | some s' => scan s' (n + 1) (((A.first s').map (⟨·, n + 1⟩)).or best) rest

section Longest
variable {A} {rules : List (LexerRule α)}

theorem lexerCandidate_iff {input : List α} {c : LexerMatch} : LexerCandidate rules input c ↔
    0 < c.length ∧ c.length ≤ input.length ∧
      input.take c.length ∈ (rules.map (·.language)).getD c.ruleIndex 0 := by
  unfold LexerCandidate PrefixMatch
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rules[c.ruleIndex]? with
  | none => simp [Language.notMem_zero]
  | some rule => simp

/-- `best` is the longest candidate with at most `n` letters. -/
private def Best (rules : List (LexerRule α)) (input : List α) (n : Nat) : Option LexerMatch → Prop
  | none => ∀ c, LexerCandidate rules input c → n < c.length
  | some m => LexerCandidate rules input m ∧ m.length ≤ n ∧
      ∀ c, LexerCandidate rules input c → c.length ≤ n → m.Dominates c

private theorem Best.lexOne {input : List α} {n : Nat} {best : Option LexerMatch} (here : Best rules input n best)
    (all : ∀ c, LexerCandidate rules input c → c.length ≤ n) : best = lexOne rules input := by
  cases best with
  | none => exact ((lexOne_none_iff rules input).mpr fun c own => absurd (all c own) (Nat.not_le.mpr (here c own))).symm
  | some m => exact ((lexOne_some_iff rules input m).mpr ⟨here.1, fun c own => here.2.2 c own (all c own)⟩).symm

private theorem scan_best (correct : A.Recognizes (rules.map (·.language))) (input : List α) :
    ∀ (rest word : List α) (s : A.State) (best : Option LexerMatch), input = word ++ rest →
      A.behind A.start word = some s → Best rules input word.length best →
        A.scan s word.length best rest = lexOne rules input
  | [], word, s, best, same, _, here => here.lexOne fun c own => by
      rw [same, List.append_nil] at own
      exact (lexerCandidate_iff.mp own).2.1
  | a :: rest, word, s, best, same, state, here => by
      have further : input = (word ++ [a]) ++ rest := by rw [same, List.append_assoc]; rfl
      have length : (word ++ [a]).length = word.length + 1 := List.length_append
      have behind : A.behind A.start (word ++ [a]) = A.step s (A.classOf a) := by
        have one : A.behind A.start (word ++ [a]) = (A.behind A.start word).bind (A.behind · [a]) := List.foldlM_append
        rw [one, state, Option.bind_some]
        exact bind_pure _
      have read : input.take (word.length + 1) = word ++ [a] := by
        rw [further, ← length, List.take_left]
      rw [scan]
      cases next : A.step s (A.classOf a) with
      | none =>
        refine here.lexOne fun c own => ?_
        obtain ⟨_, bound, member⟩ := lexerCandidate_iff.mp own
        by_contra longer
        have more : word.length + 1 ≤ c.length := Nat.lt_of_not_le longer
        have split : input.take c.length = (word ++ [a]) ++ (input.take c.length).drop (word.length + 1) := by
          conv_lhs => rw [← List.take_append_drop (word.length + 1) (input.take c.length)]
          rw [List.take_take, Nat.min_eq_left more, read]
        rw [List.getD_eq_getElem?_getD] at member
        cases rule : (rules.map (·.language))[c.ruleIndex]? with
        | none => rw [rule] at member; exact Language.notMem_zero _ member
        | some L =>
          rw [rule, split] at member
          exact correct.stop _ (behind.trans next) L (List.mem_of_getElem? rule) _ member
      | some s' =>
        have first := correct.first _ s' (behind.trans next)
        refine length ▸ scan_best correct input rest (word ++ [a]) s' _ further (behind.trans next) ?_
        rw [length]
        have shorter : ∀ c, LexerCandidate rules input c → c.length ≤ word.length + 1 → c.length ≤ word.length ∨
            c.length = word.length + 1 ∧ word ++ [a] ∈ (rules.map (·.language)).getD c.ruleIndex 0 := by
          intro c own bound
          rcases Nat.lt_or_eq_of_le bound with less | equal
          · exact .inl (Nat.le_of_lt_succ less)
          · refine .inr ⟨equal, ?_⟩
            have member := (lexerCandidate_iff.mp own).2.2
            rwa [equal, read] at member
        cases found : A.first s' with
        | some i =>
          obtain ⟨member, before⟩ := (first i).mp found
          have fits : word.length + 1 ≤ input.length := by
            rw [further, List.length_append, length]
            exact Nat.le_add_right _ _
          refine ⟨lexerCandidate_iff.mpr ⟨Nat.succ_pos _, fits, read ▸ member⟩, Nat.le_refl _, fun c own bound => ?_⟩
          refine ⟨bound, fun equal => Nat.le_of_not_lt fun less => ?_⟩
          rcases shorter c own bound with shorter | ⟨_, other⟩
          · exact absurd (equal ▸ shorter) (Nat.not_succ_le_self _)
          · exact before _ less other
        | none =>
          have nothing : ∀ i, word ++ [a] ∉ (rules.map (·.language)).getD i 0 := fun i => by
            induction i using Nat.strong_induction_on with
            | _ i ih => exact fun member => nomatch found.symm.trans ((first i).mpr ⟨member, ih⟩)
          have old : ∀ c, LexerCandidate rules input c → c.length ≤ word.length + 1 → c.length ≤ word.length :=
            fun c own bound => (shorter c own bound).resolve_right fun ⟨_, member⟩ => nothing _ member
          cases best with
          | none =>
            exact fun c own => Nat.lt_of_not_le fun bound => absurd (old c own bound) (Nat.not_le.mpr (here c own))
          | some m =>
            exact ⟨here.1, here.2.1.trans (Nat.le_succ _), fun c own bound => here.2.2 c own (old c own bound)⟩

/-- **The automaton finds the longest word, and the earliest rule for it.** -/
theorem scan_eq_lexOne (correct : A.Recognizes (rules.map (·.language))) (input : List α) :
    A.scan A.start 0 none input = lexOne rules input :=
  scan_best correct input input [] A.start none rfl rfl fun _ own => own.1
end Longest
end LexerAutomaton

/-- The words of an expression as a rule. -/
def GeneralizedRegex.rule {α : Type u} (x : GeneralizedRegex α) : LexerRule α :=
  ⟨x.language, x.fullMatch, x.fullMatch_correct⟩

/-! ## An example -/

namespace LexerAutomatonControls
open GeneralizedRegex

/-- The word `if`, and names of letters. -/
def expressions : List (GeneralizedRegex Char) :=
  [.comp (.letters (· == 'i')) (.letters (· == 'f')), .comp (.letters Char.isAlpha) (.star (.letters Char.isAlpha))]

/-- To which of the three sets a letter belongs. -/
def classOf (c : Char) : Bool × Bool × Bool := (c == 'i', c == 'f', c.isAlpha)

def one : Bool × Bool × Bool → Char
  | (true, _) => 'i'
  | (_, true, _) => 'f'
  | (_, _, true) => 'a'
  | _ => ' '

theorem alike : ∀ x ∈ expressions, ∀ c, x.Alike (one (classOf c)) c := by
  have sets : ∀ c : Char, classOf (one (classOf c)) = classOf c := fun c => by
    by_cases i : c = 'i'
    · subst i
      decide +kernel
    by_cases f : c = 'f'
    · subst f
      decide +kernel
    cases letter : c.isAlpha <;> simp only [classOf, beq_eq_false_iff_ne.mpr i, beq_eq_false_iff_ne.mpr f, letter] <;>
      decide +kernel
  intro x mem c
  have first := congrArg (·.1) (sets c)
  have second := congrArg (·.2.1) (sets c)
  have third := congrArg (·.2.2) (sets c)
  simp only [expressions, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨first, second⟩
  · exact ⟨third, third⟩

def automaton : LexerAutomaton Char := .ofExpressions expressions classOf one alike

/-- `if` is found as the first rule, and `ifs` as the second one, since it is longer. -/
theorem longest : automaton.scan automaton.start 0 none "if (".toList = some ⟨0, 2⟩ ∧
    automaton.scan automaton.start 0 none "ifs (".toList = some ⟨1, 3⟩ := by decide +kernel

/-- One class for all letters is not enough: the first expression tells `i` from `a`. -/
theorem one_class_for_letters : ¬ ∀ x ∈ expressions, ∀ c, x.Alike (if c.isAlpha then 'a' else ' ') c := fun all =>
  have same : ('a' == 'i') = ('i' == 'i') := (all _ (List.mem_cons_self ..) 'i').1
  absurd same (by decide +kernel)
end LexerAutomatonControls

end Mettapedia.Computability.RegularLanguages
