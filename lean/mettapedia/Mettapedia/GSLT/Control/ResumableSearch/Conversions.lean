module

public import Mettapedia.GSLT.Control.ResumableSearch.Cursor
public import Mettapedia.GSLT.Compilation.Correctness.PathConversion

/-!
# Conversion words as search data, rewrite steps as identity

A step up to the equations is found through a word of oriented equation uses to the term where
a rule fires, the rule, and a word from the term it makes. Words are the finite descriptions the
search enumerates (`PathConversion.directed`, as in `DependentMovementEnumeration`). The witness
the search publishes keeps the term where the rule fired, the rule and the term it made; its words
are dropped. The reference step keeps the same data: `ReferenceStep.Witness` has no conversion
field, and the authored local witnesses of `Stages` record a representative with each step and
state the conversion to it as a proposition.

- `Valid`, `Chained`, `erase`: a witness, a description chaining two terms, and the witness a
  description names. `valid_iff_erased`: the valid witnesses are exactly the erasures of chained
  descriptions, so the published observation is the quotient of words by their erasure.
- `fired` and `words`: the same descriptions, observed as witnesses and as themselves.
- `not_exhausts`: a cursor whose specification has infinitely many members exhausts at no round.
- `Occurrence`, `occurrences`: the witness also keeps its occurrence, the place and members the
  rule used, so firings that differ only there stay distinct witnesses.
- `Examples`: two equations `b = c` and a rule `c ~> d`. One witness steps from `b` to `d`. Its
  cursor publishes it at the second round and is exhausted from then on. Infinitely many words
  name it, none containing a use followed by its inverse, so the word cursor is exhausted at no
  round even when words are reduced. Adding the equations `t n = t (n + 1)` for every `n`, an
  infinite class unrelated to the question, changes neither the witness nor the round at which it
  is published and exhausted. A rule splitting the bag `use(a, a)` into two parts has four
  witnesses, one for each split, published and exhausted at the first round; forgetting the
  occurrence would leave one.

The identity is finer than rewriting modulo the equations: a rule firing at two representatives
of one class gives two witnesses, and an infinite class can give infinitely many.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch.Conversions

open Mettapedia.GSLT.Compilation.Correctness
open PathPremises (Shape follows)
open Relation (EqvGen)

/-! ## Unbounded specifications -/

/-- **A specification with infinitely many members is exhausted at no round.** Every published
list is finite. -/
theorem not_exhausts {W : Type} [DecidableEq W] {batch : Nat → List W} {Valid : W → Prop}
    (g : Nat → W) (injective : Function.Injective g) (valid : ∀ n, Valid (g n)) (c : Cursor batch) :
    ¬ c.Exhausts Valid := by
  intro all
  have sub : (Finset.range (c.published.length + 1)).image g ⊆ c.published.toFinset := by
    intro x member
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp member
    exact List.mem_toFinset.mpr (all _ (valid n))
  have bigger := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective, Finset.card_range] at bigger
  have smaller := List.toFinset_card_le c.published
  omega

/-! ## Words and witnesses -/

/-- **The witness of a step up to the equations**: the term where a rule fired, the rule, and
the term it made. -/
structure Fired (Q X : Type) where
  before : X
  rule : Q
  after : X
  deriving DecidableEq

/-- A description: oriented equation uses to the rule, the rule, oriented uses after it. -/
abbrev Description (Q : Type) := List (Q × Bool) × Q × List (Q × Bool)

section Generic

variable {Q X : Type} (read : Q → Shape X)

/-- Two terms are equal by one declared equation. -/
abbrev Equal (x y : X) : Prop := PathConversion.equation read (fun _ => True) x y

/-- **A step from `x` to `y` up to the equations.** The rule steps from `before` to `after`,
`x` converts to `before`, and `after` converts to `y`. -/
def Valid (x y : X) (f : Fired Q X) : Prop :=
  read f.rule = .step f.before f.after ∧ EqvGen (Equal read) x f.before ∧ EqvGen (Equal read) f.after y

/-- The witness a description names: its rule with the rule's ends. Its words are dropped. -/
def erase (d : Description Q) : Option (Fired Q X) :=
  match read d.2.1 with
  | .step a b => some ⟨a, d.2.1, b⟩
  | _ => none

variable [DecidableEq X]

/-- The description chains `x` to `y`: its words follow the equations from `x` to the rule and
from the rule's result to `y`. -/
def Chained (x y : X) (d : Description Q) : Bool :=
  match read d.2.1 with
  | .step a b => follows (PathConversion.directed read) x a d.1 && follows (PathConversion.directed read) b y d.2.2
  | _ => false

/-- A word of oriented equation uses witnesses exactly the conversions. -/
theorem converts_iff {x y : X} :
    (∃ word, follows (PathConversion.directed read) x y word = true) ↔ EqvGen (Equal read) x y := by
  rw [← PathConversion.conversion_iff read (fun _ => True) x y]
  simp

theorem erase_valid {x y : X} {d : Description Q} (chained : Chained read x y d = true) :
    ∃ f, erase read d = some f ∧ Valid read x y f := by
  unfold Chained at chained
  split at chained
  · rename_i a b step
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp chained
    exact ⟨⟨a, d.2.1, b⟩, by simp [erase, step], step, (converts_iff read).mp ⟨_, left⟩,
      (converts_iff read).mp ⟨_, right⟩⟩
  · contradiction

theorem erase_onto {x y : X} {f : Fired Q X} (valid : Valid read x y f) :
    ∃ d, Chained read x y d = true ∧ erase read d = some f := by
  obtain ⟨step, left, right⟩ := valid
  obtain ⟨before, toBefore⟩ := (converts_iff read).mpr left
  obtain ⟨after, fromAfter⟩ := (converts_iff read).mpr right
  exact ⟨(before, f.rule, after), by simp [Chained, step, toBefore, fromAfter], by simp [erase, step]⟩

/-- **The valid witnesses are the erased words.** -/
theorem valid_iff_erased {x y : X} {f : Fired Q X} :
    Valid read x y f ↔ ∃ d, Chained read x y d = true ∧ erase read d = some f := by
  refine ⟨erase_onto read, fun ⟨_, chained, erased⟩ => ?_⟩
  obtain ⟨g, again, valid⟩ := erase_valid read chained
  rw [erased] at again
  exact (Option.some.inj again).symm ▸ valid

/-- **Witnesses of a step up to the equations, described by words.** The search reads every
description, words included; the published witness keeps the rule's ends and drops the words. -/
def fired (x y : X) : ResumableSearch.Presentation (Description Q) (Fired Q X) (Valid read x y) where
  offer d _ := if Chained read x y d then (erase read d).toList else []
  sound d _ f member := by
    split at member
    · rename_i chained
      obtain ⟨g, erased, valid⟩ := erase_valid read chained
      rw [erased] at member
      simp only [Option.toList_some, List.mem_singleton] at member
      exact member ▸ valid
    · cases member
  complete f valid := by
    obtain ⟨d, chained, erased⟩ := erase_onto read valid
    exact ⟨d, 0, by simp [chained, erased]⟩

/-- The same descriptions, each published as itself. -/
def words (x y : X) :
    ResumableSearch.Presentation (Description Q) (Description Q) (fun d => Chained read x y d = true) where
  offer d _ := if Chained read x y d then [d] else []
  sound d _ e member := by
    split at member
    · rename_i chained
      obtain rfl := List.mem_singleton.mp member
      exact chained
    · cases member
  complete d chained := ⟨d, 0, by simp [chained]⟩

theorem fired_persistent (x y : X) : Persistent (fired read x y).offer := fun _ _ _ _ _ offered => offered

theorem words_persistent (x y : X) : Persistent (words read x y).offer := fun _ _ _ _ _ offered => offered

end Generic

/-! ## Occurrences -/

/-- **A firing with its occurrence**: the term where a rule fired, the rule, the place and members
of that term it used, and the term it made. Two firings that differ only in their occurrence are
two witnesses. -/
structure Occurrence (Q O X : Type) where
  before : X
  rule : Q
  place : O
  after : X
  deriving DecidableEq

/-- A description: a word of oriented equation uses to a representative, the representative, a
rule, and a word from the rule's result. -/
abbrev Located (Q X : Type) := List (Q × Bool) × X × Q × List (Q × Bool)

section Occurrences

variable {Q O X : Type} (read : Q → Shape X) (fire : Q → X → List (O × X))

/-- **A step up to the equations, at an occurrence.** `fire q a` lists every occurrence at which
rule `q` fires in `a`, with the term it makes there. -/
def ValidAt (x y : X) (f : Occurrence Q O X) : Prop :=
  (f.place, f.after) ∈ fire f.rule f.before ∧ EqvGen (Equal read) x f.before ∧ EqvGen (Equal read) f.after y

variable [DecidableEq X]

/-- **Firings with their occurrences, described by words.** Every firing of the rule at the
representative is offered, each with its own occurrence. -/
def occurrences (x y : X) :
    ResumableSearch.Presentation (Located Q X) (Occurrence Q O X) (ValidAt read fire x y) where
  offer d _ :=
    if follows (PathConversion.directed read) x d.2.1 d.1 then
      (fire d.2.2.1 d.2.1).filterMap fun p =>
        if follows (PathConversion.directed read) p.2 y d.2.2.2 then some ⟨d.2.1, d.2.2.1, p.1, p.2⟩ else none
    else []
  sound d _ f member := by
    split at member
    · rename_i left
      obtain ⟨p, fired, made⟩ := List.mem_filterMap.mp member
      split at made
      · rename_i right
        obtain rfl := Option.some.inj made
        exact ⟨fired, (converts_iff read).mp ⟨_, left⟩, (converts_iff read).mp ⟨_, right⟩⟩
      · cases made
    · cases member
  complete f valid := by
    obtain ⟨fired, left, right⟩ := valid
    obtain ⟨before, toBefore⟩ := (converts_iff read).mpr left
    obtain ⟨after, fromAfter⟩ := (converts_iff read).mpr right
    refine ⟨(before, f.before, f.rule, after), 0, ?_⟩
    simp only [toBefore, ite_true]
    exact List.mem_filterMap.mpr ⟨(f.place, f.after), fired, by simp [fromAfter]⟩

end Occurrences

/-! ## Two equations between the same terms -/

namespace Examples

inductive Term where | a | b | c | d deriving DecidableEq

inductive Name where | r1 | e1 | e2 | r3 deriving DecidableEq

/-- `a ~> b`, two equations `b = c`, and `c ~> d`. -/
def shapes : Name → Shape Term
  | .r1 => .step .a .b
  | .e1 => .equation .b .c
  | .e2 => .equation .b .c
  | .r3 => .step .c .d

/-- The witness of a step from `b` to `d`: the rule `r3`, fired at `c`. -/
def only : Fired Name Term := ⟨.c, .r3, .d⟩

/-- Each equation relates two terms of one level, so conversion keeps the level. -/
def level : Term → Nat
  | .a => 0
  | .b => 1
  | .c => 1
  | .d => 2

theorem level_eq {x y : Term} (h : EqvGen (Equal shapes) x y) : level x = level y := by
  induction h with
  | rel x y e =>
      obtain ⟨q, shape, -⟩ := e
      cases q <;> simp [shapes] at shape
      all_goals (obtain ⟨rfl, rfl⟩ := shape; rfl)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- **One witness steps from `b` to `d`.** -/
theorem unique {f : Fired Name Term} (valid : Valid shapes .b .d f) : f = only := by
  obtain ⟨before, rule, after⟩ := f
  obtain ⟨step, left, right⟩ := valid
  have l := level_eq left
  cases rule <;> simp [shapes] at step
  · obtain ⟨rfl, rfl⟩ := step
    simp [level] at l
  · obtain ⟨rfl, rfl⟩ := step
    rfl

def names : List Name := [.r1, .e1, .e2, .r3]

/-- Every oriented use, generated from the names. -/
def alphabet : List (Name × Bool) := names.flatMap fun q => [(q, false), (q, true)]

theorem in_names (q : Name) : q ∈ names := by cases q <;> decide

theorem in_alphabet (u : Name × Bool) : u ∈ alphabet := by
  obtain ⟨q, o⟩ := u
  cases q <;> cases o <;> decide

/-- The words of length at most `n`. -/
def wordsUpTo : Nat → List (List (Name × Bool))
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap fun u => (wordsUpTo n).map (u :: ·)

theorem mem_wordsUpTo : ∀ {n : Nat} {w : List (Name × Bool)}, w.length ≤ n → w ∈ wordsUpTo n
  | 0, [], _ => List.mem_singleton.mpr rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => List.mem_cons_self
  | _ + 1, u :: _, h => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, in_alphabet u,
      List.mem_map.mpr ⟨_, mem_wordsUpTo (by simp at h; omega), rfl⟩⟩)

/-- The size of a description: the length of its longer word. -/
def size (d : Description Name) : Nat := max d.1.length d.2.2.length

/-- The descriptions of size at most `n`. -/
def upTo (n : Nat) : List (Description Name) :=
  (wordsUpTo n).flatMap fun left => names.flatMap fun center => (wordsUpTo n).map fun right => (left, center, right)

theorem mem_upTo {n : Nat} {d : Description Name} (h : size d ≤ n) : d ∈ upTo n := by
  obtain ⟨left, center, right⟩ := d
  simp only [size] at h
  exact List.mem_flatMap.mpr ⟨left, mem_wordsUpTo (le_of_max_le_left h), List.mem_flatMap.mpr
    ⟨center, in_names center, List.mem_map.mpr ⟨right, mem_wordsUpTo (le_of_max_le_right h), rfl⟩⟩⟩

/-- Round `n` serves every description of size at most `n`, with work `n`. -/
def schedule : Schedule (Description Name) := fun n => (upTo n).map fun d => (d, n)

theorem schedule_fair : schedule.Fair := fun d n =>
  ⟨max n (size d), max n (size d), le_max_left _ _, List.mem_map.mpr ⟨d, mem_upTo (le_max_right _ _), rfl⟩⟩

abbrev FiredCursor := Cursor (batchOf (fired shapes Term.b Term.d) schedule)

abbrev WordCursor := Cursor (batchOf (words shapes Term.b Term.d) schedule)

/-- **Every witness and every word is eventually published.** -/
theorem eventually_fired (c : FiredCursor) {f : Fired Name Term} (valid : Valid shapes .b .d f) :
    ∃ k, f ∈ (c.resume k).published :=
  (fired shapes .b .d).eventually_of_fair schedule_fair (fired_persistent shapes .b .d) c valid

theorem eventually_word (c : WordCursor) {d : Description Name}
    (chained : Chained shapes .b .d d = true) : ∃ k, d ∈ (c.resume k).published :=
  (words shapes .b .d).eventually_of_fair schedule_fair (words_persistent shapes .b .d) c chained

/-- **Published at the second round and exhausted from then on.** The words through `e1` and
through `e2` name the one witness, published once. -/
theorem fired_exhausted :
    (Cursor.start.resume 2 : FiredCursor).published = [only] ∧
      ∀ c : FiredCursor, 2 ≤ c.round → c.Exhausts (Valid shapes .b .d) := by
  refine ⟨by decide +kernel, fun c late => Cursor.exhausts_of_closed (r := 2) ?_ c late⟩
  intro f valid
  obtain rfl := unique valid
  exact ⟨1, by omega, by decide +kernel⟩

/-- Forward along `e1`, then `n` times back along `e2` and forward along `e1`. No use is
followed by its inverse. -/
def zigzag : Nat → List (Name × Bool)
  | 0 => [(.e1, false)]
  | n + 1 => (.e1, false) :: (.e2, true) :: zigzag n

theorem zigzag_follows : ∀ n, follows (PathConversion.directed shapes) Term.b Term.c (zigzag n) = true
  | 0 => by decide
  | n + 1 => by
      show (decide (Term.b = Term.b) && (decide (Term.c = Term.c) &&
        follows (PathConversion.directed shapes) Term.b Term.c (zigzag n))) = true
      rw [zigzag_follows n]
      decide

theorem zigzag_length : ∀ n, (zigzag n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp [zigzag, zigzag_length n]; omega

/-- The description through the `n`-th zigzag. -/
def through (n : Nat) : Description Name := (zigzag n, .r3, [])

theorem through_chained (n : Nat) : Chained shapes .b .d (through n) = true := by
  show (follows (PathConversion.directed shapes) Term.b Term.c (zigzag n) &&
    follows (PathConversion.directed shapes) Term.d Term.d []) = true
  rw [zigzag_follows n]
  decide

theorem through_erases (n : Nat) : erase shapes (through n) = some only := rfl

theorem through_injective : Function.Injective through := by
  intro n m same
  have lengths := congrArg (fun d : Description Name => d.1.length) same
  simp only [through, zigzag_length] at lengths
  omega

/-- **The word cursor is exhausted at no round**: infinitely many descriptions name the one
witness. -/
theorem words_never_exhausted (c : WordCursor) :
    ¬ c.Exhausts (fun d => Chained shapes .b .d d = true) :=
  not_exhausts through through_injective through_chained c

/-! ### An irrelevant equation family without end -/

namespace Family

/-- The terms of the two-equation example's question, and a separate family `t 0, t 1, ...`. -/
inductive Term where
  | b | c | d
  | t (n : Nat)
  deriving DecidableEq

inductive Name where
  | e1 | r3
  | next (n : Nat)
  deriving DecidableEq

/-- `b = c` and `c ~> d`, and `t n = t (n + 1)` for every `n`: one class with infinitely many
representatives, unrelated to the question from `b` to `d`. -/
def shapes : Name → Shape Term
  | .e1 => .equation .b .c
  | .r3 => .step .c .d
  | .next n => .equation (.t n) (.t (n + 1))

def only : Fired Name Term := ⟨.c, .r3, .d⟩

/-- **One witness from `b` to `d`**, whatever the family. -/
theorem unique {f : Fired Name Term} (valid : Valid shapes .b .d f) : f = only := by
  obtain ⟨before, rule, after⟩ := f
  obtain ⟨step, -, -⟩ := valid
  cases rule <;> simp [shapes] at step
  obtain ⟨rfl, rfl⟩ := step
  rfl

/-- The names used by round `n`: `e1`, `r3`, and the first `n` equations of the family. -/
def names (n : Nat) : List Name := [.e1, .r3] ++ (List.range n).map .next

def alphabet (n : Nat) : List (Name × Bool) := (names n).flatMap fun q => [(q, false), (q, true)]

def wordsUpTo (n : Nat) : Nat → List (List (Name × Bool))
  | 0 => [[]]
  | k + 1 => [] :: (alphabet n).flatMap fun u => (wordsUpTo n k).map (u :: ·)

/-- Round `n` serves the descriptions of size at most `n` over the first `n` equations of the
family, with work `n`. -/
def schedule : Schedule (Description Name) := fun n =>
  ((wordsUpTo n n).flatMap fun left => (names n).flatMap fun center =>
    (wordsUpTo n n).map fun right => (left, center, right)).map fun d => (d, n)

abbrev Witnesses := Cursor (batchOf (fired shapes Term.b Term.d) schedule)

/-- **The family does not hold up the question.** The witness is published at the second round,
and every cursor is exhausted from then on, although the family's class is infinite. -/
theorem family_irrelevant :
    (Cursor.start.resume 2 : Witnesses).published = [only] ∧
      ∀ c : Witnesses, 2 ≤ c.round → c.Exhausts (Valid shapes .b .d) := by
  refine ⟨by decide +kernel, fun c late => Cursor.exhausts_of_closed (r := 2) ?_ c late⟩
  intro f valid
  obtain rfl := unique valid
  exact ⟨1, by omega, by decide +kernel⟩

/-- The family's class is infinite: `t 0` converts to every `t n`. -/
theorem family_infinite (n : Nat) : EqvGen (Equal shapes) (Term.t 0) (Term.t n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .trans _ _ _ ih (.rel _ _ ⟨.next n, rfl, trivial⟩)

end Family

/-! ### Equal members of a bag -/

namespace Bag

inductive Member where | a deriving DecidableEq

/-- `use` holds a bag of members, listed in one order; `done` is the result. -/
inductive Term where
  | use (members : List Member)
  | done
  deriving DecidableEq

inductive Name where | forget deriving DecidableEq

/-- No equations: a list of equal members is its own only representative. -/
def shapes : Name → Shape Term := fun _ => .ordinary

/-- Every way to send each member to the first or the second part. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).flatMap fun m => [false :: m, true :: m]

/-- `forget : use(x, y) ~> done`, where `x` and `y` split the bag between them; an occurrence
says which part each member goes to. -/
def fire : Name → Term → List (List Bool × Term)
  | .forget, .use members => (masks members.length).map fun m => (m, .done)
  | .forget, .done => []

def start : Term := .use [.a, .a]

theorem equal_of_converts {x y : Term} (h : EqvGen (Equal shapes) x y) : x = y := by
  induction h with
  | rel x y e =>
      obtain ⟨q, shape, -⟩ := e
      cases q
      simp [shapes] at shape
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- One description: the start itself, `forget`, and empty words. -/
def schedule : Schedule (Located Name Term) := fun n => [(([], start, .forget, []), n)]

abbrev Firings := Cursor (batchOf (occurrences shapes fire start .done) schedule)

/-- **Four occurrences, four witnesses.** The members of `use(a, a)` split between `x` and `y` in
four ways, all ending at `done`. Without the occurrence they are one firing. -/
theorem four_witnesses :
    (Cursor.start.resume 1 : Firings).published.length = 4 ∧
      ((Cursor.start.resume 1 : Firings).published.map fun f => (f.before, f.rule, f.after)).eraseDups.length = 1 := by
  decide +kernel

/-- **The first round has published every witness.** -/
theorem bag_exhausted : (Cursor.start.resume 1 : Firings).Exhausts (ValidAt shapes fire start .done) := by
  rintro ⟨before, rule, place, after⟩ ⟨fired, left, right⟩
  obtain rfl := equal_of_converts left
  obtain rfl := equal_of_converts right
  cases rule
  have listed : place ∈ masks 2 := by
    obtain ⟨m, member, same⟩ := List.mem_map.mp fired
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, -⟩ := same
    exact member
  have all : ∀ m ∈ masks 2, (⟨start, .forget, m, .done⟩ : Occurrence Name (List Bool) Term) ∈
      (Cursor.start.resume 1 : Firings).published := by decide +kernel
  exact all place listed

end Bag

end Examples

#print axioms not_exhausts
#print axioms converts_iff
#print axioms erase_valid
#print axioms erase_onto
#print axioms valid_iff_erased
#print axioms fired
#print axioms words
#print axioms Examples.unique
#print axioms Examples.eventually_fired
#print axioms Examples.eventually_word
#print axioms Examples.fired_exhausted
#print axioms Examples.through_erases
#print axioms Examples.words_never_exhausted
#print axioms occurrences
#print axioms Examples.Family.unique
#print axioms Examples.Family.family_irrelevant
#print axioms Examples.Family.family_infinite
#print axioms Examples.Bag.four_witnesses
#print axioms Examples.Bag.bag_exhausted

end Mettapedia.GSLT.Control.ResumableSearch.Conversions
