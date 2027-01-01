module

public import Mettapedia.GSLT.Coordination.InteractionLaws.LiveWordsInStores

/-!
# Waiting for something that is still being computed

In a store there is `(ping (f 4))`, and somebody waits for `(ping 40)`. By the equation of `f` it is the same thing, but
it isn't written there yet. If a transform that waits looks at what is written, it is deaf: it waits for ever for
something that is there. If things are computed where they are, it hears it. But then computing and waiting go on side
by side in one store, and the question is whether they get in each other's way.

They don't, if whoever waits asks only for what is **certain** (`Certain`). There are three answers, not two: the thing
fits, it will never fit, or that can't be said yet. What has been said once has to stay true when the thing is computed
further.

* **It doesn't matter who comes first** (`early_or_late`): if a thing is heard before it has been computed further, or
  after, the two go on to the same store. So nothing has to be finished before somebody may use it, and an endless part
  that nobody asks for is in nobody's way.
* **What is absent for certain stays absent** (`absent_for_certain`), as long as nothing new arrives. That nothing fits
  yet is no absence (`Controls.not_yet_is_not_absent`).
* **The usual patterns ask for what is certain** (`ask_certain`): those of words that aren't defined, with variables. They
  look at a call only to say that the answer has to be waited for. So the pattern itself says how far a thing has to be
  computed. A variable that occurs twice is found twice here, and the two aren't compared. That they have to be equal
  is a further demand, which can make somebody wait longer (`RepeatedPatterns`).
* **Who waits for code races with whoever computes it** (`Controls.code_races`): a pattern that names a defined word fits
  before the call is computed and not afterwards, and then the two orders end differently. Code that is to be looked at
  has to be kept from computing.

This is the ask of concurrent constraint programming (V. A. Saraswat, M. Rinard and P. Panangaden, *Semantic
foundations of concurrent constraint programming*, POPL 1991): it waits until the store says enough, and what the store
has said it doesn't take back.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HalfComputed

open Relation (ReflTransGen)

universe u v w

/-! ## What can be said of a thing that may still change -/

/-- It fits, and this was found in it; it will never fit; or that can't be said yet. -/
inductive Verdict (Found : Type v) where
  | fits (found : Found)
  | never
  | notYet

section Stores

variable {Thing : Type u} {Found : Type v} (computes : Thing → Thing → Prop) (later : Found → Found → Prop)
  (ask : Thing → Verdict Found)

/-- **The question asks only for what is certain**: what has been said stays true when the thing is computed further.
What was found in it may have been computed further, too. -/
structure Certain : Prop where
  fits : ∀ {a b x}, computes a b → ask a = .fits x → ∃ y, ask b = .fits y ∧ later x y
  never : ∀ {a b}, computes a b → ask a = .never → ask b = .never

variable (make : Found → Multiset Thing)

/-- A store in which things are computed where they are, beside a transform that takes each thing that fits, and makes
something with what it has found. -/
inductive Step : Multiset Thing → Multiset Thing → Prop
  | compute {a b : Thing} (rest : Multiset Thing) : computes a b → Step (a ::ₘ rest) (b ::ₘ rest)
  | hear {a : Thing} {x : Found} (rest : Multiset Thing) : ask a = .fits x → Step (a ::ₘ rest) (make x + rest)

variable {computes later ask make}

theorem Step.beside {M N : Multiset Thing} (step : Step computes ask make M N) (more : Multiset Thing) :
    Step computes ask make (more + M) (more + N) := by
  cases step with
  | compute rest further => simpa only [Multiset.add_cons] using Step.compute (more + rest) further
  | @hear a x rest fits =>
      have := Step.hear (computes := computes) (make := make) (more + rest) fits
      rwa [← Multiset.add_cons, add_left_comm] at this

theorem steps_beside {M N : Multiset Thing} (steps : ReflTransGen (Step computes ask make) M N) (more : Multiset Thing) :
    ReflTransGen (Step computes ask make) (more + M) (more + N) := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.beside more)

/-- **It doesn't matter who comes first.** One thing is computed further, one thing is heard, perhaps the same one: the
two stores go on to a common one. -/
theorem early_or_late (certain : Certain computes later ask)
    (made : ∀ {x y}, later x y → ReflTransGen (Step computes ask make) (make x) (make y))
    {rest rest' : Multiset Thing} {a b c : Thing} {x : Found} (same : a ::ₘ rest = c ::ₘ rest') (further : computes a b)
    (fits : ask c = .fits x) :
    ∃ N, ReflTransGen (Step computes ask make) (b ::ₘ rest) N ∧ ReflTransGen (Step computes ask make) (make x + rest') N := by
  rcases Multiset.cons_eq_cons.mp same with ⟨rfl, rfl⟩ | ⟨_, others, rfl, rfl⟩
  · obtain ⟨y, fits', since⟩ := certain.fits further fits
    refine ⟨make y + rest, .single (.hear rest fits'), ?_⟩
    have := steps_beside (made since) rest
    rwa [add_comm rest, add_comm rest] at this
  · refine ⟨make x + (b ::ₘ others), .single ?_, .single ?_⟩
    · rw [Multiset.cons_swap]
      exact .hear _ fits
    · rw [Multiset.add_cons, Multiset.add_cons]
      exact .compute _ further

/-- **What is absent for certain stays absent**: if it is said of each thing that it will never fit, then this is so
after any computing. -/
theorem absent_for_certain (certain : Certain computes later ask) {M N : Multiset Thing}
    (absent : ∀ a ∈ M, ask a = .never) (steps : ReflTransGen (Step computes ask make) M N) : ∀ a ∈ N, ask a = .never := by
  induction steps with
  | refl => exact absent
  | tail _ step ih =>
      cases step with
      | compute rest further =>
          intro b member
          rcases Multiset.mem_cons.mp member with rfl | other
          · exact certain.never further (ih _ (Multiset.mem_cons_self _ _))
          · exact ih b (Multiset.mem_cons_of_mem other)
      | hear rest fits =>
          have := ih _ (Multiset.mem_cons_self _ _)
          rw [fits] at this
          cases this

end Stores

/-! ## The usual patterns -/

section Patterns

open LiveWords.InStores (Atom)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Commutative (Pat)

variable {W : Type w} (defined : W → Bool) (equation : Atom W → Atom W → Prop)

/-- An atom is computed further: a call becomes what an equation says, anywhere in the atom. Only calls of defined words
have equations. -/
inductive Computes : Atom W → Atom W → Prop
  | call {f : W} {l r b : Atom W} : defined f = true → equation (.node f l r) b → Computes (.node f l r) b
  | left {f : W} {l l' r : Atom W} : Computes l l' → Computes (.node f l r) (.node f l' r)
  | right {f : W} {l r r' : Atom W} : Computes r r' → Computes (.node f l r) (.node f l r')

/-- Both parts have to fit; if one never will, neither will the whole. -/
def Verdict.both {A : Type v} : Verdict (List A) → Verdict (List A) → Verdict (List A)
  | .fits x, .fits y => .fits (x ++ y)
  | .never, _ => .never
  | _, .never => .never
  | _, _ => .notYet

variable [DecidableEq W]

/-- **Ask whether an atom fits a pattern**, and what stands for each variable. Where the pattern wants a word and finds a
call, it can't be said yet. -/
def asks : Atom W → Atom W → Verdict (List (ℕ × Atom W))
  | .var n, a => .fits [(n, a)]
  | .leaf c, .leaf d => if c = d then .fits [] else .never
  | .leaf _, .var _ => .never
  | .leaf _, .node g _ _ => if defined g then .notYet else .never
  | .node _ _ _, .leaf _ => .never
  | .node _ _ _, .var _ => .never
  | .node f p q, .node g l r =>
      if defined g then .notYet else if f = g then (asks p l).both (asks q r) else .never

/-- What was found, computed further. -/
def Later : List (ℕ × Atom W) → List (ℕ × Atom W) → Prop :=
  List.Forall₂ fun x y => x.1 = y.1 ∧ ReflTransGen (Computes defined equation) x.2 y.2

variable {defined equation}

omit [DecidableEq W] in
theorem Later.refl (x : List (ℕ × Atom W)) : Later defined equation x x :=
  List.forall₂_same.mpr fun _ _ => ⟨rfl, .refl⟩

theorem both_certain {p q l r l' r' : Atom W}
    (left : (∀ x, asks defined p l = .fits x → ∃ y, asks defined p l' = .fits y ∧ Later defined equation x y) ∧
      (asks defined p l = .never → asks defined p l' = .never))
    (right : (∀ x, asks defined q r = .fits x → ∃ y, asks defined q r' = .fits y ∧ Later defined equation x y) ∧
      (asks defined q r = .never → asks defined q r' = .never)) :
    (∀ x, (asks defined p l).both (asks defined q r) = .fits x →
      ∃ y, (asks defined p l').both (asks defined q r') = .fits y ∧ Later defined equation x y) ∧
      ((asks defined p l).both (asks defined q r) = .never → (asks defined p l').both (asks defined q r') = .never) := by
  constructor
  · intro z both
    cases first : asks defined p l with
    | never => rw [first] at both; cases both
    | notYet => rw [first] at both; cases second : asks defined q r <;> rw [second] at both <;> cases both
    | fits x =>
        cases second : asks defined q r with
        | never => rw [first, second] at both; cases both
        | notYet => rw [first, second] at both; cases both
        | fits y =>
            rw [first, second] at both
            obtain rfl : x ++ y = z := by injection both
            obtain ⟨x', fits, since⟩ := left.1 x first
            obtain ⟨y', fits', since'⟩ := right.1 y second
            exact ⟨x' ++ y', by rw [fits, fits']; rfl, List.rel_append since since'⟩
  · intro both
    cases first : asks defined p l with
    | never => rw [left.2 first]; rfl
    | notYet =>
        cases second : asks defined q r with
        | never => rw [right.2 second]; cases asks defined p l' <;> rfl
        | notYet => rw [first, second] at both; cases both
        | fits y => rw [first, second] at both; cases both
    | fits x =>
        cases second : asks defined q r with
        | never => rw [right.2 second]; cases asks defined p l' <;> rfl
        | notYet => rw [first, second] at both; cases both
        | fits y => rw [first, second] at both; cases both

/-- **The usual patterns ask only for what is certain**, whatever the equations are. -/
theorem ask_certain (p : Atom W) : Certain (Computes defined equation) (Later defined equation) (asks defined p) := by
  have key : ∀ (p : Atom W) {a b : Atom W}, Computes defined equation a b →
      (∀ x, asks defined p a = .fits x → ∃ y, asks defined p b = .fits y ∧ Later defined equation x y) ∧
        (asks defined p a = .never → asks defined p b = .never) := by
    intro p
    induction p with
    | var n =>
        intro a b further
        refine ⟨fun x fits => ?_, fun never => by cases never⟩
        obtain rfl : [(n, a)] = x := by injection fits
        exact ⟨[(n, b)], rfl, .cons ⟨rfl, .single further⟩ .nil⟩
    | leaf c =>
        intro a b further
        cases further with
        | call isDefined _ => simp [asks, isDefined]
        | @left f _ _ _ _ => cases is : defined f <;> simp [asks, is]
        | @right f _ _ _ _ => cases is : defined f <;> simp [asks, is]
    | node f p q ihp ihq =>
        intro a b further
        have still : ∀ (q : Atom W) (a : Atom W),
            (∀ x, asks defined q a = .fits x → ∃ y, asks defined q a = .fits y ∧ Later defined equation x y) ∧
              (asks defined q a = .never → asks defined q a = .never) :=
          fun q a => ⟨fun x fits => ⟨x, fits, Later.refl x⟩, id⟩
        cases further with
        | call isDefined _ => simp [asks, isDefined]
        | @left g l l' r inside =>
            cases is : defined g
            · by_cases same : f = g
              · simpa [asks, is, same] using both_certain (ihp inside) (still q r)
              · simp [asks, is, same]
            · simp [asks, is]
        | @right g l r r' inside =>
            cases is : defined g
            · by_cases same : f = g
              · simpa [asks, is, same] using both_certain (still p l) (ihq inside)
              · simp [asks, is, same]
            · simp [asks, is]
  exact ⟨fun further fits => (key p further).1 _ fits, fun further never => (key p further).2 never⟩

end Patterns

/-! ## Controls -/

namespace Controls

open LiveWords.InStores (Atom)

/-- The word `0` is `ping`, `1` is `f`, and the other words are numbers. The call `(f 4 4)` gives `40`. -/
def equation (a b : Atom ℕ) : Prop := a = .node 1 (.leaf 4) (.leaf 4) ∧ b = .leaf 40

abbrev computes : Atom ℕ → Atom ℕ → Prop := Computes (fun a => a = 1) equation

/-- `(ping (f 4 4) 9)`, and what it is when it has been computed. -/
abbrev before : Atom ℕ := .node 0 (.node 1 (.leaf 4) (.leaf 4)) (.leaf 9)
abbrev after : Atom ℕ := .node 0 (.leaf 40) (.leaf 9)

theorem before_after : computes before after := .left (.call (by decide) ⟨rfl, rfl⟩)

/-- **That nothing fits yet is no absence**: of `(ping (f 4 4) 9)` it can't be said yet whether it is `(ping 40 $0)`, and
when it has been computed it is. -/
theorem not_yet_is_not_absent :
    asks (fun a => a = 1) (.node 0 (.leaf 40) (.var 0)) before = .notYet ∧
      asks (fun a => a = 1) (.node 0 (.leaf 40) (.var 0)) after = .fits [(0, .leaf 9)] := ⟨rfl, rfl⟩

/-- Somebody who looks at what is written, and waits for a `ping` with a call of `f`. -/
def looksAtCode : Atom ℕ → Verdict Unit
  | .node 0 (.node 1 _ _) _ => .fits ()
  | _ => .never

/-- **Who waits for code races with whoever computes it.** Computed first, `(ping (f 4 4) 9)` is never heard; heard
first, there is an answer. The two don't come together again. -/
theorem code_races : ¬ Certain computes (fun _ _ => True) looksAtCode ∧
    let step := Step computes looksAtCode fun _ => {.leaf 7}
    step {before} {after} ∧ step {before} {.leaf 7} ∧
      ¬ ∃ N, ReflTransGen step {after} N ∧ ReflTransGen step {.leaf 7} N := by
  have stuck : ∀ {a : Atom ℕ}, looksAtCode a = .never → (∀ b, ¬ computes a b) → ∀ {N},
      ReflTransGen (Step computes looksAtCode fun _ => {.leaf 7}) {a} N → N = {a} := by
    intro a unheard done N steps
    induction steps with
    | refl => rfl
    | tail _ step ih =>
        subst ih
        generalize start : ({a} : Multiset (Atom ℕ)) = M at step
        cases step with
        | @compute c d rest further =>
            obtain ⟨rfl, _⟩ := Multiset.singleton_eq_cons_iff _ |>.mp start
            exact (done _ further).elim
        | @hear c x rest fits =>
            obtain ⟨rfl, _⟩ := Multiset.singleton_eq_cons_iff _ |>.mp start
            rw [unheard] at fits
            cases fits
  have noLeaf : ∀ (n : ℕ) (b : Atom ℕ), ¬ computes (.leaf n) b := fun n b further => by cases further
  have noAfter : ∀ b, ¬ computes after b := fun b further => by
    cases further with
    | call isDefined _ => simp at isDefined
    | left inside => exact noLeaf _ _ inside
    | right inside => exact noLeaf _ _ inside
  refine ⟨fun certain => ?_, .compute 0 before_after, .hear (x := ()) 0 rfl, ?_⟩
  · obtain ⟨_, fits, _⟩ := certain.fits before_after (x := ()) rfl
    cases fits
  · rintro ⟨N, first, second⟩
    have one := stuck rfl noAfter first
    have two := stuck rfl (noLeaf 7) second
    have := Multiset.singleton_inj.mp (one.symm.trans two)
    cases this

end Controls

#print axioms early_or_late
#print axioms absent_for_certain
#print axioms ask_certain
#print axioms Controls.not_yet_is_not_absent
#print axioms Controls.code_races

end Mettapedia.GSLT.Coordination.InteractionLaws.HalfComputed
