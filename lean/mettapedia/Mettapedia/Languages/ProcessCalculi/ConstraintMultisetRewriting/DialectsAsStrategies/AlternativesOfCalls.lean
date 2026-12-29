module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PartsOfLanguages
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.WhatWaits
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.MeaningOfStores

/-!
# Who can see that a call was evaluated

`CallsAsFunctions` and `MeaningOfStores` prove that a call may be replaced by what an evaluation has
found: the answers of the query are the same, in the same order and number, and so is the end. This
module is about everybody who looks at something else.

## The difference

The search that makes the call itself may leave alternatives of it waiting. The evaluation has seen
that all of them fail, and leaves none. So there is a time at which something waits in the one
search, and nothing in the other. **What waits at a given moment is not preserved.**

A cleanup sees this. `call_cleanup(p(X), C)` runs `C` at once if `p(X)` has left nothing, and
otherwise only when the rest has failed or has been cut away. So what the goals after it show and
what `C` shows may come in another order. A prompt sees it when it offers to look for more answers.

## Who sees it, and until when

* **After a commitment to a scope that holds the call, nobody sees any difference**, whatever he
  looks at: `Evaluates.nobody_can_tell`. Such a commitment is made by the cut of a clause in whose
  body the call is, by `->` after a condition with the call in it, by `\+` and by `once`; not by
  `*->`.
* Whoever asks about a scope that was opened after the call sees no difference at any time:
  `Evaluates.same_in_later_scopes`.
* If the call has no answer, there is no difference at all: `Evaluates.leaves_nothing`.

## One alternative is enough

The evaluation knows whether the search leaves anything: this is its mark (`Evaluates.mark_exact`).
**If the mark is set, let one alternative wait that fails at once. Then nobody can tell the
difference by asking whether anything waits** (`Evaluates.among_others`). This is proved for searches
with any other goals besides those of Prolog: goals that show something, that change the program, that
catch errors, that ask and act on the answer. They have to use scopes as names only, and to see only
the values of terms. In particular a program may change in the middle of a search, and not only
between two answers of a query.

Which alternatives a search makes depends on how closely it looks at a clause beforehand. Prolog does
not say how closely. `solveLooking` is the search that makes an alternative for each clause that may
match as far as it has looked (`Look`). **The mark is exact if the evaluation tries just the clauses
that the look lets through** (`does_looking`). It is then set if such a clause comes after the one
that has returned, whatever it is that makes this clause fail.

## What is proved besides

* `Evaluates.comes_back`: the search comes back from a call that was evaluated, in some steps that
  show nothing, with the values that were found, and what it leaves waiting lies at the node of the
  call or below it, and beside the node at which it goes on.
* `Evaluates.first_among_others`, `Evaluates.failure_among_others`: the same among any other goals,
  for a call of which only the first answer counts, and for a call without an answer.

## What is not covered

How many alternatives wait, and how many steps are made. Goals that see more of a term than its
value, such as the age of a variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation
open Search.Commitment

/-! ## In Prolog's search -/

section InPlace

variable {Term Store Rel Op ε Ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {D : Set Ω}
  {world : X.Valuation → Ω} {query : List Term} {W : World L Store Rel Op ε (Text L Rel Op)}
  {tries : ClausesTried Rel Ω V} {rules : List (Rule L (Text L Rel Op))} {found : List Store}
  {c b : Bool} {m n : ℕ} {d : Demand} {rel : Rel} {as : Pattern Ω V.Value} {out : List (Ω → V.Value)}
  {σ σ' : Store} {args : List Term} {u : List ℕ} {K : List (Pending (Atom Rel Op Term) (List ℕ))}
  {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε}

variable (u) in
/-- **The search comes back from the call, too.** After `m'` steps that show nothing it goes on with
what comes after the call, at a node `w`, in a store `σ₁` with the values that were found. What the
call has left waiting is `left`, at the node of the call or below it. This is so whatever comes after
the call and whatever else waits. -/
theorem Evaluates.comes_back (steady : Steady W found) (sifts : Sifts V D tries W found)
    (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses d rules as (some out)))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as) :
    ∃ m' w σ₁, ∃ left : Waiting (Branch (Atom Rel Op Term) Store) Store,
      Returned V world σ args out σ₁ ∧ Beside u w left ∧
        ∀ (K : List (Pending (Atom Rel Op Term) (List ℕ)))
          (rest : Waiting (Branch (Atom Rel Op Term) Store) Store) (raised : Option ε),
          (∀ e ∈ rest, ¬ u <+: e.1) →
            (treeMachine (prologRules L S W)).run m'
              ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ =
                some ⟨found, (w, .inr ⟨K, σ₁⟩) :: (left.map (continuedBy K) ++ rest), raised⟩ := by
  obtain ⟨w, σ₁, left, gone, come⟩ := eval.comes (does_prolog steady sifts) tried known called u
  obtain ⟨m', -, steps⟩ := come.steps
  have beside := come.beside
  rw [Bool.cond_self, List.append_nil] at steps
  rw [List.append_nil] at beside
  refine ⟨m', w, σ₁, left, come.holds, beside, fun K rest raised outside => ?_⟩
  have ran := (Goes.search steps).run K outside raised
  rw [searchGoals_rules] at ran
  exact ran

/-- **A call without an answer leaves nothing**, and the search is then in the very state in which it
goes on after the evaluation. -/
theorem Evaluates.leaves_nothing (steady : Steady W found)
    (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses d rules as none))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1) :
    ∃ m', (treeMachine (prologRules L S W)).run m'
      ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ =
        some ⟨found, rest, raised⟩ := by
  obtain ⟨m', -, steps⟩ := eval.comes (does_prolog steady sifts) tried known called u
  have ran := (Goes.search steps).run K outside raised
  rw [searchGoals_rules] at ran
  exact ⟨m', ran⟩

/-- **After a commitment to a scope that holds the call, nobody can tell whether the call was
evaluated**, whatever he looks at.

The search makes the call itself, and comes back after `m'` steps to the node `w`, with the values
that were found. Let then `i + 1` steps be made on what comes after the call, before anything else
that waits has its turn, and let the last of them commit to a scope `s` in which the call was made.
From this moment on (`j`) the two searches look alike (`LookAlike`): the one that has made the call,
and the one that has gone on in its place from the store `σ'` with the results. They have the same
answers; the same branches wait, in the same order, with the same goals about terms of the same
values; and each scope covers the same of them. -/
theorem Evaluates.nobody_can_tell (sees : SeesValues V query W) (steady : Steady W found)
    (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses d rules as (some out)))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (orderly : Orderly V query ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩)
    (returned : Returned V world σ args out σ') :
    ∃ m' w σ₁, Returned V world σ args out σ₁ ∧ u <+: w ∧
      ∀ {i : ℕ} {l : Divided (List ℕ) Store (Branch (Atom Rel Op Term) Store (List ℕ)) ε}
        {t s : List ℕ} {b b' : Branch (Atom Rel Op Term) Store (List ℕ)}
        {waits : Waiting (Branch (Atom Rel Op Term) Store) Store},
        (aboveMachine addresses (prologRules L S W)).run i
            ⟨found, [(w, .inr ⟨K, σ₁⟩)], rest, raised⟩ = some l →
          l.above = (t, .inr b) :: waits →
            prologRules L S W l.found (List ℕ) b = .commit s b' → s <+: u →
              ∀ {j : ℕ} {x : PrologState Term Store Rel Op ε},
                (treeMachine (prologRules L S W)).run (m' + (i + 1 + j))
                    ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ = some x →
                  ∃ y, (treeMachine (prologRules L S W)).run (i + 1 + j)
                      ⟨found, (u, .inr ⟨K, σ'⟩) :: rest, raised⟩ = some y ∧
                    LookAlike V query x y := by
  obtain ⟨m', w, σ₁, left, returned₁, beside, runs⟩ :=
    eval.comes_back u steady sifts tried known called
  refine ⟨m', w, σ₁, returned₁, beside.above, fun {i l t s b b' waits} ran first commits holds {j x}
    later => ?_⟩
  have back := runs K rest raised (apart_cons.mp orderly.apart).1
  obtain ⟨y₁, ran₁, ran₂⟩ := same_after_commitment (extra := left.map (continuedBy K))
    (extra' := []) ran first commits fun e member => by
      rw [List.append_nil] at member
      obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
      exact decide_eq_true (holds.trans (beside.inside e' there))
  have whole := Machine.run_trans back ran₁
  rw [show m' + (i + 1 + j) = m' + (i + 1) + j by omega] at later
  obtain ⟨y₂, before, after⟩ := Machine.run_split later
  obtain rfl := Option.some.inj (before.symm.trans whole)
  have direct : (treeMachine (prologRules L S W)).run (i + 1 + j)
      ⟨found, (w, .inr ⟨K, σ₁⟩) :: rest, raised⟩ = some x := Machine.run_trans ran₂ after
  have here := orderly.later returned.good returned.keeps
  have there := orderly.later returned₁.good returned₁.keeps
  have known' := (orderly.inOrder u _ (List.mem_cons_self ..)).later called.good
    fun _ known => known
  have look := (same_store_alike returned returned₁ known' here).lookAlike sees
  rw [LookAlike, ← view_below there.apart beside.above found raised] at look
  exact (prologRules_paired sees).run (fun _ => control_natural _) (fun _ => control_natural _)
    (there.apart.below beside.above fun _ mentioned => mentioned) here.apart look direct

/-- **Whoever asks about a scope that was opened after the call sees no difference**, at no time: as
long as anything is left of what comes after the call, the search that has made the call and the
same search without what the call has left waiting have shown the same, and give the same answer to
the question whether anything waits in such a scope. -/
theorem Evaluates.same_in_later_scopes (steady : Steady W found)
    (sifts : Sifts V D tries W found) (tried : tries rel as rules)
    (eval : Evaluates V D (W.errors found) tries c m n b (.clauses d rules as (some out)))
    (known : (W.errors found).unknown rel = none) (called : Called V D world σ args as)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1) :
    ∃ m' w σ₁, Returned V world σ args out σ₁ ∧ u <+: w ∧
      ∀ {i : ℕ} {l : Divided (List ℕ) Store (Branch (Atom Rel Op Term) Store (List ℕ)) ε},
        (aboveMachine addresses (prologRules L S W)).run i
            ⟨found, [(w, .inr ⟨K, σ₁⟩)], rest, raised⟩ = some l → l.above ≠ [] →
          ∃ x y, (treeMachine (prologRules L S W)).run (m' + i)
              ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ = some x ∧
            (treeMachine (prologRules L S W)).run i
              ⟨found, (w, .inr ⟨K, σ₁⟩) :: rest, raised⟩ = some y ∧
            x.found = y.found ∧ x.raised = y.raised ∧
              ∀ s, w <+: s → x.waitsIn addresses s = y.waitsIn addresses s := by
  obtain ⟨m', w, σ₁, left, returned₁, beside, runs⟩ :=
    eval.comes_back u steady sifts tried known called
  refine ⟨m', w, σ₁, returned₁, beside.above, fun {i l} ran something => ?_⟩
  obtain ⟨x, y, ranX, ranY, sameFound, sameRaised, same⟩ :=
    waits_exactly ran something (left.map (continuedBy K))
  refine ⟨x, y, Machine.run_trans (runs K rest raised outside) ranX, ranY, sameFound, sameRaised,
    fun s later => (same s).trans ?_⟩
  have none_ : ((left.map (continuedBy K)).any fun e =>
      stays addresses (prologRules L S W) i ⟨found, [(w, .inr ⟨K, σ₁⟩)], rest, raised⟩ e.1 &&
        addresses.covers s e.1) = false := by
    refine List.any_eq_false.mpr fun e member => ?_
    obtain ⟨e', there, rfl⟩ := List.mem_map.mp member
    have apart : ¬ s <+: e'.1 := fun inside => (beside.apart e' there).1 (later.trans inside)
    simp [addresses, continuedBy, apart]
  rw [none_, Bool.or_false]

end InPlace

/-! ## A search that looks at the clauses first -/

section Looking

variable {Term Store Rel Op ε Ω : Type} [DecidableEq Rel] {L : TemplateLanguage Term}
  (S : StoreAlgebra Term Store Op)

/-- **How closely a search looks at a clause before it makes an alternative for it.** `look rel args σ
rule` is true if the call may match the clause, as far as the search has looked: at the first
argument, at the forms of all arguments, or at tests with which the body begins. -/
abbrev Look (L : TemplateLanguage Term) (Store Rel Op : Type) : Type :=
  Rel → List Term → Store → Rule L (Text L Rel Op) → Bool

/-- What the search does with a clause when its turn comes: it enters it, or fails. -/
def tryClause (args : List Term) (σ : Store) (rule : Rule L (Text L Rel Op)) :
    Body (Atom Rel Op Term) × Store :=
  match enterOne S args σ rule with
  | some a => entering a
  | none => (.fail .nil, σ)

/-- **What an atomic goal does in a search that looks at the clauses first.** A call makes an
alternative for each clause that may match as far as one has looked. All other goals do what they do
in `solve`. -/
def solveLooking (P : Program L Rel (Text L Rel Op)) (R : Errors Term Store Rel Op ε)
    (look : Look L Store Rel Op) : Atomic (Atom Rel Op Term) Store ε
  | .call rel args, σ =>
      match R.unknown rel with
      | some e => .error e
      | none => .ok (((rulesOf P rel).filter (look rel args σ)).map (tryClause S args σ))
  | .op goal, σ => (perform S R goal σ).bodies

variable {S}

omit [DecidableEq Rel] in
/-- Each of the clauses leads to a branch. -/
theorem tried_all (args : List Term) (σ : Store) (rules : List (Rule L (Text L Rel Op))) :
    Tried S args σ rules (rules.map (tryClause S args σ)) := by
  induction rules with
  | nil => exact .nil
  | cons rule rules ih =>
      rw [List.map_cons]
      cases enters : enterOne S args σ rule with
      | none =>
          rw [show tryClause S args σ rule = (.fail .nil, σ) by simp only [tryClause, enters]]
          exact .fails enters ih
      | some a =>
          rw [show tryClause S args σ rule = entering a by simp only [tryClause, enters]]
          exact .enters enters ih

omit [DecidableEq Rel] in
/-- The clauses that a look lets through lead to branches. The others lead to nothing, and would not
be entered. -/
theorem tried_some {args : List Term} {σ : Store} {keeps : Rule L (Text L Rel Op) → Bool}
    {rules : List (Rule L (Text L Rel Op))}
    (sound : ∀ rule ∈ rules, keeps rule = false → enterOne S args σ rule = none) :
    Tried S args σ rules ((rules.filter keeps).map (tryClause S args σ)) := by
  induction rules with
  | nil => exact .nil
  | cons rule rules ih =>
      have later := ih fun other member => sound other (List.mem_cons_of_mem _ member)
      cases kept : keeps rule with
      | false =>
          rw [List.filter_cons_of_neg (by simp only [kept, Bool.false_eq_true, not_false_eq_true])]
          exact .nothing (sound rule (List.mem_cons_self ..) kept) later
      | true =>
          rw [List.filter_cons_of_pos kept, List.map_cons]
          cases enters : enterOne S args σ rule with
          | none =>
              rw [show tryClause S args σ rule = (.fail .nil, σ) by simp only [tryClause, enters]]
              exact .fails enters later
          | some a =>
              rw [show tryClause S args σ rule = entering a by simp only [tryClause, enters]]
              exact .enters enters later

variable {X : ExactStore S} {V : TermValues L X} {D : Set Ω} {world : X.Valuation → Ω}
  {tries : ClausesTried Rel Ω V} {ι : Type*} {programs : ι → Program L Rel (Text L Rel Op)}
  {errors : ι → Errors Term Store Rel Op ε} {looks : ι → Look L Store Rel Op} {i₀ : ι}

variable (V D world tries programs errors looks i₀) in
/-- **The evaluation tries the clauses that the look lets through.**

* `now`: for a call at present, just those.
* `lasting`: a procedure that is inspected in a refutation exists and has the same clauses at every
  moment, and the look leaves out none that the call would enter. -/
structure Looked : Prop where
  now : ∀ {rel : Rel} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))}
    {args : List Term} {σ : Store}, tries.now rel as rules → Called V D world σ args as →
      (rulesOf (programs i₀) rel).filter (looks i₀ rel args σ) = rules
  lasting : ∀ i {rel : Rel} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))}
    {args : List Term} {σ : Store}, tries.lasting rel as rules → (errors i₀).unknown rel = none →
      Bounded V D world σ args as → (errors i).unknown rel = none ∧
        rulesOf (programs i) rel = rules ∧
          ∀ rule ∈ rules, looks i rel args σ rule = false → enterOne S args σ rule = none

/-- **If the evaluation tries just the clauses that the look lets through, it is precise.** The
programs, the errors that calls raise, and even the look may change from one moment to the next; only
the errors of primitives and tests have to stay, and the procedures that are inspected in
refutations. -/
theorem does_looking
    (steady : ∀ i, (errors i).prim = (errors i₀).prim ∧ (errors i).test = (errors i₀).test)
    (looked : Looked V D world tries programs errors looks i₀) :
    Does V D world (errors i₀) tries (fun i => solveLooking S (programs i) (errors i) (looks i)) i₀
      True where
  op i goal σ := by
    simp only [solveLooking, perform_congr (steady i).1 (steady i).2 goal σ]
  call known tried called := by
    refine ⟨_, ?_, tried_all _ _ _, fun _ => List.length_map _⟩
    simp only [solveLooking, known, looked.now tried called]
  lasting i rel as rules args σ known tried bounded := by
    obtain ⟨knownThen, same, sound⟩ := looked.lasting i tried known bounded
    refine ⟨_, ?_, tried_some sound⟩
    simp only [solveLooking, knownThen, same]

end Looking

/-! ## The mark -/

section Mark

variable {Term Store Rel Op ε Ω : Type} {ι : Type*} {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {D : Set Ω}
  {world : X.Valuation → Ω} {R : Errors Term Store Rel Op ε} {tries : ClausesTried Rel Ω V}
  {moments : ι → Atomic (Atom Rel Op Term) Store ε} {i₀ : ι} {precise : Prop} {c b : Bool} {m n : ℕ}
  {rel : Rel} {as : Pattern Ω V.Value} {rules : List (Rule L (Text L Rel Op))}
  {out : List (Ω → V.Value)} {args : List Term} {σ : Store}

/-- **The mark says whether anything waits.** An evaluation has found the only answer of a call. The
search comes back from the call after at least `n + 1` steps of its own, and has left the branches
`left` waiting. Nothing comes of them whenever their turn comes. If the mark is not set, there are
none. If it is set, and the evaluation is precise, there are some. -/
theorem Evaluates.mark_exact (does : Does V D world R tries moments i₀ precise)
    (tried : tries rel as rules)
    (eval : Evaluates V D R tries c m n b (.clauses .only rules as (some out)))
    (known : R.unknown rel = none) (called : Called V D world σ args as) (u : List ℕ) :
    ∃ k w σ₁ left, n + 1 ≤ k ∧ Returned V world σ args out σ₁ ∧ Beside u w left ∧
      Goes (moments i₀) u k [(u, .inr ⟨[.atom (.call rel args)], σ⟩)]
          ((w, .inr ⟨[], σ₁⟩) :: left) ∧
        Whenever (fun i => moment (moments i)) u left [] ∧ (left ≠ [] → b = true) ∧
          (precise → b = true → left ≠ []) := by
  obtain ⟨w, σ₁, left, gone, come⟩ := eval.comes does tried known called u
  obtain ⟨k, enough, steps⟩ := come.steps
  have beside := come.beside
  have nothing := come.later rfl
  rw [Bool.cond_self, List.append_nil] at steps nothing
  rw [List.append_nil] at beside
  exact ⟨k, w, σ₁, left, enough, come.holds, beside, steps, nothing, come.seen rfl,
    fun sharp => come.truly rfl sharp⟩

end Mark

/-! ## Among any other goals -/

/-- A goal that fails raises no error. -/
theorem fail_is_calm {A σ ε : Type} (does : Atomic A σ ε) (S : Type) (τ : σ) (e : ε) :
    (moment does).act [] S .fail τ ≠ .raise e := by
  intro raises
  replace raises : (.split [] : Move (Branch A σ) σ ε S) = .raise e := raises
  cases raises

/-- Nor does a commitment. -/
theorem commit_is_calm {A σ ε : Type} (does : Atomic A σ ε) (S : Type) (s : S) (τ : σ) (e : ε) :
    (moment does).act [] S (.commit s) τ ≠ .raise e := by
  intro raises
  replace raises : (.commit s ⟨[], τ⟩ : Move (Branch A σ) σ ε S) = .raise e := raises
  cases raises

section Others

variable {Term Store Rel Op ε Ω ω ω' : Type} {L : TemplateLanguage Term}
  {S : StoreAlgebra Term Store Op} {X : ExactStore S} {V : TermValues L X} {D : Set Ω}
  {world : X.Valuation → Ω} {R : Errors Term Store Rel Op ε} {tries : ClausesTried Rel Ω V}
  {precise : Prop} {c b : Bool} {m n : ℕ} {rel : Rel} {as : Pattern Ω V.Value}
  {rules : List (Rule L (Text L Rel Op))} {out : List (Ω → V.Value)} {args : List Term}
  {σ σ' : Store} {G : Type → Type} [Scoped G] {all : GoalLanguage G Store ω ε}
  {asks : GoalQuestions G} {goal : Reading (Pending (Atom Rel Op Term)) G} {shows : Store → ω}
  {found : List ω} {moments : {found' // found <+: found'} → Atomic (Atom Rel Op Term) Store ε}
  {I : Type*} [Preorder I] {A : ω → ω → Prop} {Stores : I → Store → Store → Prop}
  {Goals : I → ∀ S : Type, G S → G S → Prop} {look : ω → ω'} {u : List ℕ} {K : List (G (List ℕ))}
  {rest : Waiting (Agenda G Store) ω}

/-- **A call among any other goals may be evaluated for its only answer, and nobody can tell.**

`all` is a language in which Prolog's goals are read by `goal`. After `found` has been shown they do
there what `moments` say. What the other goals do is left open. They may show something, change the
program, catch errors, commit to scopes, and ask whether anything waits (`asks`). Assumed is that
scopes are only names to them (`natural`), and that no goal sees a difference between stores that say
the same (`rel`, `questions`, `alike`).

If the evaluation has found the only answer of a call, the search may go on after the call in a store
`σ'` with the results. If the mark `b` is set, one alternative that fails waits beside it; if not,
none. Then the search shows the same in the same order and number, and has the same end, whatever is
asked on the way, and at least `n + 1` steps are saved. -/
theorem Evaluates.among_others (natural : all.Natural) (rel_ : all.Related A Stores Goals all)
    (questions : asks.Related Stores Goals) (agree : ∀ o o', A o o' → look o = look o')
    (same : ∀ o, A o o) (part : ∀ later, (moment (moments later)).Part all asks goal shows later)
    (does : Does V D world R tries moments ⟨found, List.prefix_rfl⟩ precise) (sharp : precise)
    (tried : tries rel as rules)
    (eval : Evaluates V D R tries c m n b (.clauses .only rules as (some out)))
    (known : R.unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨goal.read (.atom (.call rel args)) :: K, σ⟩) :: rest))
    (alike : ∀ σ₁, Returned V world σ args out σ₁ →
      ∃ i, Stores i σ' σ₁ ∧ ∀ a ∈ K, Goals i (List ℕ) a a)
    (others : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related Stores Goals (List ℕ) b b)
    (orderly : Agenda.Related Stores Goals (List ℕ) ⟨goal.read .fail :: K, σ⟩
      ⟨goal.read .fail :: K, σ⟩) (raised : Option ε) :
    ((askingTree (asks.agenda Store) all.rules).watch (shownAs look)).Saves (n + 1)
      ⟨found, (u, .inr ⟨goal.read (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩
      ⟨found, answerWith u b ⟨K, σ'⟩ ⟨goal.read .fail :: K, σ⟩ ++ rest, raised⟩ := by
  obtain ⟨k, w, σ₁, left, enough, returned, beside, steps, nothing, seen, truly⟩ :=
    eval.mark_exact does tried known called u
  refine (answer_among_others natural rel_ questions agree same part steps beside nothing
    ⟨truly sharp, seen⟩ apart (alike σ₁ returned) others (fun found' later => ?_) ?_ ?_ orderly
      raised).fewer enough
  · change all.andThen K (all.act found' (List ℕ) (goal.read .fail) σ) = _
    rw [(part ⟨found', later⟩).act _ _ _ (fail_is_calm _ _ _)]
    rfl
  · simp only [GoalQuestions.agenda, (part ⟨found, List.prefix_rfl⟩).silent, Option.map_none]
  · rintro s ⟨a, member, named⟩
    rcases List.mem_cons.mp member with rfl | member
    · have none_ : (none : Option (List ℕ)) = some s := goal.mentions named
      cases none_
    · exact ⟨a, member, named⟩

/-- **A call without an answer among any other goals.** The search comes to the very state in which it
is without the call and its branch. -/
theorem Evaluates.failure_among_others {d : Demand}
    (part : (moment (moments ⟨found, List.prefix_rfl⟩)).Part all asks goal shows found)
    (does : Does V D world R tries moments ⟨found, List.prefix_rfl⟩ precise)
    (tried : tries rel as rules) (eval : Evaluates V D R tries c m n b (.clauses d rules as none))
    (known : R.unknown rel = none) (called : Called V D world σ args as)
    (outside : ∀ e ∈ rest, ¬ u <+: e.1) (raised : Option ε) :
    ∃ k, n + 1 ≤ k ∧ (askingTree (asks.agenda Store) all.rules).run k
      ⟨found, (u, .inr ⟨goal.read (.atom (.call rel args)) :: K, σ⟩) :: rest, raised⟩ =
        some ⟨found, rest, raised⟩ := by
  obtain ⟨k, enough, steps⟩ := eval.comes does tried known called u
  exact ⟨k, enough, nothing_among_others part steps outside raised⟩

/-- **A call among any other goals of which only the first answer counts**: a commitment to a scope
that holds the call comes next. It takes away whatever the call has left, so there is no mark to look
at. The search may go on after the commitment. -/
theorem Evaluates.first_among_others {s : List ℕ} (within : s <+: u) (natural : all.Natural)
    (rel_ : all.Related A Stores Goals all) (questions : asks.Related Stores Goals)
    (agree : ∀ o o', A o o' → look o = look o') (same : ∀ o, A o o)
    (part : (moment (moments ⟨found, List.prefix_rfl⟩)).Part all asks goal shows found)
    (does : Does V D world R tries moments ⟨found, List.prefix_rfl⟩ precise)
    (tried : tries rel as rules)
    (eval : Evaluates V D R tries c m n b (.clauses .first rules as (some out)))
    (known : R.unknown rel = none) (called : Called V D world σ args as)
    (apart : Apart ((u, .inr ⟨goal.read (.atom (.call rel args)) :: goal.read (.commit s) :: K, σ⟩) ::
      rest))
    (alike : ∀ σ₁, Returned V world σ args out σ₁ →
      ∃ i, Stores i σ' σ₁ ∧ ∀ a ∈ K, Goals i (List ℕ) a a)
    (others : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related Stores Goals (List ℕ) b b)
    (raised : Option ε) :
    ((askingTree (asks.agenda Store) all.rules).watch (shownAs look)).Saves (n + 2)
      ⟨found, (u, .inr ⟨goal.read (.atom (.call rel args)) :: goal.read (.commit s) :: K, σ⟩) ::
        rest, raised⟩
      ⟨found, (u, .inr ⟨K, σ'⟩) :: rest.filter (fun e => !addresses.covers s e.1), raised⟩ := by
  obtain ⟨outside, above, restApart⟩ := apart_cons.mp apart
  obtain ⟨w, σ₁, left, gone, come⟩ := eval.comes does tried known called u
  obtain ⟨k, enough, steps⟩ := come.steps
  rw [Bool.cond_self, List.append_nil] at steps
  have ran := steps.asked part (goal.read (.commit s) :: K) outside raised
  have cut : ((left.map (readIn Store goal shows)).map (continuedBy (goal.read (.commit s) :: K)) ++
      rest).filter (fun e => !addresses.covers s e.1) =
        rest.filter fun e => !addresses.covers s e.1 := by
    rw [List.filter_append, filter_inside, List.nil_append]
    intro e member
    obtain ⟨e₁, there₁, rfl⟩ := List.mem_map.mp member
    obtain ⟨e₂, there₂, rfl⟩ := List.mem_map.mp there₁
    exact within.trans (come.inside e₂ there₂)
  have one : (askingTree (asks.agenda Store) all.rules).next
      ⟨found, (w, .inr ⟨goal.read (.commit s) :: K, σ₁⟩) ::
        ((left.map (readIn Store goal shows)).map (continuedBy (goal.read (.commit s) :: K)) ++
          rest), raised⟩ =
      some ⟨found, (w, .inr ⟨K, σ₁⟩) :: rest.filter (fun e => !addresses.covers s e.1),
        raised⟩ := by
    have move : all.rules found (List ℕ) ⟨goal.read (.commit s) :: K, σ₁⟩ =
        .commit s ⟨K, σ₁⟩ := by
      change all.andThen K (all.act found (List ℕ) (goal.read (.commit s)) σ₁) = _
      rw [part.act _ _ _ (commit_is_calm _ _ _ _)]
      rfl
    rw [asking_move (by simp only [GoalQuestions.agenda, part.silent, Option.map_none]), ← cut]
    simp only [progressMachine, step, move]
    rfl
  have whole := Machine.run_trans ran ((Machine.run_one ..).trans one)
  have kept : Apart ((u, .inr ⟨K, σ'⟩) :: rest.filter fun e => !addresses.covers s e.1) := by
    refine apart_cons.mpr ⟨fun e member => outside e (List.mem_filter.mp member).1, ?_,
      restApart.filter _⟩
    rintro _ ⟨rfl⟩ s' ⟨a, member, named⟩
    exact above _ rfl s' ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member), named⟩
  refine ((Machine.Saves.of_run whole rfl).watch _).trans (.of_goesOnFor
    (written_another_way natural rel_ questions agree same kept come.beside.above (alike σ₁ come.holds)
      (fun v b member => others v b (List.mem_filter.mp member).1) raised)) |>.fewer (by omega)

end Others

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.Evaluates.comes_back
#print axioms ISOProlog.ClausesWithControl.Evaluates.leaves_nothing
#print axioms ISOProlog.ClausesWithControl.Evaluates.nobody_can_tell
#print axioms ISOProlog.ClausesWithControl.Evaluates.same_in_later_scopes
#print axioms ISOProlog.ClausesWithControl.does_looking
#print axioms ISOProlog.ClausesWithControl.Evaluates.mark_exact
#print axioms ISOProlog.ClausesWithControl.Evaluates.among_others
#print axioms ISOProlog.ClausesWithControl.Evaluates.failure_among_others
#print axioms ISOProlog.ClausesWithControl.Evaluates.first_among_others

end Axioms
