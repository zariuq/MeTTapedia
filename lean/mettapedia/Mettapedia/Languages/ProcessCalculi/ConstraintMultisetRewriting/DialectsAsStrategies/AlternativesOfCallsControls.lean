module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAsFunctionsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluationsAmongAnyGoals

/-!
# Controls for who can see that a call was evaluated

Prolog's goals among others, on a stack: goals that write a note, goals that are run with a cleanup,
and a note that puts another program in the place of the present one. The cleanup asks whether the stack
is higher than it was when its goal was called, and writes its note at once or later. For each example
the kernel runs the search and the evaluator. The programs and the evaluator are those of
`CallsAsFunctionsControls`.

* `marks`: when the mark is set: by a later clause that fails in its body, and by the right part of a
  disjunction; not after a cut, and not if the search sees from the heads that no other clause
  matches.
* **`cleanup_cannot_tell`**: `call_cleanup(p(X), write(c)), write(r)`, where the second clause of
  `p/1` fails. The search writes `r`, answers, and writes `c`. If `p(X)` is evaluated, and one
  alternative that fails waits in the place of the call, the same is written.
* **`cleanup_can_tell`**: if nothing waits there, `c` is written before `r`. So the alternative cannot
  be left out where somebody may ask.
* `cleanup_at_once`: a call that leaves nothing; there the note is written at once in any case.
* `program_changes`: a clause `q(X, Y) :- p(X), r(q), p(Y)`, where the call of `r/1` writes `q`, and this
  changes the program. Evaluated or not, the first call has its answer from the old program, and the
  second from the new one.

None of this depends on the program or on the query:

* `extras_see_values`, `extras_written`, `extras_nest`: all that `EvaluationsAmongAnyGoals` assumes of
  other goals is true of these.
* **`extras_never_tell`**: take any two programs and any query with these goals. At every moment of the
  run (`extras_in_order`) the evaluator may be asked for the next call. If it finds the only answer, and
  one alternative that fails takes the place of the call if it says so, then the same notes and the same
  answers are shown in the same order.
* **`extras_on_credit`**: the same for any number of calls, whatever the policy is, and in time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl.FunctionControls

open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies (Tm Tp Op)
open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (StoreAlgebra unifyAll)
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.GSLT.LanguageDef.PartlyKnownTerms
open Mettapedia.Machines.CreditSimulation (Machine GoesOnFor WithAccount)
open Mettapedia.Machines.CreditSimulation.Examples (careful)
open Mettapedia.Logic.LP hiding Atom
open Search.Commitment

/-! ## The mark -/

/-- `q(X) :- ( X = 1 ; X = 2, fail ).  r(X) :- ( X = 1 ; X = 2, fail ), !.` -/
def choices : Clauses :=
  [clause .q 1 [.slot 0] (.disj (same (.slot 0) (.num 1)) (.conj (same (.slot 0) (.num 2)) .fail)),
    clause .r 1 [.slot 0]
      (.conj (.disj (same (.slot 0) (.num 1)) (.conj (same (.slot 0) (.num 2)) .fail)) .cut)]

/-- The mark that the evaluator reports with the only answer of a call. `index` gives the clauses that
are tried. -/
def markOf (P : Clauses) (index : ClauseIndex (headTemplates terms) Name Op 0) (rel : Name)
    (places : List (Option (Tp 0))) : Option Bool :=
  (index.now rel (places.map (Option.map ofTree))).bind fun rules =>
    match (evaluator (termInsight arithmetic (unknown P []) 0) .careful index 20).clauses true .only
        rules (places.map (Option.map ofTree)) with
    | .found _ _ (waits, some _) => some waits
    | _ => none

/-- **When something waits.** The second clause of `dead` matches the call and fails in its body: it
waits. The right part of a disjunction waits, but not after a cut. `append([1], [2], X)` leaves the
second clause waiting when it comes to `append([], [2], T)`, if the search tries every clause; and it
leaves nothing if the search looks at the heads first. -/
theorem marks :
    markOf dead (allOf dead) .p [none] = some true ∧
      markOf choices (allOf choices) .q [none] = some true ∧
      markOf choices (allOf choices) .r [none] = some false ∧
      markOf appends (allOf appends) .append
        [some (cons (.num 1) nil), some (cons (.num 2) nil), none] = some true ∧
      markOf appends (matching appends 100 [] 0) .append
        [some (cons (.num 1) nil), some (cons (.num 2) nil), none] = some false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Goals that write, and goals with a cleanup -/

/-- **Goals besides those of Prolog.** `write` shows a note. `cleanup` runs a goal, and shows its note
when the goal has come to an answer and has left nothing waiting, or when nothing comes of it any
more. `exit` is what a cleanup does when its goal has come to an answer: `inside` is the scope of the
goal, and `whole` holds the branch, too, that waits with the note. (A cut that takes this branch away
writes nothing here.) -/
inductive Extra (S : Type) : Type where
  | write (note : String)
  | cleanup (goal : Body (Atom Name Op (Term terms))) (note : String)
  | exit (inside whole : S) (note : String)

instance : Scoped Extra where
  rename f
    | .write note => .write note
    | .cleanup goal note => .cleanup goal note
    | .exit inside whole note => .exit (f inside) (f whole) note
  Mentions
    | .exit inside whole _, s => s = inside ∨ s = whole
    | _, _ => False
  rename_id a := by cases a <;> rfl
  rename_rename g f a := by cases a <;> rfl
  mentions_rename := by
    rintro S T f a t mentioned
    cases a with
    | write note => exact mentioned.elim
    | cleanup goal note => exact mentioned.elim
    | exit inside whole note =>
        rcases mentioned with rfl | rfl
        · exact ⟨inside, .inl rfl, rfl⟩
        · exact ⟨whole, .inr rfl, rfl⟩
  restrict a P holds := by
    cases a with
    | write note => exact ⟨.write note, rfl⟩
    | cleanup goal note => exact ⟨.cleanup goal note, rfl⟩
    | exit inside whole note =>
        exact ⟨.exit ⟨inside, holds inside (.inl rfl)⟩ ⟨whole, holds whole (.inr rfl)⟩ note, rfl⟩

/-- Prolog's goals and these. -/
abbrev Mixed : Type → Type := EitherForm (Pending (Atom Name Op (Term terms))) Extra

/-- What is shown: notes, and answers. -/
abbrev Shown := String ⊕ (Subst terms × ℕ)

/-- The goals of a body among these goals, with the scope at `s`. -/
def among {S : Type} (goal : Body (Atom Name Op (Term terms))) (s : S) : List (Mixed S) :=
  (goal.goals s).map .inl

theorem among_rename {S T : Type} (g : S → T) (goal : Body (Atom Name Op (Term terms))) (s : S) :
    (among goal s).map (rename g) = among goal (g s) := by
  have both : ∀ l : List (Pending (Atom Name Op (Term terms)) S),
      (l.map .inl : List (Mixed S)).map (rename g) = (l.map (rename g)).map .inl := fun l => by
    induction l with
    | nil => rfl
    | cons p l ih => exact congrArg (List.cons _) ih
  exact (both _).trans (congrArg (List.map Sum.inl) (Body.map_goals g s goal))

/-- **What these goals do.** A cleanup runs its goal while a branch waits that will write the note and
fail. -/
def extraAct (S : Type) (τ : Subst terms × ℕ) :
    Extra S → Move (Agenda Mixed (Subst terms × ℕ)) Shown Err S
  | .write note => .split [.inl (.inl note), .inr ⟨[], τ⟩]
  | .cleanup goal note =>
      .fork ⟨among goal .first ++ [.inr (.exit .first .whole note)], τ⟩
        ⟨[.inr (.write note), .inl .fail], τ⟩
  | .exit _ _ _ => .next ⟨[], τ⟩

/-- **What a cleanup asks**: does anything wait in the scope of its goal? If not, it takes away the
branch that waits with the note, and writes the note now. -/
def extraAsks (S : Type) : Extra S → Option (S × List (Mixed S) × List (Mixed S))
  | .exit inside whole note => some (inside, [], [.inl (.commit whole), .inr (.write note)])
  | _ => none

/-- The note that is written by a call with these arguments: the only one, if it is an atom. -/
def noteOf : List (Term terms) → Option String
  | [.const (.inl note)] => some note
  | _ => none

/-- **A goal of a clause that Prolog alone does not know**: if the program has no procedure `r/1`, a call
of it writes its argument, an atom. All other errors are errors. -/
def extraStands (S : Type) (τ : Subst terms × ℕ) (e : Err) :
    Pending (Atom Name Op (Term terms)) S →
      Move (Agenda Mixed (Subst terms × ℕ)) Shown Err S
  | .atom (.call .r args) =>
      match noteOf (args.map τ.1.applyTerm) with
      | some note => .split [.inl (.inl note), .inr ⟨[], τ⟩]
      | none => .raise e
  | _ => .raise e

/-- Scopes are only names to these goals, so they may stand beside those of any language. -/
def extras : OtherGoals (Pending (Atom Name Op (Term terms))) Extra (Subst terms × ℕ) Shown Err where
  act _ S e τ := extraAct S τ e
  stands _ S p e τ := extraStands S τ e p
  catches _ _ _ := none
  ask := extraAsks
  stands_rename := by
    intro _ S T g p e τ
    cases p with
    | atom a =>
        cases a with
        | op goal => rfl
        | call rel args =>
            cases rel with
            | r =>
                change extraStands T τ e (.atom (.call .r args)) =
                  (extraStands S τ e (.atom (.call .r args))).rename g
                simp only [extraStands]
                cases noteOf (args.map τ.1.applyTerm) <;> rfl
            | _ => rfl
    | _ => rfl
  act_rename := by
    intro _ S T g e τ
    cases e with
    | write note => rfl
    | exit inside whole note => rfl
    | cleanup goal note =>
        simp only [extraAct, Move.rename, rename_agenda, List.map_append, among_rename]
        rfl
  catches_rename _ _ _ := rfl
  ask_rename g e := by cases e <;> rfl

/-- The note that changes the program. -/
def changes : Shown → Bool
  | .inl note => note == "q"
  | .inr _ => false

/-- **A program that the note `q` changes** in the middle of a run, from `P` to `Q`, as goals do that
add and remove clauses. The search tries each clause. -/
def changing (P Q : Clauses) :
    Present (headTemplates terms) (Subst terms × ℕ) Name Op Err Shown where
  program found := if found.any changes then Q else P
  errors found := termErrors arithmetic (unknown (if found.any changes then Q else P) [])
  look _ _ _ _ _ := true

/-- **Prolog's goals among these, on a stack.** -/
abbrev running (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (P Q : Clauses) :
    Machine (Progress ℕ Shown (Agenda Mixed (Subst terms × ℕ) Height) Err)
      (List Shown × Option Err) :=
  onStack S (changing P Q) extras .inr

/-- A state of the search with these goals. -/
abbrev MixedState := Progress ℕ Shown (Agenda Mixed (Subst terms × ℕ) Height) Err

/-- **The next goal, a call, is evaluated** with the program that is in force, and the search goes on
with what was found. If the mark is set, a goal that fails takes the place of the call, or not, as
`keep` says. `depth` is how deep calls may lie in one another. -/
def evaluating (P Q : Clauses) (depth : ℕ) (keep : Bool → Bool) (x : MixedState) :
    Option MixedState :=
  match x.pending with
  | (j, .inr ⟨.inl (.atom (.call rel args)) :: K, σ⟩) :: rest =>
      let program := (changing P Q).program x.found
      if (unknown program [] rel).isNone then
        match (evaluator (termInsight arithmetic (unknown program []) _) .careful (allOf program)
            depth).clauses true .only (rulesOf program rel) (placesOf (args.map σ.1.applyTerm)) with
        | .found _ _ (waits, some outs) =>
            (unifyAll kernelStore (outputsOf (placesOf (args.map σ.1.applyTerm)) args)
              (resultTerms (L := headTemplates terms) (placesOf (args.map σ.1.applyTerm)) outs
                fun i => .var ((partsOf (args.map σ.1.applyTerm)).get i)) σ).map fun σ' =>
                  ⟨x.found, answerOn j (keep waits) ⟨K, σ'⟩ ⟨.inl .fail :: K, σ⟩ ++ rest, x.raised⟩
        | _ => none
      else none
  | _ => none

/-- What is written when a run has come to its end within `n` steps, and the values of the variables
`xs` in the answers. -/
def written (P Q : Clauses) (n : ℕ) (xs : List ℕ) (x : MixedState) : List (String ⊕ List Tm) :=
  ((askingStep heights (extras.questions.agenda _)
      (prologAmong kernelStore (changing P Q) extras .inr).rules)^[n] x).found.map
    (Sum.map id fun s => xs.map fun v => tree (s.1.applyTerm (.var v)))

/-- `p(X)`, where `X` is the variable `v`. -/
def ofVar (v : ℕ) : Atom Name Op (Term terms) := .call .p [.var v]

/-- `call_cleanup(p(X), write(c)), write(r)` -/
def cleanly : Agenda Mixed (Subst terms × ℕ) Unit :=
  ⟨[.inr (.cleanup (.atom (ofVar 0) .nil) "c"), .inr (.write "r")], (Subst.id terms, 1)⟩

/-- The same query after its first step: the call is the next goal. -/
def calling (P : Clauses) : MixedState :=
  askingStep heights (extras.questions.agenda _)
    (prologAmong kernelStore (changing P P) extras .inr).rules (fromBottom cleanly)

/-- **A cleanup cannot tell whether its goal was evaluated**, if one alternative that fails waits where
the search has left some. The second clause of `p/1` still waits when `p(X)` has answered, so the
search writes `r`, answers `X = 1`, and writes `c`. With the evaluation the same is shown, in the same
order. -/
theorem cleanup_cannot_tell :
    written dead dead 30 [0] (calling dead) = [.inl "r", .inr [.num 1], .inl "c"] ∧
      ((evaluating dead dead 20 id (calling dead)).map (written dead dead 30 [0])) =
        some [.inl "r", .inr [.num 1], .inl "c"] := by
  decide +kernel

/-- **The alternative cannot be left out.** With nothing in the place of the call the cleanup finds
that the stack is no higher than before, and writes `c` before `r`. -/
theorem cleanup_can_tell :
    ((evaluating dead dead 20 (fun _ => false) (calling dead)).map (written dead dead 30 [0])) =
      some [.inl "c", .inl "r", .inr [.num 1]] := by
  decide +kernel

/-- `p(1).` -/
def single : Clauses := [clause .p 0 [.num 1]]

/-- **Where the search leaves nothing, the mark is not set**, and the note is written at once in both
searches. -/
theorem cleanup_at_once :
    written single single 30 [0] (calling single) = [.inl "c", .inl "r", .inr [.num 1]] ∧
      ((evaluating single single 20 id (calling single)).map (written single single 30 [0])) =
        some [.inl "c", .inl "r", .inr [.num 1]] := by
  decide +kernel

/-- `q(X, Y) :- p(X), r(q), p(Y).` The call of `r/1` writes `q`, and this changes the program. -/
def between : Name × Piece :=
  clause .q 2 [.slot 0, .slot 1]
    (.conj (call .p [.slot 0]) (.conj (call .r [.atom "q"]) (call .p [.slot 1])))

/-- `p(1).  p(2) :- fail.` and `between`. -/
def before : Clauses := between :: dead

/-- `p(3).` and `between`. -/
def afterwards : Clauses := [between, clause .p 0 [.num 3]]

/-- `q(X, Y)` -/
def meanwhile : Agenda Mixed (Subst terms × ℕ) Unit :=
  ⟨[.inl (.atom (.call .q [.var 0, .var 1]))], (Subst.id terms, 2)⟩

/-- **A clause may change the program in the middle of the search.** The first call of `p/1` has its
answer from the program `before`, then `q` is written, and the second call has its answer from the
program `afterwards`. If the first call is evaluated, the same is shown. The call of `q/2` itself is not
evaluated: the evaluator declines where the clause writes. -/
theorem program_changes :
    written before afterwards 30 [0, 1] (fromBottom meanwhile) =
        [.inl "q", .inr [.num 1, .num 3]] ∧
      ((evaluating before afterwards 20 id (askingStep heights (extras.questions.agenda _)
          (prologAmong kernelStore (changing before afterwards) extras .inr).rules
            (fromBottom meanwhile))).map (written before afterwards 30 [0, 1])) =
        some [.inl "q", .inr [.num 1, .num 3]] ∧
      (evaluating before afterwards 20 id (fromBottom meanwhile)).isNone := by
  decide +kernel

/-! ## Every program, every query, every moment -/

section Every

/-- The values of these terms. -/
abbrev values := termValues (σ := terms) (name := id) Function.injective_id arithmetic

/-- Two of these goals that are the same but for their terms, which are paired. -/
inductive Extra.Same (pairs : Term terms → Term terms → Prop) (T : Type) : Extra T → Extra T → Prop
  | write {note : String} : Extra.Same pairs T (.write note) (.write note)
  | cleanup {goal goal' : Body (Atom Name Op (Term terms))} {note : String} :
      Body.Forall₂ (Atom.Forall₂ pairs) goal goal' →
        Extra.Same pairs T (.cleanup goal note) (.cleanup goal' note)
  | exit {inside whole : T} {note : String} :
      Extra.Same pairs T (.exit inside whole note) (.exit inside whole note)

/-- The terms that are written in one of these goals. -/
def Extra.terms (T : Type) : Extra T → List (Term terms)
  | .cleanup goal _ => goal.terms
  | _ => []

theorem extras_written : TermsWritten Extra.Same Extra.terms where
  renamed g a := by cases a <;> rfl
  same_iff := by
    intro pairs T a
    cases a with
    | write note => exact ⟨fun _ _ member => (List.not_mem_nil member).elim, fun _ => .write⟩
    | exit inside whole note =>
        exact ⟨fun _ _ member => (List.not_mem_nil member).elim, fun _ => .exit⟩
    | cleanup goal note =>
        refine Iff.trans ⟨fun same => ?_, .cleanup⟩ Body.forall₂_same
        cases same with
        | cleanup same => exact same

/-- What one of these goals may still commit to. -/
def Extra.uses (T : Type) : Extra T → List (Use T)
  | .exit inside whole _ => [.cut inside, .cut whole]
  | _ => []

theorem among_uses {T : Type} (goal : Body (Atom Name Op (Term terms))) (s : T) :
    (among goal s).flatMap (OtherGoals.usesOfBoth (fun _ => Pending.uses) Extra.uses T) =
      (goal.goals s).flatMap Pending.uses := by
  unfold among
  generalize goal.goals s = goals
  induction goals with
  | nil => rfl
  | cons p goals ih => exact congrArg (p.uses ++ ·) ih

/-- They commit to no scope that is no longer there. -/
theorem extras_nest : extras.Nests (fun _ => Pending.uses) Extra.uses where
  renamed g a := by cases a <;> rfl
  mentions := by
    intro S a s mentioned
    cases a with
    | write note => exact False.elim mentioned
    | cleanup goal note => exact False.elim mentioned
    | exit inside whole note =>
        rcases mentioned with rfl | rfl
        · exact .inl (List.mem_cons_self ..)
        · exact .inl (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  act := by
    intro found τ j a rest nested
    cases a with
    | write note =>
        intro b member after
        rcases List.mem_cons.mp member with same | member
        · cases same
        · obtain rfl := Sum.inr.inj (List.mem_singleton.mp member)
          exact nested.mono (Nat.le_add_right ..)
    | exit inside whole note => exact nested.tail.tail
    | cleanup goal note =>
        -- the goal of the cleanup stands above the branch that waits with the note
        refine ⟨?_, nested⟩
        change Nested (j + 1) ((List.map (rename (heights.inFork j))
          (among goal Inside.first ++ ([.inr (.exit .first .whole note)] :
            List (Mixed (Inside Height))) : List (Mixed (Inside Height)))).flatMap
              (OtherGoals.usesOfBoth (fun _ => Pending.uses) Extra.uses Height) ++ rest)
        rw [List.map_append, among_rename, List.flatMap_append, among_uses, List.append_assoc]
        refine Body.goals_nested ?_ goal
        exact ⟨j + 1, le_rfl, rfl, j + 1, le_rfl, rfl, j, Nat.le_succ j, rfl, nested⟩
  stands := by
    intro found e τ j p rest nested
    cases p with
    | atom a =>
        cases a with
        | op goal => trivial
        | call rel args =>
            cases rel with
            | r =>
                change (extraStands Height τ e (.atom (.call .r args))).Keeps _ j
                simp only [extraStands]
                cases noteOf (args.map τ.1.applyTerm) with
                | none => trivial
                | some note =>
                    intro b member after
                    rcases List.mem_cons.mp member with same | member
                    · cases same
                    · obtain rfl := Sum.inr.inj (List.mem_singleton.mp member)
                      exact nested.mono (Nat.le_add_right ..)
            | _ => trivial
    | _ => trivial
  catches caught := by cases caught
  ask := by
    intro j a s yes no rest asked nested
    cases a with
    | write note => cases asked
    | cleanup goal note => cases asked
    | exit inside whole note =>
        cases asked
        exact ⟨nested.tail.tail, nested.tail.inside [.arrow ()]⟩

/-- What somebody sees of what is shown: the notes, and of an answer the values of the query. -/
def visible (query : List (Term terms)) : Shown → String ⊕ Set (List values.Value) :=
  Sum.map id (values.seen query)

variable {P Q : Clauses} {query : List (Term terms)}

/-- The goals of two bodies on paired terms, among these goals. -/
theorem goals_same {pairs : Term terms → Term terms → Prop}
    {goal goal' : Body (Atom Name Op (Term terms))}
    (same : Body.Forall₂ (Atom.Forall₂ pairs) goal goal') {T : Type} (s : T) :
    List.Forall₂ (SameGoals Extra.Same pairs T) (among goal s) (among goal' s) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    ((same.goals s).imp fun _ _ same => same))

/-- Whether the program has changed can be seen from what was shown. -/
theorem changes_same {found found' : List Shown}
    (same : List.Forall₂ (fun o o' => visible query o = visible query o') found found') :
    found.any changes = found'.any changes := by
  induction same with
  | nil => rfl
  | @cons o o' _ _ first _ ih =>
      rw [List.any_cons, List.any_cons, ih]
      refine congrArg (· || _) ?_
      rcases o with note | s <;> rcases o' with note' | s'
      · obtain rfl : note = note' := Sum.inl.inj first
        rfl
      · cases first
      · cases first
      · rfl

/-- What is written does not depend on the names of variables. -/
theorem noteOf_blind (ps qs : List (Term terms)) (same : VariantMatching.VariantBatch ps qs) :
    noteOf ps = noteOf qs := by
  obtain ⟨names, -, rfl⟩ := same
  rcases ps with _ | ⟨t, _ | ⟨t', ts⟩⟩
  · rfl
  · cases t with
    | const c => cases c <;> rfl
    | _ => rfl
  · cases t with
    | const c => cases c <;> rfl
    | _ => rfl

/-- **All that is assumed of other goals is true of these**, for all programs and every query: they see
only the values of terms. -/
theorem extras_see_values (P Q : Clauses) (query : List (Term terms)) :
    SeesValuesAmong (S := termStore id arithmetic) (changing P Q) extras .inr values query
      (fun o o' => visible query o = visible query o') Extra.Same where
  world same := by
    simp only [changing, changes_same same, and_self]
  values found := seesValues_termWorld (P := (changing P Q).program found)
    (unknown := unknown ((changing P Q).program found) []) arithmetic_blind
  look := by
    intros
    rfl
  answer stores := congrArg Sum.inr (stores.values.seen (List.forall₂_same.mpr stores.asked))
  renamed g := by
    rintro _ _ (_ | same | _)
    · exact .write
    · exact .cleanup same
    · exact .exit
  later more := by
    rintro T _ _ (_ | same | _)
    · exact .write
    · exact .cleanup (same.imp (Atom.Forall₂.imp more))
    · exact .exit
  act := by
    rintro _ _ pairs T _ _ σ σ' _ stores (_ | same | _)
    · exact .split (.cons (.inl rfl) (.cons (.inr ⟨pairs, le_rfl, stores, .nil⟩) .nil))
    · exact .fork ⟨pairs, le_rfl, stores, List.rel_append (goals_same same Inside.first)
        (.cons .exit .nil)⟩ ⟨pairs, le_rfl, stores, .cons .write (.cons .fail .nil)⟩
    · exact .next ⟨pairs, le_rfl, stores, .nil⟩
  stands := by
    intro _ _ pairs T p p' σ σ' e _ stores same
    cases same with
    | @atom a a' same =>
        cases same with
        | op _ => exact .raise
        | @call rel args args' same =>
            cases rel with
            | r =>
                have equal : noteOf (args.map σ.1.applyTerm) = noteOf (args'.map σ'.1.applyTerm) :=
                  stores.values.read_eq noteOf_blind same
                change (extraStands T σ e (.atom (.call .r args))).Related _ _
                  (extraStands T σ' e (.atom (.call .r args')))
                simp only [extraStands, equal]
                cases noteOf (args'.map σ'.1.applyTerm) with
                | none => exact .raise
                | some note =>
                    exact .split (.cons (.inl rfl) (.cons (.inr ⟨pairs, le_rfl, stores, .nil⟩) .nil))
            | _ => exact .raise
    | _ => exact .raise
  catches _ _ := .none
  ask := by
    rintro pairs _ _ _ _ _ (_ | _ | _)
    · exact .none
    · exact .none
    · exact .some ⟨rfl, .nil, .cons .commit (.cons .write .nil)⟩

/-- **Whatever a run comes to from a query is in order**, if the store of the query is good and knows its
terms. -/
theorem extras_in_order {i : ℕ} {b₀ : Agenda Mixed (Subst terms × ℕ) Unit}
    (start : BranchInOrder values query Extra.terms b₀) {x : MixedState}
    (ran : (running (termStore id arithmetic) P Q).run i (fromBottom b₀) = some x) :
    StackInOrder values query Extra.terms Extra.uses x :=
  (stack_keeps (extras_see_values P Q query) (fun _ => rfl) extras_written extras_nest).run
    (fromBottom_inOrder (changing P Q) .inr extras_nest extras_written start) ran

/-- All clauses of the program in force are what the search tries. In refutations no call is
inspected. -/
theorem allOf_looked (P Q : Clauses) (found : List Shown) {k : ℕ}
    (world : Subst terms → (Fin k → values.Value)) :
    (changing P Q).Looked values Set.univ world
      ((allOf ((changing P Q).program found)).tries values) found where
  now := by
    rintro rel _ rules args σ ⟨as, -, given⟩ _
    exact (List.filter_eq_self.mpr fun _ _ => rfl).trans (Option.some.inj given)
  lasting := by
    rintro later rel _ rules args σ ⟨as, -, given⟩
    exact nomatch (show (none : Option (List Piece)) = _ from given)

/-- **Nobody can tell whether a call was evaluated**, for all programs `P` and `Q` and at every state `x`
that is in order. The evaluator is asked for the next call. If it finds the only answer, the search goes
on with it, and a goal that fails takes the place of the call if the evaluator says that the search
would have left something. The same notes and the same answers are shown in the same order and number,
the end is the same, and steps are saved. The new state is in order again, so the next call may be
evaluated, too. -/
theorem extras_never_tell {depth : ℕ} {x y : MixedState}
    (inOrder : StackInOrder values query Extra.terms Extra.uses x)
    (evaluated : evaluating P Q depth id x = some y) :
    (∃ n, ((running (termStore id arithmetic) P Q).watch (shownAs (visible query))).Saves (n + 1)
        x y) ∧ StackInOrder values query Extra.terms Extra.uses y := by
  obtain ⟨found, pending, raised⟩ := x
  unfold evaluating at evaluated
  split at evaluated
  · next j rel args K σ rest shape =>
      obtain rfl : pending = _ := shape
      dsimp only at evaluated
      split at evaluated
      · next known =>
          split at evaluated
          · next m n waits outs report =>
              rw [kernelStore_is] at evaluated
              obtain ⟨σ', unified, rfl⟩ := Option.map_eq_some_iff.mp evaluated
              have first := inOrder.inOrder j _ (List.mem_cons_self ..)
              have read : ReadAs values σ args
                  (fun i => .var ((partsOf (args.map σ.1.applyTerm)).get i))
                    (placesOf (args.map σ.1.applyTerm)) :=
                placesOf_readAs first.good fun a member =>
                  first.knows (.inl (.atom (.call rel args))) (List.mem_cons_self ..) a member
              have right := (evaluator_right (V := values)
                (index := allOf ((changing P Q).program found))
                (R := termErrors arithmetic (unknown ((changing P Q).program found) []))
                  (termInsight_right arithmetic_blind) (fun _ _ => (Term.var 0 : Term terms))
                    (allOf ((changing P Q).program found)).gives depth).clauses true .only
                      (rulesOf ((changing P Q).program found) rel)
                        (placesOf (args.map σ.1.applyTerm))
              rw [report] at right
              obtain ⟨σ₁, unified₁, returned⟩ := Evaluates.binds read right
              obtain rfl := Option.some.inj (unified.symm.trans unified₁)
              obtain ⟨saves, later⟩ := Evaluates.only_on_a_stack (extras_see_values P Q query)
                (fun _ _ same => same) (fun _ => rfl) extras_written extras_nest
                (fun _ _ => ⟨rfl, rfl⟩) (allOf_looked P Q found _) ⟨_, rfl, rfl⟩ right
                (Option.isNone_iff_eq_none.mp known) read.called returned inOrder
              exact ⟨⟨n, saves⟩, later⟩
          · cases evaluated
      · cases evaluated
  · cases evaluated

/-! ### Any number of calls, on credit -/

/-- Whether a procedure exists can be seen from its clauses. -/
theorem known_iff (P : Clauses) (rel : Name) :
    unknown P [] rel = none ↔ rulesOf P rel ≠ [] := by
  have any_ : (P.any fun c => c.1 == rel) = true ↔ rulesOf P rel ≠ [] := by
    rw [List.any_eq_true, rulesOf, Ne, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    constructor
    · rintro ⟨c, member, is⟩ none_
      exact none_ c member is
    · intro some_
      by_contra none_
      exact some_ fun c member is => none_ ⟨c, member, is⟩
  rw [← any_, unknown]
  cases P.any fun c => c.1 == rel <;> simp

/-- A procedure that is the same in both programs is the same at every moment. -/
theorem shared_stays (P Q : Clauses) {rel : Name} (shared : rulesOf P rel = rulesOf Q rel)
    (found found' : List Shown) :
    rulesOf ((changing P Q).program found') rel = rulesOf ((changing P Q).program found) rel := by
  simp only [changing]
  split <;> split <;> first | rfl | exact shared | exact shared.symm

/-- All clauses of the procedure in the program that is in force, if they cost at most `bound`.
Refutations inspect the calls of the procedures that `named` allows, `deep` of them one within
another. -/
def allNow (P Q : Clauses) (bound : ℕ) (named : Name → Bool) (deep : ℕ) (found : List Shown)
    (k : ℕ) : ClauseIndex (headTemplates terms) Name Op k where
  now rel _ := if rulesCost (rulesOf ((changing P Q).program found) rel) ≤ bound then
    some (rulesOf ((changing P Q).program found) rel) else none
  lasting rel _ :=
    if named rel = true ∧ rulesCost (rulesOf ((changing P Q).program found) rel) ≤ bound then
      some (rulesOf ((changing P Q).program found) rel) else none
  depth := deep

/-- This is what the search tries, if only such procedures are inspected in refutations that are the
same in both programs. -/
theorem allNow_agrees (P Q : Clauses) (bound : ℕ) {named : Name → Bool}
    (shared : ∀ rel, named rel = true → rulesOf P rel = rulesOf Q rel) (deep : ℕ) :
    IndexAgrees values (changing P Q) (allNow P Q bound named deep)
      (bound * inspectCost bound deep) where
  looked found k parts :=
    { now := by
        rintro rel _ rules args σ ⟨as, -, given⟩ _
        simp only [allNow] at given
        split at given
        · obtain rfl := Option.some.inj given
          exact List.filter_eq_self.mpr fun _ _ => rfl
        · cases given
      lasting := by
        rintro later rel _ rules args σ ⟨as, -, given⟩ known _
        simp only [allNow] at given
        split at given
        · next both =>
            obtain rfl := Option.some.inj given
            have same := shared_stays P Q (shared rel both.1) found later.1
            have now : unknown ((changing P Q).program found) [] rel = none := known
            refine ⟨?_, same, fun _ _ no => by cases no⟩
            change unknown ((changing P Q).program later.1) [] rel = none
            rw [known_iff, same, ← known_iff]
            exact now
        · cases given }
  within found k := by
    refine ⟨bound, ⟨?_, ?_⟩, le_rfl⟩
    · rintro rel _ rules ⟨as, -, given⟩
      simp only [allNow] at given
      split at given
      · next short =>
          obtain rfl := Option.some.inj given
          exact short
      · cases given
    · rintro rel _ rules ⟨as, -, given⟩
      simp only [allNow] at given
      split at given
      · next both =>
          obtain rfl := Option.some.inj given
          exact both.2
      · cases given

/-- **Every call may be tried**, in the way that the policy says. -/
def tryAny (policy : Policy MixedState) (x : MixedState) : Option (Trial (headTemplates terms)) :=
  match x with
  | ⟨_, (_, .inr ⟨.inl (.atom (.call _ args)) :: _, σ⟩) :: _, _⟩ =>
      if policy.use x then
        some ⟨_, fun i => .var ((partsOf (args.map σ.1.applyTerm)).get i),
          placesOf (args.map σ.1.applyTerm), policy.depth x, policy.before x, policy.after x,
          policy.claimed x⟩
      else none
  | _ => none

/-- **Nothing is left to be assumed.** Take any two programs `P` and `Q`, and any query `b₀` that calls
goals with a cleanup, writes notes and changes the program from `P` to `Q`. It may be run on a stack
with evaluations or without. Whichever calls are tried, however deep the evaluator goes, however long it
takes to copy inputs and results, and whatever is learned from what has happened before: the same notes
and the same answers are shown in the same order and number, the end is the same, and the search with
evaluations is not slower than by the factor of the tariff and by what the account holds in the
beginning. Refutations may inspect the calls of the procedures that are the same in both programs
(`shared`), as many of them one within another as `deep` says. -/
theorem extras_on_credit (P Q : Clauses) {b₀ : Agenda Mixed (Subst terms × ℕ) Unit}
    (start : BranchInOrder values query Extra.terms b₀) {N : Type} (policies : N → Policy MixedState)
    (learn : N → WithAccount MixedState → WithAccount MixedState → N) (n₀ : N) (rate bound b : ℕ)
    {named : Name → Bool} (shared : ∀ rel, named rel = true → rulesOf P rel = rulesOf Q rel)
    (deep : ℕ) :
    GoesOnFor
      (stackEvaluating (termStore id arithmetic) (changing P Q) extras .inr (visible query)
        (tariff rate (bound * inspectCost bound deep)) (fun _ => careful)
          (fun n => tryOnStack (termStore id arithmetic)
            (fun found k => termInsight arithmetic (unknown ((changing P Q).program found) []) k)
              (allNow P Q bound named deep) rate (tryAny (policies n))) learn)
      ((running (termStore id arithmetic) P Q).watch (shownAs (visible query)))
        (tariff rate (bound * inspectCost bound deep)).factor b
          (⟨fromBottom b₀, 0, 0, b⟩, n₀) (fromBottom b₀) := by
  refine evaluated_among_any_goals (extras_see_values P Q query) (fun _ _ same => same)
    (fun _ => rfl) extras_written extras_nest Nat.one_pos of_decide_eq_true (Nat.lt_succ_self _)
      (fun inOrder planned => tryOnStack_right (fun _ _ => termInsight_right arithmetic_blind)
        (fun _ _ => (Term.var 0 : Term terms)) (fun _ _ _ => ⟨rfl, rfl⟩)
          (allNow_agrees P Q bound shared deep)
            (fun {found j rel args K σ rest raised t} inOrder chosen => ?_) inOrder planned)
              start n₀ b
  simp only [tryAny] at chosen
  split at chosen
  · obtain rfl := Option.some.inj chosen
    have first := inOrder.inOrder j _ (List.mem_cons_self ..)
    exact placesOf_readAs first.good fun a member =>
      first.knows (.inl (.atom (.call rel args))) (List.mem_cons_self ..) a member
  · cases chosen

end Every

end ISOProlog.ClausesWithControl.FunctionControls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.FunctionControls.marks
#print axioms ISOProlog.ClausesWithControl.FunctionControls.cleanup_cannot_tell
#print axioms ISOProlog.ClausesWithControl.FunctionControls.cleanup_can_tell
#print axioms ISOProlog.ClausesWithControl.FunctionControls.cleanup_at_once
#print axioms ISOProlog.ClausesWithControl.FunctionControls.program_changes
#print axioms ISOProlog.ClausesWithControl.FunctionControls.extras_written
#print axioms ISOProlog.ClausesWithControl.FunctionControls.extras_nest
#print axioms ISOProlog.ClausesWithControl.FunctionControls.extras_see_values
#print axioms ISOProlog.ClausesWithControl.FunctionControls.extras_never_tell
#print axioms ISOProlog.ClausesWithControl.FunctionControls.extras_on_credit

end Axioms
