module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalsByReference
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.LastCalls

/-!
# Compiled Prolog clauses, call by call

`ClausesWithControl` runs whole programs compiled. Here only some of the procedures of a program are
compiled, and only while their clauses are what they were. The others, and every other goal, stay
with Prolog's search, and the two call each other in the middle of a search, with alternatives, cuts
and conditions open. It is `Step.GoalsByReference` for Prolog: a compiled clause is its text and a
frame, and what cannot be done with the text and the frame is one goal that the search does.

## What the search may be

Prolog's control is a language of goals for any atomic goals whatever (`prologLanguage`). So the
goals that are not compiled may be anything of the kind that `Atomic` describes: they look at the
store and at the answers so far, and leave clause bodies in new stores, or raise an error.
`CompiledBodies` says what a compiler gives for such a search:

* `value`: what an atomic goal of a clause is when its variables have the values of the frame;
* `atOnce`: do an atomic goal of a clause at once, without another branch, or say no;
* `pick` and `enter`: the clauses to be tried for a goal, or no, and how one is entered.

Control in a clause needs no reading at all. A condition whose goals can all be done at once is a
branch, for which no alternative is made (`ifThenElse_amountsTo`, `ifThen_amountsTo`,
`softIfThenElse_amountsTo`).

## What is proved

* `CompiledBodies.admissible`: if `atOnce` and `pick` say what the atomic goals do (`Right`), these
  clauses are admissible, and so everything follows that `Step.GoalsByReference` proves: the machine
  goes on for the search from every query, takes over from every state of it, and may decide anew
  before every step whether the clauses are used.
* `prolog_by_reference`: this for programs, unification, tests and primitives. A `Plan` says which
  procedures are compiled and current, which of their clauses are tried, and which tests,
  primitives and unifications the machine does itself. It is enough that it is right about the
  first two (`Plan.Right`): where a plan says that a procedure is current, the clauses that it gives
  are those of the program now, and the procedure is known. The same answers come in the same order
  and number, the same error stops the run, and it ends when Prolog's search ends
  (`Search.Commitment.same_answers`, `GoesOnFor.ends_iff`).
* `prolog_taken_over`: from any state of Prolog's search on a stack of branches.
* `prolog_as_decided`: whatever decides, step by step, which of two plans is used.

## What is not covered

What `ClausesWithControl` lists: errors that are caught, goals that run a term as a goal, unless they
leave it as a clause body, and goals that wait. The program may change between two answers, and a
plan has to notice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Search.Commitment
open Mettapedia.Machines.CreditSimulation (Machine Simulates GoesOnFor)

/-! ## Prolog's goals are a language of goals -/

section Language

variable {A A' σ ε S T : Type}

/-- Change the atomic goals of a goal that waits. -/
def Pending.map (f : A → A') : Pending A S → Pending A' S
  | .fail => .fail
  | .commit s => .commit s
  | .atom a => .atom (f a)
  | .disj l r s => .disj (l.map f) (r.map f) s
  | .ifThen t y s => .ifThen (t.map f) (y.map f) s
  | .ifThenElse t y n s => .ifThenElse (t.map f) (y.map f) (n.map f) s
  | .softIfThenElse t y n s => .softIfThenElse (t.map f) (y.map f) (n.map f) s

theorem Pending.rename_map (g : S → T) (f : A → A') (p : Pending A S) :
    rename g (p.map f) = (rename g p).map f := by
  cases p <;> rfl

theorem Body.goals_map (f : A → A') (s : S) (b : Body A) :
    (b.map f).goals s = (b.goals s).map (Pending.map f) := by
  induction b <;> simp_all [Body.map, Body.goals, Pending.map]

/-- **Prolog's goals are a language of goals.** What a goal does is what `control` says of it when it
stands alone. An answer is the store, and no goal catches an error. -/
def prologLanguage (atomic : List σ → Atomic A σ ε) : GoalLanguage (Pending A) σ σ ε where
  answer := id
  act found S p τ := control (atomic found) S ⟨[p], τ⟩
  catches _ _ _ := none

theorem prologLanguage_unwind (atomic : List σ → Atomic A σ ε) (e : ε) (K : List (Pending A S)) :
    (prologLanguage atomic).unwind e K = none := by
  induction K with
  | nil => rfl
  | cons a K ih => exact ih

/-- **The search over lists of these goals is Prolog's search.** -/
theorem prologLanguage_rules (atomic : List σ → Atomic A σ ε) :
    (prologLanguage atomic).rules = fun found => control (atomic found) := by
  funext found S b
  obtain ⟨_ | ⟨p, K⟩, τ⟩ := b
  · rfl
  · change (prologLanguage atomic).andThen K (control (atomic found) S ⟨[p], τ⟩) = _
    cases p with
    | atom a =>
        simp only [control]
        cases atomic found a τ with
        | error e => simp only [GoalLanguage.andThen, prologLanguage_unwind]
        | ok bodies =>
            simp only [GoalLanguage.andThen, List.map_map, Function.comp_def, Sum.map_inr,
              Agenda.andThen, List.map_nil, List.append_nil]
    | _ => simp [control, GoalLanguage.andThen, Agenda.andThen]

theorem prologLanguage_natural (atomic : List σ → Atomic A σ ε) :
    (prologLanguage atomic).Natural where
  act found _ _ f p τ := control_natural (atomic found) _ _ f ⟨[p], τ⟩
  catches _ _ _ := rfl

/-- What a goal may still commit to. A cut that is met, and the arrow after a condition, are passed
once. -/
def Pending.uses : Pending A S → List (Use S)
  | .fail => []
  | .commit s => [.arrow s]
  | .atom _ => []
  | .disj _ _ s => [.cut s]
  | .ifThen _ _ s => [.cut s]
  | .ifThenElse _ _ _ s => [.cut s]
  | .softIfThenElse _ _ _ s => [.cut s]

theorem Pending.uses_rename (f : S → T) (p : Pending A S) :
    (rename f p).uses = p.uses.map (Use.map f) := by
  cases p <;> rfl

theorem Pending.uses_map (f : A → A') (p : Pending A S) : (p.map f).uses = p.uses := by
  cases p <;> rfl

theorem Pending.mentions_uses {p : Pending A S} {s : S} (mentioned : Mentions p s) :
    .cut s ∈ p.uses ∨ .arrow s ∈ p.uses := by
  change p.scope? = some s at mentioned
  cases p <;> simp_all [Pending.scope?, Pending.uses]

/-- The goals of a body know one scope. If it reaches to the top, they may commit to it as they
like. -/
theorem Body.goals_nested {j : ℕ} {s : Height} {rest : List (Use Height)}
    (nested : Nested j (.cut s :: rest)) (b : Body A) :
    Nested j ((b.goals s).flatMap Pending.uses ++ rest) := by
  have one : (b.goals s).flatMap Pending.uses =
      ((b.goals ()).flatMap Pending.uses).map (Use.map fun _ => s) := by
    rw [← Body.map_goals (fun _ => s) () b, List.flatMap_map, List.map_flatMap]
    exact congrArg (fun g => (b.goals ()).flatMap g) (funext fun p => Pending.uses_rename _ p)
  rw [one]
  exact nested.inside _

/-- **Prolog's goals keep scopes nested.** -/
theorem prologLanguage_nests (atomic : List σ → Atomic A σ ε) :
    (prologLanguage atomic).Nests fun _ => Pending.uses where
  renamed f p := Pending.uses_rename f p
  mentions mentioned := Pending.mentions_uses mentioned
  catches caught := by cases caught
  act := by
    intro found τ j p rest nested
    cases p with
    | fail =>
        intro b member
        simp at member
    | commit s => exact nested.2
    | atom a =>
        simp only [prologLanguage, control]
        cases atomic found a τ with
        | error e => trivial
        | ok bodies =>
            intro b member after
            obtain ⟨next, -, same⟩ := List.mem_map.mp member
            rw [← Sum.inr.inj same]
            change Nested (j + after) (((next.1.goals none ++ []).map
              (rename (heights.inSplit j))).flatMap Pending.uses ++ rest)
            rw [List.append_nil, Body.map_goals]
            exact Body.goals_nested ⟨j, Nat.le_add_right .., rfl, nested⟩ next.1
    | disj l r s =>
        intro b member after
        have later := nested.mono (Nat.le_add_right j after)
        rcases List.mem_cons.mp member with same | member
        · rw [Sum.inr.inj same]
          change Nested (j + after) (((l.goals (some s) ++ []).map
            (rename (heights.inSplit j))).flatMap Pending.uses ++ rest)
          rw [List.append_nil, Body.map_goals]
          exact Body.goals_nested later l
        · rw [Sum.inr.inj (List.mem_singleton.mp member)]
          change Nested (j + after) (((r.goals (some s) ++ []).map
            (rename (heights.inSplit j))).flatMap Pending.uses ++ rest)
          rw [List.append_nil, Body.map_goals]
          exact Body.goals_nested later r
    | ifThen t y s =>
        intro b member after
        rw [Sum.inr.inj (List.mem_singleton.mp member)]
        change Nested (j + after) (((t.goals none ++ Pending.commit none ::
          (y.goals (some s) ++ [])).map (rename (heights.inSplit j))).flatMap Pending.uses ++ rest)
        rw [List.append_nil, List.map_append, List.map_cons, Body.map_goals, Body.map_goals,
          List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
        refine Body.goals_nested ?_ t
        refine ⟨j, Nat.le_add_right .., rfl, le_refl j, ?_⟩
        have kept : heights.kept j (.upFrom j) = j := by simp [heights]
        change Nested (heights.kept j (.upFrom j)) _
        rw [kept]
        exact Body.goals_nested nested y
    | ifThenElse t y n s =>
        refine ⟨?_, ?_⟩
        · change Nested (j + 1) (((t.goals Inside.first ++ Pending.commit Inside.whole ::
            (y.goals (Inside.outer s) ++ [])).map (rename (heights.inFork j))).flatMap
              Pending.uses ++ rest)
          rw [List.append_nil, List.map_append, List.map_cons, Body.map_goals, Body.map_goals,
            List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
          refine Body.goals_nested ?_ t
          refine ⟨j + 1, le_rfl, rfl, Nat.le_succ j, ?_⟩
          have kept : heights.kept (j + 1) (.upFrom j) = j := by simp [heights]
          change Nested (heights.kept (j + 1) (.upFrom j)) _
          rw [kept]
          exact Body.goals_nested nested y
        · change Nested j ((n.goals s ++ []).flatMap Pending.uses ++ rest)
          rw [List.append_nil]
          exact Body.goals_nested nested n
    | softIfThenElse t y n s =>
        refine ⟨?_, ?_⟩
        · change Nested (j + 1) (((t.goals Inside.first ++ Pending.commit Inside.second ::
            (y.goals (Inside.outer s) ++ [])).map (rename (heights.inFork j))).flatMap
              Pending.uses ++ rest)
          rw [List.append_nil, List.map_append, List.map_cons, Body.map_goals, Body.map_goals,
            List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
          refine Body.goals_nested ?_ t
          refine ⟨j + 1, le_rfl, rfl, Nat.lt_succ_self j, ?_⟩
          have kept : heights.kept (j + 1) (.only j) = j := by simp [heights]
          change Nested (heights.kept (j + 1) (.only j)) _
          rw [kept]
          exact Body.goals_nested nested y
        · change Nested j ((n.goals s ++ []).flatMap Pending.uses ++ rest)
          rw [List.append_nil]
          exact Body.goals_nested nested n

end Language

/-! ## Goals that are done at once -/

section AtOnce

variable {A Q σ ω ε S T : Type} {G : Type → Type}

/-- What an atomic goal that enters no clause leaves: nothing to do, in a new store, or no
alternative, or an error. -/
def Outcome.bodies : Outcome σ ε → Except ε (List (Body A × σ))
  | .yes τ => .ok [(.nil, τ)]
  | .no => .ok []
  | .raise e => .error e

/-- What a branch does with such a goal, if it has `left` to do afterwards. -/
def Outcome.leaves (left : List (G S)) : Outcome σ ε → Move (Agenda G σ) ω ε S
  | .yes τ => .next ⟨left, τ⟩
  | .no => .split []
  | .raise e => .raise e

/-- **A plain branch**: `yes` in the new store, or `no` in the old one. -/
def Outcome.choose (yes no : List (G S)) (τ : σ) : Outcome σ ε → Move (Agenda G σ) ω ε S
  | .yes υ => .next ⟨yes, υ⟩
  | .no => .next ⟨no, τ⟩
  | .raise e => .raise e

/-- The atomic goals of a body that has no others. -/
def Body.atoms : Body A → Option (List A)
  | .nil => some []
  | .atom a rest => rest.atoms.map (a :: ·)
  | _ => none

theorem Body.goals_atoms {b : Body A} {as : List A} (only : b.atoms = some as) (s : S) :
    b.goals s = as.map Pending.atom := by
  induction b generalizing as with
  | nil => cases only; rfl
  | atom a rest ih =>
      simp only [Body.atoms, Option.map_eq_some_iff] at only
      obtain ⟨as', here, rfl⟩ := only
      simp only [Body.goals, ih here, List.map_cons]
  | _ => simp [Body.atoms] at only

/-- **Goals one after the other**, up to the first that has no yes for an answer, if each of these
can be done at once. -/
def allAtOnce (one : Q → σ → Option (Outcome σ ε)) : List Q → σ → Option (Outcome σ ε)
  | [], τ => some (.yes τ)
  | q :: qs, τ =>
      match one q τ with
      | some (.yes υ) => allAtOnce one qs υ
      | other => other

variable {atomic : List σ → Atomic A σ ε} {found : List σ}

/-- Such a goal is one step of the search. -/
theorem atom_step {a : A} {τ : σ} {o : Outcome σ ε} (same : atomic found a τ = o.bodies)
    (raised : Option ε) (left : List (Pending A Cover)) (rest : List (σ ⊕ Branch A σ Cover)) :
    (searchMachine fun found => control (atomic found)).run 1
        ⟨found, .inr ⟨.atom a :: left, τ⟩ :: rest, raised⟩ =
      some (Seen.act found raised rest (o.leaves left)) := by
  rw [Machine.run_one]
  change some (Seen.act found raised rest (control (atomic found) Cover ⟨.atom a :: left, τ⟩)) = _
  refine congrArg some ?_
  simp only [control, same]
  cases o with
  | yes υ => exact act_split_one found raised rest ⟨left, υ⟩
  | no => rfl
  | raise e => rfl

theorem atom_amountsTo {a : A} {τ : σ} {o : Outcome σ ε} (same : atomic found a τ = o.bodies)
    (left : List (Pending A Cover)) :
    AmountsTo (fun found => control (atomic found)) found ⟨.atom a :: left, τ⟩ (o.leaves left) := by
  intro f raised rest
  refine ⟨1, Nat.one_pos, (atom_step same raised (left.map (rename f)) rest).trans ?_⟩
  cases o <;> rfl

variable {value : Q → A} {one : Q → σ → Option (Outcome σ ε)}

/-- **Goals that are done at once run one after the other**, whatever waits, without another
branch. -/
theorem atoms_run (right : ∀ q τ o, one q τ = some o → atomic found (value q) τ = o.bodies)
    {qs : List Q} {τ : σ} {o : Outcome σ ε} (all : allAtOnce one qs τ = some o) (raised : Option ε)
    (left : List (Pending A Cover)) (rest : List (σ ⊕ Branch A σ Cover)) :
    ∃ n, (searchMachine fun found => control (atomic found)).run n
        ⟨found, .inr ⟨(qs.map fun q => .atom (value q)) ++ left, τ⟩ :: rest, raised⟩ =
      some (Seen.act found raised rest (o.leaves left)) := by
  induction qs generalizing τ with
  | nil =>
      cases all
      exact ⟨0, rfl⟩
  | cons q qs ih =>
      simp only [allAtOnce] at all
      cases did : one q τ with
      | none => simp [did] at all
      | some o' =>
          have first := atom_step (right q τ o' did) raised
            ((qs.map fun q => .atom (value q)) ++ left) rest
          rw [did] at all
          cases o' with
          | yes υ =>
              obtain ⟨n, ran⟩ := ih all
              exact ⟨1 + n, Machine.run_trans first ran⟩
          | no =>
              cases all
              exact ⟨1, first⟩
          | raise e =>
              cases all
              exact ⟨1, first⟩

/-- An arrow that commits to the alternative of `else`, with or without its own branch, takes away
that alternative and nothing else. -/
theorem commit_of_fork {commits : Cover} {raised : Option ε} {υ : σ} {K : List (Pending A Cover)}
    {x : σ ⊕ Branch A σ Cover} {rest : List (σ ⊕ Branch A σ Cover)}
    (marks : commits.2 = true :: List.replicate rest.length false) :
    (searchMachine fun found => control (atomic found)).run 1
        ⟨found, .inr ⟨.commit commits :: K, υ⟩ :: x :: rest, raised⟩ =
      some ⟨found, .inr ⟨K.map (rename (Cover.strike (true :: List.replicate rest.length false))),
        υ⟩ :: rest, raised⟩ := by
  rw [Machine.run_one]
  change some (Seen.act found raised (x :: rest) (.commit commits ⟨K, υ⟩)) = _
  simp only [Seen.act, marks, strikeWaiting_fork, rename_branch]

/-- What comes after a fork is what it was, when the arrow has been passed. -/
theorem outer_strike (n : ℕ) (y : Body A) (s : Cover) (left : List (Pending A Cover)) :
    (y.goals (forkCover n (.outer s)) ++
        (left.map (rename Inside.outer)).map (rename (forkCover n))).map
          (rename (Cover.strike (true :: List.replicate n false))) = y.goals s ++ left := by
  have back : ((left.map (rename Inside.outer)).map (rename (forkCover n))).map
      (rename (Cover.strike (true :: List.replicate n false))) = left := by
    rw [map_rename_rename, map_rename_rename]
    refine (List.map_congr_left fun p _ => ?_).trans (map_rename_id left)
    exact congrArg (fun f => rename f p) (funext fun c => strike_forkCover n c)
  rw [List.map_append, Body.map_goals, strike_forkCover, back]

/-- **A condition whose goals are all done at once is a plain branch.** The search makes the
alternative for `else`, does the goals, and then either commits and is rid of the alternative, or
takes it at once, in the store from before the condition. -/
theorem ifThenElse_amountsTo
    (right : ∀ q τ o, one q τ = some o → atomic found (value q) τ = o.bodies)
    {t : Body A} {qs : List Q} {τ : σ} {o : Outcome σ ε}
    (goals : ∀ s : Cover, t.goals s = qs.map fun q => .atom (value q))
    (all : allAtOnce one qs τ = some o) (y n : Body A) (s : Cover)
    (left : List (Pending A Cover)) :
    AmountsTo (fun found => control (atomic found)) found ⟨.ifThenElse t y n s :: left, τ⟩
      (o.choose (y.goals s ++ left) (n.goals s ++ left) τ) := by
  intro f raised rest
  have opens : (searchMachine fun found => control (atomic found)).run 1
      ⟨found, .inr (rename f ⟨.ifThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
        some ⟨found, .inr ⟨(qs.map fun q => .atom (value q)) ++
          .commit (forkCover rest.length .whole) ::
            (y.goals (forkCover rest.length (.outer (f s))) ++
              ((left.map (rename f)).map (rename Inside.outer)).map
                (rename (forkCover rest.length))), τ⟩ ::
          .inr ⟨n.goals (f s) ++ left.map (rename f), τ⟩ :: rest, raised⟩ := by
    rw [Machine.run_one, ← goals (forkCover rest.length .first)]
    change some (Seen.act found raised rest (control (atomic found) Cover
      ⟨.ifThenElse t y n (f s) :: left.map (rename f), τ⟩)) = _
    simp only [control, Seen.act, rename_branch, List.map_append, Body.map_goals, List.map_cons,
      rename_commit]
  obtain ⟨m, tried⟩ := atoms_run right all raised
    (.commit (forkCover rest.length .whole) :: (y.goals (forkCover rest.length (.outer (f s))) ++
      ((left.map (rename f)).map (rename Inside.outer)).map (rename (forkCover rest.length))))
    (.inr ⟨n.goals (f s) ++ left.map (rename f), τ⟩ :: rest)
  have start := Machine.run_trans opens tried
  cases o with
  | yes υ =>
      refine ⟨1 + m + 1, Nat.succ_pos _,
        (Machine.run_trans start (commit_of_fork rfl)).trans ?_⟩
      rw [outer_strike]
      simp only [Outcome.choose, Move.rename, Seen.act, rename_branch, List.map_append,
        Body.map_goals]
  | no =>
      refine ⟨1 + m, by omega, start.trans ?_⟩
      simp only [Outcome.leaves, Outcome.choose, Move.rename, Seen.act, rename_branch,
        List.map_append, Body.map_goals]
      rfl
  | raise e => exact ⟨1 + m, by omega, start⟩

/-- The same for `( C *-> T ; E )`: such a condition has one answer at most. -/
theorem softIfThenElse_amountsTo
    (right : ∀ q τ o, one q τ = some o → atomic found (value q) τ = o.bodies)
    {t : Body A} {qs : List Q} {τ : σ} {o : Outcome σ ε}
    (goals : ∀ s : Cover, t.goals s = qs.map fun q => .atom (value q))
    (all : allAtOnce one qs τ = some o) (y n : Body A) (s : Cover)
    (left : List (Pending A Cover)) :
    AmountsTo (fun found => control (atomic found)) found ⟨.softIfThenElse t y n s :: left, τ⟩
      (o.choose (y.goals s ++ left) (n.goals s ++ left) τ) := by
  intro f raised rest
  have opens : (searchMachine fun found => control (atomic found)).run 1
      ⟨found, .inr (rename f ⟨.softIfThenElse t y n s :: left, τ⟩) :: rest, raised⟩ =
        some ⟨found, .inr ⟨(qs.map fun q => .atom (value q)) ++
          .commit (forkCover rest.length .second) ::
            (y.goals (forkCover rest.length (.outer (f s))) ++
              ((left.map (rename f)).map (rename Inside.outer)).map
                (rename (forkCover rest.length))), τ⟩ ::
          .inr ⟨n.goals (f s) ++ left.map (rename f), τ⟩ :: rest, raised⟩ := by
    rw [Machine.run_one, ← goals (forkCover rest.length .first)]
    change some (Seen.act found raised rest (control (atomic found) Cover
      ⟨.softIfThenElse t y n (f s) :: left.map (rename f), τ⟩)) = _
    simp only [control, Seen.act, rename_branch, List.map_append, Body.map_goals, List.map_cons,
      rename_commit]
  obtain ⟨m, tried⟩ := atoms_run right all raised
    (.commit (forkCover rest.length .second) :: (y.goals (forkCover rest.length (.outer (f s))) ++
      ((left.map (rename f)).map (rename Inside.outer)).map (rename (forkCover rest.length))))
    (.inr ⟨n.goals (f s) ++ left.map (rename f), τ⟩ :: rest)
  have start := Machine.run_trans opens tried
  cases o with
  | yes υ =>
      refine ⟨1 + m + 1, Nat.succ_pos _,
        (Machine.run_trans start (commit_of_fork rfl)).trans ?_⟩
      rw [outer_strike]
      simp only [Outcome.choose, Move.rename, Seen.act, rename_branch, List.map_append,
        Body.map_goals]
  | no =>
      refine ⟨1 + m, by omega, start.trans ?_⟩
      simp only [Outcome.leaves, Outcome.choose, Move.rename, Seen.act, rename_branch,
        List.map_append, Body.map_goals]
      rfl
  | raise e => exact ⟨1 + m, by omega, start⟩

/-- **`( C -> T )` with such a condition runs in its place.** There is no alternative to save. -/
theorem ifThen_amountsTo
    (right : ∀ q τ o, one q τ = some o → atomic found (value q) τ = o.bodies)
    {t : Body A} {qs : List Q} {τ : σ} {o : Outcome σ ε}
    (goals : ∀ s : Cover, t.goals s = qs.map fun q => .atom (value q))
    (all : allAtOnce one qs τ = some o) (y : Body A) (s : Cover) (left : List (Pending A Cover)) :
    AmountsTo (fun found => control (atomic found)) found ⟨.ifThen t y s :: left, τ⟩
      (o.leaves (y.goals s ++ left)) := by
  intro f raised rest
  have opens : (searchMachine fun found => control (atomic found)).run 1
      ⟨found, .inr (rename f ⟨.ifThen t y s :: left, τ⟩) :: rest, raised⟩ =
        some ⟨found, .inr ⟨(qs.map fun q => .atom (value q)) ++
          .commit (splitCover rest.length 0 none) ::
            (y.goals (f s) ++ left.map (rename f)), τ⟩ :: rest, raised⟩ := by
    have back : ((left.map (rename f)).map (rename some)).map
        (rename (splitCover rest.length 0)) = left.map (rename f) := by
      rw [map_rename_rename]
      refine (List.map_congr_left fun p _ => ?_).trans (map_rename_id _)
      exact congrArg (fun f => rename f p) (funext fun c => splitCover_only rest.length c)
    rw [Machine.run_one, ← goals (splitCover rest.length 0 none)]
    change some (Seen.act found raised rest (control (atomic found) Cover
      ⟨.ifThen t y (f s) :: left.map (rename f), τ⟩)) = _
    simp only [control, Seen.act, splitSeen, List.length_nil, renameItem_inr, rename_branch,
      List.map_append, Body.map_goals, List.map_cons, rename_commit, back, splitCover_only,
      List.cons_append, List.nil_append]
  obtain ⟨m, tried⟩ := atoms_run right all raised
    (.commit (splitCover rest.length 0 none) :: (y.goals (f s) ++ left.map (rename f))) rest
  have start := Machine.run_trans opens tried
  cases o with
  | yes υ =>
      have closes : (searchMachine fun found => control (atomic found)).run 1
          ⟨found, .inr ⟨.commit (splitCover rest.length 0 none) ::
            (y.goals (f s) ++ left.map (rename f)), υ⟩ :: rest, raised⟩ =
          some ⟨found, .inr ⟨y.goals (f s) ++ left.map (rename f), υ⟩ :: rest, raised⟩ := by
        have none_ : (splitCover rest.length 0 none).2 = List.replicate rest.length false := by
          simp [splitCover]
        have still : Cover.strike (List.replicate rest.length false) = id := by
          funext c
          simp [Cover.strike, strike_replicate]
        rw [Machine.run_one]
        change some (Seen.act found raised rest (.commit (splitCover rest.length 0 none)
          ⟨y.goals (f s) ++ left.map (rename f), υ⟩)) = _
        simp only [Seen.act, none_, strikeWaiting_replicate, still, Scoped.rename_id]
      refine ⟨1 + m + 1, Nat.succ_pos _, (Machine.run_trans start closes).trans ?_⟩
      simp only [Outcome.leaves, Move.rename, Seen.act, rename_branch, List.map_append,
        Body.map_goals]
  | no => exact ⟨1 + m, by omega, start⟩
  | raise e => exact ⟨1 + m, by omega, start⟩

end AtOnce

/-! ## Clause bodies by reference -/

/-- **What a compiler gives for clause bodies**, over the atomic goals `Q` as the clauses have them,
in a search with the atomic goals `A`. The functions are explained at the head of the module. -/
structure CompiledBodies (Q A Env Call Rule σ ε : Type) where
  value : Env → Q → A
  atOnce : List σ → Env → Q → σ → Option (Outcome σ ε)
  pick : List σ → Env → Q ⊕ A → σ → Option (Call × List Rule)
  enter : Call → σ → Rule → Option (Env × Body Q × σ)

namespace CompiledBodies

variable {Q A Env Call Rule σ ε S T : Type}

/-- What a goal of a clause does without being read: control does what it does, an atomic goal is
done at once if it can be, and a condition of such goals is a plain branch. -/
def step (C : CompiledBodies Q A Env Call Rule σ ε) (found : List σ) (S : Type) (env : Env)
    (p : Pending Q S) (τ : σ) :
    Option (Move (Agenda (EitherForm (Pending Q) (Pending A)) σ) σ ε S) :=
  match p with
  | .atom q => (C.atOnce found env q τ).map (Outcome.leaves [])
  | .ifThenElse t y n s =>
      match t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
      | some o => some (o.choose ((y.goals s).map firstForm.read) ((n.goals s).map firstForm.read) τ)
      | none => some ((control (fun _ _ => .ok []) S ⟨[.ifThenElse t y n s], τ⟩).map
          (firstForm.agenda σ) id)
  | .softIfThenElse t y n s =>
      match t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
      | some o => some (o.choose ((y.goals s).map firstForm.read) ((n.goals s).map firstForm.read) τ)
      | none => some ((control (fun _ _ => .ok []) S ⟨[.softIfThenElse t y n s], τ⟩).map
          (firstForm.agenda σ) id)
  | .ifThen t y s =>
      match t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
      | some o => some (o.leaves ((y.goals s).map firstForm.read))
      | none => some ((control (fun _ _ => .ok []) S ⟨[.ifThen t y s], τ⟩).map
          (firstForm.agenda σ) id)
  | p => some ((control (fun _ _ => .ok []) S ⟨[p], τ⟩).map (firstForm.agenda σ) id)

/-- **The clauses, as `Step.GoalsByReference` wants them.** -/
def clauses (C : CompiledBodies Q A Env Call Rule σ ε) :
    CompiledClauses (Pending Q) (Pending A) Env Call Rule σ σ ε where
  look env := ⟨fun p => ⟨p.map (C.value env), []⟩, fun f p =>
    congrArg (fun p => (⟨p, []⟩ : Block (Pending A) _)) (Pending.rename_map f (C.value env) p)⟩
  step := C.step
  pick found _ env a τ :=
    match a with
    | .inl (.atom q) => C.pick found env (.inl q) τ
    | .inr (.atom a) => C.pick found env (.inr a) τ
    | _ => none
  enter call τ rule := (C.enter call τ rule).map fun x =>
    (x.1, ⟨(x.2.1.goals ()).map firstForm.read, x.2.2⟩)

/-- **What a compiler has to get right**: a goal that is done at once is what the atomic goal does,
and the clauses that are picked are, each entered by itself, what the goal leaves. -/
structure Right (C : CompiledBodies Q A Env Call Rule σ ε) (atomic : List σ → Atomic A σ ε) :
    Prop where
  atOnce : ∀ (found : List σ) (env : Env) (q : Q) (τ : σ) (o : Outcome σ ε),
    C.atOnce found env q τ = some o → atomic found (C.value env q) τ = o.bodies
  pick : ∀ (found : List σ) (env : Env) (a : Q ⊕ A) (τ : σ) (call : Call) (rules : List Rule),
    C.pick found env a τ = some (call, rules) → atomic found (a.elim (C.value env) id) τ =
      .ok ((rules.filterMap (C.enter call τ)).map fun x => (x.2.1.map (C.value x.1), x.2.2))

variable {C : CompiledBodies Q A Env Call Rule σ ε}

/-- Goals of a clause, read. -/
theorem known_first (env : Env) (goals : List (Pending Q S)) (τ : σ) :
    ((C.clauses.known env).blocks σ).read
        (⟨goals.map firstForm.read, τ⟩ : Agenda (EitherForm (Pending Q) (Pending A)) σ S) =
      ⟨goals.map (Pending.map (C.value env)), τ⟩ := by
  refine congrArg (Agenda.mk · τ) ?_
  induction goals with
  | nil => rfl
  | cons p goals ih =>
      rw [List.map_cons, List.flatMap_cons, ih]
      rfl

theorem known_body (env : Env) (b : Body Q) (s : S) (τ : σ) :
    ((C.clauses.known env).blocks σ).read
        (⟨(b.goals s).map firstForm.read, τ⟩ : Agenda (EitherForm (Pending Q) (Pending A)) σ S) =
      ⟨(b.map (C.value env)).goals s, τ⟩ := by
  rw [known_first, Body.goals_map]

/-- **Control needs no reading.** What a goal does by reference, read, is what it does when it has
been read. -/
theorem control_known (atomic : Atomic A σ ε) (env : Env) {p : Pending Q S}
    (other : ∀ q, p ≠ .atom q) (τ : σ) :
    ((control (fun _ _ => .ok []) S (⟨[p], τ⟩ : Branch Q σ S)).map
        ((firstForm (B₂ := Pending A)).agenda σ) id).map ((C.clauses.known env).blocks σ) id =
      control atomic S ⟨[p.map (C.value env)], τ⟩ := by
  have read : ∀ {S : Type} (goals : List (Pending Q S)),
      ((C.clauses.known env).blocks σ).read ((firstForm.agenda σ).read ⟨goals, τ⟩) =
        ⟨goals.map (Pending.map (C.value env)), τ⟩ := fun goals => known_first env goals τ
  cases p with
  | atom q => exact absurd rfl (other q)
  | fail => rfl
  | commit s => rfl
  | disj l r s =>
      simp only [control, Move.map, List.map_cons, List.map_nil, Reading.item_inr, read,
        List.append_nil, Pending.map, Body.goals_map]
  | ifThen t y s =>
      simp only [control, Move.map, List.map_cons, List.map_nil, Reading.item_inr, read,
        List.append_nil, List.map_append, Pending.map, Body.goals_map]
  | ifThenElse t y n s =>
      simp only [control, Move.map, List.map_nil, read, List.append_nil, List.map_append,
        List.map_cons, Pending.map, Body.goals_map]
  | softIfThenElse t y n s =>
      simp only [control, Move.map, List.map_nil, read, List.append_nil, List.map_append,
        List.map_cons, Pending.map, Body.goals_map]

/-- The atomic goals of a condition, read. -/
theorem atoms_read {t : Body Q} {qs : List Q} (only : t.atoms = some qs) (env : Env) (s : S) :
    (t.map (C.value env)).goals s = qs.map fun q => .atom (C.value env q) := by
  rw [Body.goals_map, Body.goals_atoms only, List.map_map]
  rfl

/-- **Clause bodies are done as the search does them**, if the compiler is right about the atomic
goals. -/
theorem sound {atomic : List σ → Atomic A σ ε} (right : C.Right atomic) :
    C.clauses.Sound (prologLanguage atomic) where
  step := by
    intro found env p τ move stepped K
    have opened : (∀ q, p ≠ .atom q) →
        move = (control (fun _ _ => .ok []) Cover ⟨[p], τ⟩).map (firstForm.agenda σ) id →
          AmountsTo (prologLanguage atomic).rules found
            ⟨(((C.clauses.look env).read p).goals) ++ K, τ⟩
            ((prologLanguage atomic).andThen K
              (move.map ((C.clauses.known env).blocks σ) id)) := by
      rintro other rfl
      refine CompiledClauses.amountsTo_act (prologLanguage_natural atomic)
        (b := (C.clauses.look env).read p) ?_ K
      rw [control_known (atomic found) env other]
      exact (GoalLanguage.andThen_nil _ _).symm
    have whole : (prologLanguage atomic).rules = fun found => control (atomic found) :=
      prologLanguage_rules atomic
    have chosen : ∀ (y n : Body Q) (s : Cover) (o : Outcome σ ε),
        (prologLanguage atomic).andThen K ((o.choose ((y.goals s).map firstForm.read)
            ((n.goals s).map firstForm.read) τ : Move (Agenda (EitherForm (Pending Q) (Pending A)) σ)
              σ ε Cover).map ((C.clauses.known env).blocks σ) id) =
          o.choose ((y.map (C.value env)).goals s ++ K) ((n.map (C.value env)).goals s ++ K) τ := by
      intro y n s o
      cases o with
      | yes υ => simp only [Outcome.choose, Move.map, known_body]; rfl
      | no => simp only [Outcome.choose, Move.map, known_body]; rfl
      | raise e => simp only [Outcome.choose, Move.map, GoalLanguage.andThen, prologLanguage_unwind]
    have left : ∀ (goals : List (Pending Q Cover)) (o : Outcome σ ε),
        (prologLanguage atomic).andThen K ((o.leaves (goals.map firstForm.read) :
            Move (Agenda (EitherForm (Pending Q) (Pending A)) σ) σ ε Cover).map
              ((C.clauses.known env).blocks σ) id) =
          o.leaves (goals.map (Pending.map (C.value env)) ++ K) := by
      intro goals o
      cases o with
      | yes υ => simp only [Outcome.leaves, Move.map, known_first]; rfl
      | no => rfl
      | raise e => simp only [Outcome.leaves, Move.map, GoalLanguage.andThen, prologLanguage_unwind]
    have one := right.atOnce found env
    change C.step found Cover env p τ = some move at stepped
    cases p with
    | atom q =>
        simp only [CompiledBodies.step, Option.map_eq_some_iff] at stepped
        obtain ⟨o, did, rfl⟩ := stepped
        have nothing := left [] o
        simp only [List.map_nil, List.nil_append] at nothing
        rw [nothing, whole]
        exact atom_amountsTo (one q τ o did) K
    | ifThenElse t y n s =>
        simp only [CompiledBodies.step] at stepped
        cases tests : t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none =>
            rw [tests] at stepped
            exact opened (by simp) (Option.some.inj stepped).symm
        | some o =>
            rw [tests] at stepped
            obtain ⟨qs, only, all⟩ := Option.bind_eq_some_iff.mp tests
            rw [← Option.some.inj stepped, chosen, whole]
            exact ifThenElse_amountsTo one (fun s => atoms_read only env s) all _ _ s K
    | softIfThenElse t y n s =>
        simp only [CompiledBodies.step] at stepped
        cases tests : t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none =>
            rw [tests] at stepped
            exact opened (by simp) (Option.some.inj stepped).symm
        | some o =>
            rw [tests] at stepped
            obtain ⟨qs, only, all⟩ := Option.bind_eq_some_iff.mp tests
            rw [← Option.some.inj stepped, chosen, whole]
            exact softIfThenElse_amountsTo one (fun s => atoms_read only env s) all _ _ s K
    | ifThen t y s =>
        simp only [CompiledBodies.step] at stepped
        cases tests : t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none =>
            rw [tests] at stepped
            exact opened (by simp) (Option.some.inj stepped).symm
        | some o =>
            rw [tests] at stepped
            obtain ⟨qs, only, all⟩ := Option.bind_eq_some_iff.mp tests
            rw [← Option.some.inj stepped, left, whole, ← Body.goals_map]
            exact ifThen_amountsTo one (fun s => atoms_read only env s) all _ s K
    | fail => exact opened (by simp) (Option.some.inj stepped).symm
    | commit s => exact opened (by simp) (Option.some.inj stepped).symm
    | disj l r s => exact opened (by simp) (Option.some.inj stepped).symm
  pick := by
    intro found S env a τ call rules picked
    have entered : ∀ a' : Q ⊕ A, C.pick found env a' τ = some (call, rules) →
        control (atomic found) S ⟨[.atom (a'.elim (C.value env) id)], τ⟩ =
          .split ((rules.filterMap (C.clauses.enter call τ)).map fun x =>
            .inr (rename (fun _ => none) (((C.clauses.known x.1).blocks σ).read x.2))) := by
      intro a' picked
      have enters : rules.filterMap (C.clauses.enter call τ) =
          (rules.filterMap (C.enter call τ)).map fun x =>
            (x.1, ⟨(x.2.1.goals ()).map firstForm.read, x.2.2⟩) := (List.map_filterMap ..).symm
      simp only [control, right.pick found env a' τ call rules picked]
      refine congrArg Move.split ?_
      rw [enters, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      have read := known_body (C := C) x.1 x.2.1 () x.2.2
      simp only [Function.comp_apply, List.map_nil, List.append_nil]
      exact congrArg Sum.inr (by rw [read, rename_branch, Body.map_goals])
    rcases a with p | p
    · cases p with
      | atom q => exact entered (.inl q) picked
      | _ => cases picked
    · cases p with
      | atom a => exact entered (.inr a) picked
      | _ => cases picked

/-- The names of scopes play no part in it. -/
theorem natural (C : CompiledBodies Q A Env Call Rule σ ε) : C.clauses.Natural where
  step := by
    intro found S T f env p τ
    change C.step found T env (rename f p) τ = (C.step found S env p τ).map (Move.rename f)
    have opened : ∀ p : Pending Q S,
        (control (ε := ε) (fun _ _ => .ok []) T ⟨[rename f p], τ⟩).map
            ((firstForm (B₂ := Pending A)).agenda σ) id =
          ((control (fun _ _ => .ok []) S ⟨[p], τ⟩).map (firstForm.agenda σ) id).rename f := by
      intro p
      rw [← Move.map_rename]
      exact congrArg (fun move => Move.map _ _ move)
        (control_natural (fun _ _ => .ok []) S T f ⟨[p], τ⟩)
    have goals : ∀ (b : Body Q) (s : S),
        (b.goals (f s)).map (firstForm (B₂ := Pending A)).read =
          ((b.goals s).map (firstForm (B₂ := Pending A)).read).map (rename f) := by
      intro b s
      rw [← Body.map_goals, List.map_map, List.map_map]
      rfl
    cases p with
    | atom q =>
        change (C.atOnce found env q τ).map _ = ((C.atOnce found env q τ).map _).map _
        rw [Option.map_map]
        refine congrArg (fun g => (C.atOnce found env q τ).map g) (funext fun o => ?_)
        cases o <;> rfl
    | ifThenElse t y n s =>
        change (match t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
          | some o => _
          | none => _) = _
        simp only [CompiledBodies.step]
        cases t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none => exact congrArg some (opened (.ifThenElse t y n s))
        | some o =>
            simp only [goals, Option.map_some, Option.some.injEq]
            cases o <;> rfl
    | softIfThenElse t y n s =>
        change (match t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
          | some o => _
          | none => _) = _
        simp only [CompiledBodies.step]
        cases t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none => exact congrArg some (opened (.softIfThenElse t y n s))
        | some o =>
            simp only [goals, Option.map_some, Option.some.injEq]
            cases o <;> rfl
    | ifThen t y s =>
        change (match t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
          | some o => _
          | none => _) = _
        simp only [CompiledBodies.step]
        cases t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none => exact congrArg some (opened (.ifThen t y s))
        | some o =>
            simp only [goals, Option.map_some, Option.some.injEq]
            cases o <;> rfl
    | fail => exact congrArg some (opened .fail)
    | commit s => exact congrArg some (opened (.commit s))
    | disj l r s => exact congrArg some (opened (.disj l r s))
  pick := by
    intro found S T f env a τ
    rcases a with p | p <;> cases p <;> rfl

/-- Clause bodies keep scopes nested. -/
theorem nests (C : CompiledBodies Q A Env Call Rule σ ε) :
    C.clauses.Nests (fun _ => Pending.uses) fun _ => Pending.uses where
  look env S p := (List.append_nil _).trans (Pending.uses_map (C.value env) p)
  mentions mentioned := Pending.mentions_uses mentioned
  step := by
    intro found env τ p move j rest stepped nested
    change C.step found Height env p τ = some move at stepped
    have same : ∀ goals : List (Pending Q Height),
        (goals.map (firstForm (B₂ := Pending A)).read).flatMap
          (CompiledClauses.usesOf (fun _ => Pending.uses) (fun _ => Pending.uses) Height) =
            goals.flatMap Pending.uses := by
      intro goals
      rw [List.flatMap_map]
      rfl
    have opened : some ((control (fun _ _ => .ok []) Height ⟨[p], τ⟩).map (firstForm.agenda σ) id) =
        some move → move.Keeps (fun j b => Nested j (b.goals.flatMap (CompiledClauses.usesOf
          (fun _ => Pending.uses) (fun _ => Pending.uses) Height) ++ rest)) j := by
      intro is
      rw [← Option.some.inj is]
      refine Move.Keeps.read (firstForm.agenda σ) ?_
        ((prologLanguage_nests (ε := ε) fun _ _ _ => .ok []).act found τ nested)
      intro j b here
      change Nested j ((b.goals.map firstForm.read).flatMap _ ++ rest)
      rwa [same]
    have chosen : ∀ (y n : Body Q) (s : Height) (o : Outcome σ ε), Nested j (.cut s :: rest) →
        (o.choose ((y.goals s).map firstForm.read) ((n.goals s).map firstForm.read) τ :
          Move (Agenda (EitherForm (Pending Q) (Pending A)) σ) σ ε Height).Keeps
            (fun j b => Nested j (b.goals.flatMap (CompiledClauses.usesOf
              (fun _ => Pending.uses) (fun _ => Pending.uses) Height) ++ rest)) j := by
      intro y n s o nested
      cases o with
      | yes υ =>
          change Nested j (((y.goals s).map firstForm.read).flatMap _ ++ rest)
          rw [same]
          exact Body.goals_nested nested y
      | no =>
          change Nested j (((n.goals s).map firstForm.read).flatMap _ ++ rest)
          rw [same]
          exact Body.goals_nested nested n
      | raise e => trivial
    cases p with
    | atom q =>
        simp only [CompiledBodies.step, Option.map_eq_some_iff] at stepped
        obtain ⟨o, -, rfl⟩ := stepped
        cases o with
        | yes υ => exact nested
        | no =>
            intro b member
            simp at member
        | raise e => trivial
    | ifThenElse t y n s =>
        simp only [CompiledBodies.step] at stepped
        cases tests : t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none =>
            rw [tests] at stepped
            exact opened stepped
        | some o =>
            rw [tests] at stepped
            rw [← Option.some.inj stepped]
            exact chosen y n s o nested
    | softIfThenElse t y n s =>
        simp only [CompiledBodies.step] at stepped
        cases tests : t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none =>
            rw [tests] at stepped
            exact opened stepped
        | some o =>
            rw [tests] at stepped
            rw [← Option.some.inj stepped]
            exact chosen y n s o nested
    | ifThen t y s =>
        simp only [CompiledBodies.step] at stepped
        cases tests : t.atoms.bind fun qs => allAtOnce (C.atOnce found env) qs τ with
        | none =>
            rw [tests] at stepped
            exact opened stepped
        | some o =>
            rw [tests] at stepped
            rw [← Option.some.inj stepped]
            cases o with
            | yes υ => exact chosen y y s (.yes υ) nested
            | no =>
                intro b member
                simp at member
            | raise e => trivial
    | fail => exact opened stepped
    | commit s => exact opened stepped
    | disj l r s => exact opened stepped

/-- **Compiled clause bodies are admissible** in every search with Prolog's control, if the compiler
is right about the atomic goals and never picks more than `most` clauses for one. -/
theorem admissible {atomic : List σ → Atomic A σ ε} {most : ℕ} (right : C.Right atomic)
    (few : ∀ (found : List σ) (env : Env) (a : Q ⊕ A) (τ : σ) (call : Call) (rules : List Rule),
      C.pick found env a τ = some (call, rules) → rules.length ≤ most) :
    C.clauses.Admissible (prologLanguage atomic) (fun _ => Pending.uses) (fun _ => Pending.uses)
      most where
  language := prologLanguage_natural atomic
  languageNests := prologLanguage_nests atomic
  names := C.natural
  nests := C.nests
  sound := sound right
  bounded := by
    intro found env a τ call rules picked
    rcases a with p | p
    · cases p with
      | atom q => exact few found env (.inl q) τ call rules picked
      | _ => cases picked
    · cases p with
      | atom a => exact few found env (.inr a) τ call rules picked
      | _ => cases picked

end CompiledBodies

/-! ## Programs -/

section Programs

variable {Term Store Rel Op ε : Type} (L : TemplateLanguage Term) (S : StoreAlgebra Term Store Op)

/-- An atomic goal of a clause, over the slots of the clause. -/
abbrev Written (L : TemplateLanguage Term) (Rel Op : Type) : Type := Σ k, Atom Rel Op (L.Tmpl k)

/-- The frame of a clause, one value for each slot. Nothing refers to the others. -/
def frameOf [Inhabited Term] {k : ℕ} (frame : Fin k → Term) : ℕ → Term := fun i =>
  if inside : i < k then frame ⟨i, inside⟩ else default

theorem frameOf_slots [Inhabited Term] {k : ℕ} (frame : Fin k → Term) :
    (fun i : Fin k => frameOf frame i.val) = frame := by
  funext i
  simp only [frameOf, i.isLt, dite_true, Fin.eta]

/-- **What is compiled, and when it is used.** `current found rel`: the procedure `rel` runs compiled
after the answers `found`. `clauses`: the clauses that are tried for a call. `able`: the machine does
this test, primitive or unification itself. -/
structure Plan (L : TemplateLanguage Term) (Store Rel Op : Type) where
  current : List Store → Rel → Bool
  clauses : Rel → List Term → Store → List (Rule L (Text L Rel Op))
  able : List Store → Local Term Op → Store → Bool

/-- **When a plan is right**: where it says that a procedure is current, the procedure is known, and
the clauses that are tried are those of the program now, but for some that would not be entered.
Nothing is asked of `able`. -/
structure Plan.Right [DecidableEq Rel] (plan : Plan L Store Rel Op)
    (W : World L Store Rel Op ε (Text L Rel Op)) : Prop where
  known : ∀ found rel, plan.current found rel = true → (W.errors found).unknown rel = none
  clauses : ∀ found rel, plan.current found rel = true → ∀ args τ,
    (plan.clauses rel args τ).filterMap (enterOne S args τ) =
      enter L S (W.program found) rel args τ

variable [Inhabited Term]

/-- **The compiled clauses of a plan.** The frame of a clause has the terms of its variables, and a
call has the terms of its arguments. -/
def Plan.bodies (plan : Plan L Store Rel Op) (R : List Store → Errors Term Store Rel Op ε) :
    CompiledBodies (Written L Rel Op) (Atom Rel Op Term) (ℕ → Term) (List Term)
      (Rule L (Text L Rel Op)) Store ε where
  value env q := instAtom L (fun i => env i.val) q.2
  atOnce found env q τ :=
    match instAtom L (fun i => env i.val) q.2 with
    | .call _ _ => none
    | .op goal => if plan.able found goal τ then some (perform S (R found) goal τ) else none
  pick found env a τ :=
    match a.elim (fun q => instAtom L (fun i => env i.val) q.2) id with
    | .call rel args => if plan.current found rel then some (args, plan.clauses rel args τ) else none
    | .op _ => none
  enter args τ rule := (enterOne S args τ rule).map fun a =>
    (frameOf a.frame, a.body.map (Sigma.mk a.slots), a.store)

/-- The answers of the search are the stores. -/
abbrev searchGoals [DecidableEq Rel] (W : World L Store Rel Op ε (Text L Rel Op)) :
    GoalLanguage (Pending (Atom Rel Op Term)) Store Store ε :=
  prologLanguage fun found => solve L S (W.program found) (W.errors found)

omit [Inhabited Term] in
theorem searchGoals_rules [DecidableEq Rel] (W : World L Store Rel Op ε (Text L Rel Op)) :
    (searchGoals L S W).rules = prologRules L S W := prologLanguage_rules _

variable {L S}

theorem Plan.Right.bodies [DecidableEq Rel] {plan : Plan L Store Rel Op}
    {W : World L Store Rel Op ε (Text L Rel Op)} (right : plan.Right L S W) :
    (plan.bodies L S W.errors).Right fun found =>
      solve L S (W.program found) (W.errors found) where
  atOnce := by
    intro found env q τ o did
    simp only [Plan.bodies] at did ⊢
    cases goal : instAtom L (fun i => env i.val) q.2 with
    | call rel args => simp [goal] at did
    | op goal' =>
        simp only [goal] at did
        split at did
        · cases did
          simp only [solve]
          cases perform S (W.errors found) goal' τ <;> rfl
        · cases did
  pick := by
    intro found env a τ call rules picked
    simp only [Plan.bodies] at picked ⊢
    cases goal : a.elim (fun q => instAtom L (fun i => env i.val) q.2) id with
    | op goal' => simp [goal] at picked
    | call rel args =>
        simp only [goal] at picked
        split at picked
        · next current =>
            cases picked
            simp only [solve, right.known found rel current, ← right.clauses found rel current,
              List.map_filterMap, Option.map_map]
            refine congrArg (fun g => Except.ok (List.filterMap g _)) (funext fun rule => ?_)
            refine congrArg (fun g => Option.map g _) (funext fun a => ?_)
            simp only [Function.comp_apply, Prod.mk.injEq, and_true]
            have slots := frameOf_slots a.frame
            generalize frameOf a.frame = env' at slots
            rw [← slots]
            induction a.body <;> simp_all [Body.map]
        · cases picked

/-- A state of the machine: the branches that wait, and the frames of all of them. -/
abbrev ReferenceState (L : TemplateLanguage Term) (Store Rel Op ε : Type) : Type :=
  SharedStack (Activity (List Term) (Rule L (Text L Rel Op)) Store
      (EitherForm (Pending (Written L Rel Op)) (Pending (Atom Rel Op Term))))
    (GoalFrame (ℕ → Term) (EitherForm (Pending (Written L Rel Op)) (Pending (Atom Rel Op Term))))
    Store ε

/-- The start of a query, by reference to a frame of its own. -/
def startByReference (q : Query Term Store (Text L Rel Op)) : ReferenceState L Store Rel Op ε :=
  .start ⟨.run q.store (((q.body.map (Sigma.mk q.slots)).goals ()).map firstForm.read),
    [⟨frameOf q.frame, []⟩]⟩

variable [DecidableEq Rel] {plan : Plan L Store Rel Op} {W : World L Store Rel Op ε (Text L Rel Op)}
  {most : ℕ}

variable (S) in
/-- **The machine of a plan**: what the plan compiles runs compiled, and Prolog's search does the
rest, in the same state. -/
abbrev Plan.machine (plan : Plan L Store Rel Op) (W : World L Store Rel Op ε (Text L Rel Op))
    (keep : ℕ → ℕ → ℕ) : Machine (ReferenceState L Store Rel Op ε) (List Store × Option ε) :=
  sharedMachine keep ((plan.bodies L S W.errors).clauses.rules (searchGoals L S W))

/-- The clauses of a plan that is right are admissible in Prolog's search. -/
theorem Plan.Right.admissible (right : plan.Right L S W)
    (few : ∀ rel args τ, (plan.clauses rel args τ).length ≤ most) :
    (plan.bodies L S W.errors).clauses.Admissible (searchGoals L S W) (fun _ => Pending.uses)
      (fun _ => Pending.uses) most :=
  CompiledBodies.admissible right.bodies (by
    intro found env a τ call rules picked
    simp only [Plan.bodies] at picked
    split at picked
    · split at picked
      · cases picked
        exact few _ _ _
      · cases picked
    · cases picked)

/-- The machine and Prolog's search at the start of a query belong together. -/
theorem Plan.Right.start (right : plan.Right L S W)
    (few : ∀ rel args τ, (plan.clauses rel args τ).length ≤ most)
    (q : Query Term Store (Text L Rel Op)) :
    (plan.bodies L S W.errors).clauses.Related (fun _ => Pending.uses) (fun _ => Pending.uses) most
      0 (startByReference q) (prologStart q) := by
  have related := CompiledClauses.related_start (right.admissible few) (frameOf q.frame)
    ⟨((q.body.map (Sigma.mk q.slots)).goals ()).map firstForm.read, q.store⟩
  have read := CompiledBodies.known_body (C := plan.bodies L S W.errors) (frameOf q.frame)
    (q.body.map (Sigma.mk q.slots)) () q.store
  have body : (q.body.map (Sigma.mk q.slots)).map ((plan.bodies L S W.errors).value
      (frameOf q.frame)) = q.body.map (instAtom L q.frame) := by
    have slots := frameOf_slots q.frame
    simp only [Plan.bodies]
    generalize frameOf q.frame = env' at slots
    rw [← slots]
    induction q.body <;> simp_all [Body.map]
  have start : Progress.start ⟨(q.body.map (instAtom L q.frame)).goals (), q.store⟩ =
      (prologStart q : PrologState Term Store Rel Op ε) := by
    simp only [Progress.start, prologStart, rename_branch, Body.map_goals]
  rw [read, body, start] at related
  exact related

/-- **Compiled clauses and Prolog's search, call by call, are Prolog's search**, for every program,
every query, and every plan that is right: whatever is compiled, whatever the machine leaves to the
search, and however they call each other. If at most `most` clauses are tried for a call, the machine
makes at most `2 * (most + 2)` steps for one of the search. -/
theorem prolog_by_reference (right : plan.Right L S W)
    (few : ∀ rel args τ, (plan.clauses rel args τ).length ≤ most) {keep : ℕ → ℕ → ℕ}
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (q : Query Term Store (Text L Rel Op)) :
    GoesOnFor (plan.machine S W keep) (progressMachine addresses (prologRules L S W))
      (2 * (most + 2)) 0 (startByReference q) (prologStart q) := by
  rw [← searchGoals_rules]
  exact (CompiledClauses.goes_on (right.admissible few) enough).goesOnFor (right.start few q)

/-- **The machine may take over from Prolog's search in the middle**, from any state in which a
stack of its branches can be: the goals that wait stay as they are, and the scopes keep their
heights. -/
theorem prolog_taken_over (right : plan.Right L S W)
    (few : ∀ rel args τ, (plan.clauses rel args τ).length ≤ most) {keep : ℕ → ℕ → ℕ}
    (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    {m : Stack Store (Branch (Atom Rel Op Term) Store Height) ε}
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap Pending.uses)) m.search.pending) :
    GoesOnFor (plan.machine S W keep) (progressMachine addresses (prologRules L S W))
      (2 * (most + 2)) (dead m.places) (.takeOver CompiledClauses.onStack m)
      m.search.readdress := by
  rw [← searchGoals_rules]
  exact CompiledClauses.takes_over (right.admissible few) enough stacked

/-- **Which of two plans is used may be decided anew before every step**, on any ground: `use` sees
the state and whatever `after` has noted down of the states before. So a machine may stop using
compiled clauses in the middle of a search, and take them up again. -/
theorem prolog_as_decided {plan' : Plan L Store Rel Op} (right : plan.Right L S W)
    (right' : plan'.Right L S W) (few : ∀ rel args τ, (plan.clauses rel args τ).length ≤ most)
    (few' : ∀ rel args τ, (plan'.clauses rel args τ).length ≤ most) {keep keep' : ℕ → ℕ → ℕ}
    (enough : ∀ n l, n ≤ l → n ≤ keep n l) (enough' : ∀ n l, n ≤ l → n ≤ keep' n l) {N : Type}
    (use : N → ReferenceState L Store Rel Op ε → Bool)
    (after : N → ReferenceState L Store Rel Op ε → N) (note : N)
    (q : Query Term Store (Text L Rel Op)) :
    GoesOnFor ((plan.machine S W keep).deciding (plan'.machine S W keep') use after)
      (progressMachine addresses (prologRules L S W)) (2 * (most + 2)) 0
      (note, startByReference q) (prologStart q) := by
  rw [← searchGoals_rules]
  exact (CompiledClauses.decides (right.admissible few)
    (step := (plan'.bodies L S W.errors).clauses.step)
    (pick := (plan'.bodies L S W.errors).clauses.pick) (right'.admissible few') enough enough' use
      after).goesOnFor (x := (note, startByReference q)) (right.start few q)

end Programs

/-! ## Axioms -/

#print axioms prologLanguage_rules
#print axioms prologLanguage_nests
#print axioms ifThenElse_amountsTo
#print axioms softIfThenElse_amountsTo
#print axioms ifThen_amountsTo
#print axioms CompiledBodies.sound
#print axioms CompiledBodies.admissible
#print axioms Plan.Right.bodies
#print axioms prolog_by_reference
#print axioms prolog_taken_over
#print axioms prolog_as_decided

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
