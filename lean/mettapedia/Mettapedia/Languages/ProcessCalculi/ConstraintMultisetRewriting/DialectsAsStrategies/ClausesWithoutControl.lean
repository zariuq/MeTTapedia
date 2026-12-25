module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithControl

/-!
# Definite clauses are the clauses without control

`ClausesAsEquations` runs clauses whose bodies are lists of calls. This module shows that it is the
part of `ClausesWithControl` that uses no control. A list of calls is a clause body (`calls`), and
then nothing is new: there is one search and one machine, and what is proved of clauses with control
holds of definite clauses as they were.

## What is proved

* `prologStep_definite`, `prologRun_definite`: Prolog's search with control is, on definite clauses,
  the depth-first search of the tree, step for step, at the same nodes, and no error is raised.
* `code_bodyCode`: the two compilers agree on the bodies of definite clauses, last calls included.
* `equationStep_definite`, `machineAt_definite`, `equationRun_definite`: the machine with control
  is, on these equations, the equation machine, step for step: the same tasks, the same return
  frames with the same slots, and the same answers. The scopes that its tasks carry are never used.
* `admissible_without_control`: so `ClausesAsEquations.definite_clauses_admissible` follows from
  `clauses_with_control_admissible`.

## What is not covered

The equation language has a test, `ite`, that no definite clause uses. It is not the if-then-else of
Prolog: where a test has no value, for example the comparison of an atom with a number, `ite` fails
the whole call, while here the branch of `else` runs unless the test raises an error. A control
program in `ClausesWithControlControls` shows the difference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs argsSupport frameSupport activate inspectCode
    resumeControl compiled unifyAll capture reconstruct)
open Mettapedia.GSLT.Dynamics.ObservationQualified
open Search (Space Config Policy)
open Search.Commitment
open ClausesAsEquations (Truth Clause ClauseProgram StrictRun asSequence asSequenceOrError
  Translated FrameTranslated)

namespace Definite

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term}

/-! ## The clauses -/

/-- A list of calls as a clause body. -/
def calls {X : Type} : List (Rel × List X) → Body (Atom Rel Op X)
  | [] => .nil
  | goal :: goals => .atom (.call goal.1 goal.2) (calls goals)

theorem calls_goals {X T : Type} (s : T) (goals : List (Rel × List X)) :
    (calls goals : Body (Atom Rel Op X)).goals s =
      goals.map fun goal => .atom (.call goal.1 goal.2) := by
  induction goals with
  | nil => rfl
  | cons goal goals ih => simp only [calls, Body.goals, ih, List.map_cons]

theorem calls_map {k : ℕ} (frame : Fin k → Term) (goals : List (Rel × List (L.Tmpl k))) :
    (calls goals : Body (Atom Rel Op (L.Tmpl k))).map (instAtom L frame) =
      calls (ClausesAsEquations.instGoals L frame goals) := by
  induction goals with
  | nil => rfl
  | cons goal goals ih =>
      simp only [calls, Body.map, ih, ClausesAsEquations.instGoals, List.map_cons]
      rfl

/-- A definite clause as a clause. -/
def rule (c : Clause L Rel) : Rule L (Text L Rel Op) := ⟨c.slots, c.params, calls c.body⟩

/-- A definite program as a program. -/
def program (P : ClauseProgram L Rel) : Program L Rel (Text L Rel Op) :=
  P.map fun c => (c.1, rule c.2)

/-- A query of a definite program that its caller may change, as an input. Nothing raises an
error. -/
def input (i : ClausesAsEquations.Input L Store Rel) : Input L Store Rel Op ε (Text L Rel Op) where
  world := ⟨fun answers => program (i.1 answers), fun _ => Errors.none⟩
  query := ⟨i.2.slots, calls i.2.body, i.2.frame, i.2.store⟩

/-! ## Prolog's search -/

section Prolog

/-- A list of goals and its store as a branch. It mentions no scope. -/
def branch {S : Type} (b : List (ClausesAsEquations.Goal Term Rel) × Store) :
    Branch (Atom Rel Op Term) Store S :=
  ⟨b.1.map fun goal => .atom (.call goal.1 goal.2), b.2⟩

theorem rename_definite {S S' : Type} (f : S → S')
    (b : List (ClausesAsEquations.Goal Term Rel) × Store) :
    rename f (branch b : Branch (Atom Rel Op Term) Store S) = branch b := by
  simp only [branch, rename_branch, List.map_map]
  rfl

/-- **A state of the search of definite clauses as a state of the search with control**: the same
branches, at the same nodes of the tree. -/
def search (c : ClausesAsEquations.PrologState Term Store Rel) : PrologState Term Store Rel Op ε :=
  ⟨c.found.map Prod.snd, c.pending.map fun e => (e.1, Sum.map id branch e.2), none⟩

theorem children_branch
    (space : Space (List (ClausesAsEquations.Goal Term Rel) × Store) Store) (w : List ℕ)
    (b : List (ClausesAsEquations.Goal Term Rel) × Store) :
    (space.children w b).map (fun e => (e.1, Sum.map id branch e.2)) =
      (addresses.place w 0 ((space.unfold b).map (Sum.map id branch)) :
        List (List ℕ × (Store ⊕ Branch (Atom Rel Op Term) Store (List ℕ)))) := by
  have plain : space.children w b =
      addresses.place (B := Plain (List (ClausesAsEquations.Goal Term Rel) × Store)) w 0
        (space.unfold b) := by
    have laid := place_addresses w (space.unfold b) 0
    simp only [Nat.zero_add] at laid
    exact laid.symm
  rw [plain]
  refine place_map (B := Plain (List (ClausesAsEquations.Goal Term Rel) × Store)) addresses w
    (Sum.map id branch) (Sum.map id branch) (fun x => ?_) (space.unfold b) 0
  rcases x with a | b'
  · rfl
  · exact congrArg Sum.inr (rename_definite (addresses.inSplit w) b').symm

variable [DecidableEq Rel] {S : StoreAlgebra Term Store Op}

/-- The clauses that a goal enters, and what it leaves of them. -/
theorem enter_program (P : ClauseProgram L Rel) (rel : Rel) (args : List Term) (σ : Store) :
    (enter L S (program P : Program L Rel (Text L Rel Op)) rel args σ).map
        (fun a => (a.body.map (instAtom L a.frame), a.store)) =
      (ClausesAsEquations.enter L S P (rel, args) σ).map fun b => (calls b.1, b.2) := by
  simp only [enter, program, ClausesAsEquations.enter, List.filter_map, List.filterMap_map,
    List.map_filterMap, Option.map_map, Function.comp_def, rule, calls_map]

/-- **Step for step the same search.** -/
theorem prologStep_definite (P : List Store → ClauseProgram L Rel)
    (c : ClausesAsEquations.PrologState Term Store Rel) :
    prologStep L S (⟨fun answers => program (P answers), fun _ => Errors.none⟩ :
        World L Store Rel Op ε (Text L Rel Op)) (search c) =
      search (ClausesAsEquations.prologStep L S P c) := by
  rcases c with ⟨found, _ | ⟨⟨w, a | ⟨goals, σ⟩⟩, rest⟩⟩
  · rfl
  · simp [search, prologStep, step, ClausesAsEquations.prologStep, Space.step]
  · have opened := children_branch (Op := Op)
      (ClausesAsEquations.sldOpen L S (P (found.map Prod.snd))) w (goals, σ)
    simp only [search, prologStep, ClausesAsEquations.prologStep, Space.step, Policy.dfs,
      List.map_append, opened, List.map_cons, step, Sum.map_inr, prologRules]
    cases goals with
    | nil => rfl
    | cons goal goals =>
        simp only [branch, List.map_cons, control, solve, Errors.none, enter_program, Naming.act,
          List.map_map, ClausesAsEquations.sldOpen, Function.comp_def, calls_goals, rename_atom,
          Sum.map_inr, List.map_append]

omit [DecidableEq Rel] in
theorem search_start (q : ClausesAsEquations.Query L Store Rel) :
    (prologStart ⟨q.slots, calls q.body, q.frame, q.store⟩ : PrologState Term Store Rel Op ε) =
      search (ClausesAsEquations.prologStart q) := by
  simp only [prologStart, calls_map, calls_goals]
  rfl

theorem prologAt_definite (i : ClausesAsEquations.Input L Store Rel) (k : ℕ) :
    prologAt S (input i : Input L Store Rel Op ε (Text L Rel Op)) k =
      search
        ((ClausesAsEquations.prologStep L S i.1)^[k] (ClausesAsEquations.prologStart i.2)) := by
  have along := (Function.Semiconj.iterate_right
    (f := (search : _ → PrologState Term Store Rel Op ε))
    (fun c => (prologStep_definite (S := S) (ε := ε) i.1 c).symm) k).eq
      (ClausesAsEquations.prologStart i.2)
  rw [← search_start] at along
  exact along.symm

/-- **The meaning of a query of definite clauses is what it was**, and no error is raised. -/
theorem prologRun_definite (i : ClausesAsEquations.Input L Store Rel) :
    prologRun S (input i : Input L Store Rel Op ε (Text L Rel Op)) =
      ⟨ClausesAsEquations.prologRun L S i, fun _ => none⟩ := by
  simp only [prologRun, prologAt_definite, search, ClausesAsEquations.prologRun,
    List.map_eq_nil_iff, and_true]

end Prolog

/-! ## The equations -/

section Equations

/-- Code of the equation language as code of the machine with control. A test is a condition of one
goal; where it has no value, the equation language fails the whole call, and a condition takes
`else`. -/
def code {k : ℕ} : Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.Code L Rel Op k →
    Code L Rel Op k
  | .ret v => .ret v
  | .fail => .fail
  | .letCall p rel args body => .letE p (.call rel args) (code body)
  | .letPrim p op args body => .run (.prim op args p) (code body)
  | .bind p v body => .run (.unify p v) (code body)
  | .ite op args yes no => .branch [.test op args] (code yes) (code no)
  | .tail rel args => .call rel args

theorem support_code {k : ℕ}
    (c : Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.Code L Rel Op k) :
    (code c).support L = c.support L := by
  induction c with
  | ret v => rfl
  | fail => rfl
  | tail rel args => rfl
  | letCall p rel args body ih =>
      simp only [code, Code.support, ih,
        Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.Code.support]
  | letPrim p op args body ih =>
      simp only [code, Code.support, Local.support, ih,
        Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.Code.support]
      rw [Finset.union_comm (argsSupport L args)]
  | bind p v body ih =>
      simp only [code, Code.support, Local.support, ih,
        Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.Code.support]
  | ite op args yes no ihYes ihNo =>
      simp only [code, Code.support, localsSupport, Local.support, ihYes, ihNo, Finset.union_empty,
        Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.Code.support]

variable {S : StoreAlgebra Term Store Op}

/-- A call is a last call only if no goal follows it. -/
theorem before_calls (T : Truth L S) {k : ℕ} (first : Code L Rel Op k)
    (goal : Rel × List (L.Tmpl k)) (goals : List (Rel × List (L.Tmpl k))) :
    Code.before T.tmpl first (Body.code T (calls (goal :: goals))) =
      .letE T.tmpl first (Body.code T (calls (goal :: goals))) := by
  simp only [calls, Body.code]
  cases Body.code T (calls goals) <;> rfl

/-- The two compilers agree on the bodies of definite clauses. -/
theorem code_bodyCode (T : Truth L S) {k : ℕ} (goals : List (Rel × List (L.Tmpl k))) :
    code (ClausesAsEquations.bodyCode T goals) = Body.code T (calls goals) := by
  induction goals with
  | nil => rfl
  | cons goal goals ih =>
      cases goals with
      | nil => rfl
      | cons next rest =>
          rw [ClausesAsEquations.bodyCode, code, ih]
          exact (before_calls T (.call goal.1 goal.2) next rest).symm

/-- A return frame as a return frame of the machine with control. -/
def returnFrame
    (f : Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.ReturnFrame L Rel Op) :
    ReturnFrame L Rel Op Unit :=
  ⟨f.slots, .bind f.pattern (code f.body) (), [], f.captured⟩

/-- A task as a task of the machine with control. It names no scope. -/
def task (t : ClausesAsEquations.EquationTask L Rel Op Store) : Task L Rel Op Store Unit :=
  ⟨t.control.slots, t.control.frame, t.control.store, code t.control.code, (), [],
    t.returns.map returnFrame⟩

/-- **The two machines are in the same state**: the same answers, and the same tasks but for the
names of scopes, which the equation machine does not have. -/
structure Same (m : EquationState L Rel Op Store ε)
    (s : ClausesAsEquations.EquationState L Rel Op Store) : Prop where
  found : m.found = s.emitted.map Prod.snd
  places : m.places.map (Option.map (renameItem fun _ => ())) =
    s.frontier.map fun t => some (.inr (task t))
  raised : m.raised = none

variable [DecidableEq Rel]

/-- The equations of a definite program that its caller may change. -/
def equations (T : Truth L S) (P : List Store → ClauseProgram L Rel) :
    World L Store Rel Op ε (Code L Rel Op) :=
  ⟨fun answers => (program (P answers)).map fun rule => (rule.1, rule.2.map (Body.code T)),
    fun _ => Errors.none⟩

/-- A call enters the same equations. -/
theorem enter_equations (T : Truth L S) (P : ClauseProgram L Rel) (rel : Rel) (args : List Term)
    (σ : Store) :
    enter L S ((program P).map fun rule => (rule.1, rule.2.map (Body.code T))) rel args σ =
      (activate L S (ClausesAsEquations.equations T P) (rel, args, σ)).map fun a =>
        ⟨a.slots, a.frame, a.store, code a.code⟩ := by
  simp only [ClausesAsEquations.activate_equations, enter, program, List.map_map, List.filter_map,
    List.filterMap_map, List.map_filterMap, Option.map_map, Function.comp_def, rule, Rule.map,
    code_bodyCode]

omit [DecidableEq Rel] in
theorem support_kept (T : Truth L S) {k : ℕ}
    (c : Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.Code L Rel Op k) :
    segmentsSupport L [(.bind T.tmpl (code c) () : Segment L Rel Op k Unit)] =
      frameSupport L T.tmpl c := by
  simp only [segmentsSupport, Segment.support, support_code, frameSupport, Finset.union_empty]

variable [Inhabited Term]

/-- **Step for step the same machine.** -/
theorem equationStep_definite (T : Truth L S) (P : List Store → ClauseProgram L Rel)
    {m : EquationState L Rel Op Store ε} {s : ClausesAsEquations.EquationState L Rel Op Store}
    (same : Same m s) (translated : Translated T s) :
    Same (equationStep L S (equations T P) m) (ClausesAsEquations.equationStep T P s) := by
  rcases m with ⟨found, places, raised⟩
  obtain ⟨sameFound, samePlaces, calm⟩ := same
  dsimp only at sameFound samePlaces calm
  subst calm
  rcases s with ⟨_ | ⟨⟨⟨⟩, ⟨k, code', frame, σ⟩, returns⟩, rest⟩, emitted⟩
  · obtain rfl : places = [] := List.map_eq_nil_iff.mp samePlaces
    exact ⟨sameFound, rfl, rfl⟩
  obtain ⟨⟨body, shape⟩, frames⟩ := translated _ (List.mem_cons_self ..)
  dsimp only at body shape frames
  subst shape
  obtain ⟨p, below, rfl, here, others⟩ := List.map_eq_cons_iff.mp samePlaces
  obtain ⟨x, rfl, unnamed⟩ := Option.map_eq_some_iff.mp here
  cases x with
  | inl a => simp at unnamed
  | inr b =>
  have named : rename (fun _ => ()) b =
      task (Store := Store) ⟨(), ⟨k, ClausesAsEquations.bodyCode T body, frame, σ⟩, returns⟩ :=
    Sum.inr.inj unnamed
  have answers : found.map Prod.snd = emitted.map fun a => a.2.2 := by
    rw [sameFound, List.map_map]
    rfl
  have natural : (equationRules L S (equations T P : World L Store Rel Op ε (Code L Rel Op))
      found).Natural := equationRules_natural _ found
  -- A call opens the same tasks in both machines.
  have opened (returns : List
        (Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.ReturnFrame L Rel Op))
      (rel : Rel) (args : List Term) (σ : Store)
      (move : equationRules L S (equations T P : World L Store Rel Op ε (Code L Rel Op)) found Unit
          (rename (fun _ => ()) b) =
        .split ((enter L S ((equations T P : World L Store Rel Op ε (Code L Rel Op)).program
            (found.map Prod.snd)) rel args σ).map fun a =>
          .inr ⟨a.slots, a.frame, a.store, a.body, none, [],
            (returns.map returnFrame).map (rename some)⟩)) :
      Same (equationStep L S (equations T P : World L Store Rel Op ε (Code L Rel Op))
          ⟨found, some (.inr b) :: below, none⟩)
        ⟨((compiled L S (ClausesAsEquations.equations T (P (emitted.map fun a => a.2.2)))).branches
          () (rel, args, σ)).map (fun next => ⟨next.1, next.2, returns⟩) ++ rest, emitted⟩ := by
    obtain ⟨places, next, unnamed⟩ :=
      stackStep_splits (below := below) (raised := none) natural move
    have back : (returns.map (rename some ∘ returnFrame)).map
        (rename (fun _ : Option Unit => ())) = returns.map returnFrame := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      rw [Function.comp_apply, Function.comp_apply, Scoped.rename_rename]
      exact Scoped.rename_id (returnFrame r)
    rw [equationStep, next]
    refine ⟨sameFound, ?_, rfl⟩
    dsimp only
    rw [List.map_append, List.map_append, unnamed, others]
    refine congrArg (· ++ _) ?_
    rw [equations, answers]
    simp only [enter_equations, compiled, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, renameItem_inr, task]
    change some (Sum.inr (⟨a.slots, a.frame, a.store, code a.code, (), [],
      (returns.map (rename some ∘ returnFrame)).map (rename fun _ : Option Unit => ())⟩ :
        Task L Rel Op Store Unit)) = _
    rw [back]
  rcases body with _ | ⟨g, _ | ⟨g', more⟩⟩
  · rcases returns with _ | ⟨⟨slots, pattern, rest', captured⟩, pending⟩
    · -- the last value is an answer
      have move : equationRules L S (equations T P : World L Store Rel Op ε (Code L Rel Op)) found
          Unit (rename (fun _ => ()) b) = .answer (L.inst T.tmpl frame, σ) := by
        rw [named]
        rfl
      rw [equationStep, stackStep_answer natural move]
      refine ⟨?_, others, rfl⟩
      change found ++ [_] = (emitted ++ [((), (L.inst T.tmpl frame, σ))]).map Prod.snd
      rw [List.map_append, sameFound]
      rfl
    · -- a value goes to the frame that waits for it
      obtain ⟨waits, g, more, continues⟩ := frames _ (List.mem_cons_self ..)
      dsimp only at waits continues
      subst waits
      have move : equationRules L S (equations T P : World L Store Rel Op ε (Code L Rel Op)) found
          Unit (rename (fun _ => ()) b) =
            .next ⟨slots, reconstruct captured, σ, code rest', (), [],
              pending.map returnFrame⟩ := by
        rw [named]
        change (match S.unify (L.inst T.tmpl (reconstruct captured)) (L.inst T.tmpl frame) σ with
          | some σ' => _
          | none => _) = _
        simp only [T.inst_tmpl, T.unify_self]
      obtain ⟨b₀, unnamed, next⟩ := stackStep_goes (below := below) (raised := none) natural move
      have old : ClausesAsEquations.equationStep T P
          ⟨⟨(), ⟨k, ClausesAsEquations.bodyCode T [], frame, σ⟩,
            ⟨slots, T.tmpl, rest', captured⟩ :: pending⟩ :: rest, emitted⟩ =
          ⟨⟨(), ⟨slots, rest', reconstruct captured, σ⟩, pending⟩ :: rest, emitted⟩ := by
        simp only [ClausesAsEquations.equationStep, Mettapedia.Machines.SharedContinuation.step,
          compiled, inspectCode, ClausesAsEquations.bodyCode, resumeControl, T.inst_tmpl,
          T.unify_self]
      rw [equationStep, next, old]
      refine ⟨sameFound, ?_, rfl⟩
      simp only [List.map_cons, Option.map_some, renameItem_inr, unnamed, others]
      rfl
  · -- a last call
    refine opened returns g.1 (instArgs L g.2 frame) σ ?_
    rw [named]
    rfl
  · -- a call whose rest waits
    refine opened (⟨k, T.tmpl, ClausesAsEquations.bodyCode T (g' :: more),
      capture frame (frameSupport L T.tmpl (ClausesAsEquations.bodyCode T (g' :: more)))⟩ ::
        returns) g.1 (instArgs L g.2 frame) σ ?_
    rw [named, List.map_cons, returnFrame, ← support_kept]
    rfl

omit [DecidableEq Rel] [Inhabited Term] in
/-- The two machines start in the same state. -/
theorem same_start (T : Truth L S) (i : ClausesAsEquations.Input L Store Rel) :
    Same (equationStart (compile T (input i : Input L Store Rel Op ε (Text L Rel Op))).query :
        EquationState L Rel Op Store ε)
      (ClausesAsEquations.equationStart T i.2) := by
  refine ⟨rfl, ?_, rfl⟩
  change [some (Sum.inr (⟨i.2.slots, i.2.frame, i.2.store, Body.code T (calls i.2.body), (), [],
    []⟩ : Task L Rel Op Store Unit))] = [some (.inr ⟨i.2.slots, i.2.frame, i.2.store,
      code (ClausesAsEquations.bodyCode T i.2.body), (), [], []⟩)]
  rw [code_bodyCode]

/-- **The machine of definite clauses is the machine with control on programs that use none**, step
for step. -/
theorem machineAt_definite (T : Truth L S) (i : ClausesAsEquations.Input L Store Rel) (n : ℕ) :
    Same (machineAt S (compile T (input i : Input L Store Rel Op ε (Text L Rel Op))) n)
        ((ClausesAsEquations.equationStep T i.1)^[n] (ClausesAsEquations.equationStart T i.2)) ∧
      Translated T
        ((ClausesAsEquations.equationStep T i.1)^[n] (ClausesAsEquations.equationStart T i.2)) := by
  induction n with
  | zero => exact ⟨same_start T i, ClausesAsEquations.translated_start T i.2⟩
  | succ n ih =>
      obtain ⟨same, translated⟩ := ih
      rw [machineAt, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨equationStep_definite T i.1 same translated,
        (ClausesAsEquations.equationStep_simulates T i.1 _ translated).2⟩

/-- To their callers they are the same run, and no error is raised. -/
theorem equationRun_definite (T : Truth L S) (i : ClausesAsEquations.Input L Store Rel) :
    equationRun S (compile T (input i : Input L Store Rel Op ε (Text L Rel Op))) =
      ⟨ClausesAsEquations.equationRun T i, fun _ => none⟩ := by
  have same (n : ℕ) := (machineAt_definite (ε := ε) T i n).1
  simp only [equationRun, ClausesAsEquations.equationRun, ClausesAsEquations.repeats_eq_iterate,
    StrictRun.mk.injEq, ClausesAsEquations.Run.mk.injEq]
  refine ⟨⟨funext fun n => ?_, funext fun n => ?_⟩, funext fun n => (same n).raised⟩
  · rw [(same n).found, List.map_map]
    rfl
  · have places := congrArg List.length (same n).places
    rw [List.length_map, List.length_map] at places
    refine propext ⟨fun ended => ?_, fun ended => ⟨?_, (same n).raised⟩⟩
    · rw [ended.1] at places
      exact List.length_eq_zero_iff.mp places.symm
    · rw [ended] at places
      exact List.length_eq_zero_iff.mp places

/-- **What is proved of clauses with control holds of definite clauses as they were.** This is
`ClausesAsEquations.definite_clauses_admissible`, got back from
`clauses_with_control_admissible`. -/
theorem admissible_without_control (T : Truth L S) :
    ClausesAsEquations.Evaluator.equations ∈
      Applicability.available (ClausesAsEquations.evaluate (Rel := Rel) T)
        (ClausesAsEquations.prologRun L S) (asSequence Store) Set.univ := by
  intro i _ question
  have same := clauses_with_control_admissible (ε := Empty) T (Set.mem_univ (input i))
    (.inl question)
  rw [prologRun_definite] at same
  change (asSequenceOrError Store Empty).read (.inl question)
    (equationRun S (compile T (input i))) = _ at same
  rw [equationRun_definite] at same
  exact same

end Equations

/-! ## Axioms -/

#print axioms prologStep_definite
#print axioms prologRun_definite
#print axioms code_bodyCode
#print axioms equationStep_definite
#print axioms machineAt_definite
#print axioms equationRun_definite
#print axioms admissible_without_control

end Definite

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
