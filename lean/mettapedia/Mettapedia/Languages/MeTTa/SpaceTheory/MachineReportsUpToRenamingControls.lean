module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsUpToRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples

/-!
# One fresh renaming per lookup is not enough for HE

HE's lookup renames each matching equation by **any** injective renaming that avoids the names
visible to the query (`Steps.AlphaVariantRel`), independently for each stored row. Two rows may
therefore receive the same fresh name or different ones, and both choices are lookups of HE. The
choice is observable: collecting the answers of the two rows into one value reports a value with
one variable in the first case and two in the second, and no renaming identifies them.

The fixture is a space holding `(= a $x)` and `(= a $y)` with the binding-snapshot service.

* `frontier`, `lookup_steps`: for **all** fresh names `first` and `second`, the lookup of `a` steps
  to the work renaming `$x` to `$first` and `$y` to `$second`.
* `shared_not_renamed`, `raw_not_renamed`: the lookup's targets are not related by one renaming of
  the configuration when the rows share a fresh name in one and not in the other, nor when a fresh
  name equals the stored row's name in one and not in the other.
* `one_frontier_cannot_follow`: hence **no enumeration whose machine has at most one firing at the
  lookup follows HE's evaluation up to renaming of configurations** (`Follows`, `RenamedBy`).
* `collapse_reports`: `(collapse-bind (eval a))` reports `(($first 0) ($second 1))` for all fresh
  names; `shared_not_equivalent`: the report with a shared name is not equivalent to one with
  distinct names, at any set of visible names. So the reports of HE's evaluation form at least
  two classes that differ only in the fresh names of one lookup (`two_report_classes`), and
  `same_sharing_equivalent`: within a sharing pattern all choices are equivalent.
* `capturing_name_not_a_lookup`, `captured_not_equivalent`: **control**: a fresh-name supply that may
  return a visible name produces no lookup of HE, and its answer is not equivalent to HE's.
* `follows_eq_fails`: following HE up to equality fails at the single-equation lookup for every
  enumeration; this is `Enumerations.HEFrontier.machine_misses_a_lookup`, the reason the exact
  report equality of `he_machine_reports_iff` is out of reach
  (`Enumerations.HEFrontier.complete_unsatisfiable`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.UpToRenaming.Controls

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Trace observe)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm nodes batches)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (matcher answers bagOf)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Policy Result WorldEnvironment CaptureRowsRel)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge (semanticLoopFree_empty)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task Continuation WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (WorldStepWith worldObserve)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Condition)
open HEFocused (Focus)
open HESnapshotPaths (here)
open HESnapshotExamples (env code snapshots)
open HEControlOnTransform (source source_of_focus)
open EvaluationObservations (heView heEmit)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-- Bindings of the machine's unknowns. -/
local notation "RowBindings" => Mettapedia.Machines.TIsa.Derivation.Conditions.Rows.Bindings

/-- HE's binding records. -/
local notation "HEBindings" => Mettapedia.Languages.MeTTa.HE.Bindings

/-- The empty binding record. -/
local notation "noBindings" => Mettapedia.Languages.MeTTa.HE.Bindings.empty

/-- Worlds of the fixture: the stored programs of the two contexts and the captured frames. -/
abbrev World := HESnapshotExamples.World

/-! ## The space and its lookups -/

/-- The equation `(= a $x)`. -/
def equationX : Atom := .expression [.symbol "=", .symbol "a", .var "x"]

/-- The equation `(= a $y)`. -/
def equationY : Atom := .expression [.symbol "=", .symbol "a", .var "y"]

/-- The active context holds the two equations. -/
def program : HESnapshotExamples.Base := fun active => if active then [equationX, equationY] else []

/-- The world before the run: the program, and no captured frames. -/
def initial : World := (program, [])

/-- The call of `a`, with no bindings. -/
def query : HEInvocationEntry.Input := ⟨[], [], .symbol "a", Frame.empty⟩

/-- The lookup of `a`. -/
def lookup : HEInvocationEntry.Request := .invoke query (.raw none)

/-- The work of the stored row at a position, with its variable `$raw` renamed to `$fresh`. -/
def work (position : ℕ) (raw fresh : String) : EquationWork :=
  ⟨position, .symbol "a", .var raw, .symbol "a", .var fresh, noBindings⟩

/-- The two rows' work, with `$x` renamed to `$first` and `$y` to `$second`. -/
def works (first second : String) : List EquationWork := [work 0 "x" first, work 1 "y" second]

/-- The retained work of the lookup. -/
def pending (rest : List EquationWork) : HEInvocationEntry.Request := .retained query none rest

/-- No name is visible to the lookup. -/
theorem nothing_visible (name : String) : ¬ QueryVisibleName [] (.symbol "a") noBindings name := by
  rintro (occurs | ⟨atom, inside, occurs⟩ | ⟨value, assigned⟩ | ⟨key, value, assigned, _⟩ |
    ⟨left, right, equal, _⟩)
  · cases occurs
  · cases inside
  · cases assigned
  · cases assigned
  · cases equal

/-- **Every fresh name renames a row within HE's law.** -/
theorem alpha (raw fresh : String) :
    AlphaVariantRel [] (.symbol "a") noBindings (.symbol "a") (.var raw) (.symbol "a") (.var fresh) := by
  refine ⟨Equiv.swap raw fresh, (Equiv.swap raw fresh).injective, .symbol "a", ?_, ?_⟩
  · have renamed := AlphaRenameAtomRel.variable (rename := Equiv.swap raw fresh) raw
    rwa [Equiv.swap_apply_left] at renamed
  · intro name _
    exact nothing_visible _

/-- **The complete frontier of the lookup, for all fresh names of the two rows.** -/
theorem frontier (first second : String) :
    EquationFrontierRel (env.view initial true) [] (.symbol "a") noBindings (works first second) := by
  apply EquationFrontierRel.completed (blocks := [[work 0 "x" first], [work 1 "y" second]])
  exact .cons (.hit 0 (.symbol "a") (.var "x") (.symbol "a") (.var first) noBindings noBindings
      (alpha "x" first) (.symSym "a" semanticLoopFree_empty) Enumerations.HEFrontier.merge)
    (.cons (.hit 1 (.symbol "a") (.var "y") (.symbol "a") (.var second) noBindings noBindings
      (alpha "y" second) (.symSym "a" semanticLoopFree_empty) Enumerations.HEFrontier.merge) .nil)

/-- Steps of HE's evaluation between focused configurations of the fixture. -/
abbrev FromTo (before after : Focus Bool World) : Prop :=
  (source env .unmarked).Step (HEFocused.restore before) (HEFocused.restore after)

/-- **HE's evaluation looks `a` up with any fresh names**, under any continuation. -/
theorem lookup_steps (first second : String) (stack : List Continuation) :
    FromTo (here initial true stack [] [] (.work lookup.task))
      (here initial true stack [] [] (.work (pending (works first second)).task)) := by
  apply source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
  apply (HEInvocationEntry.step_iff env .unmarked lookup initial true stack [] [] _).mpr
  refine ⟨.query (works first second), initial, _, _, ⟨rfl, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro _ impossible
    cases impossible
  · simp [NonGroundedCallRel, Minimal.HostCall, Minimal.embeddedInstruction, query, env,
      Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.environment, Entry.Value.erase]
  · have erased : query.value.erase = .symbol "a" := by simp [query, Entry.Value.erase]
    have protects : (HEInvocationEntry.Mode.raw none).protect query.live = [] := rfl
    have bound : query.frame.bindings = noBindings := rfl
    rw [erased, protects, bound]
    exact frontier first second

/-! ## The lookup's targets are not related by one renaming -/

/-- The fresh names, in the order of the rows, of the retained work of a configuration. -/
def freshNames (c : WorldConfiguration Bool World) : List Atom :=
  match c.control with
  | .work (.invocationEquations _ _ _ _ rest) => rest.map EquationWork.body
  | _ => []

/-- The stored rows' right-hand sides, in order, of the retained work of a configuration. -/
def rawNames (c : WorldConfiguration Bool World) : List Atom :=
  match c.control with
  | .work (.invocationEquations _ _ _ _ rest) => rest.map EquationWork.right
  | _ => []

theorem freshNames_rename (p : Equiv.Perm String) (first second : String) (stack : List Continuation) :
    freshNames (renameConfiguration p (HEFocused.restore (here initial true stack [] []
      (.work (pending (works first second)).task)))) = [.var (p first), .var (p second)] := by
  simp [freshNames, renameConfiguration, renameControl, HEFocused.restore, HEFocused.enclose, here,
    HEFocused.Leaf.control,
    pending, works, work, HEInvocationEntry.Request.task, Task.rename, EquationWork.rename]

theorem rawNames_rename (p : Equiv.Perm String) (first second : String) (stack : List Continuation) :
    rawNames (renameConfiguration p (HEFocused.restore (here initial true stack [] []
      (.work (pending (works first second)).task)))) = [.var (p "x"), .var (p "y")] := by
  simp [rawNames, renameConfiguration, renameControl, HEFocused.restore, HEFocused.enclose, here,
    HEFocused.Leaf.control,
    pending, works, work, HEInvocationEntry.Request.task, Task.rename, EquationWork.rename]

/-- **Sharing a fresh name is not a renaming of not sharing one**: the lookup's target in which the
two rows share a fresh name is not related by any renaming to one in which they do not. -/
theorem shared_not_renamed (visible : Set String) {shared first second : String} (distinct : first ≠ second)
    (stack stack' : List Continuation) :
    ¬ RenamedBy visible (HEFocused.restore (here initial true stack [] [] (.work (pending (works shared shared)).task)))
      (HEFocused.restore (here initial true stack' [] [] (.work (pending (works first second)).task))) := by
  rintro ⟨p, _, same⟩
  have names := congrArg freshNames same
  rw [freshNames_rename] at names
  have target : freshNames (HEFocused.restore (here initial true stack' [] []
      (.work (pending (works first second)).task))) = [.var first, .var second] := rfl
  rw [target] at names
  simp only [List.cons.injEq, Atom.var.injEq, and_true] at names
  exact distinct (names.1.symm.trans names.2)

/-- **Reusing the stored name is not a renaming of a fresh one**: the target in which a row keeps its
stored name is not related by any renaming to one in which it is renamed apart. -/
theorem raw_not_renamed (visible : Set String) {first : String} (renamed : first ≠ "x")
    (second second' : String) (stack stack' : List Continuation) :
    ¬ RenamedBy visible (HEFocused.restore (here initial true stack [] [] (.work (pending (works "x" second)).task)))
      (HEFocused.restore (here initial true stack' [] [] (.work (pending (works first second')).task))) := by
  rintro ⟨p, _, same⟩
  have raws := congrArg rawNames same
  have fresh := congrArg freshNames same
  rw [rawNames_rename] at raws
  rw [freshNames_rename] at fresh
  have rawTarget : rawNames (HEFocused.restore (here initial true stack' [] []
      (.work (pending (works first second')).task))) = [.var "x", .var "y"] := rfl
  have freshTarget : freshNames (HEFocused.restore (here initial true stack' [] []
      (.work (pending (works first second')).task))) = [.var first, .var second'] := rfl
  rw [rawTarget] at raws
  rw [freshTarget] at fresh
  simp only [List.cons.injEq, Atom.var.injEq, and_true] at raws fresh
  exact renamed (fresh.1.symm.trans raws.1)

/-- The store holding the lookup. -/
def start : Store Expr :=
  single (HEControlOnTransform.encodeFocus code (HEFocused.focus
    (HEFocused.restore (here initial true [] [] [] (.work lookup.task)))))

/-- **One firing at the lookup cannot follow HE up to renaming**: for every enumeration whose machine
has at most one firing from the store holding the lookup, the machine does not follow HE's
evaluation up to one renaming of configurations, whatever names are visible. -/
theorem one_frontier_cannot_follow (list : Condition ℕ RTm → RowBindings → List Expr) (visible : Set String)
    (oneFiring : ∀ s₁ s₂, Fires matcher (answers list) HEControlOnTransform.rules start s₁ →
      Fires matcher (answers list) HEControlOnTransform.rules start s₂ → s₁ = s₂) :
    ¬ Follows env .unmarked code list (RenamedBy visible) start := by
  intro follows
  let asking := HEFocused.restore (here initial true [] [] [] (.work lookup.task))
  have shown : heStoreShows code asking start := rfl
  obtain ⟨s₁, d₁, fired₁, shown₁, related₁⟩ :=
    follows start .refl asking shown _ (lookup_steps "u" "u" [])
  obtain ⟨s₂, d₂, fired₂, shown₂, related₂⟩ :=
    follows start .refl asking shown _ (lookup_steps "u" "v" [])
  obtain rfl := oneFiring s₁ s₂ fired₁ fired₂
  have bags : ({HEControlOnTransform.encodeFocus code (HEFocused.focus d₁)} : Multiset Expr) =
      {HEControlOnTransform.encodeFocus code (HEFocused.focus d₂)} := shown₁.symm.trans shown₂
  have sameTarget : d₁ = d₂ := HEFocused.focusing.injective
    (HEControlOnTransform.encodeFocus_injective code (Multiset.singleton_inj.mp bags))
  subst sameTarget
  have equivalence := renamedBy_equivalence (Context := Bool) (World := World) visible
  exact shared_not_renamed visible (shared := "u") (by decide) [] []
    (equivalence.trans related₁ (equivalence.symm related₂))

/-! ## The fresh-name choice is observable -/

/-- `(eval a)`. -/
def evalValue : Entry.Value := .expression .active [.symbol "eval", .symbol "a"]

/-- The evaluation of `(eval a)`. -/
def evalTask : Task := .minimal [] [] none evalValue Frame.empty

/-- The evaluation of `(collapse-bind (eval a))`. -/
def collapseTask : Task :=
  .minimal [] [] none (.expression .active [.symbol "collapse-bind", evalValue]) Frame.empty

/-- The body of a row's work, `$fresh`, returned as produced. -/
def producer (fresh : String) : Task :=
  .boundary [] [] (some (.symbol "a")) .producer (Entry.Value.ofAtom (.var fresh)) Frame.empty

/-- The answer `$fresh`. -/
def answer (fresh : String) : Result := (Entry.Value.ofAtom (.var fresh), Frame.empty)

/-- The collected value `(($first 0) ($second 1))`, pairing each answer with its snapshot handle. -/
def packedAtom (first second : String) : Atom :=
  .expression [.expression [.var first, .grounded (.int 0)], .expression [.var second, .grounded (.int 1)]]

/-- An answer paired with its snapshot handle. -/
def pair (fresh : String) (handle : Int) : Entry.Value :=
  .expression .active [(answer fresh).1, .grounded (.int handle)]

/-- The collected value, as the snapshot service builds it. -/
def packed (first second : String) : Entry.Value := .expression .active [pair first 0, pair second 1]

theorem packed_eq (first second : String) : packed first second = Entry.Value.ofAtom (packedAtom first second) := by
  simp [packed, pair, answer, packedAtom, Entry.Value.ofAtom]

/-- The collected answer. -/
def collected (first second : String) : Result := (packed first second, Frame.empty)

/-- The world after capturing the two answers' frames. -/
def captured : World := (program, [Frame.empty, Frame.empty])

/-- The collecting continuation. -/
abbrev collect : Continuation := .collect Frame.empty

theorem open_collapse :
    FromTo (here initial true [] [] [] (.work collapseTask)) (here initial true [collect] [] [] (.work evalTask)) :=
  source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
    ((HESnapshotEntry.step_iff env .unmarked collapseTask rfl initial true [] [] [] _).mpr
      ⟨initial, .work evalTask, [collect], .openCollapse (snapshots := snapshots) rfl, rfl⟩)

theorem enter_eval :
    FromTo (here initial true [collect] [] [] (.work evalTask)) (here initial true [collect] [] [] (.work lookup.task)) :=
  source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
    ((HEMinimalEntry.step_iff env .unmarked evalTask rfl rfl rfl rfl initial true [collect] [] [] _).mpr
      ⟨_, [], .eval, by simp [here, lookup, query, HEInvocationEntry.Request.task, Frame.read_empty]⟩)

theorem enter_occurrence (position : ℕ) (raw fresh : String) (rest : List EquationWork) (stack : List Continuation) :
    FromTo (here initial true stack [] [] (.work (pending (work position raw fresh :: rest)).task))
      (here initial true (.append (pending rest).task :: stack) [] [] (.work (producer fresh))) := by
  apply source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
  apply (HEInvocationEntry.step_iff env .unmarked (pending (work position raw fresh :: rest)) initial true
    stack [] [] _).mpr
  refine ⟨.use (work position raw fresh) rest Frame.empty, initial, _, _, ?_, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, .ordinary (.identical ?_)⟩
    simp [query, work, Entry.Value.ofAtom, Entry.Value.substitute]
  · simp [here, producer, pending, query, work, Entry.Value.erase, Entry.Value.ofAtom, Frame.read_empty]

theorem produce_occurrence (fresh : String) (stack : List Continuation) :
    FromTo (here initial true stack [] [] (.work (producer fresh)))
      (here initial true stack [] [] (.returning [answer fresh])) :=
  source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
    ((HEBodyEntry.step_iff env .unmarked (producer fresh) rfl initial true stack [] [] _).mpr
      ⟨.returning [answer fresh], [], .producerRaw (by
        simp [Completed.FunctionPending, Minimal.IsFunction, Entry.Value.erase, Entry.Value.ofAtom]), rfl⟩)

theorem continue_occurrence (rest : List EquationWork) (results : List Result) (stack : List Continuation) :
    FromTo (here initial true (.append (pending rest).task :: stack) [] [] (.returning results))
      (here initial true (.prepend results :: stack) [] [] (.work (pending rest).task)) :=
  source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
    ((HEReturnEntry.step_iff env .unmarked (.append (pending rest).task) rfl results initial true stack [] [] _).mpr
      ⟨_, _, .append, rfl⟩)

theorem exhausted (stack : List Continuation) :
    FromTo (here initial true stack [] [] (.work (pending []).task)) (here initial true stack [] [] (.returning [])) :=
  source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
    ((HEInvocationEntry.step_iff env .unmarked (pending []) initial true stack [] [] _).mpr
      ⟨.exhausted, initial, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩)

theorem restore_occurrence (saved batch : List Result) (stack : List Continuation) :
    FromTo (here initial true (.prepend saved :: stack) [] [] (.returning batch))
      (here initial true stack [] [] (.returning (saved ++ batch))) :=
  source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
    ((HEReturnEntry.step_iff env .unmarked (.prepend saved) rfl batch initial true stack [] [] _).mpr
      ⟨_, _, .prepend, rfl⟩)

theorem begin_collect (batch : List Result) :
    FromTo (here initial true [collect] [] [] (.returning batch))
      (here initial true [] [] [] (.work (.capture batch [] Frame.empty))) :=
  source_of_focus env .unmarked (HEControlOnTransform.all_covered _)
    ((HESnapshotEntry.collect_iff env .unmarked Frame.empty batch initial true [] [] [] _).mpr ⟨⟨_, rfl⟩, rfl⟩)

/-- **The snapshot service captures both answers**, giving each its handle. -/
theorem capture (first second : String) :
    CaptureRowsRel snapshots true initial [answer first, answer second] [] (packed first second) captured := by
  have keep : ∀ fresh : String, (answer fresh).1.erase ≠ Atom.empty := by
    intro fresh
    simp [answer, Entry.Value.erase, Entry.Value.ofAtom, Atom.empty]
  exact .cons (nextWorld := (program, [Frame.empty])) (payload := .int 0) (keep first) ⟨rfl, rfl⟩
    (.cons (payload := .int 1) (keep second) ⟨rfl, rfl⟩ .nil)

/-- The configuration that evaluates `(collapse-bind (eval a))`. -/
def collapsing : WorldConfiguration Bool World :=
  HEFocused.restore (here initial true [] [] [] (.work collapseTask))

/-- The configuration that has published the collected answer. -/
def published (first second : String) : WorldConfiguration Bool World :=
  HEFocused.restore ⟨captured, true, .returning [], [], [], [] ++ [collected first second]⟩

/-- **HE's run of `(collapse-bind (eval a))`**, with the lookup's fresh names `first` and `second`. -/
theorem collapse_run (first second : String) :
    Nonempty (ExecutionPath (source env .unmarked) collapsing (published first second)) := by
  obtain ⟨captures, _⟩ := HESnapshotPaths.capture_path env .unmarked true [] [] [] rfl Frame.empty
    (capture first second)
  obtain ⟨publishes, _⟩ := HEControlOnTransform.publish_path env .unmarked captured true
    [collected first second] []
  let w₁ := work 1 "y" second
  let toCapture : ExecutionPath (source env .unmarked) collapsing
      (HEFocused.restore (here initial true [] [] [] (.work (.capture [answer first, answer second] [] Frame.empty)))) :=
    .cons ⟨open_collapse⟩ (.cons ⟨enter_eval⟩ (.cons ⟨lookup_steps first second [collect]⟩
      (.cons ⟨enter_occurrence 0 "x" first [w₁] [collect]⟩
      (.cons ⟨produce_occurrence first _⟩
      (.cons ⟨continue_occurrence [w₁] [answer first] [collect]⟩
      (.cons ⟨enter_occurrence 1 "y" second [] (.prepend [answer first] :: [collect])⟩
      (.cons ⟨produce_occurrence second _⟩
      (.cons ⟨continue_occurrence [] [answer second] (.prepend [answer first] :: [collect])⟩
      (.cons ⟨exhausted (.prepend [answer second] :: .prepend [answer first] :: [collect])⟩
      (.cons ⟨restore_occurrence [answer second] [] (.prepend [answer first] :: [collect])⟩
      (.cons ⟨restore_occurrence [answer first] [answer second] [collect]⟩
      (.cons ⟨begin_collect [answer first, answer second]⟩ (.refl _)))))))))))))
  exact ⟨(toCapture.append captures).append publishes⟩

/-! ## Reading the published answers off a run -/

/-- Each step of HE's evaluation keeps the published answers and may add more. -/
theorem published_extends {Context World' : Type} {env' : WorldEnvironment Context World'} {policy : Policy}
    {c d : WorldConfiguration Context World'} (stepped : (source env' policy).Step c d) :
    ∃ added, d.emitted = c.emitted ++ added := by
  obtain ⟨_, moved⟩ := stepped
  cases moved with
  | internal _ => exact ⟨[], (List.append_nil _).symm⟩
  | publish => exact ⟨_, rfl⟩

theorem nodes_head {sys : GSLT} {a b : sys.Term} (run : ExecutionPath sys a b) :
    ∃ tail, nodes run = a :: tail := by
  cases run with
  | refl => exact ⟨[], rfl⟩
  | cons _ rest => exact ⟨nodes rest, rfl⟩

/-- **The answers a run publishes**, read off its views, are those added to the published list. -/
theorem flatten_batches {Context World' : Type} {env' : WorldEnvironment Context World'} {policy : Policy} :
    ∀ {c f : WorldConfiguration Context World'} (run : ExecutionPath (source env' policy) c f),
      (batches heEmit ((nodes run).map heView)).flatten = f.emitted.drop c.emitted.length ∧
        ∃ added, f.emitted = c.emitted ++ added
  | c, _, .refl _ => ⟨by rw [List.drop_length]; rfl, ⟨[], (List.append_nil _).symm⟩⟩
  | c, f, .cons (middle := middle) first rest => by
      obtain ⟨added, grows⟩ := published_extends first.down
      obtain ⟨readRest, more, growsRest⟩ := flatten_batches rest
      obtain ⟨tail, split⟩ := nodes_head rest
      refine ⟨?_, ⟨added ++ more, by rw [growsRest, grows, List.append_assoc]⟩⟩
      rw [split] at readRest
      have unfolded : nodes (Mettapedia.GSLT.Ultrainfinite.Route.cons first rest) = c :: nodes rest := rfl
      rw [unfolded, split]
      change heEmit (heView c) (heView middle) ++ (batches heEmit ((middle :: tail).map heView)).flatten = _
      rw [readRest]
      simp only [heEmit, heView]
      rw [growsRest, grows]
      simp [List.append_assoc]

/-- **`(collapse-bind (eval a))` reports `(($first 0) ($second 1))`**, at the ordered demand, for
**all** fresh names `first` and `second`. -/
theorem collapse_reports (first second : String) :
    reports (completed (sys := source env .unmarked) heView (·.finished = true) heEmit collapsing) .ordered
      [collected first second] := by
  obtain ⟨run⟩ := collapse_run first second
  refine ⟨_, ⟨published first second, run, rfl, rfl⟩, ?_⟩
  change (batches heEmit ((nodes run).map heView)).flatten = _
  rw [(flatten_batches run).1]
  rfl

theorem rename_collected (p : Equiv.Perm String) (first second : String) :
    Completed.Result.rename p (collected first second) = collected (p first) (p second) := by
  simp [collected, packed_eq, Completed.Result.rename, Entry.Value.rename_ofAtom, packedAtom]

/-- **A shared fresh name is not equivalent to distinct ones**: at any set of visible names, the
collected answer whose two rows share a fresh name is not equivalent to one whose rows do not. -/
theorem shared_not_equivalent (visible : Set String) {shared first second : String} (distinct : first ≠ second) :
    ¬ ResultEquiv visible (collected shared shared) (collected first second) := by
  rintro ⟨p, _, presented, _⟩
  rw [rename_collected] at presented
  have erased := congrArg Entry.Value.erase presented
  simp [collected, packed_eq, packedAtom, Entry.Value.erase_ofAtom] at erased
  exact distinct (erased.1.symm.trans erased.2)

/-- **Within a sharing pattern all fresh names are equivalent**: with nothing visible, two collected
answers whose rows both use distinct fresh names are equivalent. -/
theorem same_sharing_equivalent {first second first' second' : String} (distinct : first ≠ second)
    (distinct' : first' ≠ second') :
    ResultEquiv ∅ (collected first second) (collected first' second') := by
  let q := Equiv.swap first first'
  let p := Equiv.swap (q second) second' * q
  have firstMoved : p first = first' := by
    have away : first' ≠ q second := by
      intro same
      apply distinct
      exact q.injective (by rw [← same]; simp [q])
    simp [p, q, Equiv.Perm.coe_mul, Equiv.swap_apply_of_ne_of_ne away distinct']
  have secondMoved : p second = second' := by
    simp [p, Equiv.Perm.coe_mul]
  refine ⟨p, fun _ inside => absurd inside (Set.notMem_empty _), ?_⟩
  rw [rename_collected, firstMoved, secondMoved]
  exact Presents.refl _

/-- **HE's reports form at least two classes that differ only in the fresh names of one lookup**:
at the ordered demand, `(collapse-bind (eval a))` reports a collected answer with a shared fresh
name and one with distinct fresh names, and the two reports are not equivalent. -/
theorem two_report_classes (visible : Set String) :
    reports (completed (sys := source env .unmarked) heView (·.finished = true) heEmit collapsing) .ordered
        [collected "u" "u"] ∧
      reports (completed (sys := source env .unmarked) heView (·.finished = true) heEmit collapsing) .ordered
        [collected "u" "v"] ∧
      ¬ ObservationEquiv visible .ordered [collected "u" "u"] [collected "u" "v"] := by
  refine ⟨collapse_reports "u" "u", collapse_reports "u" "v", ?_⟩
  intro related
  cases related with
  | cons head _ => exact shared_not_equivalent visible (shared := "u") (by decide) head

/-! ## Control: a fresh-name supply that may return a visible name -/

/-- Incoming bindings that make `$z` visible: `$z = b`. -/
def binding : HEBindings := ⟨[("z", .symbol "b")], []⟩

/-- **A visible name is not a fresh name**: renaming the row's variable to the visible `$z` is not an
alpha variant at the call, so no lookup of HE retains it. -/
theorem capturing_name_not_a_lookup (space : Mettapedia.Languages.MeTTa.HE.Space)
    {rest : List EquationWork} :
    ¬ EquationFrontierRel space [] (.symbol "a") binding (⟨0, .symbol "a", .var "x", .symbol "a", .var "z", binding⟩ :: rest) := by
  intro looked
  obtain ⟨_, occurrence⟩ := looked.occurrence (List.mem_cons_self)
  obtain ⟨rename, _, _, renamed, fresh⟩ := occurrence.selected.1
  have same : rename "x" = "z" := by
    simpa only [Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.renameTypeVars, Atom.var.injEq] using (Mettapedia.Languages.MeTTa.HE.EquationFreshening.alphaRename_eq renamed).symm
  have away := fresh "x" (Or.inr (.var "x"))
  rw [same] at away
  exact away (Or.inr (Or.inr (Or.inl ⟨.symbol "b", by simp [binding]⟩)))

/-- **Capture breaks equivalence**: the answer `$z` produced under the binding `$z = b` is not
equivalent to an answer with a fresh name, at any visible names that include `z`. -/
theorem captured_not_equivalent (visible : Set String) (inside : "z" ∈ visible) {fresh : String}
    (apart : fresh ≠ "z") (frame : Frame) :
    ¬ ResultEquiv visible (Entry.Value.ofAtom (.var fresh), frame) (Entry.Value.ofAtom (.var "z"), frame) := by
  rintro ⟨p, fixed, presented, _⟩
  have value : Entry.Value.rename p (Entry.Value.ofAtom (.var fresh)) = Entry.Value.ofAtom (.var "z") := presented
  rw [Entry.Value.rename_ofAtom] at value
  simp only [Entry.Value.ofAtom, Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.renameTypeVars,
    Entry.Value.var.injEq] at value
  apply apart
  apply p.injective
  rw [value, fixed "z" inside]

/-! ## Following up to equality fails at a lookup -/

/-- **No enumeration follows HE up to equality at the single-equation lookup**: the machine's
finitely many firings miss a lookup step (`Enumerations.HEFrontier.machine_misses_a_lookup`). -/
theorem follows_eq_fails (list : Condition ℕ RTm → RowBindings → List Expr) :
    ¬ Follows Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.environment .unmarked
      HENativeTransformExamples.code list Eq Enumerations.HEFrontier.start := by
  intro follows
  obtain ⟨fresh, missed⟩ := Enumerations.HEFrontier.machine_misses_a_lookup list
  obtain ⟨s', d', fired, shown, rfl⟩ := follows _ .refl (HEFocused.restore Enumerations.HEFrontier.asking)
    rfl _ (Enumerations.HEFrontier.lookup_steps fresh)
  refine missed ⟨s', fired, ?_⟩
  have bag : bagOf s' = {(HEControlOnTransform.encodeFocus HENativeTransformExamples.code
      (HEFocused.focus (HEFocused.restore (Enumerations.HEFrontier.selected fresh))))} := shown
  rwa [HEFocused.focus_restore] at bag

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.UpToRenaming.Controls
