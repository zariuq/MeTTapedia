module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaReadingTargets
public import Mettapedia.Languages.MeTTa.PeTTa.Eval
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.LiveTheoryReadings

/-!
# Program visibility specimens

The source-world evaluator executes edits and applications over a space of
atoms. The PeTTa loader classifies equation atoms and type-assignment atoms. A
position whose type assignment says `Atom` is held, as the PeTTa evaluator
decides it (`Eval.argumentIsRaw`). Selected bodies run in the saturated
expression evaluator. Held arguments are passed unevaluated; these specimens
never inspect them, so one symbol stands for each.

The specimens of `PeTTaReadingTargets` are the last sections: the minimal
argument-mode program in the gap between best SWI-PeTTa and the live reading,
equation edits outside it, inlining ahead of a call, and the refreshed
translation behind call grain. The minimal call-or-data program is
`late_installation_and_entry`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaProgramVisibility.Controls

open Mettapedia.Machines
open ProgramVisibility (Grain Site)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation index)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Trace Search)
open PeTTaWorldSemantics (Expr Model)
open PeTTaWorldSemantics.DecisionStaging (Capture capture)
open AdaptiveStorePrograms (Command source)
open PeTTaReadingTargets (Decision decisionAt withDecisions)

def call (head : String) (args : List Atom := []) : Atom :=
  .expression (.symbol head :: args)

def integer (n : Int) : Atom := .grounded (.int n)

/-- The argument positions that the type assignments of `head` mention. -/
def positions (program : SpaceSemantics.Program) (head : String) : Nat :=
  program.declarations.foldr (fun declaration widest =>
    match declaration with
    | .expression [.symbol ":", .symbol name, .expression (.symbol "->" :: types)] =>
        if name = head then max widest types.length else widest
    | _ => widest) 0

/-- Argument modes from the stored type assignments: a position declared `Atom`
is held. -/
def modes (atoms : List Atom) (head : String) : List PeTTaWorldSemantics.ArgumentMode :=
  let program := index atoms
  (List.range (positions program head)).map fun position =>
    if Eval.argumentIsRaw program head position then .hold else .evaluate

def runEquation (equation : Equation) (arguments : List Atom) :
    Search (List Atom) Atom :=
  fun atoms =>
    let program := index atoms
    match SpaceSemantics.matchValue.matchValues [] equation.arguments arguments with
    | none => .done atoms
    | some bindings =>
      let config : Eval.Configuration :=
        { state := Effects.loaded program, control := .evaluate bindings equation.body }
      match Eval.run program 3000 config with
      | .complete after answers _ _ => Search.superpose answers ((after.read .self).getD [])
      | .exhausted _ => Search.superpose [.grounded (.custom "PeTTa.Outcome" "exhausted")] atoms
      | .fault _ _ => Search.superpose [.grounded (.custom "PeTTa.Outcome" "fault")] atoms

def model : Model (List Atom) String Atom Command Equation where
  update command atoms := (source atoms command).2
  editValue _ := Effects.boolean true
  argumentModes := modes
  holdArgument _ := .symbol "held"
  data head arguments := call head arguments
  candidates atoms head := (index atoms).equations.filter (·.head == head)
  runCandidate := runEquation

abbrev Body := Expr String Atom Command

def headCall (head : String) (arguments : List Atom := []) : Body :=
  .apply head (arguments.foldr (fun arg rest => .cons (.value arg) rest) .nil)

def emptySite : Site (List Atom) := ⟨[], [], [], []⟩

def late : Equation := ⟨"late", [], .symbol "v"⟩

def installLate : Search (List Atom) Atom :=
  PeTTaWorldSemantics.eval model (.edit (.append [late.toAtom]))

def afterEdit (policy : Policy) (boundary : Option Grain) : List Atom :=
  ((installLate.bind fun _ =>
    match boundary with
    | none => evaluate model policy emptySite (headCall "late")
    | some grain => enter model policy emptySite [grain] (headCall "late")) []).drain.1

/-- One installation and one reached application distinguish retaining any
of the three earlier boundaries from entering that boundary afresh. -/
theorem late_installation_and_entry :
    afterEdit live none = [.symbol "v"] ∧
    afterEdit (staged .call) none = [call "late"] ∧
    afterEdit (staged .call) (some .call) = [.symbol "v"] ∧
    afterEdit (staged .scope) none = [call "late"] ∧
    afterEdit (staged .scope) (some .call) = [call "late"] ∧
    afterEdit (staged .scope) (some .scope) = [.symbol "v"] ∧
    afterEdit (staged .unit) none = [call "late"] ∧
    afterEdit (staged .unit) (some .unit) = [.symbol "v"] := by
  decide +kernel

/-- A reached call selects among replacements. Unfolding an earlier
equation by syntax can keep its old body even at read grain. -/
theorem early_unfolding_changes_live_answer :
    let old : Equation := ⟨"f", [], .symbol "old"⟩
    let new : Equation := ⟨"f", [], .symbol "new"⟩
    let edited (body : Body) : Body :=
      .seq (.edit (.remove (· == old.toAtom))) (.seq (.edit (.append [new.toAtom])) body)
    (evaluate model live emptySite (edited (headCall "f")) [old.toAtom]).drain.1 =
      [.symbol "new"] ∧
    (evaluate model live emptySite (edited (.value old.body)) [old.toAtom]).drain.1 =
      [.symbol "old"] := by
  decide +kernel

def fib : Equation :=
  let n := Atom.var "N"
  let previous (i : Int) := call "fib" [call "-" [n, integer i]]
  ⟨"fib", [n], call "if" [call "<" [n, integer 2], n, call "+" [previous 1, previous 2]]⟩

def callQuoteBody (expr : Body) : Body :=
  .seq (.edit (.append [fib.toAtom])) expr

/-- The recursive equation is the one in callquoteevalreduce. The real
selected-body evaluator computes 5. The bare occurrence in compilefib
differs across the two observations and the quoted occurrence is inert. -/
theorem callquoteevalreduce_bare_and_quoted :
    let bare := callQuoteBody (headCall "fib" [integer 5])
    let quoted := callQuoteBody (.quote (call "fib" [integer 5]))
    (evaluate model (staged .read) emptySite bare []).drain.1 = [integer 5] ∧
    (evaluate model (staged .unit) emptySite bare []).drain.1 = [call "fib" [integer 5]] ∧
    (evaluate model (staged .read) emptySite quoted []).drain.1 = [call "fib" [integer 5]] ∧
    (evaluate model (staged .unit) emptySite quoted []).drain.1 = [call "fib" [integer 5]] := by
  decide +kernel

/-- In the same corpus case, an explicit fresh translation or a saturated
invocation from values sees the definition that was just installed. -/
theorem callquoteevalreduce_explicit_entry :
    let install : Search (List Atom) Atom :=
      PeTTaWorldSemantics.eval model (.edit (.append [fib.toAtom]))
    ((install.bind fun _ =>
        enter model (staged .unit) emptySite [.unit] (headCall "fib" [integer 5])) []).drain.1 =
      [integer 5] ∧
    ((install.bind fun _ => PeTTaWorldSemantics.invokeAtEntry model "fib" [integer 5]) []).drain.1 =
      [integer 5] := by
  decide +kernel

/-- The interval of agreement includes an older retained translation.
A body doing no edits itself can still distinguish it from a live lookup. -/
theorem no_local_edits_with_earlier_capture :
    (evaluate model (staged .read) emptySite (headCall "late") [late.toAtom]).drain.1 = [.symbol "v"] ∧
    (evaluate model (staged .unit) emptySite (headCall "late") [late.toAtom]).drain.1 =
      [call "late"] := by
  decide +kernel

/-- Unit-entry staging and a frozen definition snapshot differ. A call
already recognized by the unit can see new clause alternatives. -/
theorem staged_dispatch_keeps_clause_selection_live :
    let old : Equation := ⟨"f", [], .symbol "old"⟩
    let new : Equation := ⟨"f", [], .symbol "new"⟩
    let saved : Site (List Atom) := ⟨[old.toAtom], [old.toAtom], [old.toAtom], [old.toAtom]⟩
    let body : Body := .seq (.edit (.append [new.toAtom])) (headCall "f")
    (evaluate model (staged .unit) saved body [old.toAtom]).drain.1 = [.symbol "old", .symbol "new"] ∧
    (evaluate model (fun _ => .unit) saved body [old.toAtom]).drain.1 = [.symbol "old"] := by
  decide +kernel

section Histories

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)

def brackets : Site (Cut 3) := ⟨0, 1, 2, 3⟩

def observeOne : ReadOnlyQuery.Program (ProgramVisibility.Request (Cut 3) Unit) Nat Nat :=
  .read (brackets, ()) .pure

/-- With three intervening publications, the four nested boundaries can
all be distinguished. A finer timestamp is no order on the answers. -/
theorem four_nested_boundaries :
    ([Grain.unit, .scope, .call, .read].map fun g =>
      (ProgramVisibility.run (fun (time : Cut 3) _ => time.val) (fun _ => g) observeOne).answer) =
        [0, 1, 2, 3] := by
  decide +kernel

/-- A translation may happen inside an already entered scope. Comparing
the two names without the nesting hypothesis orders the samples incorrectly. -/
theorem translation_can_follow_scope_entry :
    let site : Site (Cut 3) := ⟨1, 0, 2, 3⟩
    Grain.scope.sample site < Grain.unit.sample site ∧ ¬ site.nested := by
  unfold Site.nested
  decide +kernel

def rewindHistory (time : Cut 3) (_ : Unit) : Nat :=
  if time = 1 then 1 else 0

/-- Changing a definition and restoring it can preserve the entire
observed trace. A changed version alone has no such converse. -/
theorem restored_definition_preserves_observation :
    ProgramVisibility.run rewindHistory (fun _ => .unit) observeOne =
      ProgramVisibility.run rewindHistory (fun _ => .read) observeOne ∧
    rewindHistory 0 () ≠ rewindHistory 1 () := by
  constructor
  · rfl
  · decide +kernel

def ignoreRead : ReadOnlyQuery.Program (ProgramVisibility.Request (Cut 3) Unit) Nat Nat :=
  .read (brackets, ()) fun _ => .pure 4

/-- Even endpoint disagreement need not be visible in the answer when
a program uses different values to produce the same result. -/
theorem same_answer_can_have_different_observations :
    let history : Cut 3 → Unit → Nat := fun time _ => time
    let first := ProgramVisibility.run history (fun _ => .unit) ignoreRead
    let last := ProgramVisibility.run history (fun _ => .read) ignoreRead
    first.answer = last.answer ∧ first.reads ≠ last.reads := by
  constructor
  · rfl
  · intro same
    have values := congrArg (List.map Prod.snd) same
    change ([0] : List Nat) = [3] at values
    exact (by decide : ([0] : List Nat) ≠ [3]) values

end Histories

section Imports

open Mettapedia.GSLT.Contracts.LiveTheoryProjections
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)

def exported (n : Int) : Atom := Equation.toAtom ⟨"f", [], integer n⟩

def importWorld (time : Cut 1) : World (Fin 3) Atom where
  resolution _ := if time = 0 then [1] else [2]
  occurrences space :=
    if space = 1 then [exported 1] else if space = 2 then [exported 2] else []

def interface := Bridges.LiveTheoryReadings.classify (fun _ => none) (fun _ => none)

/-- The import path can change an answer while both declaration catalogues
stay identical. The query's first observation is part of its footprint. -/
theorem changed_import_path_changes_grain_result :
    let history := fun time => read interface (importWorld time)
    let program := ProgramVisibility.atSites (fun _ _ => ⟨0, 0, 0, 1⟩) 0
      (resolve (0 : Fin 3) .rewrite "f")
    (ProgramVisibility.run history (fun _ => .unit) program).answer = [exported 1] ∧
    (ProgramVisibility.run history (fun _ => .read) program).answer = [exported 2] ∧
    fieldRead interface (importWorld 0) (.catalog 1 .rewrite) =
      fieldRead interface (importWorld 1) (.catalog 1 .rewrite) ∧
    fieldRead interface (importWorld 0) (.catalog 2 .rewrite) =
      fieldRead interface (importWorld 1) (.catalog 2 .rewrite) := by
  decide +kernel

end Imports

/-! ## Argument modes: the minimal program in the gap -/

def unary : Equation := ⟨"f", [.var "x"], .symbol "done"⟩

def assignment (parameter : String) : Atom :=
  .expression [.symbol ":", .symbol "f",
    .expression [.symbol "->", .symbol parameter, .symbol parameter]]

def marker : Atom := .expression [.symbol "marker"]

def loaded : List Atom := [unary.toAtom]

def atLoad : Site (List Atom) := ⟨loaded, loaded, loaded, loaded⟩

/-- `(f (add-atom &self (marker)))`: the argument's evaluation is visible in the space. -/
def callWithEdit : Body := .apply "f" (.cons (.edit (.append [marker])) .nil)

/-- Run `(add-atom &self (: f (-> T T)))`, then reach `callWithEdit`, either in the
running code or after entering a fresh boundary. -/
def afterTypeAssignment (parameter : String) (policy : Policy) (boundary : Option Grain) :
    List Atom × List Atom :=
  ((PeTTaWorldSemantics.eval model (.edit (.append [assignment parameter])) |>.bind fun _ =>
    match boundary with
    | none => evaluate model policy atLoad callWithEdit
    | some grain => enter model policy atLoad [grain] callWithEdit) loaded).drain

/-- With `(= (f $x) done)` loaded,
`!(let $u (add-atom &self (: f (-> Atom Atom))) (f (add-atom &self (marker))))`.
The live reading reads the new type assignment when `f` is reached, holds the
argument, and never adds `(marker)`. Best SWI-PeTTa and stable-fixed staging
keep the modes of their entries and add it. Entering a fresh call after the type
assignment refreshes best SWI-PeTTa but not a translated unit. -/
theorem late_type_assignment_holds_argument :
    afterTypeAssignment "Atom" live none =
      ([.symbol "done"], [unary.toAtom, assignment "Atom"]) ∧
    afterTypeAssignment "Atom" (staged .call) none =
      ([.symbol "done"], [unary.toAtom, assignment "Atom", marker]) ∧
    afterTypeAssignment "Atom" (staged .unit) none =
      ([.symbol "done"], [unary.toAtom, assignment "Atom", marker]) ∧
    afterTypeAssignment "Atom" (staged .call) (some .call) =
      ([.symbol "done"], [unary.toAtom, assignment "Atom"]) ∧
    afterTypeAssignment "Atom" (staged .unit) (some .call) =
      ([.symbol "done"], [unary.toAtom, assignment "Atom", marker]) ∧
    afterTypeAssignment "Atom" (staged .unit) (some .unit) =
      ([.symbol "done"], [unary.toAtom, assignment "Atom"]) := by
  decide +kernel

/-- Positive control: a type assignment that holds no parameter changes no
mode, so both readings evaluate the argument. The gap concerns argument modes,
not type assignments as such. -/
theorem modes_unchanged_by_declaration :
    afterTypeAssignment "Number" live none =
      ([.symbol "done"], [unary.toAtom, assignment "Number", marker]) ∧
    afterTypeAssignment "Number" (staged .call) none =
      ([.symbol "done"], [unary.toAtom, assignment "Number", marker]) := by
  decide +kernel

/-! ## Equation edits: outside the gap -/

def previous : Equation := ⟨"g", [], .symbol "old"⟩

def replacement : Equation := ⟨"g", [], .symbol "new"⟩

/-- `(= (g $x) new)` -/
def unaryReplacement : Equation := ⟨"g", [.var "x"], .symbol "new"⟩

def defined : List Atom := [previous.toAtom]

def atDefinition : Site (List Atom) := ⟨defined, defined, defined, defined⟩

def replaceThen (body : Body) : Body :=
  .seq (.edit (.remove (· == previous.toAtom))) (.seq (.edit (.append [replacement.toAtom])) body)

def answers (policy : Policy) (body : Body) : List Atom :=
  (evaluate model policy atDefinition body defined).drain.1

/-- With `(= (g) old)` defined at the entry, replacing the equation, adding a
second one, or removing it, and then reaching `(g)`, gives the same answers under
best SWI-PeTTa and the live reading. Removing the last equation returns the
occurrence to data under both. -/
theorem equation_edits_outside_gap :
    answers (staged .call) (replaceThen (headCall "g")) = [.symbol "new"] ∧
    answers live (replaceThen (headCall "g")) = [.symbol "new"] ∧
    answers (staged .call) (.seq (.edit (.append [replacement.toAtom])) (headCall "g")) =
      [.symbol "old", .symbol "new"] ∧
    answers live (.seq (.edit (.append [replacement.toAtom])) (headCall "g")) =
      [.symbol "old", .symbol "new"] ∧
    answers (staged .call) (.seq (.edit (.remove (· == previous.toAtom))) (headCall "g")) =
      [call "g"] ∧
    answers live (.seq (.edit (.remove (· == previous.toAtom))) (headCall "g")) =
      [call "g"] := by
  decide +kernel

/-- One corner is inside the gap. The program removes the only equation of `g` and
then reaches `(g (add-atom &self (= (g $x) new)))`, whose argument defines `g` again.
The live reading decides that `g` is no function when the application is reached,
before the argument, and gives data. Best SWI-PeTTa has decided at the entry that
it is a call, and finds the new equation when the argument has been evaluated. -/
theorem lost_and_defined_again_by_the_argument :
    let defineAgain : Body := .apply "g" (.cons (.edit (.append [unaryReplacement.toAtom])) .nil)
    let body : Body := .seq (.edit (.remove (· == previous.toAtom))) defineAgain
    answers live body = [call "g" [Effects.boolean true]] ∧
    answers (staged .call) body = [.symbol "new"] := by
  decide +kernel

/-! ## Inlining ahead of the call -/

/-- Substituting the body of `(= (g) old)` for the call before the program
replaces the equation keeps `old`. The live reading and best SWI-PeTTa select the
replacement when the call is reached (`equation_edits_outside_gap`), and so does
unit staging, so none of the three licenses that substitution
(`early_unfolding_changes_live_answer` for the live reading). A policy that
selects clauses at the translation agrees with the substitution. -/
theorem inlining_ahead_of_the_call :
    answers (staged .unit) (replaceThen (headCall "g")) = [.symbol "new"] ∧
    answers (fun _ => .unit) (replaceThen (headCall "g")) = [.symbol "old"] ∧
    answers (fun _ => .unit) (replaceThen (.value previous.body)) = [.symbol "old"] := by
  decide +kernel

/-! ## Refreshing stored translations -/

/-- One covered edit installs `(= (late) v)`; its footprint is `late`. -/
def lateInstallation : PeTTaCallGrain.Edits (List Atom) String :=
  [([late.toAtom], fun head => head == "late")]

def loadTime (head : String) : Capture String Decision Decision :=
  capture (decisionAt model []) (.read head .pure)

def refreshed (head : String) : Decision :=
  ((PeTTaCallGrain.refreshed (decisionAt model) lateInstallation
    [loadTime head]).headD (loadTime head)).plan

/-- The construction behind `refreshed_decisions_are_call_grain`. The load-time
translation decides that `(late)` is data. Translating it again after the edit
that installs `late` decides that it is a call, and the next entry calls it. Code
that keeps the load-time decision still returns the data. -/
theorem refreshed_translation_calls_late_definition :
    (loadTime "late").plan = ⟨false, []⟩ ∧
    refreshed "late" = ⟨true, []⟩ ∧
    (PeTTaWorldSemantics.eval (withDecisions model fun head => (loadTime head).plan)
      (headCall "late") [late.toAtom]).drain.1 = [call "late"] ∧
    (PeTTaWorldSemantics.eval (withDecisions model refreshed)
      (headCall "late") [late.toAtom]).drain.1 = [.symbol "v"] := by
  decide +kernel

#print axioms late_installation_and_entry
#print axioms early_unfolding_changes_live_answer
#print axioms callquoteevalreduce_bare_and_quoted
#print axioms callquoteevalreduce_explicit_entry
#print axioms no_local_edits_with_earlier_capture
#print axioms staged_dispatch_keeps_clause_selection_live
#print axioms four_nested_boundaries
#print axioms translation_can_follow_scope_entry
#print axioms restored_definition_preserves_observation
#print axioms same_answer_can_have_different_observations
#print axioms changed_import_path_changes_grain_result
#print axioms late_type_assignment_holds_argument
#print axioms modes_unchanged_by_declaration
#print axioms equation_edits_outside_gap
#print axioms lost_and_defined_again_by_the_argument
#print axioms inlining_ahead_of_the_call
#print axioms refreshed_translation_calls_late_definition

end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaProgramVisibility.Controls
