module

public import Mettapedia.Languages.MeTTa.PeTTa.Eval
public import Mettapedia.Languages.MeTTa.PeTTa.Unifying
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingCompilerLocals
public import Mettapedia.Languages.MeTTa.BindingVersions
public import Mettapedia.Languages.MeTTa.SequenceProjection
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRigidHead
public import Mettapedia.Machines.TIsa.PreparedWordGuards

/-!
# Slot-based observations at a PeTTa handoff

Elaboration replaces source names by frame indices. Constructor syntax is
shared until a consumer asks for its contents. A metatype observation can
inspect a ready slot or a constructor root and uses the reached world.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOccurrenceSlots

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst applySubst_nil)
open SubstitutionAlgebra (vars subst comp restrict)

inductive SlotTerm where
  | literal (value : Atom)
  | read (index : Nat)
  | node (children : List SlotTerm)

def lower (layout : List String) : Atom → Option SlotTerm
  | .symbol name => some (.literal (.symbol name))
  | .grounded value => some (.literal (.grounded value))
  | .var name => (layout.idxOf? name).map SlotTerm.read
  | .expression children => (lowerArgs children).map SlotTerm.node
where
  lowerArgs : List Atom → Option (List SlotTerm)
    | [] => some []
    | a :: as => do
        let head ← lower layout a
        let tail ← lowerArgs as
        pure (head :: tail)

def capture (layout : List String) (env : SubstitutionAlgebra.Subst) : Array Atom :=
  (layout.map fun name => (env name).getD (.var name)).toArray

theorem capture_read (layout : List String) (env : SubstitutionAlgebra.Subst)
    {name : String} {index : Nat} (found : layout.idxOf? name = some index) :
    (capture layout env)[index]? = some ((env name).getD (.var name)) := by
  obtain ⟨bound, atIndex, _⟩ := List.idxOf?_eq_some_iff.mp found
  have cell : layout[index]? = some name := by
    rw [List.getElem?_eq_getElem bound, atIndex]
  simp [capture, cell]

def force (slots : Array Atom) : SlotTerm → Option Atom
  | .literal atom => some atom
  | .read index => slots[index]?
  | .node children => (forceArgs children).map Atom.expression
where
  forceArgs : List SlotTerm → Option (List Atom)
    | [] => some []
    | a :: as => do
        let head ← force slots a
        let tail ← forceArgs as
        pure (head :: tail)

theorem force_lower_view (layout : List String) (environment : SubstitutionAlgebra.Subst) :
    ∀ (source : Atom) (code : SlotTerm), lower layout source = some code →
      force (capture layout environment) code = some (subst environment source)
  | .symbol name, code, lowered => by
      simp [lower] at lowered
      subst code
      rfl
  | .grounded value, code, lowered => by
      simp [lower] at lowered
      subst code
      rfl
  | .var name, code, lowered => by
      cases found : layout.idxOf? name with
      | none => simp [lower, found] at lowered
      | some index =>
          simp [lower, found] at lowered
          subst code
          exact capture_read layout environment found
  | .expression children, code, lowered => by
      cases found : lower.lowerArgs layout children with
      | none => simp [lower, found] at lowered
      | some terms =>
          simp [lower, found] at lowered
          subst code
          simp [force, subst, force_lowerArgs children terms found]
where
  force_lowerArgs : ∀ (children : List Atom) (terms : List SlotTerm),
      lower.lowerArgs layout children = some terms →
      force.forceArgs (capture layout environment) terms =
        some (subst.substList environment children)
    | [], terms, lowered => by
        simp [lower.lowerArgs] at lowered
        subst terms
        rfl
    | a :: as, terms, lowered => by
        cases head : lower layout a with
        | none => simp [lower.lowerArgs, head] at lowered
        | some first =>
            cases tail : lower.lowerArgs layout as with
            | none => simp [lower.lowerArgs, head, tail] at lowered
            | some rest =>
                simp [lower.lowerArgs, head, tail] at lowered
                subst terms
                simp [force.forceArgs, subst.substList,
                  force_lower_view layout environment a first head, force_lowerArgs as rest tail]

theorem force_lower (layout : List String) (bindings : Subst)
    (source : Atom) (code : SlotTerm) (lowered : lower layout source = some code) :
    force (capture layout bindings.lookup) code = some (applySubst bindings source) := by
  rw [Mettapedia.Languages.ProcessCalculi.MORK.applySubst_eq_subst]
  exact force_lower_view layout bindings.lookup source code lowered

theorem force_lower.force_lowerArgs (layout : List String) (bindings : Subst)
    (children : List Atom) (terms : List SlotTerm) (lowered : lower.lowerArgs layout children = some terms) :
    force.forceArgs (capture layout bindings.lookup) terms = some (applySubst.applySubstList bindings children) := by
  rw [Mettapedia.Languages.ProcessCalculi.MORK.applySubstList_eq_substList]
  exact force_lower_view.force_lowerArgs layout bindings.lookup children terms lowered

/-- Reopen the authored syntax of an ordinary hole. Slot references become
lexical variables, so arguments still observe values at their own demand
boundaries. -/
def reopen (layout : List String) (code : SlotTerm) (caller : Eval.Configuration)
    (bindings : Subst) : Option Eval.Configuration :=
  (force (capture layout (Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup [])) code).map fun source =>
    { caller with control := .evaluate bindings source }

theorem reopen_lower (layout : List String) (source : Atom) (code : SlotTerm)
    (caller : Eval.Configuration) (bindings : Subst)
    (lowered : lower layout source = some code) :
    reopen layout code caller bindings =
      some { caller with control := .evaluate bindings source } := by
  simp [reopen, force_lower layout [] source code lowered, applySubst_nil]

/-- The constructor opens the same ordered operand continuation while
retaining its lexical substitution. Selecting this transition spends one
source step. Calls in the operands still open in the world they reach. -/
theorem reopen_constructor_step (program : SpaceSemantics.Program)
    (caller : Eval.Configuration) (bindings : Subst) (head : String) (arguments : List Atom)
    (layout : List String) (code : SlotTerm)
    (lowered : lower layout (.expression (.symbol head :: arguments)) = some code)
    (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (inert : (Eval.ioHead head || StdLib.known head || program.equations.any (·.head == head)) = false) :
    (reopen layout code caller bindings).bind (Eval.step program) =
      some { caller with control := .arguments bindings .data (.symbol head :: arguments) [] 0 } := by
  rw [reopen_lower _ _ _ _ _ lowered, Option.bind_some]
  apply (Eval.step_iff_transition _ _ _).mpr
  have unknown : StdLib.known head = false := by
    simp only [Bool.or_eq_false_iff] at inert
    exact inert.1.2
  exact .data_enter rfl
    (Eval.controlForm_application ordinary (.inl (Eval.ne_match_of_not_known unknown))) inert

def constructorSource (caller : Eval.Configuration) (bindings : Subst)
    (head : String) (fields : List Atom) : Eval.Configuration :=
  { caller with control := .evaluate bindings (.expression (.symbol head :: fields)) }

/-- Enter the ordered field continuation directly once the reached head
has been confirmed to be data. Its fields keep their lexical environment. -/
def enterConstructor (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (head : String) (written : List Atom) (layout : List String)
    (fields : List SlotTerm) : Option Eval.Configuration :=
  if Eval.ioHead head || StdLib.known head || program.equations.any (·.head == head) then
    Eval.step program (constructorSource caller bindings head written)
  else
    (force.forceArgs (capture layout (Subst.lookup [])) fields).map fun arguments =>
      { caller with control := .arguments bindings .data (.symbol head :: arguments) [] 0 }

theorem enterConstructor_step (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (head : String) (written : List Atom) (layout : List String)
    (fields : List SlotTerm) (lowered : lower.lowerArgs layout written = some fields)
    (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"]) :
    enterConstructor program caller bindings head written layout fields =
      Eval.step program (constructorSource caller bindings head written) := by
  have loweredNode : lower layout (.expression (.symbol head :: written)) =
      some (.node (.literal (.symbol head) :: fields)) := by
    simp [lower, lower.lowerArgs, lowered]
  have authored := force_lower.force_lowerArgs layout [] written fields lowered
  rw [applySubst_nil.applySubstList_nil] at authored
  unfold enterConstructor
  split
  · rfl
  · rename_i uncallable
    have inert := Bool.eq_false_iff.mpr uncallable
    rw [authored]
    have step := reopen_constructor_step program caller bindings head written layout _ loweredNode ordinary inert
    rw [reopen_lower _ _ _ _ _ loweredNode, Option.bind_some] at step
    exact step.symm

theorem constructor_callable_falls_through (program : SpaceSemantics.Program)
    (caller : Eval.Configuration) (bindings : Subst) (head : String) (written : List Atom)
    (layout : List String) (fields : List SlotTerm)
    (installed : program.equations.any (·.head == head) = true) :
    enterConstructor program caller bindings head written layout fields =
      Eval.step program (constructorSource caller bindings head written) := by
  simp [enterConstructor, installed]

/-- Enter the ordinary operand worklist for a known equation head. Each
operand is reopened as source under the same lexical frame. -/
def enterNamedArguments (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (head : String) (written : List Atom) (layout : List String)
    (fields : List SlotTerm) : Option Eval.Configuration :=
  if program.equations.any (·.head == head) then
    (force.forceArgs (capture layout (Subst.lookup [])) fields).map fun arguments =>
      { caller with control := .arguments bindings (.function head) arguments [] 0 }
  else Eval.step program (constructorSource caller bindings head written)

theorem enterNamedArguments_step (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (head : String) (written : List Atom) (layout : List String)
    (fields : List SlotTerm) (lowered : lower.lowerArgs layout written = some fields)
    (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (notIntrinsic : StdLib.known head = false) :
    enterNamedArguments program caller bindings head written layout fields =
      Eval.step program (constructorSource caller bindings head written) := by
  have authored := force_lower.force_lowerArgs layout [] written fields lowered
  rw [applySubst_nil.applySubstList_nil] at authored
  unfold enterNamedArguments
  split
  · rename_i callable
    rw [authored]
    apply ((Eval.step_iff_transition _ _ _).mpr ?_).symm
    exact .call_enter rfl
      (Eval.controlForm_application ordinary (.inl (Eval.ne_match_of_not_known notIntrinsic)))
      (by simp [callable])
  · rfl

/-- Variables the next environment may read. Follow only the source names
occurring in this term and the values supplied for those names. -/
def reachableVars (bindings : SubstitutionAlgebra.Subst) (source : Atom) : List String :=
  (vars source).flatMap fun name => vars ((bindings name).getD (.var name))

theorem vars_after_substitution (bindings : SubstitutionAlgebra.Subst) (source : Atom) :
    vars (subst bindings source) = reachableVars bindings source := by
  match source with
  | .symbol _ => rfl
  | .grounded _ => rfl
  | .var _ => simp [reachableVars, vars, subst]
  | .expression children =>
      simp only [reachableVars, vars, subst]
      exact children_support children (fun child _ => vars_after_substitution bindings child)
where
  children_support (children : List Atom)
      (ih : ∀ child ∈ children, vars (subst bindings child) = reachableVars bindings child) :
      vars.varsList (subst.substList bindings children) =
        (vars.varsList children).flatMap (fun name => vars ((bindings name).getD (.var name))) := by
    induction children with
    | nil => rfl
    | cons first rest tail =>
        simp only [vars.varsList, subst.substList, List.flatMap_append]
        rw [ih first (List.mem_cons_self ..), tail (fun child member => ih child (List.mem_cons_of_mem _ member))]
        rfl
/-- Compose the two restricted environments before the consumer observes a
value. The second boundary can read a name introduced through the first. -/
theorem composed_on_reachable_vars (first next : SubstitutionAlgebra.Subst) (source : Atom) :
    subst (comp (restrict first (vars source)) (restrict next (reachableVars first source))) source =
      subst next (subst first source) := by
  rw [← SubstitutionAlgebra.subst_subst, SubstitutionAlgebra.subst_restrict_vars,
    ← vars_after_substitution]
  exact SubstitutionAlgebra.subst_restrict_vars _ _

def aliasEnv (name : String) : Option Atom :=
  if name = "x" then some (.var "y") else none

def valueEnv (name : String) : Option Atom :=
  if name = "y" then some (.symbol "value") else none

theorem second_environment_reads_alias :
    subst (comp aliasEnv (restrict valueEnv (vars (.var "x")))) (.var "x") = .var "y" ∧
      subst (comp aliasEnv (restrict valueEnv (reachableVars aliasEnv (.var "x")))) (.var "x") =
        .symbol "value" := by
  simp [aliasEnv, valueEnv, reachableVars, vars, subst, restrict, comp]

/-- Structural inspection of the current value at the ready-argument boundary. -/
def metatype (world : Effects.State) (slots : Array Atom) : SlotTerm → Option Atom
  | .literal atom => some (StdLib.metatype world atom)
  | .read index => slots[index]?.map (StdLib.metatype world)
  | .node _ => some (.symbol "Expression")

theorem metatype_force (world : Effects.State) (slots : Array Atom)
    (code : SlotTerm) (value : Atom) (ready : force slots code = some value) :
    metatype world slots code = some (StdLib.metatype world value) := by
  cases code with
  | literal atom =>
      simp [force] at ready
      subst value
      rfl
  | read index =>
      simp only [force] at ready
      simp [metatype, ready]
  | node children =>
      cases built : force.forceArgs slots children with
      | none => simp [force, built] at ready
      | some items =>
          simp [force, built] at ready
          subst value
          rfl

def resumeMetatype (slots : Array Atom) (code : SlotTerm)
    (current : Eval.Configuration) : Option Eval.Configuration :=
  (metatype current.state slots code).map
    fun answer => { current with control := .returned [answer] }

def metatypeSource (current : Eval.Configuration) (bindings : Subst) (value : Atom) :
    Eval.Configuration :=
  { current with control := .arguments bindings (.function "get-metatype") [] [value] 1 }

private theorem ready_metatype (program : SpaceSemantics.Program) (current : Eval.Configuration)
    (bindings : Subst) (value : Atom) :
    Eval.step program (metatypeSource current bindings value) =
      some { current with control := .returned [StdLib.metatype current.state value] } := by
  have localOp : Eval.ioHead "get-metatype" = false := by decide
  have intrinsic : StdLib.known "get-metatype" = true := by decide
  have answer : StdLib.apply current.state "get-metatype" [value] =
      .ok (current.state, [StdLib.metatype current.state value]) := rfl
  simp only [metatypeSource, Eval.step, localOp, intrinsic, Bool.false_eq_true, ↓reduceIte, answer]

theorem resumeMetatype_step (program : SpaceSemantics.Program) (current : Eval.Configuration)
    (layout : List String) (bindings : Subst) (source : Atom) (code : SlotTerm)
    (lowered : lower layout source = some code) :
    resumeMetatype (capture layout bindings.lookup) code current =
      Eval.step program (metatypeSource current bindings (applySubst bindings source)) := by
  rw [resumeMetatype, metatype_force current.state (capture layout bindings.lookup) code
    (applySubst bindings source) (force_lower layout bindings source code lowered), ready_metatype]
  rfl

theorem resumeMetatype_run (program : SpaceSemantics.Program) (current : Eval.Configuration)
    (layout : List String) (bindings : Subst) (source : Atom) (code : SlotTerm)
    (lowered : lower layout source = some code) (fuel : Nat) :
    (resumeMetatype (capture layout bindings.lookup) code current).map (Eval.run program fuel) =
      some (Eval.run program (fuel + 1) (metatypeSource current bindings (applySubst bindings source))) := by
  rw [resumeMetatype_step program current layout bindings source code lowered]
  rw [ready_metatype, Eval.run_succ_of_step _ _ _ _ (ready_metatype program current bindings _)]
  rfl

open BindingVersions (BindingUpdate Image)
open Mettapedia.GSLT.Core.BranchCaptureAlgebra (Admitted)

/-- Observe an exposed expression's field or suffix while leaving its
lexical environment attached. The caller has already resolved the root. -/
def selectSequence (direction : SequenceProjection.Direction)
    (fields : List Atom) (image : Image) : Option SubstitutionAlgebra.Closure :=
  (SequenceProjection.project direction (.expression fields)).map fun selected =>
    (selected, image.denote)

/-- Selecting the view before a later refinement preserves the observation
of applying both environments to the source before selecting. Escape may
share the captured bindings with independently live branches. -/
theorem selectSequence_refinement (direction : SequenceProjection.Direction)
    (fields : List Atom) (image : Image) (later : SubstitutionAlgebra.Subst) :
    (selectSequence direction fields image.escape).map
        (fun value => SubstitutionAlgebra.force (SubstitutionAlgebra.extend value later)) =
      SequenceProjection.project direction (subst later (subst image.denote (.expression fields))) := by
  rw [SequenceProjection.project_subst_refinement]
  simp only [selectSequence, Option.map_map, Function.comp_def,
    SubstitutionAlgebra.extend, SubstitutionAlgebra.force, BindingVersions.escape_exact]

theorem selectSequence_interleaved :
    let shared : Image := .shared (.root SubstitutionAlgebra.empty)
    let first := shared.write ⟨"first", .symbol "a"⟩
    let second := first.escape.write ⟨"first", .symbol "b"⟩
    let answer := fun image =>
      (selectSequence .head [.var "first", .symbol "unused"] image.escape).map
        SubstitutionAlgebra.force
    [answer first, answer second, answer first] =
      [some (.symbol "a"), some (.symbol "b"), some (.symbol "a")] := by
  rfl

private theorem projectedFields_length (bindings : SubstitutionAlgebra.Subst) (fields : List Atom) :
    (subst.substList bindings fields).length = fields.length := by
  induction fields with
  | nil => rfl
  | cons first rest ih => simp only [subst.substList, List.length_cons, ih]

/-- Distinct arities of exposed expression roots decide structural
inequality under every refinement of their captured operands. -/
theorem expressionArity_rejects (first second : List Atom) (left right : Image)
    (later : SubstitutionAlgebra.Subst) (different : first.length ≠ second.length) :
    SubstitutionAlgebra.force (SubstitutionAlgebra.extend (.expression first, left.denote) later) ≠
      SubstitutionAlgebra.force (SubstitutionAlgebra.extend (.expression second, right.denote) later) := by
  intro same
  have equalLength := congrArg (fun
      | Atom.expression fields => fields.length
      | _ => 0) same
  simp only [SubstitutionAlgebra.force, SubstitutionAlgebra.extend, subst, projectedFields_length] at equalLength
  exact different equalLength

theorem equalArity_can_observe_later_binding :
    let openValue := Atom.expression [.symbol "cell", .var "value"]
    let closedValue := Atom.expression [.symbol "cell", .symbol "done"]
    let later : SubstitutionAlgebra.Subst := fun name =>
      if name = "value" then some (.symbol "done") else none
    openValue ≠ closedValue ∧ subst later openValue = closedValue := by
  decide

def resumeCapturedMetatype (layout : List String) (image : Image) (code : SlotTerm)
    (current : Eval.Configuration) : Option Eval.Configuration :=
  resumeMetatype (capture layout image.denote) code current

theorem resumeCapturedMetatype_escape (layout : List String) (image : Image) (code : SlotTerm)
    (current : Eval.Configuration) :
    resumeCapturedMetatype layout image.escape code current =
      resumeCapturedMetatype layout image code current := by
  simp only [resumeCapturedMetatype, BindingVersions.escape_exact]

theorem capture_for_frontier (layout : List String) (image : Image) (code : SlotTerm)
    (current : Eval.Configuration) :
    Admitted image.escape.capacity .ownedMultiShot ∧
      resumeCapturedMetatype layout image.escape code current =
        resumeCapturedMetatype layout image code current :=
  ⟨BindingVersions.escape_admits_multiShot image,
    resumeCapturedMetatype_escape layout image code current⟩

theorem resumeCapturedMetatype_write (layout : List String) (image : Image) (update : BindingUpdate)
    (code : SlotTerm) (current : Eval.Configuration) :
    resumeCapturedMetatype layout (image.escape.write update) code current =
      resumeMetatype (capture layout (BindingVersions.logicalWrite image.denote update)) code current := by
  unfold resumeCapturedMetatype
  have written : (image.write update).denote = BindingVersions.logicalWrite image.denote update :=
    BindingVersions.imageStore.write_exact image update
  rw [BindingVersions.escape_write_exact, written]

def beforeObservation : Eval.Configuration := Eval.start Effects.empty (.symbol "original")

def firstCapture : Image := .exclusive
  ((BindingVersions.ExclusiveRegion.thaw (.root fun _ => none)).write ⟨"value", .var "open"⟩)

def secondCapture : Image := firstCapture.escape.write ⟨"value", .expression []⟩

/-- A second continuation may write a different value and run before the first
resumes again. Each observation sees the binding captured by its own continuation. -/
theorem interleaved_metatype :
    let observe := fun image => (resumeCapturedMetatype ["value"] image (.read 0) beforeObservation).map
      (·.control)
    [observe firstCapture.escape, observe secondCapture, observe firstCapture.escape] =
      [some (.returned [.symbol "Variable"]), some (.returned [.symbol "Expression"]),
        some (.returned [.symbol "Variable"])] := by
  rfl

/-- The slot may remain shared across a space write. The operation reads the
reached registry each time, so retaining its earlier answer would be unsound. -/
theorem metatype_reads_live_registry :
    let value := Atom.symbol "widget"
    let before := beforeObservation
    let rows := [Atom.expression [.symbol "=", .expression [value], .symbol "body"]]
    let after := { before with state := NamedSpaces.Store.new rows [] }
    [metatype before.state #[value] (.read 0), metatype after.state #[value] (.read 0)] =
      [some (.symbol "Symbol"), some (.symbol "Grounded")] := by
  rfl

def branchSource (caller : Eval.Configuration) (bindings : Subst)
    (yes no : Atom) (answers : List Atom) : Eval.Configuration :=
  { caller with control := .returned answers, frames := .branch bindings yes no :: caller.frames }

/-- A residual Boolean selection passes a source view and its capture to each
selected continuation. List traversal accounts for order and multiplicity. -/
def resumeBranch (caller : Eval.Configuration) (bindings : Subst)
    (yes no : Atom) (answers : List Atom) : Eval.Configuration :=
  let continuations := answers.map fun answer =>
    if answer == Effects.boolean true then Eval.Control.evaluate bindings yes
    else Eval.Control.evaluate bindings no
  { caller with control := .sequence continuations [] }

theorem resumeBranch_step (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (yes no : Atom) (answers : List Atom) :
    Eval.step program (branchSource caller bindings yes no answers) =
      some (resumeBranch caller bindings yes no answers) := by
  simp only [Eval.step, branchSource, resumeBranch]
  congr 3
  apply List.map_congr_left
  intro answer _
  split <;> rfl

/-- Resuming a selected branch consumes the reference debit and keeps the
already reached world, effects, and caller frames. -/
theorem resumeBranch_run (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (yes no : Atom) (answers : List Atom) (fuel : Nat) :
    Eval.run program (fuel + 1) (branchSource caller bindings yes no answers) =
      Eval.run program fuel (resumeBranch caller bindings yes no answers) :=
  Eval.run_succ_of_step _ _ _ _ (resumeBranch_step program caller bindings yes no answers)

/-- A binding or case arm retains its authored body and the substitution
produced by the exact matcher. The body is entered only after selection. -/
def enterBodies (caller : Eval.Configuration) (bodies : List (Subst × Atom)) : Eval.Configuration :=
  { caller with control := .sequence (bodies.map fun (bindings, body) => .evaluate bindings body) [] }

def bindingSource (caller : Eval.Configuration) (frame : Eval.Frame) (answers : List Atom) :
    Eval.Configuration :=
  { caller with control := .returned answers, frames := frame :: caller.frames }

def resumeLet (caller : Eval.Configuration) (bindings : Subst)
    (pattern body : Atom) (answers : List Atom) : Eval.Configuration :=
  enterBodies caller (answers.filterMap fun answer =>
    (SpaceSemantics.matchBinding bindings pattern answer).map fun captured => (captured, body))

def resumeCase (caller : Eval.Configuration) (bindings : Subst)
    (cases : SpaceSemantics.Cases) (answers : List Atom) : Eval.Configuration :=
  enterBodies caller (answers.filterMap fun answer => SpaceSemantics.selectCase bindings answer cases)

theorem resumeLet_step (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (pattern body : Atom) (answers : List Atom) :
    Eval.step program (bindingSource caller (.bind bindings pattern body) answers) =
      some (resumeLet caller bindings pattern body answers) := by
  simp only [Eval.step, bindingSource, resumeLet, enterBodies, List.map_filterMap, Option.map_map]
  rfl

theorem resumeCase_step (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (cases : SpaceSemantics.Cases) (answers : List Atom) :
    Eval.step program (bindingSource caller (.select bindings cases) answers) =
      some (resumeCase caller bindings cases answers) := by
  simp only [Eval.step, bindingSource, resumeCase, enterBodies, List.map_filterMap]

def bindingSequenceSource (caller : Eval.Configuration) (bindings : Subst)
    (pairs : List Atom) (body : Atom) : Eval.Configuration :=
  { caller with control := .evaluate bindings (.expression [.symbol "let*", .expression pairs, body]) }

def applicationSource (caller : Eval.Configuration) (bindings : Subst)
    (head : String) (values : Array Atom) : Eval.Configuration :=
  { caller with control := .arguments bindings (.function head) [] values.toList values.size }

/-- A resolved ordinary head can enter ordered clauses directly through the
exact matcher. A changed arity falls back at this same ready-argument site. -/
def resumeApplication (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (head : String) (values : Array Atom)
    (compiled : Option (PeTTaRigidHead.CompiledAt program)) : Option Eval.Configuration :=
  if values.toList.length ∈ Eval.arities program head then
    some { caller with control := .sequence (PeTTaRigidHead.select program compiled head values.toList) [] }
  else Eval.step program (applicationSource caller bindings head values)

theorem resumeApplication_step (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (head : String) (values : Array Atom)
    (compiled : Option (PeTTaRigidHead.CompiledAt program))
    (ordinary : Eval.ioHead head = false) (notIntrinsic : StdLib.known head = false) :
    resumeApplication program caller bindings head values compiled =
      Eval.step program (applicationSource caller bindings head values) := by
  unfold resumeApplication
  split
  · rename_i saturated
    simp only [applicationSource, Eval.step, ordinary, notIntrinsic, Bool.false_eq_true, ↓reduceIte]
    rw [Eval.application_saturated saturated, PeTTaRigidHead.select_exact]
  · rfl

/-! A computed head has two handoffs in the unifying evaluator. The first
visits the written head and operands in order. The second selects a callee
from the ready values and the world reached by those visits. -/

def enterComputedOperands (caller : Unifying.Configuration) (bindings : Subst)
    (head operands : List Atom) : Unifying.Configuration :=
  { caller with
    control := .arguments bindings .data (.expression head :: operands) [] 0
    frames := .dispatch :: caller.frames }

theorem enterComputedOperands_step (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (head operands : List Atom) :
    Unifying.step registry
      { caller with control := .evaluate bindings (.expression (.expression head :: operands)) } =
      some (enterComputedOperands caller bindings head operands) := by
  cases operands <;>
    simp [Unifying.step, Unifying.partial?, Unifying.dynamicItems, enterComputedOperands]

theorem enterComputedOperands_run (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (head operands : List Atom) (fuel : Nat) :
    Unifying.run registry (fuel + 1)
      { caller with control := .evaluate bindings (.expression (.expression head :: operands)) } =
      Unifying.run registry fuel (enterComputedOperands caller bindings head operands) := by
  conv_lhs => rw [Unifying.run]
  rw [enterComputedOperands_step]

private theorem passiveDataStage (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (arguments pending values : List Atom)
    (index fuel : Nat) (passive : ∀ argument ∈ arguments, Eval.passiveArgument argument = true) :
    Unifying.run registry (fuel + 4 * arguments.length)
      { caller with control := .arguments bindings .data (arguments ++ pending) values index } =
    Unifying.run registry fuel
      { caller with
        control := .arguments bindings .data pending (values ++ arguments.map (Unifying.resolve bindings))
          (index + arguments.length)
        frames := List.replicate arguments.length (.sequence [] []) ++ caller.frames } := by
  induction arguments generalizing caller values index with
  | nil => simp
  | cons first rest ih =>
      let frame := Unifying.Frame.argument .data (rest ++ pending) values index
      let value := Unifying.resolve bindings first
      let next := Unifying.Control.arguments bindings .data (rest ++ pending) (values ++ [value]) (index + 1)
      have entered : Unifying.step registry
          { caller with control := .arguments bindings .data (first :: rest ++ pending) values index } =
        some { caller with control := .evaluate bindings first, frames := frame :: caller.frames } := rfl
      have ready := passive first List.mem_cons_self
      have observed : Unifying.step registry
          { caller with control := .evaluate bindings first, frames := frame :: caller.frames } =
        some { caller with control := .returned [⟨value, bindings⟩], frames := frame :: caller.frames } := by
        cases first <;> simp_all [Eval.passiveArgument, Unifying.step, value, applySubst]
      have returned : Unifying.step registry
          { caller with control := .returned [⟨value, bindings⟩], frames := frame :: caller.frames } =
        some { caller with control := .sequence [next] [] } := rfl
      have continues : Unifying.step registry { caller with control := .sequence [next] [] } =
        some { caller with control := next, frames := .sequence [] [] :: caller.frames } := rfl
      let tailFuel := fuel + 4 * rest.length
      rw [show fuel + 4 * (first :: rest).length =
        (((tailFuel + 1) + 1) + 1) + 1 by simp [tailFuel]; omega]
      have visits :
          Unifying.run registry (tailFuel + 1 + 1 + 1 + 1)
            { caller with control := .arguments bindings .data (first :: rest ++ pending) values index } =
          Unifying.run registry tailFuel
            { caller with control := next, frames := .sequence [] [] :: caller.frames } := calc
        _ = Unifying.run registry (tailFuel + 1 + 1 + 1)
            { caller with control := .evaluate bindings first, frames := frame :: caller.frames } := by
          rw [Unifying.run, entered]
        _ = Unifying.run registry (tailFuel + 1 + 1)
            { caller with control := .returned [⟨value, bindings⟩], frames := frame :: caller.frames } := by
          rw [Unifying.run, observed]
        _ = Unifying.run registry (tailFuel + 1) { caller with control := .sequence [next] [] } := by
          rw [Unifying.run, returned]
        _ = _ := by rw [Unifying.run, continues]
      rw [visits]
      have frames : List.replicate rest.length (.sequence [] [] : Unifying.Frame) ++
          .sequence [] [] :: caller.frames =
        List.replicate (rest.length + 1) (.sequence [] []) ++ caller.frames := by
        rw [List.replicate_add, List.replicate_one, List.append_assoc]
        rfl
      simpa only [next, value, tailFuel, List.map_cons, List.length_cons, List.append_assoc,
        List.singleton_append, Nat.add_assoc, Nat.add_right_comm index 1, frames] using
        ih { caller with frames := .sequence [] [] :: caller.frames } (values ++ [value]) (index + 1)
          (fun argument member => passive argument (List.mem_cons_of_mem _ member))

def readyApplicationHead : Atom → Bool
  | .var _ => true
  | compound@(.expression _) => (Unifying.partial? compound).isNone
  | _ => false

/-- Read a lexical head and passive operands as values. Restore
the dynamic dispatch frame and account for each elided source visit. -/
def enterReadyApplication (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (fields : List SlotTerm) : Option Unifying.Configuration := do
  let (head :: first :: rest) ← force.forceArgs (capture layout bindings.lookup) fields | none
  if readyApplicationHead head then
    let values := head :: first :: rest
    some { caller with
      control := .arguments bindings .data [] values values.length
      frames := List.replicate values.length (.sequence [] []) ++ .dispatch :: caller.frames }
  else none

theorem enterReadyApplication_run (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (layout : List String)
    (fields : List SlotTerm) (name : String) (first : Atom) (rest : List Atom) (fuel : Nat)
    (lowered : lower.lowerArgs layout (.var name :: first :: rest) = some fields)
    (ready : readyApplicationHead (Unifying.resolve bindings (.var name)) = true)
    (passive : ∀ argument ∈ first :: rest, Eval.passiveArgument argument = true) :
    (enterReadyApplication caller bindings layout fields).map (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + 4 * (rest.length + 2) + 1)
        { caller with control := .evaluate bindings (.expression (.var name :: first :: rest)) }) := by
  have listed (arguments : List Atom) :
      applySubst.applySubstList bindings arguments = arguments.map (Unifying.resolve bindings) := by
    induction arguments with
    | nil => rfl
    | cons argument rest ih => simp only [applySubst.applySubstList, List.map_cons, ih]
  have captured := force_lower.force_lowerArgs layout bindings _ fields lowered
  rw [listed, List.map_cons, List.map_cons] at captured
  have entry : Unifying.step registry
      { caller with control := .evaluate bindings (.expression (.var name :: first :: rest)) } =
    some { caller with
      control := .arguments bindings .data (.var name :: first :: rest) [] 0
      frames := .dispatch :: caller.frames } := by
    simp [Unifying.step, Unifying.partial?, Unifying.dynamicItems]
  have stage := passiveDataStage registry { caller with frames := .dispatch :: caller.frames }
    bindings (.var name :: first :: rest) [] [] 0 fuel (by simpa [Eval.passiveArgument] using passive)
  have starts :
      Unifying.run registry (fuel + 4 * (rest.length + 2) + 1)
        { caller with control := .evaluate bindings (.expression (.var name :: first :: rest)) } =
      Unifying.run registry (fuel + 4 * (rest.length + 2))
        { caller with
          control := .arguments bindings .data (.var name :: first :: rest) [] 0
          frames := .dispatch :: caller.frames } := by
    rw [Unifying.run, entry]
  rw [starts]
  simp only [List.length_cons, List.append_nil, List.nil_append, Nat.zero_add, List.map_cons] at stage
  rw [stage]
  simp [enterReadyApplication, captured, ready, Nat.add_assoc]

theorem enterReadyApplication_rejects_partial (caller : Unifying.Configuration) (head : String)
    (held : List Atom) (operand : Atom) :
    enterReadyApplication caller [] []
      [.literal (Eval.partialValue head held), .literal operand] = none := rfl

theorem enterReadyApplication_keeps_head_alias (caller : Unifying.Configuration) :
    enterReadyApplication caller [] ["caller"] [.read 0, .read 0] =
      some { caller with
        control := .arguments [] .data [] [.var "caller", .var "caller"] 2
        frames := [.sequence [] [], .sequence [] [], .dispatch] ++ caller.frames } := rfl

def lexicalPairHead : Atom → Bool
  | .expression [.expression _, _] => true
  | _ => false

def lexicalUnarySource (caller : Unifying.Configuration) (bindings : Subst)
    (head : String) (operand : Atom) : Unifying.Configuration :=
  { caller with control := .evaluate bindings (.expression [.var head, operand]) }

/-- Take the compound head from its slot and enter the written operand.
The operand still owns its evaluations and the dispatch still consumes every result. -/
def enterLexicalUnaryOperand (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (head : SlotTerm) (operand : Atom) : Option Unifying.Configuration := do
  let callee ← force (capture layout bindings.lookup) head
  if lexicalPairHead callee then
    some { caller with
      control := .evaluate bindings operand
      frames := .argument .data [] [callee] 1 :: .sequence [] [] :: .dispatch :: caller.frames }
  else none

theorem enterLexicalUnaryOperand_run (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (layout : List String)
    (head : SlotTerm) (name : String) (operand : Atom) (fuel : Nat)
    (lowered : lower layout (.var name) = some head)
    (pair : lexicalPairHead (Unifying.resolve bindings (.var name)) = true) :
    (enterLexicalUnaryOperand caller bindings layout head operand).map (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + 6) (lexicalUnarySource caller bindings name operand)) := by
  let callee := Unifying.resolve bindings (.var name)
  let dispatch := { caller with frames := .dispatch :: caller.frames }
  let headStage := { dispatch with control := .arguments bindings .data [.var name, operand] [] 0 }
  let argStage :=
    { dispatch with
      control := .arguments bindings .data [operand] [callee] 1
      frames := .sequence [] [] :: dispatch.frames }
  let entered :=
    { caller with
      control := .evaluate bindings operand
      frames := .argument .data [] [callee] 1 :: .sequence [] [] :: .dispatch :: caller.frames }
  have read : force (capture layout bindings.lookup) head = some callee :=
    force_lower layout bindings (.var name) head lowered
  have ready : lexicalPairHead callee = true := pair
  have sourceStep :
      Unifying.step registry (lexicalUnarySource caller bindings name operand) = some headStage := by
    simp [lexicalUnarySource, headStage, dispatch, Unifying.step, Unifying.partial?, Unifying.dynamicItems]
  have headVisit : Unifying.run registry (fuel + 1 + 4) headStage = Unifying.run registry (fuel + 1) argStage := by
    simpa [headStage, argStage, callee] using
      passiveDataStage registry dispatch bindings [.var name] [operand] [] 0 (fuel + 1)
        (by simp [Eval.passiveArgument])
  have operandStep : Unifying.step registry argStage = some entered := rfl
  have runExact : Unifying.run registry (fuel + 6) (lexicalUnarySource caller bindings name operand) =
      Unifying.run registry fuel entered := calc
    _ = Unifying.run registry (fuel + 1 + 4) headStage := by
      rw [Unifying.run, sourceStep]
      rfl
    _ = Unifying.run registry (fuel + 1) argStage := headVisit
    _ = _ := by rw [Unifying.run, operandStep]
  rw [runExact]
  simp [enterLexicalUnaryOperand, read, ready, entered]

theorem enterLexicalUnaryOperand_rejects_named_head (caller : Unifying.Configuration) (operand : Atom) :
    enterLexicalUnaryOperand caller [] [] (.literal (.symbol "target")) operand = none := rfl

/-- A completed argument vector carries its own reached branch's bindings. -/
structure ComputedCall where
  head : Atom
  arguments : List Atom
  bindings : Subst

def ComputedCall.readout (call : ComputedCall) : Unifying.Answer :=
  ⟨.expression (call.head :: call.arguments), call.bindings⟩

def resumeComputedCalls (caller : Unifying.Configuration) (calls : List ComputedCall) :
    Unifying.Configuration :=
  let pending := calls.map fun call => Unifying.Control.dynamic call.bindings call.head call.arguments
  { caller with control := .sequence pending [] }

/-- Rejoin the ordinary dynamic call at the current world. Every ready
occurrence is retained, in order, even when two vectors have equal values. -/
theorem resumeComputedCalls_step (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (calls : List ComputedCall) :
    Unifying.step registry
      { caller with
        control := .returned (calls.map ComputedCall.readout)
        frames := .dispatch :: caller.frames } = some (resumeComputedCalls caller calls) := by
  simp [Unifying.step, List.map_map, Unifying.dispatchAnswer, ComputedCall.readout,
    resumeComputedCalls, Function.comp_def]

theorem resumeComputedCalls_run (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (calls : List ComputedCall) (fuel : Nat) :
    Unifying.run registry (fuel + 1)
      { caller with
        control := .returned (calls.map ComputedCall.readout)
        frames := .dispatch :: caller.frames } =
      Unifying.run registry fuel (resumeComputedCalls caller calls) := by
  conv_lhs => rw [Unifying.run]
  rw [resumeComputedCalls_step]

/-- Read the result of an already-entered strict operand from its prepared
register. The observation itself reads the registry of the reached caller. -/
def readPreparedMetatype (registers : Array Atom) (input : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) : Option Unifying.Configuration :=
  registers[input]?.map fun value =>
    { caller with control := .returned [⟨StdLib.metatype caller.state value, bindings⟩] }

theorem readPreparedMetatype_step (registry : SpaceSemantics.Program)
    (registers : Array Atom) (input index : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (operand : Atom)
    (ready : registers[input]? = some (Unifying.resolve bindings operand)) :
    readPreparedMetatype registers input caller bindings =
      Unifying.step registry
        { caller with control := .arguments bindings (.function "get-metatype") [] [operand] index } := by
  have localOp : Eval.ioHead "get-metatype" = false := by decide
  have intrinsic : StdLib.known "get-metatype" = true := by decide
  have answer : StdLib.apply caller.state "get-metatype" [Unifying.resolve bindings operand] =
      .ok (caller.state, [StdLib.metatype caller.state (Unifying.resolve bindings operand)]) := rfl
  simp [readPreparedMetatype, ready, Unifying.step, localOp, intrinsic,
    Unifying.primitiveInputs, Unifying.primitiveOutputs, Unifying.primitiveUses, Unifying.primitiveCopies,
    answer]

theorem readPreparedMetatype_run (registry : SpaceSemantics.Program)
    (registers : Array Atom) (input index : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (operand : Atom) (fuel : Nat)
    (ready : registers[input]? = some (Unifying.resolve bindings operand)) :
    (readPreparedMetatype registers input caller bindings).map (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + 1)
        { caller with control := .arguments bindings (.function "get-metatype") [] [operand] index }) := by
  have readValue : readPreparedMetatype registers input caller bindings =
      some { caller with
        control := .returned [⟨StdLib.metatype caller.state (Unifying.resolve bindings operand), bindings⟩] } := by
    simp [readPreparedMetatype, ready]
  conv_rhs =>
    arg 1
    rw [Unifying.run]
  rw [← readPreparedMetatype_step registry registers input index caller bindings operand ready, readValue]
  rfl

namespace ReadySequence

inductive Operation where
  | head | tail | size

/-- The retained register path returns only an ordinary value. Sentinels
reopen at the intrinsic's existing boundary. -/
def ordinaryResult : Atom → Option Atom
  | .symbol "Empty" | .expression (.symbol "Error" :: _) => none
  | value => some value

def Operation.read (operation : Operation) (value : Atom) : Option Atom :=
  match operation, value with
  | .head, .expression (first :: _) => ordinaryResult first
  | .tail, .expression (_ :: rest) => ordinaryResult (.expression rest)
  | .size, .expression items => some (.grounded (.int items.length))
  | _, _ => none

def Operation.ofProjection : SequenceProjection.Direction → Operation
  | .head => .head
  | .tail => .tail

theorem projection_exact (direction : SequenceProjection.Direction) (value : Atom) :
    (Operation.ofProjection direction).read value =
      (SequenceProjection.project direction value).bind ordinaryResult := by
  cases direction <;> cases value <;> try rfl
  all_goals
    rename_i fields
    cases fields <;> rfl

def enter (operation : Operation) (slots : Array Atom) (input : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) : Option Unifying.Configuration := do
  let value ← slots[input]?
  let result ← operation.read value
  return { caller with control := .returned [⟨result, bindings⟩] }

theorem size_step (registry : SpaceSemantics.Program) (slots : Array Atom) (input index : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) (written : Atom) (items : List Atom)
    (ready : slots[input]? = some (.expression items))
    (resolved : Unifying.resolve bindings written = .expression items) :
    enter .size slots input caller bindings = Unifying.step registry
      { caller with control := .arguments bindings (.function "size-atom") [] [written] index } := by
  have localOp : Eval.ioHead "size-atom" = false := by decide
  have known : StdLib.known "size-atom" = true := by decide
  simp [enter, Operation.read, ready, Unifying.step, localOp, known, resolved,
    Unifying.primitiveInputs, Unifying.primitiveOutputs, Unifying.primitiveUses,
    Unifying.primitiveCopies]

theorem rejected_carrier_and_sentinels :
    Operation.head.read (.expression []) = none ∧
      Operation.size.read (.var "sequence") = none ∧
      Operation.head.read (.expression [.symbol "Empty", .var "tail"]) = none ∧
      Operation.tail.read (.expression [.var "head", .symbol "Error", .symbol "cause"]) = none := by
  decide +kernel

end ReadySequence

namespace ReadyInteger

open Unifying

inductive Operation where
  | add | subtract | multiply
  | lt | le | gt | ge
  deriving DecidableEq

def Operation.head : Operation → String
  | .add => "+"
  | .subtract => "-"
  | .multiply => "*"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="

def Operation.answer (left right : Int) : Operation → Atom
  | .add => .grounded (.int (left + right))
  | .subtract => .grounded (.int (left - right))
  | .multiply => .grounded (.int (left * right))
  | .lt => Effects.boolean (left < right)
  | .le => Effects.boolean (left ≤ right)
  | .gt => Effects.boolean (left > right)
  | .ge => Effects.boolean (left ≥ right)

/-- Read just the two ready scalar slots in a frame which can also hold
open values. A noninteger operand leaves this realization unavailable. -/
def execute (operation : Operation) (slots : Array Atom) (left right : Nat)
    (caller : Configuration) (bindings : Subst) : Option Configuration :=
  match slots[left]?, slots[right]? with
  | some (.grounded (.int lhs)), some (.grounded (.int rhs)) =>
      some { caller with control := .returned [⟨operation.answer lhs rhs, bindings⟩] }
  | _, _ => none

theorem Operation.exact (operation : Operation) (state : Effects.State) (left right : Int) :
    StdLib.apply state operation.head [.grounded (.int left), .grounded (.int right)] =
      .ok (state, [operation.answer left right]) := by
  cases operation <;> rfl

/-- The two demanded operands suffice, even where an unrelated lexical slot
or a suspended alternative still contains an unresolved variable. -/
theorem execute_step (registry : SpaceSemantics.Program) (operation : Operation)
    (caller : Configuration) (bindings : Subst) (slots : Array Atom)
    (left right index : Nat) (writtenLeft writtenRight : Atom) (lhs rhs : Int)
    (readLeft : slots[left]? = some (.grounded (.int lhs)))
    (readRight : slots[right]? = some (.grounded (.int rhs)))
    (valueLeft : resolve bindings writtenLeft = .grounded (.int lhs))
    (valueRight : resolve bindings writtenRight = .grounded (.int rhs)) :
    execute operation slots left right caller bindings =
      step registry { caller with
        control := .arguments bindings (.function operation.head) [] [writtenLeft, writtenRight] index } := by
  have localOp : Eval.ioHead operation.head = false := by cases operation <;> decide
  have supported : StdLib.known operation.head = true := by cases operation <;> decide
  have ordinary : operation.head ≠ "remove-atom" ∧ operation.head ≠ "match" := by
    cases operation <;> decide
  have linear : primitiveCopies operation.head = false := by cases operation <;> decide
  have inputs : primitiveInputs operation.head caller.uses
      [.grounded (.int lhs), .grounded (.int rhs)] =
        [.grounded (.int lhs), .grounded (.int rhs)] := by
    cases operation <;> rfl
  have uses : primitiveUses operation.head [operation.answer lhs rhs] = 0 := by
    cases operation <;> rfl
  simp [execute, readLeft, readRight, step, localOp, supported, ordinary.1, ordinary.2,
    valueLeft, valueRight, inputs, primitiveOutputs, linear, operation.exact, uses]

theorem execute_run (registry : SpaceSemantics.Program) (operation : Operation)
    (caller : Configuration) (bindings : Subst) (slots : Array Atom)
    (left right index : Nat) (writtenLeft writtenRight : Atom) (lhs rhs : Int) (fuel : Nat)
    (readLeft : slots[left]? = some (.grounded (.int lhs)))
    (readRight : slots[right]? = some (.grounded (.int rhs)))
    (valueLeft : resolve bindings writtenLeft = .grounded (.int lhs))
    (valueRight : resolve bindings writtenRight = .grounded (.int rhs)) :
    (execute operation slots left right caller bindings).map (run registry fuel) =
      some (run registry (fuel + 1) { caller with
        control := .arguments bindings (.function operation.head) [] [writtenLeft, writtenRight] index }) := by
  have ready := execute_step registry operation caller bindings slots left right index
    writtenLeft writtenRight lhs rhs readLeft readRight valueLeft valueRight
  conv_rhs => arg 1; rw [run]
  rw [← ready]
  simp [execute, readLeft, readRight]

theorem open_operand_defers (caller : Configuration) (bindings : Subst) :
    execute .add #[.var "caller", .grounded (.int 1)] 0 1 caller bindings = none :=
  rfl

end ReadyInteger

/-- The leftmost path of an inert nested pattern may end in a name which
is absent from the binding environment. Such a head path leaves no call to
run once the surrounding fields are values. -/
inductive FreshPatternHead (bindings : Subst) : Atom → Prop where
  | free (name : String) (absent : bindings.lookup name = none) : FreshPatternHead bindings (.var name)
  | nested {head : Atom} (rest : List Atom) (inner : FreshPatternHead bindings head) :
      FreshPatternHead bindings (.expression (head :: rest))

theorem FreshPatternHead.resolved_shape {bindings : Subst} {head : Atom}
    (fresh : FreshPatternHead bindings head) :
    (∃ name, Unifying.resolve bindings head = .var name) ∨
      (∃ fields, Unifying.resolve bindings head = .expression fields) := by
  cases fresh with
  | free name absent => exact Or.inl ⟨name, by simp [Unifying.resolve, applySubst, absent]⟩
  | nested rest inner => exact Or.inr ⟨_, rfl⟩

theorem FreshPatternHead.dynamic_data (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (head : Atom) (arguments : List Atom)
    (fresh : FreshPatternHead bindings head) :
    Unifying.step registry { caller with control := .dynamic bindings head arguments } =
      some { caller with
        control := .returned
          [⟨.expression (Unifying.resolve bindings head :: arguments.map (Unifying.resolve bindings)), bindings⟩] } := by
  cases fresh with
  | free name absent => simp [Unifying.step, Unifying.resolve, applySubst, absent, Unifying.partial?]
  | @nested inner rest proof =>
      have resolved := show Unifying.resolve bindings (.expression (inner :: rest)) =
        .expression (Unifying.resolve bindings inner :: applySubst.applySubstList bindings rest) from rfl
      rcases proof.resolved_shape with ⟨name, nameResolved⟩ | ⟨fields, fieldsResolved⟩
      · simp [Unifying.step, resolved, nameResolved, Unifying.partial?]
      · simp [Unifying.step, resolved, fieldsResolved, Unifying.partial?]

theorem heldPatternHeadDeclines :
    ¬ FreshPatternHead [("head", .symbol "target")]
      (.expression [.expression [.var "head", .symbol "field"], .var "rest"]) := by
  intro outer
  cases outer with
  | nested _ inner =>
      cases inner with
      | nested _ head =>
          cases head with
          | free _ absent =>
              have assigned : Mettapedia.Languages.ProcessCalculi.MORK.Subst.lookup
                  [("head", .symbol "target")] "head" =
                  some (.symbol "target") := rfl
              rw [assigned] at absent
              cases absent

/-- A binding destination stays below the application dispatch. Entering
the operand program preserves that caller frame and every older frame. -/
theorem computedOperands_under_binder (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (pattern body : Atom)
    (head operands : List Atom) :
    Unifying.step registry
      { caller with
        control := .evaluate bindings (.expression (.expression head :: operands))
        frames := .bind pattern body :: caller.frames } =
      some { caller with
        control := .arguments bindings .data (.expression head :: operands) [] 0
        frames := .dispatch :: .bind pattern body :: caller.frames } :=
  enterComputedOperands_step registry
    { caller with frames := .bind pattern body :: caller.frames } bindings head operands

namespace OpenOperands

open Unifying

/- A compiled binding can borrow an open value when every reached variable
   position introduces a private local, and all reached tuple positions have
   a resolved constructor. The borrow records caller identities in its slots. -/
mutual
  inductive ReadsPattern : Subst → Atom → Atom → Subst → Prop where
    | slot {bindings : Subst} (name : String) (value : Atom)
        (fresh : FreshLocal name bindings) (avoids : Avoids name value)
        (ready : resolve bindings value = value) :
        ReadsPattern bindings (.var name) value [(name, value)]
    | symbol (bindings : Subst) (name : String) (notQuote : name ≠ "quote") :
        ReadsPattern bindings (.symbol name) (.symbol name) []
    | tuple {bindings : Subst} {patterns values : List Atom} {updates : Subst}
        (ordinary : consView patterns = false)
        (ready : resolve bindings (.expression values) = .expression values)
        (fields : ReadsFields bindings patterns values updates) :
        ReadsPattern bindings (.expression patterns) (.expression values) updates

  inductive ReadsFields : Subst → List Atom → List Atom → Subst → Prop where
    | nil (bindings : Subst) : ReadsFields bindings [] [] []
    | cons {bindings first later : Subst} {pattern value : Atom} {patterns values : List Atom}
        (head : ReadsPattern bindings pattern value first)
        (tail : ReadsFields (first.reverse ++ bindings) patterns values later) :
        ReadsFields bindings (pattern :: patterns) (value :: values) (first ++ later)
end

mutual
  theorem ReadsPattern.exact {bindings updates : Subst} {pattern value : Atom}
      (read : ReadsPattern bindings pattern value updates) (fuel : Nat)
      (enough : atomSize pattern < fuel) :
      unifyPattern fuel bindings pattern value = .ok (updates.reverse ++ bindings) := by
    cases read with
    | slot name value fresh avoids ready =>
        cases fuel with
        | zero => omega
        | succ inner =>
            have positive : 0 < inner := by
              simp only [atomSize] at enough
              omega
            cases inner with
            | zero => omega
            | succ inner =>
                rw [unifyPattern_atom (inner + 1) bindings (.var name) value rfl,
                  unifyTerms_fresh_local fresh value avoids inner, ready]
                rfl
    | symbol bindings name _ =>
        cases fuel with
        | zero => omega
        | succ inner =>
            cases inner with
            | zero => simp [atomSize] at enough
            | succ inner =>
                rw [unifyPattern_atom (inner + 1) bindings
                  (.symbol name) (.symbol name) rfl]
                simp [unifyTerms, resolve, applySubst]
    | @tuple bindings patterns values updates ordinary ready fields =>
        cases fuel with
        | zero => omega
        | succ inner =>
            rw [unifyPattern_expression_of_not_cons ordinary ready]
            apply fields.exact inner
            intro item member
            have small := atomSize_lt_of_mem member
            simp only [atomSize] at small enough
            omega
  termination_by sizeOf pattern

  theorem ReadsFields.exact {bindings updates : Subst} {patterns values : List Atom}
      (read : ReadsFields bindings patterns values updates) (fuel : Nat)
      (enough : ∀ item ∈ patterns, atomSize item < fuel) :
      unifyLists (unifyPattern fuel) bindings patterns values = .ok (updates.reverse ++ bindings) := by
    cases read with
    | nil => rfl
    | @cons bindings first later pattern value patterns values head tail =>
        rw [unifyLists, head.exact fuel (enough _ List.mem_cons_self), Unified.ok_andThen,
          tail.exact fuel (fun item member => enough item (List.mem_cons_of_mem _ member))]
        simp only [List.reverse_append, List.append_assoc]
  termination_by sizeOf patterns
end

theorem ReadsPattern.bind_exact {bindings updates : Subst} {pattern value : Atom}
    (read : ReadsPattern bindings pattern value updates) :
    unifyBinding bindings pattern value = .ok (updates.reverse ++ bindings) := by
  have ordinary : ∀ term, pattern ≠ .expression [.symbol "quote", term] := by
    intro term same
    cases read with
    | slot => cases same
    | symbol => cases same
    | @tuple bindings patterns values updates _ _ fields =>
        cases same
        cases fields with
        | cons quoted rest =>
            cases quoted with
            | symbol _ _ notQuote => exact notQuote rfl
  unfold unifyBinding
  split
  · rename_i term
    exact (ordinary term rfl).elim
  · apply read.exact
    unfold fuelFor
    omega

theorem ReadsFields.arguments_exact {bindings updates : Subst} {patterns values : List Atom}
    (read : ReadsFields bindings patterns values updates) :
    unifyArguments bindings patterns values = .ok (updates.reverse ++ bindings) := by
  apply read.exact
  intro item member
  have small := atomSize_lt_of_mem member
  unfold fuelFor
  omega

def resumeBorrowedLet (caller : Configuration) (body : Atom)
    (bindings updates : Subst) : Configuration :=
  { caller with control := .sequence [.evaluate (updates.reverse ++ bindings) body] [] }

/-- The private slots enter the exact reached continuation on the current
world, with one source step spent by the binder. -/
theorem borrowedLet_step (registry : SpaceSemantics.Program) (caller : Configuration)
    {bindings updates : Subst} {pattern value : Atom} (body : Atom)
    (read : ReadsPattern bindings pattern value updates) :
    step registry { caller with
      control := .returned [⟨value, bindings⟩]
      frames := .bind pattern body :: caller.frames } =
      some (resumeBorrowedLet caller body bindings updates) := by
  simp [step, bindAnswers, read.bind_exact, resumeBorrowedLet]

theorem borrowedLet_run (registry : SpaceSemantics.Program) (caller : Configuration)
    {bindings updates : Subst} {pattern value : Atom} (body : Atom)
    (read : ReadsPattern bindings pattern value updates) (fuel : Nat) :
    run registry (fuel + 1) { caller with
      control := .returned [⟨value, bindings⟩]
      frames := .bind pattern body :: caller.frames } =
      run registry fuel (resumeBorrowedLet caller body bindings updates) := by
  rw [run, borrowedLet_step registry caller body read]

/-- Observe both fields of a nonempty sequence exposed at one read cut.
They can be delivered to a tuple matcher without building the outer pair. -/
def sequenceFields : Atom → Option (List Atom)
  | .expression (first :: rest) => some [first, .expression rest]
  | _ => none

theorem sequenceFields_eq_projections (value : Atom) :
    sequenceFields value = (do
      let first ← SequenceProjection.project .head value
      let rest ← SequenceProjection.project .tail value
      pure [first, rest]) := by
  cases value with
  | expression items => cases items <;> rfl
  | var | symbol | grounded => rfl

theorem sequenceFields_refinement (image : Image) (later : SubstitutionAlgebra.Subst)
    (items : List Atom) :
    sequenceFields (subst later (subst image.escape.denote (.expression items))) =
      (sequenceFields (.expression items)).map (subst.substList (comp image.denote later)) := by
  rw [BindingVersions.escape_exact, SubstitutionAlgebra.subst_subst]
  cases items <;> rfl

/-- Delivering borrowed fields directly enters the same body as the source
binder after its ordinary pair has been delivered. -/
theorem sequenceFields_bind_exact (registry : SpaceSemantics.Program) (caller : Configuration)
    {bindings updates : Subst} {patterns values : List Atom} {input : Atom}
    (exposed : sequenceFields input = some values) (ordinary : consView patterns = false)
    (ready : resolve bindings (.expression values) = .expression values)
    (reads : ReadsFields bindings patterns values updates) (body : Atom) :
    (sequenceFields input).map (fun _ => resumeBorrowedLet caller body bindings updates) =
      step registry { caller with
        control := .returned [⟨.expression values, bindings⟩]
        frames := .bind (.expression patterns) body :: caller.frames } := by
  rw [exposed, borrowedLet_step registry caller body (.tuple ordinary ready reads)]
  rfl

theorem sequenceFields_bind_run (registry : SpaceSemantics.Program) (caller : Configuration)
    {bindings updates : Subst} {patterns values : List Atom} {input : Atom}
    (exposed : sequenceFields input = some values) (ordinary : consView patterns = false)
    (ready : resolve bindings (.expression values) = .expression values)
    (reads : ReadsFields bindings patterns values updates) (body : Atom) (fuel : Nat) :
    (sequenceFields input).map (fun _ => run registry fuel
      (resumeBorrowedLet caller body bindings updates)) =
      some (run registry (fuel + 1) { caller with
        control := .returned [⟨.expression values, bindings⟩]
        frames := .bind (.expression patterns) body :: caller.frames }) := by
  rw [exposed, borrowedLet_run registry caller body (.tuple ordinary ready reads)]
  rfl

theorem sequenceFields_empty : sequenceFields (.expression []) = none := rfl

/-- A private result destination and the resolved arguments can be read in
either order. The absence test applies to the reached values, including
aliases resolved by the caller environment. -/
theorem result_binding_preserves_arguments {bindings : Subst} {destination : String}
    (free : bindings.lookup destination = none) (result : Atom) (arguments : List Atom)
    (independent : ∀ argument ∈ arguments, Avoids destination (resolve bindings argument)) :
    arguments.map (resolve (bindVar bindings destination result)) =
      arguments.map (resolve bindings) := by
  apply List.map_congr_left
  intro argument member
  rw [resolve_bindVar free]
  exact resolve_single_avoided destination result _ (independent argument member)

theorem shared_result_destination_changes_operand :
    resolve (bindVar [] "caller" (.symbol "chosen")) (.var "caller") ≠
      resolve [] (.var "caller") := by
  decide

/-- Two borrowed fields carry the same unresolved caller identity. A later
binding reaches both after the private read. -/
theorem borrowed_fields_preserve_alias :
    let pattern := Atom.expression [.var "left", .var "right"]
    let value := Atom.expression [.var "caller", .var "caller"]
    let slots : Subst := [("right", .var "caller"), ("left", .var "caller")]
    unifyBinding [] pattern value = .ok slots ∧
      resolve (bindVar slots "caller" (.symbol "shared")) (.var "left") = .symbol "shared" ∧
      resolve (bindVar slots "caller" (.symbol "shared")) (.var "right") = .symbol "shared" := by
  decide

/-- A tuple pattern against an unknown root can bind the caller. The private
read has no rule for that input. -/
theorem unresolved_tuple_needs_unifier :
    let pattern := Atom.expression [.var "left", .var "right"]
    let value := Atom.var "caller"
    unifyBinding [] pattern value = .ok [("caller", pattern)] ∧
      ∀ updates, ¬ ReadsPattern [] pattern value updates := by
  dsimp only
  exact ⟨rfl, fun _ read => by cases read⟩

/-- A literal matched against an unknown root must refine the caller. -/
theorem unresolved_symbol_needs_unifier :
    unifyBinding [] (.symbol "K") (.var "caller") = .ok [("caller", .symbol "K")] ∧
      ∀ updates, ¬ ReadsPattern [] (.symbol "K") (.var "caller") updates := by
  exact ⟨rfl, fun _ read => by cases read⟩

end OpenOperands

/-- Reading a native nominal into its original caller identity keeps later
refinements visible. The borrow table belongs to the entered region. -/
theorem native_nominal_refinement (image : Image) (later : SubstitutionAlgebra.Subst)
    (identities : List String) (index : Fin (2^32)) :
    (Mettapedia.Machines.TIsa.PreparedWordGuards.Nominal.read identities
        (Mettapedia.Machines.TIsa.PreparedWordGuards.Nominal.encode index)).map
      (fun name => subst later (subst image.escape.denote (.var name))) =
      identities[index.val]?.map (fun name => subst (comp image.denote later) (.var name)) := by
  rw [Mettapedia.Machines.TIsa.PreparedWordGuards.Nominal.read_encode,
    BindingVersions.escape_exact]
  simp only [SubstitutionAlgebra.subst_subst]

namespace FreshNullary

open Unifying

def answer (caller : Configuration) (bindings : Subst) (name : String) : Answer :=
  ⟨.var (freshName caller.uses name), bindings⟩

def returned (caller : Configuration) (bindings : Subst) (name : String) : Configuration :=
  { caller with control := .returned [answer caller bindings name], uses := caller.uses + 1 }

theorem application_exact (registry : SpaceSemantics.Program)
    (live : List SpaceSemantics.Equation) (head name : String) (bindings : Subst)
    (use : Nat) (saturated : 0 ∈ Eval.arities registry head)
    (one : candidates live head 0 = [⟨head, [], .var name⟩]) :
    application registry live head [] bindings use =
      some (.sequence [.evaluate bindings (.var (freshName use name))] [], 1) := by
  have fits : ([] : List Atom).length ∈ Eval.arities registry head := saturated
  rw [application, ite_eq_left fits]
  simp only [List.length_nil, one]
  rfl

/-- A sole nullary authored equation returning a variable allocates one
identity in the reached store. The returned packet retains the caller's
bindings, effects, and frames. -/
theorem run_exact (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (head name : String) (fuel : Nat)
    (ordinary : Eval.ioHead head = false)
    (noRemove : head ≠ "remove-atom") (noMatch : head ≠ "match")
    (unregistered : StdLib.known head = false)
    (saturated : 0 ∈ Eval.arities (codeRegistry registry caller.privateCode) head)
    (one : candidates (codeEquations caller.state caller.privateCode) head 0 =
      [⟨head, [], .var name⟩]) (fresh : bindings.lookup (freshName caller.uses name) = none) :
    run registry (fuel + 5)
        { caller with control := .arguments bindings (.function head) [] [] 0 } =
      run registry fuel (returned caller bindings name) := by
  have enter := application_exact (codeRegistry registry caller.privateCode)
    (codeEquations caller.state caller.privateCode) head name bindings caller.uses saturated one
  simp only [run, step, List.map_nil, ordinary, Bool.false_eq_true, noRemove, noMatch,
    unregistered, ↓reduceIte, enter, returned, answer, resolve_var_free fresh, List.nil_append]

end FreshNullary

/-- Source-indexed instructions can be entered only at their authored
control boundary. Unsupported controls use an ordinary evaluator step. -/
inductive ReachedSite : Eval.Configuration → Type where
  | metatype (caller : Eval.Configuration) (bindings : Subst) (layout : List String)
      (operand : Atom) (code : SlotTerm) (lowered : lower layout operand = some code) :
      ReachedSite (metatypeSource caller bindings (applySubst bindings operand))
  | branch (caller : Eval.Configuration) (bindings : Subst) (yes no : Atom) (answers : List Atom) :
      ReachedSite (branchSource caller bindings yes no answers)
  | binding (caller : Eval.Configuration) (bindings : Subst) (pattern body : Atom) (answers : List Atom) :
      ReachedSite (bindingSource caller (.bind bindings pattern body) answers)
  | selection (caller : Eval.Configuration) (bindings : Subst)
      (cases : SpaceSemantics.Cases) (answers : List Atom) :
      ReachedSite (bindingSource caller (.select bindings cases) answers)
  | bindingSequence (caller : Eval.Configuration) (bindings : Subst)
      (pairs : List Atom) (body expanded : Atom) (lowered : Eval.nestedLets pairs body = some expanded) :
      ReachedSite (bindingSequenceSource caller bindings pairs body)
  | application (caller : Eval.Configuration) (bindings : Subst) (head : String) (values : Array Atom)
      (compiledAt : (program : SpaceSemantics.Program) → Option (PeTTaRigidHead.CompiledAt program))
      (ordinary : Eval.ioHead head = false) (notIntrinsic : StdLib.known head = false) :
      ReachedSite (applicationSource caller bindings head values)
  | constructorFields (caller : Eval.Configuration) (bindings : Subst) (head : String)
      (written : List Atom) (layout : List String) (fields : List SlotTerm)
      (lowered : lower.lowerArgs layout written = some fields)
      (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"]) :
      ReachedSite (constructorSource caller bindings head written)
  | namedArguments (caller : Eval.Configuration) (bindings : Subst) (head : String)
      (written : List Atom) (layout : List String) (fields : List SlotTerm)
      (lowered : lower.lowerArgs layout written = some fields)
      (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
      (notIntrinsic : StdLib.known head = false) :
      ReachedSite (constructorSource caller bindings head written)

def compileMetatypeSite (caller : Eval.Configuration) (bindings : Subst) (layout : List String)
    (operand : Atom) : Option (ReachedSite (metatypeSource caller bindings (applySubst bindings operand))) :=
  match lowered : lower layout operand with
  | some code => some (.metatype caller bindings layout operand code lowered)
  | none => none

/-- Reuse the dialect's binding elaboration once for the authored sequence.
The saved instruction enters the resulting body with the reached capture. -/
def compileBindingSequence (caller : Eval.Configuration) (bindings : Subst)
    (pairs : List Atom) (body : Atom) : Option (ReachedSite (bindingSequenceSource caller bindings pairs body)) :=
  match lowered : Eval.nestedLets pairs body with
  | some expanded => some (.bindingSequence caller bindings pairs body expanded lowered)
  | none => none

def ReachedSite.advance (program : SpaceSemantics.Program) {source : Eval.Configuration} :
    ReachedSite source → Option Eval.Configuration
  | .metatype caller bindings layout _ code _ => resumeMetatype (capture layout bindings.lookup) code caller
  | .branch caller bindings yes no answers => some (resumeBranch caller bindings yes no answers)
  | .binding caller bindings pattern body answers => some (resumeLet caller bindings pattern body answers)
  | .selection caller bindings cases answers => some (resumeCase caller bindings cases answers)
  | .bindingSequence caller bindings _ _ expanded _ => some { caller with control := .evaluate bindings expanded }
  | .application caller bindings head values compiledAt _ _ =>
      resumeApplication program caller bindings head values (compiledAt program)
  | .constructorFields caller bindings head written layout fields _ _ =>
      enterConstructor program caller bindings head written layout fields
  | .namedArguments caller bindings head written layout fields _ _ _ =>
      enterNamedArguments program caller bindings head written layout fields

theorem ReachedSite.advance_exact (program : SpaceSemantics.Program) {source : Eval.Configuration}
    (site : ReachedSite source) : site.advance program = Eval.step program source := by
  cases site with
  | metatype caller bindings layout operand code lowered =>
      exact resumeMetatype_step program caller layout bindings operand code lowered
  | branch caller bindings yes no answers => exact (resumeBranch_step program caller bindings yes no answers).symm
  | binding caller bindings pattern body answers => exact (resumeLet_step program caller bindings pattern body answers).symm
  | selection caller bindings cases answers => exact (resumeCase_step program caller bindings cases answers).symm
  | bindingSequence caller bindings pairs body expanded lowered =>
      simp only [ReachedSite.advance, bindingSequenceSource, Eval.step, lowered]
  | application caller bindings head values compiledAt ordinary notIntrinsic =>
      exact resumeApplication_step program caller bindings head values (compiledAt program) ordinary notIntrinsic
  | constructorFields caller bindings head written layout fields lowered ordinary =>
      exact enterConstructor_step program caller bindings head written layout fields lowered ordinary
  | namedArguments caller bindings head written layout fields lowered ordinary notIntrinsic =>
      exact enterNamedArguments_step program caller bindings head written layout fields lowered ordinary notIntrinsic

abbrev Planner := (source : Eval.Configuration) → Option (ReachedSite source)

def advanceWith (program : SpaceSemantics.Program) (plan : Planner) (source : Eval.Configuration) :
    Option Eval.Configuration :=
  match plan source with
  | some site => site.advance program
  | none => Eval.step program source

theorem advanceWith_exact (program : SpaceSemantics.Program) (plan : Planner) (source : Eval.Configuration) :
    advanceWith program plan source = Eval.step program source := by
  unfold advanceWith
  split
  · rename_i site _
    exact site.advance_exact program
  · rfl

def drive (step : Eval.Configuration → Option Eval.Configuration) : Nat → Eval.Configuration → Eval.Outcome
  | fuel, source =>
      match source.control, source.frames with
      | .returned answers, [] => .complete source.state answers source.input source.output
      | .fault fault, _ => .fault fault source
      | _, _ =>
          match fuel with
          | 0 => .exhausted source
          | fuel + 1 =>
              match step source with
              | some next => drive step fuel next
              | none => .exhausted source

/-- Every reached handoff preserves the entire result, including the debit
at interruption and the frame, state, and IO at the saved continuation. -/
theorem drive_exact (program : SpaceSemantics.Program) (plan : Planner)
    (fuel : Nat) (source : Eval.Configuration) :
    drive (advanceWith program plan) fuel source = Eval.run program fuel source := by
  induction fuel generalizing source with
  | zero =>
      cases control : source.control <;> cases frames : source.frames <;>
        simp only [drive, Eval.run, control, frames]
  | succ fuel ih =>
      cases control : source.control <;> cases frames : source.frames <;>
        simp only [drive, Eval.run, control, frames, advanceWith_exact, ih] <;>
        cases Eval.step program source <;> rfl

def writeSource (caller : Eval.Configuration) (bindings : Subst) (location row : Atom) :
    Eval.Configuration :=
  { caller with control := .arguments bindings (.function "add-atom") [] [location, row] 2 }

theorem ready_write (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (handle : NamedSpaces.Handle) (row : Atom) (after : Effects.State)
    (concrete : row.isVariable = false) (inserted : Effects.insert caller.state handle row = some after) :
    Eval.step program (writeSource caller bindings (Effects.handleValue handle) row) =
      some { caller with state := after, control := .returned [Effects.boolean true] } := by
  have localOp : Eval.ioHead "add-atom" = false := by decide
  have intrinsic : StdLib.known "add-atom" = true := by decide
  have answer : StdLib.apply caller.state "add-atom" [Effects.handleValue handle, row] =
      .ok (after, [Effects.boolean true]) := by
    change (if row.isVariable then Except.error Effects.Fault.instantiation else
      match Effects.readHandle (Effects.handleValue handle) >>= fun location =>
        Effects.insert caller.state location row with
      | some state => .ok (state, [Effects.boolean true])
      | none => .error Effects.Fault.invalidSpace) = _
    simp [concrete, inserted]
  simp only [writeSource, Eval.step, localOp, intrinsic, Bool.false_eq_true, ↓reduceIte, answer]

/-- The first transition commits the write. A subsequent handoff uses the
saved caller with the new store, and spends the branch debit separately. -/
theorem branch_handoff_after_write (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (handle : NamedSpaces.Handle) (row : Atom) (after : Effects.State)
    (concrete : row.isVariable = false) (inserted : Effects.insert caller.state handle row = some after)
    (yes no : Atom) (fuel : Nat) :
    Eval.run program (fuel + 2) (writeSource
      { caller with frames := .branch bindings yes no :: caller.frames }
      bindings (Effects.handleValue handle) row) =
      Eval.run program fuel (resumeBranch { caller with state := after } bindings yes no [Effects.boolean true]) := by
  have committed : Eval.step program (writeSource
      { caller with frames := .branch bindings yes no :: caller.frames }
      bindings (Effects.handleValue handle) row) =
        some (branchSource { caller with state := after } bindings yes no [Effects.boolean true]) :=
    ready_write program _ bindings handle row after concrete inserted
  rw [Eval.run_succ_of_step _ (fuel + 1) _ _ committed, resumeBranch_run]

/-- The eager traversal on wholly open syntax. Each constructor in the
spine family below has a free variable beneath it. -/
def sourceVisits : Atom → Nat
  | .expression children => 1 + listVisits children
  | _ => 1
where
  listVisits : List Atom → Nat
    | [] => 0
    | first :: rest => sourceVisits first + listVisits rest

/-- Constructing a term charges one allocation per constructor. Unchanged
leaves are shared, with a slot read charged independently of allocation. -/
def constructorWrites : SlotTerm → Nat
  | .node children => 1 + listWrites children
  | _ => 0
where
  listWrites : List SlotTerm → Nat
    | [] => 0
    | first :: rest => constructorWrites first + listWrites rest

def openSpine : Nat → Atom
  | 0 => .var "value"
  | n + 1 => .expression [openSpine n]

def spineCode : Nat → SlotTerm
  | 0 => .read 0
  | n + 1 => .node [spineCode n]

theorem openSpine_lower (n : Nat) : lower ["value"] (openSpine n) = some (spineCode n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [openSpine, spineCode, lower, lower.lowerArgs, ih]

theorem openSpine_visits (n : Nat) : sourceVisits (openSpine n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [openSpine, sourceVisits, sourceVisits.listVisits, Nat.add_zero, ih, Nat.add_comm 1]

theorem spineCode_writes (n : Nat) : constructorWrites (spineCode n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [spineCode, constructorWrites, constructorWrites.listWrites, Nat.add_zero, ih, Nat.add_comm 1]

/-- A ready true condition selects the same handoff for every size of the
untaken open branch. Neither that branch nor its variable is read on entry. -/
theorem skip_openSpine (program : SpaceSemantics.Program) (caller : Eval.Configuration)
    (bindings : Subst) (selected : Atom) (n : Nat) :
    Eval.step program (branchSource caller bindings selected (openSpine n) [Effects.boolean true]) =
      some { caller with control := .sequence [.evaluate bindings selected] [] } := by
  rw [resumeBranch_step]
  rfl

/-- The shared head work and one branch instruction are charged to both
executions. The eager route also visits the untaken open constructor spine. -/
theorem skipped_spine_cost (sharedWork n : Nat) :
    sharedWork + 1 < sharedWork + 1 + sourceVisits (openSpine n) := by
  rw [openSpine_visits]
  omega

/-- When the same spine is demanded as a value, its exact substitution is
returned and the work counts every constructor written. -/
theorem materialized_spine (bindings : Subst) (n : Nat) :
    force (capture ["value"] bindings.lookup) (spineCode n) = some (applySubst bindings (openSpine n)) ∧
      constructorWrites (spineCode n) = n :=
  ⟨force_lower _ _ _ _ (openSpine_lower n), spineCode_writes n⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOccurrenceSlots
