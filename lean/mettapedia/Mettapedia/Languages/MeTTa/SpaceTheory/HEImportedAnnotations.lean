module

public import Mettapedia.Languages.MeTTa.HE.ModuleSpace
public import Mettapedia.Languages.MeTTa.SpaceTheory.HETypeQueries
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Ordered imported annotations and their read certificates

An annotation query reads the local assignment list and each dependency's
own assignments, in dependency order. The certificate includes that order
and records empty lists too. This projection does not by itself certify a
type inference that also reads equations or subtypes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEImportedAnnotations

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (invocationTypeScope scopedTypeLookup)
open Spec.Eval.Completed (Frame InvocationSelection Policy kindArgumentService)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)

structure View where
  node : ModuleNode
  source : ModuleStore

inductive Key where
  | dependencyOrder
  | localAssignment (subject : Atom)
  | importedAssignment (origin : ModId) (subject : Atom)
  deriving DecidableEq

inductive Readout where
  | order (modules : List ModId)
  | annotations (types : List Atom)
  deriving DecidableEq

def Readout.types : Readout → List Atom
  | .annotations types => types
  | .order _ => []

def Readout.modules : Readout → List ModId
  | .order modules => modules
  | .annotations _ => []

def View.read (view : View) : Key → Readout
  | .dependencyOrder => .order view.node.deps
  | .localAssignment subject => .annotations (getAnnotatedTypes view.node.main subject)
  | .importedAssignment origin subject => .annotations (getAnnotatedTypes (view.source origin) subject)

def imports (subject : Atom) : List ModId → Program Key Readout (List Atom)
  | [] => .pure []
  | origin :: remaining => .read (.importedAssignment origin subject) fun seen =>
    bind (imports subject remaining) fun tail => .pure (seen.types ++ tail)

def declarations (subject : Atom) : Program Key Readout (List Atom) :=
  .read (.localAssignment subject) fun localTypes =>
    .read .dependencyOrder fun dependencyOrder =>
      bind (imports subject dependencyOrder.modules) fun imported => .pure (localTypes.types ++ imported)

theorem read_imports (view : View) (subject : Atom) (dependencies : List ModId) :
    (run view.read (imports subject dependencies)).answer =
      dependencies.flatMap fun origin => getAnnotatedTypes (view.source origin) subject := by
  induction dependencies with
  | nil => rfl
  | cons origin remaining ih =>
    simp [imports, run, run_bind, View.read, Readout.types, ih]

theorem read_exact (view : View) (subject : Atom) :
    (run view.read (declarations subject)).answer = getAnnotatedTypes (view.node.toSpace view.source) subject := by
  rw [ModuleNode.getAnnotatedTypes_toSpace]
  simp [declarations, run, run_bind, View.read, Readout.modules, Readout.types, read_imports]

theorem reads_exact (view : View) (subject : Atom) :
    (run view.read (declarations subject)).reads =
      samples view.read (.localAssignment subject :: .dependencyOrder ::
        view.node.deps.map (fun origin => .importedAssignment origin subject)) := by
  have importReads (dependencies : List ModId) :
      (run view.read (imports subject dependencies)).reads =
        samples view.read (dependencies.map fun origin => .importedAssignment origin subject) := by
    induction dependencies with
    | nil => rfl
    | cons origin remaining ih => simp [imports, run, run_bind, samples, ih]
  simp [declarations, run, run_bind, View.read, Readout.modules, samples, importReads]

theorem stamped_read_exact {steps : Nat} {Class : Type} [DecidableEq Class]
    {views : Cut steps → View} {classify : Key → Class} {version : Cut steps → Class → Nat}
    (discipline : IsVersioning (fun tick => (views tick).read) classify version)
    {first later : Cut steps} (ordered : first ≤ later) (subject : Atom)
    (valid : StampAgrees version later
      (takeStamp classify version first (run (views first).read (declarations subject)).reads)) :
    getAnnotatedTypes ((views later).node.toSpace (views later).source) subject =
      getAnnotatedTypes ((views first).node.toSpace (views first).source) subject := by
  have same := reuse_sound discipline ordered (declarations subject) valid
  simpa only [read_exact] using congrArg Observation.answer same

/-- Protect the exact ordered lookup used during typed-call applicability,
not just membership of a preferred type. -/
theorem stamped_scoped_lookup {steps : Nat} {Class : Type} [DecidableEq Class]
    {views : Cut steps → View} {classify : Key → Class} {version : Cut steps → Class → Nat}
    (discipline : IsVersioning (fun tick => (views tick).read) classify version)
    {first later : Cut steps} (ordered : first ≤ later) (subject : Atom) (scope : List String)
    (valid : StampAgrees version later
      (takeStamp classify version first (run (views first).read (declarations subject)).reads)) :
    HETypeQueries.SameQuery
      (scopedTypeLookup scope ((views first).node.toSpace (views first).source))
      (scopedTypeLookup scope ((views later).node.toSpace (views later).source)) subject :=
  HETypeQueries.scoped_query (stamped_read_exact discipline ordered subject valid).symm scope

/-- The selection judgment sees exactly the same arrow, activation list,
or ordered diagnostics across a validated annotation footprint. This law
does not validate the body or inference beyond the annotation profile. -/
theorem stamped_call_selection {steps : Nat} {Class : Type} [DecidableEq Class]
    {views : Cut steps → View} {classify : Key → Class} {version : Cut steps → Class → Nat}
    (discipline : IsVersioning (fun tick => (views tick).read) classify version)
    {first later : Cut steps} (ordered : first ≤ later) (policy : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (arguments : List Atom)
    (expected : Atom) (caller : Frame) (outcome : InvocationSelection)
    (valid : ∀ subject ∈ operator :: arguments, StampAgrees version later
      (takeStamp classify version first (run (views first).read (declarations subject)).reads)) :
    let expression := Atom.expression (operator :: arguments)
    kindArgumentService.selection ((views first).node.toSpace (views first).source) scopedTypeLookup
      policy live scope expression operator expected caller outcome ↔
    kindArgumentService.selection ((views later).node.toSpace (views later).source) scopedTypeLookup
      policy live scope expression operator expected caller outcome := by
  dsimp only
  let expression := Atom.expression (operator :: arguments)
  let names := invocationTypeScope scope live expression expected caller.bindings
  have same (subject : Atom) (member : subject ∈ operator :: arguments) :=
    stamped_scoped_lookup discipline ordered subject names (valid subject member)
  refine HETypeQueries.selection_iff (same operator List.mem_cons_self) ?_
  apply HETypeQueries.kind_operands
  intro _ operands shape operand member
  have terms := (List.cons.inj (Atom.expression.inj shape)).2
  exact same operand (List.mem_cons_of_mem _ (terms.symm ▸ member))

namespace Examples

def probe : Atom := .symbol "measure"

def assignment (subject : Atom) (name : String) : Atom :=
  .expression [.symbol ":", subject, .symbol name]

def space (early : List Atom) : View :=
  ⟨⟨Space.ofList [assignment probe "Local"], [7, 9]⟩,
    fun origin => if origin = 7 then Space.ofList early else Space.ofList [assignment probe "Later"]⟩

theorem unrelated_imported_assignment_preserves_certificate :
    let before := space []
    let after := space [assignment (.symbol "other") "Unrelated"]
    (run before.read (declarations probe)).answer = [.symbol "Local", .symbol "Later"] ∧
    checkReads after.read (run before.read (declarations probe)).reads = true := by
  decide +kernel

theorem omitted_empty_import_probe_accepts_a_stale_read :
    let before := space []
    let after := space [assignment probe "Early"]
    let certificate := (run before.read (declarations probe)).reads
    checkReads after.read (certificate.filter fun read => read.1 != .importedAssignment 7 probe) = true ∧
    checkReads after.read certificate = false ∧
    (run after.read (declarations probe)).answer = [.symbol "Local", .symbol "Early", .symbol "Later"] ∧
    (run after.read (declarations probe)).answer ≠ (run before.read (declarations probe)).answer := by
  decide +kernel

end Examples

#print axioms read_exact
#print axioms reads_exact
#print axioms stamped_read_exact
#print axioms stamped_scoped_lookup
#print axioms stamped_call_selection
#print axioms Examples.omitted_empty_import_probe_accepts_a_stale_read

end Mettapedia.Languages.MeTTa.SpaceTheory.HEImportedAnnotations
