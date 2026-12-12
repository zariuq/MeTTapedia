module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HESubtypeDemands
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEApplicabilityReadTransport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEImportedAnnotations
public import Mettapedia.Languages.MeTTa.HE.RawTypeQueries
public import Mettapedia.Machines.ReadOnlyQueryExpansion

/-!
# Imported symbol inference with witnessed subtype reads

The declaration order is that of the existing module-space view.
Each reached subtype inquiry reads the relevant declaration packets
of those same spaces, including empty packets. Structural order and
private query state are both retained. The depth policy is read data,
not a parameter silently captured at the cached snapshot.

This connects the ordered annotation and subtype matching profiles
to the source demand discipline; it does not impose equation-aware
matching on ordinary HE.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedSymbolTypes

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SpaceTheory
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadOnlyQueryExpansion (substitute substitute_observation)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open RetainedTypePayloads (ExternalView)
open TypeReadSupply (Supply freshList remember)
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Completed (Policy)

inductive Key where
  | searchDepth
  | annotation (key : HEImportedAnnotations.Key)
  | localSubtypeDeclarations
  | importedSubtypeDeclarations (origin : ModId)
  | typeMatches (origin : Option ModId) (kind : RawTypeQueries.Kind) (demand : RawTypeQueries.Demand)
  deriving DecidableEq

inductive Value where
  | depth (limit : Nat)
  | annotation (value : HEImportedAnnotations.Readout)
  | declarations (rows : List Atom)
  | typeMatches (reply : Option RawTypeQueries.Reply)
  deriving DecidableEq

def Value.asDepth : Value → Nat
  | .depth limit => limit
  | _ => 0

def Value.asAnnotation : Value → HEImportedAnnotations.Readout
  | .annotation reply => reply
  | _ => .annotations []

def Value.asDeclarations : Value → List Atom
  | .declarations rows => rows
  | _ => []

structure Snapshot where
  visible : HEImportedAnnotations.View
  depth : Nat

def Snapshot.read (snapshot : Snapshot) : Key → Value
  | .searchDepth => .depth snapshot.depth
  | .annotation key => .annotation (snapshot.visible.read key)
  | .localSubtypeDeclarations =>
    .declarations (snapshot.visible.node.main.atoms.filter ScopedSubtypeReads.possibleRow)
  | .importedSubtypeDeclarations origin =>
    .declarations ((snapshot.visible.source origin).atoms.filter ScopedSubtypeReads.possibleRow)
  | .typeMatches .. => .typeMatches none

def annotated (subject : Atom) : Program Key Value (List Atom) :=
  substitute (fun key => .read (.annotation key) (fun reply => .pure reply.asAnnotation))
    (HEImportedAnnotations.declarations subject)

theorem annotated_exact (snapshot : Snapshot) (subject : Atom) :
    (run snapshot.read (annotated subject)).answer =
      getAnnotatedTypes (snapshot.visible.node.toSpace snapshot.visible.source) subject := by
  rw [annotated, substitute_observation]
  exact HEImportedAnnotations.read_exact snapshot.visible subject

def importedSubtypes : List ModId → Program Key Value (List Atom)
  | [] => .pure []
  | origin :: later =>
    .read (.importedSubtypeDeclarations origin) fun packet =>
      map (packet.asDeclarations ++ ·) (importedSubtypes later)

def subtypeDeclarations : Program Key Value (List Atom) :=
  .read .localSubtypeDeclarations fun localPacket =>
    .read (.annotation .dependencyOrder) fun order =>
      map (localPacket.asDeclarations ++ ·) (importedSubtypes order.asAnnotation.modules)

theorem subtype_declarations_exact (snapshot : Snapshot) :
    (run snapshot.read subtypeDeclarations).answer =
      (snapshot.visible.node.view snapshot.visible.source).filter ScopedSubtypeReads.possibleRow := by
  have imports (origins : List ModId) : (run snapshot.read (importedSubtypes origins)).answer =
      (origins.flatMap (fun origin => (snapshot.visible.source origin).atoms)).filter ScopedSubtypeReads.possibleRow := by
    induction origins with
    | nil => rfl
    | cons origin later ih =>
      simp [importedSubtypes, run, run_map, Snapshot.read, Value.asDeclarations, List.filter_append, ih]
  simp [subtypeDeclarations, run, run_map, Snapshot.read, Value.asAnnotation,
    Value.asDeclarations, HEImportedAnnotations.View.read, HEImportedAnnotations.Readout.modules,
    imports, ModuleNode.view, ModuleStore.depAtoms, List.filter_append]

theorem non_subtypes_do_not_advance_supply (world : ExternalView) (input : Atom) (fresh : String)
    (rows : List Atom) (supply : Supply) :
    ScopedSubtypeReads.rows world input fresh (rows.filter ScopedSubtypeReads.possibleRow) supply =
      ScopedSubtypeReads.rows world input fresh rows supply := by
  induction rows generalizing supply with
  | nil => rfl
  | cons row rows ih =>
    cases retained : ScopedSubtypeReads.possibleRow row <;>
      simp [retained, ScopedSubtypeReads.rows, ih]

def subtypeAsk (external : ExternalView) (fresh : String) (key : ScopedSubtypeSearch.Key) :
    Program Key Value ScopedSubtypeSearch.Reply :=
  map (fun rows => ScopedSubtypeReads.query external rows fresh key.2 key.1) subtypeDeclarations

theorem subtype_ask_exact (external : ExternalView) (fresh : String) (snapshot : Snapshot)
    (key : ScopedSubtypeSearch.Key) :
    (run snapshot.read (subtypeAsk external fresh key)).answer =
      ScopedSubtypeSearch.sourceRead external (snapshot.visible.node.view snapshot.visible.source) fresh key := by
  rcases key with ⟨supply, input⟩
  simp only [subtypeAsk, run_map, subtype_declarations_exact, ScopedSubtypeSearch.sourceRead, ScopedSubtypeReads.query]
  exact non_subtypes_do_not_advance_supply external _ _ _ _

def instantiate (scope : Supply) (subject : Atom) (written : List Atom) : List Atom × Supply :=
  freshList (remember scope [subject]) (written.filter (· != Atom.undefinedType))

def symbol {Answer : Type} (external : ExternalView) (fresh : String) (subject : Atom) (scope : Supply)
    (consume : Nat → List Atom → Supply → Program ScopedSubtypeSearch.Key ScopedSubtypeSearch.Reply Answer) :
    Program Key Value Answer :=
  .read .searchDepth fun policy =>
    bind (annotated subject) fun written =>
      let seeds := instantiate scope subject written
      substitute (subtypeAsk external fresh) (consume policy.asDepth seeds.1 seeds.2)

theorem symbol_exact {Answer : Type} (external : ExternalView) (fresh : String) (snapshot : Snapshot)
    (subject : Atom) (scope : Supply)
    (consume : Nat → List Atom → Supply → Program ScopedSubtypeSearch.Key ScopedSubtypeSearch.Reply Answer) :
    let seeds := instantiate scope subject
      (getAnnotatedTypes (snapshot.visible.node.toSpace snapshot.visible.source) subject)
    (run snapshot.read (symbol external fresh subject scope consume)).answer =
      (run (ScopedSubtypeSearch.sourceRead external (snapshot.visible.node.view snapshot.visible.source) fresh)
        (consume snapshot.depth seeds.1 seeds.2)).answer := by
  simp only [symbol, Snapshot.read, Value.asDepth, run, run_bind, annotated_exact, substitute_observation,
    subtype_ask_exact]

def family (external : ExternalView) (fresh : String) (alpha : Atom → Atom → Bool) (probes : Nat)
    (subject : Atom) (scope : Supply) (demand : HESubtypeDemands.FamilyDemand) :
    Program Key Value (Option (List HEOrderedApplicability.Inferred)) :=
  symbol external fresh subject scope (fun limit => HESubtypeDemands.family alpha limit probes subject demand)

/-- Only symbolic subjects use this iterator. A surrounding type service
can supply a separate program for non-symbolic subjects; a request not
covered here is not interpreted as a completed empty family. -/
def inquiry (external : ExternalView) (fresh : String) (alpha : Atom → Atom → Bool) (probes : Nat)
    (names : List String) (demand : HESubtypeDemands.FamilyDemand) :
    HEApplicabilityReadTransport.InferenceProgram Key Value :=
  fun bindings subject expected =>
    match subject with
    | .symbol _ =>
      family external fresh alpha probes subject ⟨invocationTypeScope names [] subject expected bindings, 0⟩ demand
    | _ => .pure none

def callReadings (snapshot : Snapshot) (policy : Policy) (external : ExternalView) (fresh : String)
    (alpha : Atom → Atom → Bool) (probes : Nat) (names : List String) : HEOrderedApplicability.Readings policy :=
  HEOrderedApplicability.separateReadings policy
    (HEApplicabilityReadTransport.freshInference (inquiry external fresh alpha probes names .operator) snapshot.read)
    (HEApplicabilityReadTransport.freshInference (inquiry external fresh alpha probes names .iterator) snapshot.read)

theorem validated_symbol {Answer Class : Type} [DecidableEq Class] {steps : Nat}
    (snapshots : Cut steps → Snapshot) (classify : Key → Class) (version : Cut steps → Class → Nat)
    (discipline : IsVersioning (fun time => (snapshots time).read) classify version)
    {earlier later : Cut steps} (ordered : earlier ≤ later)
    (external : ExternalView) (fresh : String) (subject : Atom) (scope : Supply)
    (consume : Nat → List Atom → Supply → Program ScopedSubtypeSearch.Key ScopedSubtypeSearch.Reply Answer)
    (valid : StampAgrees version later (takeStamp classify version earlier
      (run (snapshots earlier).read (symbol external fresh subject scope consume)).reads)) :
    run (snapshots later).read (symbol external fresh subject scope consume) =
      run (snapshots earlier).read (symbol external fresh subject scope consume) :=
  reuse_sound discipline ordered _ valid

namespace Examples

open HESubtypeDemands.Examples (a b c x subtype world supply)

def snapshot (origins : List ModId) (first second : List Atom) (limit : Nat) : Snapshot :=
  ⟨⟨⟨Space.ofList [.expression [.symbol ":", x, a]], origins⟩,
    fun origin => Space.ofList (if origin = 7 then first else second)⟩, limit⟩

def inquire := family world "out" (· == ·) 4 x supply .operator

def declarationOnly : Key × Value → Bool
  | (.localSubtypeDeclarations, _) | (.importedSubtypeDeclarations _, _) => false
  | _ => true

theorem empty_imported_subtype_read_is_a_real_dependency :
    let first := snapshot [7, 9] [] [] 2
    let later := snapshot [7, 9] [subtype a b] [] 2
    let observed := run first.read inquire
    observed.answer = some [.type a] ∧
      (run later.read inquire).answer = some [.type a, .type b] ∧
      checkReads later.read (observed.reads.filter declarationOnly) = true ∧
      checkReads later.read observed.reads = false := by
  cbv

theorem irrelevant_imported_annotation_does_not_change_the_read_trace :
    let first := snapshot [7, 9] [] [] 2
    let later := snapshot [7, 9] [.expression [.symbol ":", .symbol "other", b]] [] 2
    run first.read inquire = run later.read inquire := by
  cbv

theorem changing_dependency_order_changes_the_subtype_family_order :
    let first := snapshot [7, 9] [subtype a b] [subtype a c] 1
    let later := snapshot [9, 7] [subtype a b] [subtype a c] 1
    (run first.read inquire).answer = some [.type a, .type b, .type c] ∧
      (run later.read inquire).answer = some [.type a, .type c, .type b] ∧
      checkReads later.read (run first.read inquire).reads = false := by
  cbv

theorem unchanged_declarations_do_not_validate_a_changed_search_limit :
    let first := snapshot [7, 9] [subtype a b, subtype b c] [] 2
    let later := snapshot [7, 9] [subtype a b, subtype b c] [] 1
    (run first.read inquire).answer = some [.type a, .type b, .type c] ∧
      (run later.read inquire).answer = some [HESubtypeDemands.depthFailure x 1] ∧
      checkReads later.read (run first.read inquire).reads = false := by
  cbv

def afterOneEdit (before later : Snapshot) (time : Cut 1) : Snapshot :=
  if time.val = 0 then before else later

def editVersion (before later : Snapshot) (time : Cut 1) (key : Key) : Nat :=
  if time.val = 0 then 0 else if before.read key = later.read key then 0 else 1

theorem edit_is_versioning (before later : Snapshot) :
    IsVersioning (fun time => (afterOneEdit before later time).read) id (editVersion before later) := by
  apply IsVersioning.of_laws
  · intro time key
    have first : time = (0 : Fin 1) := Subsingleton.elim _ _
    subst time
    exact Nat.zero_le _
  · intro time key changed
    have first : time = (0 : Fin 1) := Subsingleton.elim _ _
    subst time
    change later.read key ≠ before.read key at changed
    change 0 < (if before.read key = later.read key then 0 else 1)
    rw [ite_eq_right changed.symm]
    decide

theorem unrelated_edit_earns_exact_stamp_and_reuse :
    let before := snapshot [7, 9] [] [] 2
    let later := snapshot [7, 9] [.expression [.symbol ":", .symbol "other", b]] [] 2
    let stamp := takeStamp id (editVersion before later) 0 (run before.read inquire).reads
    StampAgrees (editVersion before later) 1 stamp ∧ run later.read inquire = run before.read inquire := by
  dsimp only
  let before := snapshot [7, 9] [] [] 2
  let later := snapshot [7, 9] [.expression [.symbol ":", .symbol "other", b]] [] 2
  have hit : checkStamp (editVersion before later) 1
      (takeStamp id (editVersion before later) 0 (run before.read inquire).reads) = true := by cbv
  have valid := (checkStamp_iff _ _ _).mp hit
  exact ⟨valid, reuse_sound (edit_is_versioning before later) (by decide : (0 : Cut 1) ≤ 1) inquire valid⟩

theorem adding_an_imported_subtype_invalidates_the_stamp :
    let before := snapshot [7, 9] [] [] 2
    let later := snapshot [7, 9] [subtype a b] [] 2
    checkStamp (editVersion before later) 1
      (takeStamp id (editVersion before later) 0 (run before.read inquire).reads) = false := by
  cbv

end Examples

#print axioms annotated_exact
#print axioms subtype_declarations_exact
#print axioms subtype_ask_exact
#print axioms symbol_exact
#print axioms validated_symbol
#print axioms Examples.empty_imported_subtype_read_is_a_real_dependency
#print axioms Examples.irrelevant_imported_annotation_does_not_change_the_read_trace
#print axioms Examples.changing_dependency_order_changes_the_subtype_family_order
#print axioms Examples.unchanged_declarations_do_not_validate_a_changed_search_limit
#print axioms Examples.unrelated_edit_earns_exact_stamp_and_reuse
#print axioms Examples.adding_an_imported_subtype_invalidates_the_stamp

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedSymbolTypes
