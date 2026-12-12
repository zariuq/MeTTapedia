module

public import Mettapedia.Data.List.OptionMapM
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedOperations
public import Mettapedia.GSLT.LanguageDef.IndexedInductiveOperationSource
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaboration

/-! # In-module operation signatures for a direct indexed presentation

A direct indexed theory can interleave Operations blocks with its family
declarations and rewrite inventory. Removing just those blocks exposes the
input for the existing indexed backend. An omitted rewrite block denotes an
empty inventory. Every authored operation is scoped against all family and
operation declarations and checked for type formation in the chosen model.
A previously checked implementation can be linked only at its original
indexed presentation and a convertible declared type.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.IndexedOperations

open ModuleSource
open ContextualOperationDeclarations (Operation)
open IndexedInductive.OperationSource (DirectModule selectModule)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open DependentSignatures (Profile Projections)

structure Source where
  core : DirectModule
  operations : List Operation

/-- The existing direct selector sees every non-operation block and
retains its checks on the module header, theory shape, entry and imports. -/
def direct (source : ModuleSource.Module) : Option DirectModule := do
  let [theory] := source.theories | none
  let .extend none blocks := theory.body | none
  let kept := blocks.filter fun block => match block with | .operations _ => false | _ => true
  let withRules := match kept with
    | [.inductives fs] => [.inductives fs,.rewrites []]
    | other => other
  selectModule {source with theories := [{theory with body := .extend none withRules}]}

def select (source : ModuleSource.Module) : Option Source :=
  (direct source).map fun core => ⟨core,source.operationRows⟩

theorem select_written {m : ModuleSource.Module} {s : Source} (ok : select m = some s) :
    s.operations = m.operationRows := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  rfl

/-- Write a scoped Operations group into the entry theory alongside its
unchanged family and rewrite declarations. -/
def attach (core : DirectModule) (ops : List Operation) : ModuleSource.Module :=
  ⟨[],core.moduleName,[⟨core.theoryName,[],.extend none
    [.inductives core.families,.operations ops,.rewrites core.rules]⟩],some ([core.theoryName],[])⟩

theorem select_attach (core : DirectModule) (ops : List Operation) :
    select (attach core ops) = some ⟨core,ops⟩ := by cases core; simp [select,direct,attach,selectModule,ModuleSource.Module.operationRows,ModuleSource.Expr.operationRows,ModuleSource.Expr.argumentOperations,ModuleSource.Block.operationRows]

theorem select_plain (core : DirectModule) : select core.assemble = some ⟨core,[]⟩ := by
  cases core; simp [select,direct,DirectModule.assemble,selectModule,ModuleSource.Module.operationRows,ModuleSource.Expr.operationRows,ModuleSource.Expr.argumentOperations,ModuleSource.Block.operationRows]

variable {H : Type}
abbrev Globals (H : Type) := DependentSignatures.Scope H 0

def Source.profiles (s : Source) (globals : Globals H) (projections : Projections H) (qualify : String → Lean.Name) :=
  ContextualOperationDeclarations.profiles globals projections qualify s.core.families s.operations

structure CheckedOperation (R : Rules H) where
  declaration : Operation
  profile : Profile H
  universeHead : H
  universe_valid : R.isUniverse universeHead
  formed : FormationSensitive.Judgment R .nil profile.type (.head universeHead)

structure Checked (R : Rules H) where
  source : Source
  operations : List (CheckedOperation R)

variable {R : Rules H} [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (D : StructuralConversionCode.RootDecoder R.computation)
variable (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)

/-- Infer a universe for the closed Pi telescope, then independently
replay the proposed derivation in the empty context. -/
def checkOperation (rows : List (String × Profile H)) (op : Operation) : Option (CheckedOperation R) := do
  let p ← rows.lookup op.name
  let found ← FormationSensitiveElaboration.synth R choices fuel .nil p.type
  let .head level := found.type | none
  let submission : FormationSensitiveElaboration.Submission H D.Code 0 := ⟨.nil,found.evidence⟩
  if check : R.isUniverse level ∧ FormationSensitiveElaboration.replay R D .nil p.type (.head level) submission = true then
    some ⟨op,p,level,check.1,FormationSensitiveElaboration.replay_sound R D check.2⟩
  else none

def Source.requiredProfiles (data : Source) (globals : Globals H) (projections : Projections H)
    (qualify : String → Lean.Name) : Option (List (String × Profile H)) :=
  if data.operations.isEmpty then some [] else data.profiles globals projections qualify

def admit (globals : Globals H) (projections : Projections H) (qualify : String → Lean.Name)
    (source : ModuleSource.Module) : Option (Checked R) := do
  let data ← select source
  let rows ← data.requiredProfiles globals projections qualify
  return ⟨data,← data.operations.mapM (checkOperation D choices fuel rows)⟩

/-- Old direct sources have no additional typechecking obligations.
This is independent of the model, name resolver and evidence budget. -/
theorem admit_plain (globals : Globals H) (projections : Projections H) (qualify : String → Lean.Name)
    {source : ModuleSource.Module} {core : DirectModule} (read : selectModule source = some core) :
    admit D choices fuel globals projections qualify source = some ⟨⟨core,[]⟩,[]⟩ := by
  rw [← IndexedInductive.OperationSource.selectModule_exact source core read]
  simp [admit,select_plain,Source.requiredProfiles]

theorem checkOperation_origin {rows : List (String × Profile H)} {o : Operation} {result : CheckedOperation R}
    (ok : checkOperation D choices fuel rows o = some result) :
    result.declaration = o ∧ rows.lookup o.name = some result.profile := by
  unfold checkOperation at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨p,lookup,found,_,rest⟩ := ok
  cases head : found.type <;> simp only [head] at rest <;> try contradiction
  split at rest <;> try contradiction
  obtain rfl := Option.some.inj rest
  exact ⟨rfl,lookup⟩

theorem admitted_source {globals : Globals H} {projections : Projections H} {qualify : String → Lean.Name}
    {source : ModuleSource.Module} {g : Checked R} (ok : admit D choices fuel globals projections qualify source = some g) :
    select source = some g.source ∧ g.operations.map CheckedOperation.declaration = g.source.operations := by
  unfold admit at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨data,read,rows,_,vs,checked,ok⟩ := ok
  obtain rfl := Option.some.inj ok
  refine ⟨read,?_⟩
  simpa only [List.map_id_fun,id_eq] using Mettapedia.Data.List.option_mapM_projection
    (checkOperation D choices fuel rows) data.operations vs id CheckedOperation.declaration checked
    (fun _ _ issued => (checkOperation_origin D choices fuel issued).1)

theorem written_operations {globals : Globals H} {projections : Projections H} {qualify : String → Lean.Name}
    {source : ModuleSource.Module} {g : Checked R} (ok : admit D choices fuel globals projections qualify source = some g) :
    g.operations.map CheckedOperation.declaration = source.operationRows := by
  have observed := admitted_source D choices fuel ok
  exact observed.2.trans (select_written observed.1)

theorem admitted_profile {globals : Globals H} {projections : Projections H} {qualify : String → Lean.Name}
    {source : ModuleSource.Module} {g : Checked R} (ok : admit D choices fuel globals projections qualify source = some g)
    {entry : CheckedOperation R} (member : entry ∈ g.operations) :
    entry.declaration ∈ g.source.operations ∧ ∃ rows, g.source.profiles globals projections qualify = some rows ∧
      rows.lookup entry.declaration.name = some entry.profile := by
  unfold admit at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨data,_,rows,resolved,vs,checked,h⟩ := ok
  obtain rfl := Option.some.inj h
  obtain ⟨o,written,made⟩ := Mettapedia.Data.List.option_mapM_origin _ _ _ checked entry member
  have nonempty : data.operations.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨o,written⟩
  simp only [Source.requiredProfiles,nonempty,Bool.false_eq_true,ite_false] at resolved
  obtain ⟨same,profile⟩ := checkOperation_origin D choices fuel made
  rw [same]
  exact ⟨written,rows,resolved,profile⟩

structure Implementation (R : Rules H) where
  body : Tm H 0
  type : Tm H 0
  typed : FormationSensitive.Judgment R .nil body type

deriving instance DecidableEq for DirectModule

/-- All source families, raw rewrite rows and names of the checked direct
presentation must agree before one reuses its backend. -/

structure Linked (R : Rules H) (reference : DirectModule) (name : String) (implementation : Implementation R) where
  group : Checked R
  sameCore : group.source.core = reference
  operation : CheckedOperation R
  member : operation ∈ group.operations
  requested : operation.declaration.name = name
  conversion : Conv R.headEq implementation.type operation.profile.type R.computation

omit [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
  [DecidableRel R.cumulative] [DecidableRel R.headEq] in
theorem Linked.typed {reference : DirectModule} {name : String} {implementation : Implementation R}
    (linked : Linked R reference name implementation) :
    FormationSensitive.Judgment R .nil implementation.body linked.operation.profile.type :=
  ⟨implementation.typed.context,
    .conv implementation.typed.typing linked.operation.formed.typing linked.operation.universe_valid linked.conversion⟩

def link (reference : DirectModule) (name : String) (implementation : Implementation R) (g : Checked R) :
    Option (Linked R reference name implementation) := do
  if same : g.source.core = reference then
    match found : g.operations.find? (fun o => o.declaration.name == name) with
    | none => none
    | some op => do
      let code ← choices.conversion fuel implementation.type op.profile.type
      if ok : code.check R.headEq D.decode implementation.type op.profile.type = true then
        some ⟨g,same,op,List.mem_of_find?_eq_some found,eq_of_beq (List.find?_some (p := fun o : CheckedOperation R => o.declaration.name == name) found),StructuralConversionCode.Code.check_sound D ok⟩
      else none
  else none

/-- Authorize reuse of one known indexed implementation from the complete
module. Both operation typing and the original family/rewrite inventory
are checked. Operations with no registered implementation can still be read
and typechecked with `admit`. -/
def admitImplementation (globals : Globals H) (projections : Projections H) (qualify : String → Lean.Name)
    (source : ModuleSource.Module) (reference : DirectModule) (name : String) (implementation : Implementation R) :=
  (admit D choices fuel globals projections qualify source).bind
    (link D choices fuel reference name implementation)

omit [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] in
private theorem linkedGroup {reference : DirectModule} {name : String} {impl : Implementation R} {g : Checked R}
    {l : Linked R reference name impl} (ok : link D choices fuel reference name impl g = some l) : l.group = g := by
  unfold link at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,accepted⟩ := ok
  split at accepted <;> try contradiction
  obtain rfl := Option.some.inj accepted
  rfl

/-- The selected implementation is typed at an actual written operation's
profile from this module, with its exact underlying rewrite source. -/
theorem linked_source {globals : Globals H} {projections : Projections H} {qualify : String → Lean.Name}
    {source : ModuleSource.Module} {reference : DirectModule} {name : String} {impl : Implementation R}
    {l : Linked R reference name impl} (ok : admitImplementation D choices fuel globals projections qualify source
      reference name impl = some l) :
    select source = some l.group.source ∧ l.operation.declaration ∈ l.group.source.operations ∧
    ∃ rows, l.group.source.profiles globals projections qualify = some rows ∧ rows.lookup name = some l.operation.profile ∧
      FormationSensitive.Judgment R .nil impl.body l.operation.profile.type := by
  obtain ⟨g,admitted,linked⟩ := Option.bind_eq_some_iff.mp ok
  have original := linkedGroup D choices fuel linked
  subst g
  obtain ⟨authored,rows,computed,located⟩ := admitted_profile D choices fuel admitted l.member
  rw [l.requested] at located
  exact ⟨(admitted_source D choices fuel admitted).1,authored,rows,computed,located,l.typed⟩
end Mettapedia.GSLT.LanguageDef.IndexedOperations
