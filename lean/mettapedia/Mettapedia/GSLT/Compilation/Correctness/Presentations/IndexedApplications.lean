module

public import Mettapedia.GSLT.Compilation.Correctness.Presentations.SourceInstallation
public import Mettapedia.GSLT.Compilation.Correctness.ContextualIndexed
public import Mettapedia.GSLT.Compilation.Correctness.ContextualPresentations
import Mettapedia.Data.List.ExceptMapM

/-!
# Checked indexed applications with supplied notation

A family of operation definitions is external to the file. The
installation names both inputs. The inferred telescope comes from
the indexed reader and the resulting clauses enter the same HO
Transform program and finite-batch search as other
contextual questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedApplications

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Reader Files)
open IndCompiler.Contextual
open DependentJudgments
open LbnfDecode (Decode)

variable (r : Reader) (input : Files String) (pick : Option String)
  (p : Reader.Parse) (env : Atom) (forms : IndexedSource.Notation)

def source : Source where
  parser := r
  input := input
  pick := {SourceInstallation.selection pick env with indexed? := some forms}

abbrev Checked := SourceInstallation.Selected (source r input pick env forms) p

def install : Decode (Checked r input pick p env forms) :=
  SourceInstallation.select (source r input pick env forms) p

/-- The ordinary and explicitly supplied readers enter the same
diagram. The ordinary selector includes argument and import resolution. -/
def ordinary : Decode Submission :=
  SourceInstallation.submit ⟨r,input,SourceInstallation.selection pick env⟩ p

namespace Checked

variable {r input pick p env forms} (a : Checked r input pick p env forms)

theorem selected :
    ∃ docs, r.fileTrees input p = some docs ∧
      Indexed.select docs.library docs.main pick forms = .ok a.program.source ∧
      Motion.compile (contractions a.program.source) Motion.Binders.advise = .ok a.program.root ∧
      (SourceInstallation.selection pick env).services a.program.root = .ok a.program.services :=
  (Installation.submitted _ _ _ a.checked).2.1

theorem from_source :
    ∃ docs, r.Parses input docs ∧ Indexed.select docs.library docs.main pick forms = .ok a.program.source ∧
      ∃ cert, a.program.accepts cert := by
  obtain ⟨docs,parsed,selected,_,_⟩ := a.selected
  exact ⟨docs,(r.fileTrees_iff ..).mp ⟨p,parsed⟩,selected,
    a.program.accepts_iff.mpr ⟨a.stage.layout,a.stage.formed⟩⟩

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (o : Obj) (prior : G)

theorem executions {m : Nat} (qs : Fin m → IndCompiler.Code.Request a.program.system) :
    (IndCompiler.Code.execute (S := a.program.system) X o prior qs ↔
      ∀ i, a.program.consequence (· ∈ (qs i).1) (qs i).2.val) ∧
    ((∃ n, a.program.code.tryAll qs n) ↔
      ∀ i, a.program.consequence (· ∈ (qs i).1) (qs i).2.val) := by
  have semantics : (∀ i, a.program.system.Derives (· ∈ (qs i).1) (qs i).2) ↔
      ∀ i, a.program.consequence (· ∈ (qs i).1) (qs i).2.val :=
    forall_congr' fun i => a.program.derives_iff _ _
  exact ⟨(IndCompiler.Code.executes (S := a.program.system) X o prior qs).trans semantics,
    (a.program.code.all_iff qs).trans semantics⟩

#print axioms from_source
#print axioms executions

end Checked

open Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations

def obligations (s : MovementTelescopes.Selection) : Option (List Operation) :=
  (s.parts.mapM (fun
      | JudgmentTelescopes.Section.objects (.operations ops) => some ops
      | _ => none)).map List.flatten

/-- An operation interface is a list of obligations. It cannot confer
a judgment or supply a rule. The declaration types are checked in the
receiving signature when an application supplies the families. -/
structure InterfaceOnly (s : MovementTelescopes.Selection) where
  rows : List Operation
  objects : obligations s = some rows
  noRules : s.sites = []
  nonempty : rows ≠ []
  heads : (rows.map Operation.name).Nodup
  slots : rows.all IndexedSource.operationScoped

def interface? (s : MovementTelescopes.Selection) : Option (InterfaceOnly s) :=
  match e : obligations s with
  | none => none
  | some rows =>
    if h : s.sites.isEmpty ∧ rows ≠ [] ∧ (rows.map Operation.name).Nodup ∧
        rows.all IndexedSource.operationScoped then
      some ⟨rows,e,List.isEmpty_iff.mp h.1,h.2.1,h.2.2.1,h.2.2.2⟩
    else none

theorem InterfaceOnly.scoped {s : MovementTelescopes.Selection} (v : InterfaceOnly s)
    (op : Operation) (issued : op ∈ v.rows) : (op.arguments.map Argument.name).Nodup ∧
    ∀ a ∈ op.arguments, (a.locals.map InductiveSyntax.Binder.name).Nodup :=
  (IndexedSource.operationScoped_iff op).mp (List.all_eq_true.mp v.slots op issued)


/-- The selected library declaration keeps its full telescope. This
comparison checks exact implementations, including dependent result
indices. Merely sharing a name or an arity is insufficient. -/
def operations (e : Entry) : List Operation :=
  e.symbols.filterMap fun v =>
    if v.available && v.kind == .operation then some v.active.operation else none

structure Discharge (a : Submission) (file : String) (pick : Option String) where
  docs : Files Atom
  fragment : Atom
  selected : MovementTelescopes.Selection
  requests : InterfaceOnly selected
  parsed : a.source.parser.fileTrees a.source.input a.parse = some docs
  imported : docs.library.lookup file = some fragment
  opened : MovementTelescopes.select docs.library fragment pick = .ok selected
  supplied : requests.rows.Sublist (operations a.program.root.entry)

def discharge (a : Submission) (file : String) (pick : Option String) :
    Decode (Discharge a file pick) := do
  match checked : a.source.parser.fileTrees a.source.input a.parse with
  | none => throw "cannot read the supplied application"
  | some docs =>
    match imported : docs.library.lookup file with
    | none => throw "interface absent from the source library"
    | some tree =>
      match selected : MovementTelescopes.select docs.library tree pick with
      | .error msg => throw msg
      | .ok s =>
        let some v := interface? s | throw "expected a declaration-only operation interface"
        if ok : v.rows.Sublist (operations a.program.root.entry) then
          return ⟨docs,tree,s,v,checked,imported,selected,ok⟩
        else throw "unsatisfied operation telescope"

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

private theorem appears (e : Entry) (v : ConstructorNames.Named) (member : v ∈ e.symbols) :
    ∃ p ∈ (DependentJudgments.program e).profiles,
      ConstructorNames.resolve e.symbols v = .ok p := by
  have checked := e.resolved
  cases h : e.symbols.mapM (ConstructorNames.resolve e.symbols) with
  | error msg => simp [h,Except.map] at checked
  | ok rows =>
    have graph := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ h
    obtain ⟨len,order⟩ := List.forall₂_iff_get.mp graph
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    have profiles : rows ++ e.collections = e.registration.profiles := by
      simpa only [h,Except.map,Except.ok.injEq] using checked
    refine ⟨rows.get (i.cast len),?_,order i.val i.isLt (i.cast len).isLt⟩
    change _ ∈ e.registration.profiles
    rw [← profiles]
    exact List.mem_append_left _ (List.get_mem ..)

/-- Every requested operation has a checked declaration in this exact
program. Its argument and result telescope is formed under the same
rules that check the receiving stage's clauses. -/
theorem Discharge.formed {a : Submission} {file pick} (d : Discharge a file pick)
    (op : Operation) (issued : op ∈ d.requests.rows) :
    let e := a.program.root.entry
    ∃ v ∈ e.symbols, v.available ∧ v.kind = .operation ∧ v.active.operation = op ∧
      ∃ p ∈ (DependentJudgments.program e).profiles,
        ConstructorNames.resolve e.symbols v = .ok p ∧
        FormationSensitive.ContextFormation (rules e) (.snoc .nil p.2.type) := by
  have visible := d.supplied.subset issued
  obtain ⟨v,member,read⟩ := List.mem_filterMap.mp visible
  split at read
  · rename_i valid
    obtain ⟨enabled,role⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨p,atSlot,found⟩ := appears _ v member
    exact ⟨v,member,enabled,by simpa using role,Option.some.inj read,p,atSlot,found,
      a.stage.formed.constants _ atSlot⟩
  · contradiction

#print axioms Discharge.formed

end Mettapedia.GSLT.Compilation.Correctness.IndexedApplications
