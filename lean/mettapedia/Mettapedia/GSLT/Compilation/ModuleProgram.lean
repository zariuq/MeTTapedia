module

public import Mettapedia.GSLT.Compilation.CommittedStopping
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-! # Compiling the moves of an authored module at a sort

Apply the selected entry, retaining its relation signatures, lexical directives
and contextual operation declarations. Compile its ordinary sorted rewrite-and-equation
presentation through the uniform compiler. The sort and name supply specify
which moves are observed. Operation rows are returned as declarations for the
dependent-signature reader. The executable result contains the actual
Transform rules and checks the same source conditions as their semantics.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.ModuleProgram

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open RuleSyntax.Presentation.Schematic (Tm SState)
open RuleSyntax.Machines (ReadsBag)
open NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.Uniform
open QueryPremises (DataRows)
open DemandTransformation (current runRules)
open CompiledGSLT (RunsAsSortedGSLT)
open CompiledMoveObservations.Language (row)

abbrev Library := List (String × Module)
abbrev Target := List (RuleWithCondition Nat Tm)

structure Entry where
  total : LanguageDef.LogicExtension.layer.Total
  operations : List LanguageDef.ContextualOperationDeclarations.Operation
  lexical : List LanguageDef.ModuleSource.PresentationRows.Directive

abbrev Entry.language (s : Entry) := s.total.1
abbrev Entry.signatures (s : Entry) := s.total.2.1.relationDeclarations

def read (library : Library) (m : Module) (policy : ApplicationPolicy := .nominal) : Except LanguageDef.ModuleSource.Error Entry :=
  LanguageDef.ModuleSource.withEntry (policy := policy) library m fun name value => do
    return ⟨← LanguageDef.ModuleSource.elaborateValue name value, value.operations, value.lexical.map LanguageDef.ModuleSource.LexicalEntry.row⟩

/-- Agreement with the public language, operation and lexical readings, after a single evaluation of the entry. -/
theorem read_iff (library : Library) (m : Module) (s : Entry) (policy : ApplicationPolicy := .nominal) :
    read library m policy = .ok s ↔ LanguageDef.ModuleSource.elaborateWithLogic library m policy = .ok s.total ∧
      LanguageDef.ModuleSource.elaborateOperations library m policy = .ok s.operations ∧
      LanguageDef.ModuleSource.elaborateLexical library m policy = .ok s.lexical := by
  obtain ⟨t,ops,lex⟩ := s
  unfold read LanguageDef.ModuleSource.elaborateWithLogic LanguageDef.ModuleSource.elaborateOperations
    LanguageDef.ModuleSource.elaborateLexical LanguageDef.ModuleSource.withEntry
  cases h : m.entry with
  | none => simp
  | some e =>
    obtain ⟨path,args⟩ := e
    cases hv : LanguageDef.ModuleSource.applyTheory library m path args policy with
    | error err => simp [hv,bind,Except.bind]
    | ok result =>
      obtain ⟨name,value⟩ := result
      cases ht : LanguageDef.ModuleSource.elaborateValue name value <;> simp [bind,Except.bind,hv,ht,pure,Except.pure]

/-- Erasing the extra source metadata after reading agrees with ordinary
elaboration, including the exact error on a rejected entry. -/
theorem read_total (library : Library) (m : Module) (policy : ApplicationPolicy := .nominal) :
    (read library m policy).map Entry.total = LanguageDef.ModuleSource.elaborateWithLogic library m policy := by
  unfold read LanguageDef.ModuleSource.elaborateWithLogic LanguageDef.ModuleSource.withEntry
  cases e : m.entry with
  | none => rfl
  | some entry =>
    obtain ⟨path,args⟩ := entry
    cases hv : LanguageDef.ModuleSource.applyTheory library m path args policy with
    | error err => simp [hv,bind,Except.bind,Except.map]
    | ok t =>
      obtain ⟨name,value⟩ := t
      cases ht : LanguageDef.ModuleSource.elaborateValue name value <;> simp [hv,ht,bind,Except.bind,pure,Except.pure,Except.map]

/-- The selected source entry supplies each installed binding declaration.
This witnesses the read before compilation erases binder display names. -/
theorem binding_evidence {policy : ApplicationPolicy} {library : Library} {m : Module} {entry : Entry}
    (readOk : read library m policy = .ok entry) :
    ∃ path args name value addressed, ∃ input : LanguageDef.LogicExtension.layer.Total,
      m.entry = some (path,args) ∧ LanguageDef.ModuleSource.applyTheory library m path args policy = .ok (name,value) ∧
      LanguageDef.ModuleSource.BinderArity.first? (LanguageDef.ModuleSource.flattenRaw name value) = none ∧
      LanguageDef.ModuleSource.ContextualApplications.language (LanguageDef.ModuleSource.represent name value)
        = .ok addressed ∧
      LanguageDef.ModuleSource.inferSorts
        (LanguageDef.ModuleSource.interpreted (LanguageDef.ModuleSource.represent name value) addressed) = .ok input ∧
      LanguageDef.ModuleSource.AppliedDeclarations.Installed input.2.1.relationDeclarations
        (LanguageDef.ModuleSource.represent name value) input.1 entry.language ∧
      entry.total.2.1 = input.2.1 := by
  have total := ((read_iff (policy := policy) ..).mp readOk).1
  unfold LanguageDef.ModuleSource.elaborateWithLogic LanguageDef.ModuleSource.withEntry at total
  cases e : m.entry with
  | none => simp [e] at total
  | some selection =>
    obtain ⟨path,args⟩ := selection
    cases applied : LanguageDef.ModuleSource.applyTheory library m path args policy with
    | error reason => simp [e,applied,bind,Except.bind] at total
    | ok result =>
      obtain ⟨name,value⟩ := result
      simp only [e,applied,bind,Except.bind] at total
      obtain ⟨addressed,input,read,sorted,bindings,logic⟩ := LanguageDef.ModuleSource.elaborateValue_ok total
      exact ⟨path,args,name,value,addressed,input,rfl,applied,LanguageDef.ModuleSource.elaborateValue_arity total,
        read,sorted,bindings,logic⟩

inductive Error where
  | source (failure : LanguageDef.ModuleSource.Error)
  | presentation
  | sort (atType : TypeExpr)
  | lowering (failure : DemandRules.Refusal)

structure Output (type : TypeExpr) where
  entry : Entry
  clauses : List DemandTransformation.Clause

/-- The uniform compiler's installed Transform rules. Queries may reuse the
clause table directly for any input object of the selected sort. -/
def Output.rules {type : TypeExpr} (out : Output type) : Target := runRules out.clauses EquationRules.moves

/-- Compile a previously read entry at one sort, reusing its authored
signatures when a client asks for several sorts. -/
def Entry.compileAt (s : Entry) (type : TypeExpr) (supply : List String) : Except Error (Output type) :=
  let canonical := s.language.eraseBinderMetadata
  if !CompiledGSLT.presentationChecks s.signatures canonical supply then .error .presentation
  else if !CompiledGSLT.sortChecks s.signatures canonical type then .error (.sort type)
  else match EquationRules.clausesOf canonical supply with
    | .error failure => .error (.lowering failure)
    | .ok clauses => .ok ⟨s,clauses⟩

/-- The selected sort of the entry's rewrite presentation, including its
equation moves. External queries retain their declared relation interface. -/
def compileAt (library : Library) (m : Module) (type : TypeExpr) (supply : List String)
    (policy : ApplicationPolicy := .nominal) : Except Error (Output type) :=
  match read library m policy with
  | .error e => .error (.source e)
  | .ok s => s.compileAt type supply

theorem compileAt_iff (library : Library) (m : Module) (type : TypeExpr) (supply : List String) (out : Output type)
    (policy : ApplicationPolicy := .nominal) :
    compileAt library m type supply policy = .ok out ↔ read library m policy = .ok out.entry ∧
      CompiledGSLT.checks out.entry.signatures out.entry.language.eraseBinderMetadata type supply = true ∧
      EquationRules.clausesOf out.entry.language.eraseBinderMetadata supply = .ok out.clauses := by
  obtain ⟨s,rules⟩ := out
  cases src : read library m policy with
  | error e => simp [compileAt,src]
  | ok v =>
    cases a : CompiledGSLT.presentationChecks v.signatures v.language.eraseBinderMetadata supply <;>
      cases b : CompiledGSLT.sortChecks v.signatures v.language.eraseBinderMetadata type <;>
      cases c : EquationRules.clausesOf v.language.eraseBinderMetadata supply <;>
      simp [compileAt,Entry.compileAt,src,CompiledGSLT.checks,a,b,c] <;> grind

variable {policy : ApplicationPolicy} {library : Library} {m : Module} {type : TypeExpr} {supply : List String} {out : Output type}

/-- External relation rows respect the signatures inferred from the module. -/
def Entry.SortedRows (entry : Entry) (env : RelationEnv) : Prop :=
  ∀ {rel : String} {asked answer : List Pattern} {types : List TypeExpr},
    relationArgTypes? entry.signatures rel asked.length = some types →
    answer ∈ env.tuples rel asked → RowSorted entry.language FreeTypeContext.empty types answer

/-- In every admitted context the emitted program realizes the sorted moves
and reachability, including the equations of the module. -/
theorem correct (emitted : compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env)
    (data : DataRows env out.entry.language) :
    RunsAsSortedGSLT env out.entry.language out.entry.language.eraseBinderMetadata type supply ∧
      EquationRules.compile out.entry.language supply = .ok out.rules := by
  obtain ⟨_,checks,compiled⟩ := (compileAt_iff (policy := policy) ..).mp emitted
  exact ⟨CompiledGSLT.compile_correct rfl checks (fun sig mem => envRows sig mem) data,by simp [Output.rules,EquationRules.compile_eq,compiled,Except.map]⟩

/-- Qualification is complete for the compiler's decidable source fragment.
The returned target is produced through the ordinary compiler. -/
theorem accepted_iff (library : Library) (m : Module) (type : TypeExpr) (supply : List String)
    (policy : ApplicationPolicy := .nominal) :
    (∃ out, compileAt library m type supply policy = .ok out) ↔ ∃ s, read library m policy = .ok s ∧
      CompiledGSLT.checks s.signatures s.language.eraseBinderMetadata type supply = true := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨read,checks,_⟩ := (compileAt_iff (policy := policy) ..).mp h
    exact ⟨_,read,checks⟩
  · rintro ⟨s,h,checks⟩
    obtain ⟨p,clauses,_,_⟩ := CompiledGSLT.compile_correct (relEnv := RelationEnv.empty) rfl checks
      (fun _ mem => absurd mem List.not_mem_nil) (EquationRules.Controls.empty_dataRows s.language)
    exact ⟨⟨s,p⟩,(compileAt_iff (policy := policy) ..).mpr ⟨h,checks,clauses⟩⟩

/-- Reuse kernel certificates for an authored language and its relation
signatures to obtain the output of the public compiler at the selected sort. -/
theorem emits_of_readings {L : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source} {sigs : List LogicRelationDecl}
    (loaded : (LanguageDef.ModuleSource.elaborate library m policy).toOption = some L)
    (relations : ((LanguageDef.ModuleSource.elaborateWithLogic library m policy).map
      (fun result => result.2.1.relationDeclarations)).toOption = some sigs)
    (qualifies : CompiledGSLT.checks sigs L.eraseBinderMetadata type supply = true) :
    ∃ out, compileAt library m type supply policy = .ok out ∧ out.entry.language = L ∧ out.entry.signatures = sigs := by
  unfold LanguageDef.ModuleSource.elaborate at loaded
  rw [← read_total (policy := policy)] at loaded relations
  cases reading : read library m policy with
  | error e => simp [reading,Except.map,Except.toOption] at loaded
  | ok entry =>
    simp only [reading,Except.map,Except.toOption,Option.some.injEq] at loaded relations
    obtain ⟨out,h⟩ := (accepted_iff library m type supply policy).mpr
      ⟨entry,reading,by simpa only [Entry.language,Entry.signatures,loaded,relations] using qualifies⟩
    obtain rfl : entry = out.entry := Except.ok.inj (reading.symm.trans ((compileAt_iff (policy := policy) ..).mp h).1)
    exact ⟨out,h,loaded,relations⟩

/-- On physical stores representing an object, every accepted finite word
of commits and every accepted source word witness one another. The rules
installed on the physical side are exactly the returned target. -/
theorem committed {A Q : Type} (emitted : compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (envRows : out.entry.SortedRows env)
    (data : DataRows env out.entry.language) :
    let language := out.entry.language.eraseBinderMetadata
    ∀ (bound : List TypeExpr), bound ∈ collectionFreeContexts FreeTypeContext.empty →
      ∀ (s : ObjectTerm language bound type) (O : Type) [DecidableEq O] [Infinite O] (physical : SState O),
        ReadsBag physical {current (row language bound type s)} → ∀ (observe : Expr → A) (monitor : DFA A Q),
        CommittedStopping.physicalAccepts (DemandRules.premiseRelations env language) out.clauses EquationRules.moves
          physical (row language bound type s) observe monitor ↔
          CommittedStopping.sourceAccepts (TypedEquations.ObjectMove env language bound type)
            (observe ∘ row language bound type) monitor s := by
  obtain ⟨sound,_⟩ := correct emitted env envRows data
  obtain ⟨p,hp,_,words⟩ := CommittedStopping.compiled_occurrences (A := A) (Q := Q) sound
  have same := Except.ok.inj (hp.symm.trans ((compileAt_iff (policy := policy) ..).mp emitted).2.2)
  exact same ▸ words

end Mettapedia.GSLT.Compilation.ModuleProgram
