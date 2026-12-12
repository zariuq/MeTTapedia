module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRecursiveTypes
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullApplicability

@[expose] public section

/-!
# Imported type cursors in the pull-based HE planner

Only a symbolic operand has a resumable subtype frontier. Other
operands and operators use the existing completed type inquiry. Each
resume uses the current private-name supply, not the supply saved
before checking a different argument.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadOnlyQueryExpansion (substitute substitute_observation expandState)
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Completed (Frame CallSite)
open HEOrderedApplicability (Inferred)
open HEImportedSymbolTypes (Key Value)
open HEPullApplicability (Ports Pull pullList)
open RetainedTypePayloads (ExternalView)
open TypeReadSupply (Supply)

abbrev Lookup := RawTypeQueries.Kind → Supply → Atom →
  Program Key Value HEInferenceFamilies.Declarations

structure TypeSource (Presentation : Type) where
  external : ExternalView
  freshName : String
  comparisons : SubtypeClosureRounds.Comparisons
  probes : Nat
  matcher : HEInferenceFamilies.Matcher Presentation
  lookup : Option Lookup := none

inductive Cursor where
  | family (remaining : List Inferred)
  | symbolic (subject : Atom) (depthLimit : Nat) (cursor : ScopedSubtypeSearch.Cursor)

def protectedSupply (site : CallSite) (before : Frame) (subject expected : Atom) (thread : Supply) : Supply :=
  ⟨invocationTypeScope site.typeScope [] subject expected before.bindings ++ thread.used, thread.next⟩

theorem protected_supply_keeps_names (site : CallSite) (before : Frame) (subject expected : Atom) (thread : Supply) :
    thread.used ⊆ (protectedSupply site before subject expected thread).used := by
  intro name known
  exact List.mem_append_right _ known

def runSubtypeQueries {Answer : Type} (lookup : Lookup)
    (program : Program ScopedSubtypeSearch.Key ScopedSubtypeSearch.Reply Answer) (names : Supply) :
    Program Key Value (Option Answer × Supply) :=
  expandState (fun _ (supply,subject) =>
    map (fun (types,reached) => (types.map (·,reached),reached)) (lookup .supertype supply subject)) program names

def closeWithQueries (lookup : Lookup) (comparison : SubtypeClosureRounds.Comparisons) (probes : Nat)
    (names : Supply) (subject : Atom) (seeds : List Atom) : Program Key Value HEInferenceFamilies.Answer :=
  if seeds.isEmpty then .pure (some [],names) else
    .read .searchDepth fun setting =>
      let opened := ScopedSubtypeSearch.start seeds names
      map (fun
        | (none,reached) => (none,reached)
        | (some result,_) => (HESubtypeDemands.internalFamily subject .operator result,result.cursor.supply))
        (runSubtypeQueries lookup
          (ScopedSubtypeSearch.drive comparison setting.asDepth (fun _ => (none : Option Unit)) probes opened) opened.supply)

def inferenceReads {Presentation : Type} (source : TypeSource Presentation) : HEInferenceFamilies.SourceReads Key Value :=
  let literal := HEImportedRecursiveTypes.sourceReads source.external source.freshName source.comparisons source.probes
  match source.lookup with
  | none => literal
  | some lookup =>
    {literal with declared := lookup .assignment, close := closeWithQueries lookup source.comparisons source.probes}

def completeTypes {Presentation : Type} (source : TypeSource Presentation)
    (names : Supply) (subject : Atom) :
    Program Key Value (Option (List Inferred) × Supply) :=
  map (fun (family, reached) => (family.map HESubtypeDemands.publicFamily, reached))
    (HEInferenceFamilies.infer
      (inferenceReads source)
      source.matcher (HEInferenceFamilies.syntaxHeight subject)
      names subject)

def complete {Presentation : Type} (source : TypeSource Presentation)
    (site : CallSite) (thread : Supply) (before : Frame) (subject expected : Atom) :
    Program Key Value (Option (List Inferred) × Supply) :=
  completeTypes source (protectedSupply site before subject expected thread) subject

def seedsToCursor {ReadKey ReadReply : Type} (subject : Atom) (limit : Nat) (seeds : List Atom) (names : Supply) :
    Program ReadKey ReadReply (Option Cursor × Supply) :=
  match seeds with
  | [] => .pure (some (.family [.type Atom.undefinedType]),names)
  | _ :: _ =>
    let cursor := ScopedSubtypeSearch.start seeds names
    .pure (some (.symbolic subject limit cursor),cursor.supply)

def beginTypes {Presentation : Type} (source : TypeSource Presentation)
    (names : Supply) (subject : Atom) :
    Program Key Value (Option Cursor × Supply) :=
  match subject with
  | .symbol _ =>
    match source.lookup with
    | none => HEImportedSymbolTypes.symbol source.external source.freshName subject names (seedsToCursor subject)
    | some lookup => .read .searchDepth fun setting =>
      bind (lookup .assignment names subject) fun
        | (none,reached) => .pure (none,reached)
        | (some seeds,reached) => seedsToCursor subject setting.asDepth seeds reached
  | _ =>
    map (fun (family, reached) => (family.map Cursor.family, reached))
      (completeTypes source names subject)

def begin {Presentation : Type} (source : TypeSource Presentation)
    (site : CallSite) (thread : Supply) (before : Frame) (subject formal : Atom) :
    Program Key Value (Option Cursor × Supply) :=
  beginTypes source (protectedSupply site before subject formal thread) subject

def decode (subject : Atom) (limit : Nat) (result : ScopedSubtypeSearch.Result Atom) :
    Pull Inferred Cursor × Supply :=
  let advanced := result.cursor.supply
  match result.stop with
  | .complete => (.endOfStream, advanced)
  | .limit depth => (.item (HESubtypeDemands.depthFailure subject depth) (.family []), advanced)
  | .selected actual => (.item (.type actual) (.symbolic subject limit result.cursor), advanced)
  | .paused => (.unavailable, advanced)

def step {Presentation : Type} (source : TypeSource Presentation) (thread : Supply) :
    Cursor → Program Key Value (Pull Inferred Cursor × Supply)
  | .family [] => .pure (.endOfStream, thread)
  | .family (first :: remaining) => .pure (.item first (.family remaining), thread)
  | .symbolic subject limit cursor =>
    let next := ScopedSubtypeSearch.pull source.comparisons limit {cursor with supply := thread}
    match source.lookup with
    | none => map (decode subject limit)
        (substitute (HEImportedSymbolTypes.subtypeAsk source.external source.freshName) next)
    | some lookup =>
      map (fun
        | (none,reached) => (.unavailable,reached)
        | (some result,_) => decode subject limit result)
        (runSubtypeQueries lookup next thread)

theorem symbolic_step_exact {Presentation : Type} (source : TypeSource Presentation)
    (literal : source.lookup = none)
    (snapshot : HEImportedSymbolTypes.Snapshot) (thread : Supply) (subject : Atom)
    (limit : Nat) (cursor : ScopedSubtypeSearch.Cursor) :
    (run snapshot.read (step source thread (.symbolic subject limit cursor))).answer =
      decode subject limit (run (ScopedSubtypeSearch.sourceRead source.external
        (snapshot.visible.node.view snapshot.visible.source) source.freshName)
        (ScopedSubtypeSearch.pull source.comparisons limit {cursor with supply := thread})).answer := by
  simp only [step, literal, run_map, substitute_observation, HEImportedSymbolTypes.subtype_ask_exact]

theorem symbolic_pending_reads_nothing {Presentation : Type} (source : TypeSource Presentation)
    (snapshot : HEImportedSymbolTypes.Snapshot) (thread : Supply) (subject : Atom)
    (limit : Nat) (cursor : ScopedSubtypeSearch.Cursor) (first : Atom) (later : List Atom)
    (ready : cursor.pending = first :: later) :
    run snapshot.read (step source thread (.symbolic subject limit cursor)) =
      ⟨(.item (.type first) (.symbolic subject limit {cursor with supply := thread, pending := later}), thread), []⟩ := by
  have pending : ({cursor with supply := thread} : ScopedSubtypeSearch.Cursor).pending.findSome? some = some first := by
    simp [ready]
  have next : ScopedSubtypeSearch.pull source.comparisons limit {cursor with supply := thread} =
      .pure ⟨.selected first, {cursor with supply := thread, pending := later}⟩ := by
    rw [ScopedSubtypeSearch.pull,ScopedSubtypeSearch.drive,pending]
    simp [map,Mettapedia.Machines.ReadOnlyQuery.bind,ready]
  simp only [step,next]
  cases source.lookup <;>
    rfl

structure Comparison (State : Type) (Presented : Type := Frame) where
  begin : Supply → Presented → Atom → Atom → Program Key Value (Option State × Supply)
  pull : Supply → State → Program Key Value (Pull Presented State × Supply)

/-- A completed checked comparison can be consumed as a finite stream.
The planner also accepts comparison providers that genuinely pull. -/
def Comparison.ofFamily {Presented : Type}
    (read : Supply → Presented → Atom → Atom → Program Key Value (Option (List Presented) × Supply)) :
    Comparison (List Presented) Presented :=
  ⟨read, pullList⟩

def ports {Presentation MatchState : Type} (source : TypeSource Presentation) (site : CallSite)
    (comparison : Comparison MatchState) : Ports Cursor MatchState Key Value where
  operators := fun thread before subject => complete source site thread before subject Atom.undefinedType
  beginTypes := begin source site
  pullType := step source
  beginMatches := comparison.begin
  pullMatch := comparison.pull

def portsWithScope {Presentation MatchState Presented : Type} (source : TypeSource Presentation)
    (protect : Presented → Atom → Atom → Supply → Supply)
    (comparison : Comparison MatchState Presented) : Ports Cursor MatchState Key Value Presented where
  operators := fun thread record subject => completeTypes source (protect record subject Atom.undefinedType thread) subject
  beginTypes := fun thread record subject formal => beginTypes source (protect record subject formal thread) subject
  pullType := step source
  beginMatches := comparison.begin
  pullMatch := comparison.pull

/-- A cast supplies the protected scope of its reached value directly; it
does not have to manufacture an enclosing application. -/
def portsInScope {Presentation MatchState Presented : Type} (source : TypeSource Presentation) (scope : List String)
    (comparison : Comparison MatchState Presented) : Ports Cursor MatchState Key Value Presented :=
  portsWithScope source (fun _ _ _ thread => ⟨scope ++ thread.used, thread.next⟩) comparison

#print axioms protected_supply_keeps_names
#print axioms symbolic_step_exact
#print axioms symbolic_pending_reads_nothing

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability

end
