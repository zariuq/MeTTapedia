import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRecursiveTypes
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullApplicability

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
open Mettapedia.Machines.ReadOnlyQueryExpansion (substitute substitute_observation)
open Spec.Eval (invocationTypeScope)
open Spec.Eval.Completed (Frame CallSite)
open HEOrderedApplicability (Inferred)
open HEImportedSymbolTypes (Key Value)
open HEPullApplicability (Ports Pull pullList)
open RetainedTypePayloads (ExternalView)
open TypeReadSupply (Supply)

structure TypeSource (Presentation : Type) where
  external : ExternalView
  freshName : String
  alpha : Atom → Atom → Bool
  probes : Nat
  matcher : HEInferenceFamilies.Matcher Presentation

inductive Cursor where
  | family (remaining : List Inferred)
  | symbolic (subject : Atom) (depthLimit : Nat) (cursor : ScopedSubtypeSearch.Cursor)

def protectedSupply (site : CallSite) (before : Frame) (subject expected : Atom) (thread : Supply) : Supply :=
  ⟨invocationTypeScope site.typeScope [] subject expected before.bindings ++ thread.used, thread.next⟩

theorem protected_supply_keeps_names (site : CallSite) (before : Frame) (subject expected : Atom) (thread : Supply) :
    thread.used ⊆ (protectedSupply site before subject expected thread).used := by
  intro name known
  exact List.mem_append_right _ known

def completeTypes {Presentation : Type} (source : TypeSource Presentation)
    (names : Supply) (subject : Atom) :
    Program Key Value (Option (List Inferred) × Supply) :=
  map (fun (family, reached) => (family.map HESubtypeDemands.publicFamily, reached))
    (HEInferenceFamilies.infer
      (HEImportedRecursiveTypes.sourceReads source.external source.freshName source.alpha source.probes)
      source.matcher (HEInferenceFamilies.syntaxHeight subject)
      names subject)

def complete {Presentation : Type} (source : TypeSource Presentation)
    (site : CallSite) (thread : Supply) (before : Frame) (subject expected : Atom) :
    Program Key Value (Option (List Inferred) × Supply) :=
  completeTypes source (protectedSupply site before subject expected thread) subject

def beginTypes {Presentation : Type} (source : TypeSource Presentation)
    (names : Supply) (subject : Atom) :
    Program Key Value (Option Cursor × Supply) :=
  match subject with
  | .symbol _ =>
    HEImportedSymbolTypes.symbol source.external source.freshName subject names fun limit seeds supply =>
        match seeds with
        | [] => .pure (some (.family [.type Atom.undefinedType]), supply)
        | _ :: _ =>
          let cursor := ScopedSubtypeSearch.start seeds supply
          .pure (some (.symbolic subject limit cursor), cursor.supply)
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
    map (decode subject limit)
      (substitute (HEImportedSymbolTypes.subtypeAsk source.external source.freshName)
        (ScopedSubtypeSearch.pull source.alpha limit {cursor with supply := thread}))

theorem symbolic_step_exact {Presentation : Type} (source : TypeSource Presentation)
    (snapshot : HEImportedSymbolTypes.Snapshot) (thread : Supply) (subject : Atom)
    (limit : Nat) (cursor : ScopedSubtypeSearch.Cursor) :
    (run snapshot.read (step source thread (.symbolic subject limit cursor))).answer =
      decode subject limit (run (ScopedSubtypeSearch.sourceRead source.external
        (snapshot.visible.node.view snapshot.visible.source) source.freshName)
        (ScopedSubtypeSearch.pull source.alpha limit {cursor with supply := thread})).answer := by
  simp only [step, run_map, substitute_observation, HEImportedSymbolTypes.subtype_ask_exact]

theorem symbolic_pending_reads_nothing {Presentation : Type} (source : TypeSource Presentation)
    (snapshot : HEImportedSymbolTypes.Snapshot) (thread : Supply) (subject : Atom)
    (limit : Nat) (cursor : ScopedSubtypeSearch.Cursor) (first : Atom) (later : List Atom)
    (ready : cursor.pending = first :: later) :
    run snapshot.read (step source thread (.symbolic subject limit cursor)) =
      ⟨(.item (.type first) (.symbolic subject limit {cursor with supply := thread, pending := later}), thread), []⟩ := by
  simp only [step, run_map, substitute_observation, HEImportedSymbolTypes.subtype_ask_exact]
  have one := ScopedSubtypeSearch.pull_pending (ScopedSubtypeSearch.sourceRead source.external
    (snapshot.visible.node.view snapshot.visible.source) source.freshName)
    source.alpha limit {cursor with supply := thread} first later ready
  rw [one]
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
