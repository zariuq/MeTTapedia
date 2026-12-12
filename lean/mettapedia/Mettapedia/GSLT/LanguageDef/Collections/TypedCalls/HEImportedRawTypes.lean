module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability

@[expose] public section

/-!
# Ordered and witnessed import lookup for HE type queries

The type query crosses each reached space at its actual position in the
module view. One result variable is shared by the query; stored occurrences
are opened by their space and the reached supply is passed to the next space.
The observation records empty words as well as populated ones. A missing word
stops the request, rather than standing in for an empty space.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open HEImportedSymbolTypes (Key Value)
open HEInferenceFamilies (Declarations)
open OrderedSpaceReads (Reader)
open RawTypeQueries (Kind)
open TypeReadSupply (Supply)

structure Snapshot where
  own : Reader
  imports : ModId → Reader
  dependencies : List ModId
  limit : Nat
  profile : RawBindingReconciliation.Profile
  comparisonDepth : Nat

def Snapshot.space (snapshot : Snapshot) : Option ModId → Reader
  | none => snapshot.own
  | some origin => snapshot.imports origin

def Snapshot.read (snapshot : Snapshot) : Key → Value
  | .searchDepth => .depth snapshot.limit
  | .annotation .dependencyOrder => .annotation (.order snapshot.dependencies)
  | .typeMatches origin kind demand =>
    .typeMatches (RawTypeQueries.read (snapshot.space origin) snapshot.profile snapshot.comparisonDepth
      kind (demand.query kind))
  | _ => .typeMatches none

def fromReply (names : Supply) : Option RawTypeQueries.Reply → Declarations
  | none => (none,names)
  | some (types,reached) => (some types,reached)

def completed (answer : Declarations) : Option RawTypeQueries.Reply :=
  answer.1.map (·,answer.2)

@[simp] theorem completed_fromReply (names : Supply) (answer : Option RawTypeQueries.Reply) :
    completed (fromReply names answer) = answer := by
  rcases answer with _ | ⟨types,reached⟩ <;> rfl

def portion (origin : Option ModId) (kind : Kind) (demand : RawTypeQueries.Demand) : Program Key Value Declarations :=
  .read (.typeMatches origin kind demand) fun
    | .typeMatches reply => .pure (fromReply demand.supply reply)
    | _ => .pure (none,demand.supply)

def prependWord (first : List Atom) (suffix : Declarations) : Declarations :=
  (suffix.1.map (first ++ ·),suffix.2)

@[simp] theorem completed_prependWord (first : List Atom) (suffix : Declarations) :
    completed (prependWord first suffix) = (completed suffix).map (fun (later,after) => (first ++ later,after)) := by
  rcases suffix with ⟨(_ | later),after⟩ <;> rfl

def imported (kind : Kind) : List ModId → RawTypeQueries.Demand → Program Key Value Declarations
  | [], demand => .pure (some [],demand.supply)
  | origin :: later, demand =>
    bind (portion (some origin) kind demand) fun
      | (none,reached) => .pure (none,reached)
      | (some types,reached) => map (prependWord types) (imported kind later {demand with supply := reached})

def query (kind : Kind) (demand : RawTypeQueries.Demand) : Program Key Value Declarations :=
  bind (portion none kind demand) fun
    | (none,reached) => .pure (none,reached)
    | (some types,reached) => .read (.annotation .dependencyOrder) fun order =>
      map (prependWord types) (imported kind order.asAnnotation.modules {demand with supply := reached})

def lookup (fresh : String) : HEImportedPullApplicability.Lookup :=
  fun kind names subject => query kind (RawTypeQueries.demand fresh subject names)

theorem portion_exact (snapshot : Snapshot) (origin : Option ModId) (kind : Kind) (demand : RawTypeQueries.Demand) :
    run snapshot.read (portion origin kind demand) =
      let reply := RawTypeQueries.read (snapshot.space origin) snapshot.profile snapshot.comparisonDepth
        kind (demand.query kind)
      ⟨fromReply demand.supply reply,[(.typeMatches origin kind demand,.typeMatches reply)]⟩ := rfl

theorem imported_exact (snapshot : Snapshot) (kind : Kind) (dependencies : List ModId) (demand : RawTypeQueries.Demand) :
    completed (run snapshot.read (imported kind dependencies demand)).answer =
      RawTypeQueries.read (fun p d => OrderedSpaceReads.readSources p d (dependencies.map snapshot.imports))
        snapshot.profile snapshot.comparisonDepth kind (demand.query kind) := by
  induction dependencies generalizing demand with
  | nil => rfl
  | cons origin later ih =>
    simp only [imported,run_bind,portion_exact,Snapshot.space,List.map_cons,RawTypeQueries.read_sources_cons]
    cases read : RawTypeQueries.read (snapshot.imports origin) snapshot.profile snapshot.comparisonDepth
      kind (demand.query kind) with
    | none => rfl
    | some reply =>
      rcases reply with ⟨first,reached⟩
      simp only [fromReply,run_map,completed_prependWord,ih,Option.bind_some]
      rfl

theorem query_exact (snapshot : Snapshot) (kind : Kind) (demand : RawTypeQueries.Demand) :
    completed (run snapshot.read (query kind demand)).answer =
      RawTypeQueries.read (OrderedSpaceReads.moduleReader snapshot.own (snapshot.dependencies.map snapshot.imports))
        snapshot.profile snapshot.comparisonDepth kind (demand.query kind) := by
  rw [query,run_bind,portion_exact]
  change _ = RawTypeQueries.read (fun p d => OrderedSpaceReads.readSources p d
    (snapshot.own :: snapshot.dependencies.map snapshot.imports)) snapshot.profile snapshot.comparisonDepth kind
      (demand.query kind)
  rw [RawTypeQueries.read_sources_cons]
  cases read : RawTypeQueries.read snapshot.own snapshot.profile snapshot.comparisonDepth kind
      (demand.query kind) with
  | none => simp [Snapshot.space,read,run,fromReply,completed]
  | some reply =>
    rcases reply with ⟨first,reached⟩
    simp only [Snapshot.space,read,fromReply,run,Snapshot.read,Value.asAnnotation,
      Mettapedia.Languages.MeTTa.SpaceTheory.HEImportedAnnotations.Readout.modules,run_map,completed_prependWord,
      imported_exact,Option.bind_some]
    rfl

theorem unfinished_local_read_stops (snapshot : Snapshot) (kind : Kind) (demand : RawTypeQueries.Demand)
    (missing : RawTypeQueries.read snapshot.own snapshot.profile snapshot.comparisonDepth
      kind (demand.query kind) = none) :
    run snapshot.read (query kind demand) = ⟨(none,demand.supply),[(.typeMatches none kind demand,.typeMatches none)]⟩ := by
  simp only [query,run_bind,portion_exact,Snapshot.space,missing,fromReply,run,List.append_nil]

#print axioms portion_exact
#print axioms imported_exact
#print axioms query_exact
#print axioms unfinished_local_read_stops

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes

end
