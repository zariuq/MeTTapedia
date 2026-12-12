module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypePullCoordinates
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypeCoordinates

/-!
# A live frontier probe is an ordered sequence of imported type reads

The expanded cursor passes the reached supply to every actual lookup.
A failed lookup aborts the probe without presenting the discoveries
already seen in that round. A completed probe compares against the
same pre-round prefix, even as the scope grows between parent reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability

open Mettapedia.Languages.MeTTa.HE (renameAtom atomVariables atomListVariables)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadOnlyQueryExpansion (expandState)
open HEImportedSymbolTypes (Key Value)
open HEImportedRawTypes (DeclarationsRelated)
open TypeReadSupply (Supply)
open SubtypeClosureRounds (Entry Comparisons State accept)
open SubtypeClosureCoordinates (renameEntry renameState entryNames EntriesRelated AlphaEquivariant attachParent)

theorem expanded_subtype_map {A B : Type} (lookup : Lookup) (f : A → B)
    (program : Program ScopedSubtypeSearch.Key ScopedSubtypeSearch.Reply A) (names : Supply) :
    runSubtypeQueries lookup (map f program) names =
      map (fun result => (result.1.map f,result.2)) (runSubtypeQueries lookup program names) := by
  unfold runSubtypeQueries
  exact expandState_map _ _ _ _

theorem expanded_discover_cons (store : Key → Value) (lookup : Lookup)
    (comparison : Comparisons) (before : State) (entry : Entry) (parent : Nat)
    (more : List (Entry × Nat)) (names : Supply) :
    (run store (runSubtypeQueries lookup (ScopedSubtypeSearch.discover comparison before ((entry,parent) :: more) names)
      names)).answer =
    if entry.error then (run store (runSubtypeQueries lookup (ScopedSubtypeSearch.discover comparison before more names)
      names)).answer
    else match (run store (lookup .supertype names entry.type_)).answer with
      | (none,reached) => (none,reached)
      | (some word,reached) =>
        let accepted := attachParent parent (word.filter (accept comparison before parent))
        let suffix := (run store (runSubtypeQueries lookup
          (ScopedSubtypeSearch.discover comparison before more reached) reached)).answer
        (suffix.1.map (fun result => (accepted ++ result.1,result.2)),suffix.2) := by
  simp only [ScopedSubtypeSearch.discover]
  split
  · rfl
  · unfold runSubtypeQueries
    simp only [expandState,run_bind,run_map]
    generalize returned : (run store (lookup .supertype names entry.type_)).answer = optionWord
    obtain ⟨answer,reached⟩ := optionWord
    cases answer with
    | none => rfl
    | some word =>
      simp only [Option.map_some,expandState_map,run_map]
      rfl

def SubtypePortsRelated (firstStore secondStore : Key → Value) (firstLookup secondLookup : Lookup) : Prop :=
  ∀ (p : Equiv.Perm String) (live : List String) (subject : Atom) (first second : Supply),
    atomVariables subject ⊆ live → live ⊆ first.used → live.map p ⊆ second.used →
    DeclarationsRelated p live (run firstStore (firstLookup .supertype first subject)).answer
      (run secondStore (secondLookup .supertype second (renameAtom p subject))).answer

private theorem accepted_related (comparison : Comparisons) (literal : AlphaEquivariant comparison.literal)
    (ancestor : AlphaEquivariant comparison.ancestor) (p : Equiv.Perm String) (live : List String)
    (before : State) (covered : entryNames before.known ⊆ live) (parent : Nat)
    {first second : List Atom × Supply} (read : TypeReadWorlds.ResultRelated p live first second) :
    EntriesRelated p live
      (attachParent parent (first.1.filter (accept comparison before parent)),first.2)
      (attachParent parent (second.1.filter (accept comparison (renameState p before) parent)),second.2) := by
  obtain ⟨q,agrees,carried,left,right⟩ := read
  have same := SubtypeClosureCoordinates.state_rename_agrees q p live agrees before covered
  have typed := SubtypeClosureCoordinates.filtered_names parent first.1 (accept comparison before parent)
  have names : live ++ entryNames (attachParent parent (first.1.filter (accept comparison before parent))) ⊆
      live ++ atomListVariables first.1 := by
    intro name member
    exact (List.mem_append.mp member).elim (fun old => List.mem_append_left _ old)
      (fun found => List.mem_append_right _ (typed found))
  refine ⟨q,agrees,?_,fun _ member => left (names member),?_⟩
  · rw [carried,← same]
    simp only [List.filter_map,Function.comp_def,SubtypeClosureCoordinates.accept_rename_using comparison literal ancestor,
      attachParent,List.map_map,renameEntry]
  · intro name member
    obtain ⟨prior,present,rfl⟩ := List.mem_map.mp member
    exact right (List.mem_map.mpr ⟨prior,names present,rfl⟩)

inductive ProbeRelated (p : Equiv.Perm String) (live : List String) :
    (Option (List Entry × Supply) × Supply) → (Option (List Entry × Supply) × Supply) → Prop where
  | unavailable (first second : Supply) : ProbeRelated p live (none,first) (none,second)
  | found {first second : List Entry × Supply} : EntriesRelated p live first second →
      ProbeRelated p live (some first,first.2) (some second,second.2)

theorem expanded_discover_related {firstStore secondStore : Key → Value} {firstLookup secondLookup : Lookup}
    (ports : SubtypePortsRelated firstStore secondStore firstLookup secondLookup)
    (comparison : Comparisons) (literal : AlphaEquivariant comparison.literal) (ancestor : AlphaEquivariant comparison.ancestor)
    (parents : List (Entry × Nat)) :
    ∀ (p : Equiv.Perm String) (live : List String) (before : State),
      entryNames before.known ⊆ live → (∀ pair ∈ parents, atomVariables pair.1.type_ ⊆ live) →
      ∀ (first second : Supply), live ⊆ first.used → live.map p ⊆ second.used →
        ProbeRelated p live
          (run firstStore (runSubtypeQueries firstLookup (ScopedSubtypeSearch.discover comparison before parents first) first)).answer
          (run secondStore (runSubtypeQueries secondLookup (ScopedSubtypeSearch.discover comparison (renameState p before)
            (ScopedSubtypeClosureCoordinates.renameFrontier p parents) second) second)).answer := by
  induction parents with
  | nil =>
    intro p live before _ _ first second left right
    exact .found (SubtypeClosureCoordinates.empty_related p live first second left right)
  | cons pair more ih =>
    intro p live before old covered first second left right
    obtain ⟨entry,parent⟩ := pair
    have tailSupport : ∀ pair ∈ more, atomVariables pair.1.type_ ⊆ live :=
      fun pair found => covered pair (List.mem_cons_of_mem _ found)
    simp only [ScopedSubtypeClosureCoordinates.renameFrontier,List.map_cons,expanded_discover_cons,renameEntry]
    by_cases error : entry.error = true
    · simp [error]
      exact ih p live before old tailSupport first second left right
    · simp only [error]
      have replies := ports p live entry.type_ first second (covered _ List.mem_cons_self) left right
      generalize firstRead : (run firstStore (firstLookup .supertype first entry.type_)).answer = a at replies ⊢
      generalize secondRead : (run secondStore (secondLookup .supertype second (renameAtom p entry.type_))).answer = b at replies ⊢
      cases replies with
      | unavailable => exact .unavailable _ _
      | @complete a b paired =>
        let one := attachParent parent (a.1.filter (accept comparison before parent))
        let two := attachParent parent (b.1.filter (accept comparison (renameState p before) parent))
        obtain ⟨q,agrees,emitted,firstKeeps,secondKeeps⟩ := accepted_related comparison literal ancestor p live before old parent paired
        have keepsOld : entryNames before.known ⊆ live ++ entryNames one :=
          fun _ member => List.mem_append_left _ (old member)
        have keepsTail : ∀ pair ∈ more, atomVariables pair.1.type_ ⊆ live ++ entryNames one :=
          fun pair present _ member => List.mem_append_left _ (tailSupport pair present member)
        have next := ih q (live ++ entryNames one) before keepsOld keepsTail a.2 b.2 firstKeeps secondKeeps
        have same := SubtypeClosureCoordinates.state_rename_agrees q p live agrees before old
        have sameTail := ScopedSubtypeClosureCoordinates.frontier_rename_agrees q p live agrees more tailSupport
        rw [same,sameTail] at next
        change ProbeRelated p live
          (let advanced := (run firstStore (runSubtypeQueries firstLookup
            (ScopedSubtypeSearch.discover comparison before more a.2) a.2)).answer;
            (advanced.1.map (fun result => (one ++ result.1,result.2)),advanced.2))
          (let advanced := (run secondStore (runSubtypeQueries secondLookup
            (ScopedSubtypeSearch.discover comparison (renameState p before)
              (ScopedSubtypeClosureCoordinates.renameFrontier p more) b.2) b.2)).answer;
            (advanced.1.map (fun result => (two ++ result.1,result.2)),advanced.2))
        generalize tailLeft : (run firstStore (runSubtypeQueries firstLookup
          (ScopedSubtypeSearch.discover comparison before more a.2) a.2)).answer = remaining at next ⊢
        generalize tailRight : (run secondStore (runSubtypeQueries secondLookup
          (ScopedSubtypeSearch.discover comparison (renameState p before)
            (ScopedSubtypeClosureCoordinates.renameFrontier p more) b.2) b.2)).answer = other at next ⊢
        cases next with
        | unavailable => exact .unavailable _ _
        | found later =>
          exact .found (SubtypeClosureCoordinates.append_related p q live one two _ _ agrees emitted later)

inductive ExpandedPullRelated (p : Equiv.Perm String) (live : List String) :
    (Option (ScopedSubtypeSearch.Result Atom) × Supply) → (Option (ScopedSubtypeSearch.Result Atom) × Supply) → Prop where
  | unavailable (first second : Supply) : ExpandedPullRelated p live (none,first) (none,second)
  | pulled {first second : ScopedSubtypeSearch.Result Atom} : ScopedSubtypeSearch.PullRelated p live first second →
      ExpandedPullRelated p live (some first,first.cursor.supply) (some second,second.cursor.supply)

theorem expanded_pull_related {firstStore secondStore : Key → Value} {firstLookup secondLookup : Lookup}
    (ports : SubtypePortsRelated firstStore secondStore firstLookup secondLookup)
    (comparison : Comparisons) (literal : AlphaEquivariant comparison.literal) (ancestor : AlphaEquivariant comparison.ancestor)
    (p : Equiv.Perm String) (live : List String) (limit : Nat) (cursor : ScopedSubtypeSearch.Cursor) (other : Supply)
    (covered : cursor.names ⊆ live) (left : live ⊆ cursor.supply.used) (right : live.map p ⊆ other.used) :
    ExpandedPullRelated p live
      (run firstStore (runSubtypeQueries firstLookup (ScopedSubtypeSearch.pull comparison limit cursor) cursor.supply)).answer
      (run secondStore (runSubtypeQueries secondLookup (ScopedSubtypeSearch.pull comparison limit (cursor.renamed p other)) other)).answer := by
  cases pending : cursor.pending with
  | cons first later =>
    have waiting : (cursor.renamed p other).pending = renameAtom p first :: later.map (renameAtom p) := by
      simp only [ScopedSubtypeSearch.Cursor.renamed,pending,List.map_cons]
    rw [ScopedSubtypeSearch.pull_pending_program _ _ _ pending,ScopedSubtypeSearch.pull_pending_program _ _ _ waiting]
    exact .pulled (ScopedSubtypeSearch.pending_related p live cursor other covered left right pending)
  | nil =>
    have waiting : (cursor.renamed p other).pending = [] := by simp only [ScopedSubtypeSearch.Cursor.renamed,pending,List.map_nil]
    rw [ScopedSubtypeSearch.pull_empty_program _ _ _ pending,ScopedSubtypeSearch.pull_empty_program _ _ _ waiting]
    simp only [expanded_subtype_map,run_map]
    have old : entryNames cursor.discovered.known ⊆ live :=
      fun _ member => covered (List.mem_append_left _ member)
    have paired := expanded_discover_related ports comparison literal ancestor (ScopedSubtypeSearch.frontier cursor.discovered)
      p live cursor.discovered old (ScopedSubtypeClosureCoordinates.frontier_covered _ _ old) cursor.supply other left right
    have renamedFrontier : ScopedSubtypeSearch.frontier (renameState p cursor.discovered) =
        ScopedSubtypeClosureCoordinates.renameFrontier p (ScopedSubtypeSearch.frontier cursor.discovered) :=
      ScopedSubtypeClosureCoordinates.frontier_rename p cursor.discovered
    rw [← renamedFrontier] at paired
    generalize firstStage : (run firstStore (runSubtypeQueries firstLookup (ScopedSubtypeSearch.discover comparison
      cursor.discovered (ScopedSubtypeSearch.frontier cursor.discovered) cursor.supply) cursor.supply)).answer = a at paired ⊢
    change ExpandedPullRelated p live (a.1.map (ScopedSubtypeSearch.finishProbe limit cursor),a.2)
      (((run secondStore (runSubtypeQueries secondLookup (ScopedSubtypeSearch.discover comparison (renameState p cursor.discovered)
        (ScopedSubtypeSearch.frontier (renameState p cursor.discovered)) other) other)).answer.1).map
        (ScopedSubtypeSearch.finishProbe limit (cursor.renamed p other)),
        (run secondStore (runSubtypeQueries secondLookup (ScopedSubtypeSearch.discover comparison (renameState p cursor.discovered)
        (ScopedSubtypeSearch.frontier (renameState p cursor.discovered)) other) other)).answer.2)
    generalize secondStage : (run secondStore (runSubtypeQueries secondLookup (ScopedSubtypeSearch.discover comparison
      (renameState p cursor.discovered) (ScopedSubtypeSearch.frontier (renameState p cursor.discovered)) other) other)).answer = b at paired ⊢
    cases paired with
    | unavailable => exact .unavailable _ _
    | found observed =>
      simpa only [Option.map_some,ScopedSubtypeSearch.finishProbe_supply] using
        ExpandedPullRelated.pulled (ScopedSubtypeSearch.finish_probe_related p live limit cursor other covered observed)

#print axioms expanded_discover_cons
#print axioms expanded_discover_related
#print axioms expanded_pull_related

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability
