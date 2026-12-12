module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeClosureCoordinates
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch
public import Mettapedia.Machines.ReadOnlyQueryStateComposition

/-!
# The generated subtype cursor preserves its observation coordinates

Pulling a waiting type does not probe the frontier. If the batch is
empty, the next probe may allocate names even when it finishes or
produces a semantic limit diagnostic. Neither case rewrites the
existing parent indices.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch

open Mettapedia.Languages.MeTTa.HE (atomVariables atomListVariables renameAtom)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open TypeReadSupply (Supply)
open SubtypeClosureRounds (Entry Comparisons)
open SubtypeClosureCoordinates (renameEntry renameState entryNames EntriesRelated variables_append variables_member)

def Cursor.names (cursor : Cursor) : List String :=
  entryNames cursor.discovered.known ++ atomListVariables cursor.pending

def Cursor.renamed (p : Equiv.Perm String) (supply : Supply) (cursor : Cursor) : Cursor :=
  ⟨renameState p cursor.discovered,cursor.pending.map (renameAtom p),supply,cursor.depth⟩

def Stop.renamed (p : Equiv.Perm String) : Stop Atom → Stop Atom
  | .selected type_ => .selected (renameAtom p type_)
  | .complete => .complete
  | .limit depth => .limit depth
  | .paused => .paused

def Stop.names : Stop Atom → List String
  | .selected type_ => atomVariables type_
  | _ => []

def Result.names (ans : Result Atom) : List String := ans.cursor.names ++ ans.stop.names

def PullRelated (p : Equiv.Perm String) (live : List String) (first second : Result Atom) : Prop :=
  ∃ q : Equiv.Perm String,
    (∀ name ∈ live, q name = p name) ∧ second.stop = first.stop.renamed q ∧
    second.cursor = first.cursor.renamed q second.cursor.supply ∧
    live ++ first.names ⊆ first.cursor.supply.used ∧ (live ++ first.names).map q ⊆ second.cursor.supply.used

/-- This projection is the single-probe continuation of the existing
pull, not a second frontier search. The depth limit tests a discovered
nonempty next round; an empty round completes at that same limit. -/
def finishProbe (limit : Nat) (cursor : Cursor) : List Entry × Supply → Result Atom
  | ([], reached) => ⟨.complete,{cursor with pending := [], supply := reached}⟩
  | (first :: later, reached) =>
    if 0 < limit ∧ cursor.depth = limit then
      ⟨.limit limit,{cursor with pending := [], supply := reached}⟩
    else ⟨.selected first.type_,⟨afterRound cursor.discovered (first :: later),later.map Entry.type_,reached,cursor.depth + 1⟩⟩

theorem finishProbe_supply (limit : Nat) (cursor : Cursor) (round : List Entry × Supply) :
    (finishProbe limit cursor round).cursor.supply = round.2 := by
  obtain ⟨entries,reached⟩ := round
  cases entries <;> simp [finishProbe]
  split <;> rfl

theorem pull_pending_program (comparison : Comparisons) (limit : Nat) (cursor : Cursor)
    {first : Atom} {later : List Atom} (pending : cursor.pending = first :: later) :
    pull comparison limit cursor = .pure ⟨.selected first,{cursor with pending := later}⟩ := by
  simp [pull,drive,pending,map,Mettapedia.Machines.ReadOnlyQuery.bind]

theorem pull_empty_program (comparison : Comparisons) (limit : Nat) (cursor : Cursor)
    (pending : cursor.pending = []) :
    pull comparison limit cursor =
      map (finishProbe limit cursor) (discover comparison cursor.discovered (frontier cursor.discovered) cursor.supply) := by
  simp only [pull,drive,pending,List.findSome?_nil,map,bind_associate]
  apply congrArg (bind (discover comparison cursor.discovered (frontier cursor.discovered) cursor.supply))
  funext seen
  obtain ⟨entries,reached⟩ := seen
  cases entries with
  | nil => rfl
  | cons first later =>
    by_cases limited : 0 < limit ∧ cursor.depth = limit <;>
      simp [limited,finishProbe,Mettapedia.Machines.ReadOnlyQuery.bind]

private theorem after_round_renamed (p : Equiv.Perm String) (before : SubtypeClosureRounds.State)
    (added : List Entry) :
    afterRound (renameState p before) (added.map (renameEntry p)) = renameState p (afterRound before added) := by
  simp [afterRound,renameState,List.map_append]

private theorem retained_batch_names {first : Atom} {later : List Atom} {before : Cursor}
    (waiting : before.pending = first :: later) :
    (⟨.selected first,{before with pending := later}⟩ : Result Atom).names ⊆ before.names := by
  intro name member
  simp only [Result.names,Cursor.names,Stop.names,List.mem_append] at member
  rcases member with (known | tailName) | chosen
  · exact List.mem_append_left _ known
  · exact List.mem_append_right _ (by rw [waiting]; exact List.mem_append_right _ tailName)
  · exact List.mem_append_right _ (by rw [waiting]; exact List.mem_append_left _ chosen)

theorem pending_related (p : Equiv.Perm String) (live : List String)
    (cursor : Cursor) (supply : Supply) (covered : cursor.names ⊆ live)
    (firstKeeps : live ⊆ cursor.supply.used) (secondKeeps : live.map p ⊆ supply.used)
    {first : Atom} {later : List Atom} (waiting : cursor.pending = first :: later) :
    PullRelated p live ⟨.selected first,{cursor with pending := later}⟩
      ⟨.selected (renameAtom p first),{cursor.renamed p supply with pending := later.map (renameAtom p)}⟩ := by
  have outer : live ++ (⟨.selected first,{cursor with pending := later}⟩ : Result Atom).names ⊆ live := by
    intro name member
    exact (List.mem_append.mp member).elim id (fun fromBatch => covered (retained_batch_names waiting fromBatch))
  exact ⟨p,fun _ _ => rfl,rfl,rfl,fun _ member => firstKeeps (outer member),
    (fun _ member => by
      obtain ⟨name,known,rfl⟩ := List.mem_map.mp member
      exact secondKeeps (List.mem_map.mpr ⟨name,outer known,rfl⟩))⟩

theorem finish_probe_related (p : Equiv.Perm String) (live : List String)
    (limit : Nat) (cursor : Cursor) (supply : Supply) (covered : cursor.names ⊆ live)
    {first second : List Entry × Supply} (probe : EntriesRelated p live first second) :
    PullRelated p live (finishProbe limit cursor first) (finishProbe limit (cursor.renamed p supply) second) := by
  obtain ⟨q,agrees,found,firstKeeps,secondKeeps⟩ := probe
  have oldKnown : entryNames cursor.discovered.known ⊆ live :=
    fun _ member => covered (List.mem_append_left _ member)
  have known := SubtypeClosureCoordinates.state_rename_agrees p q live (fun n mem => (agrees n mem).symm)
    cursor.discovered oldKnown
  have preserve {a : Result Atom} (names : a.names ⊆ live ++ entryNames first.1)
      (supplyUsed : a.cursor.supply = first.2)
      {b : Result Atom} (otherUsed : b.cursor.supply = second.2)
      (stop : b.stop = a.stop.renamed q) (shape : b.cursor = a.cursor.renamed q b.cursor.supply) :
      PullRelated p live a b := by
    have all : live ++ a.names ⊆ live ++ entryNames first.1 := by
      intro name member
      exact (List.mem_append.mp member).elim (fun old => List.mem_append_left _ old) (fun reached => names reached)
    refine ⟨q,agrees,stop,shape,?_,?_⟩
    · rw [supplyUsed]
      exact fun _ member => firstKeeps (all member)
    · rw [otherUsed]
      intro name member
      obtain ⟨prior,present,rfl⟩ := List.mem_map.mp member
      exact secondKeeps (List.mem_map.mpr ⟨prior,all present,rfl⟩)
  cases batch : first.1 with
  | nil =>
    have empty : second.1 = [] := by simpa only [batch,List.map_nil] using found
    change PullRelated p live (finishProbe limit cursor (first.1,first.2))
      (finishProbe limit (cursor.renamed p supply) (second.1,second.2))
    rw [batch,empty]
    refine preserve ?_ rfl rfl rfl ?_
    · intro name member
      apply List.mem_append_left
      exact oldKnown (by simpa [Result.names,Cursor.names,Stop.names,finishProbe,atomListVariables] using member)
    · change Cursor.mk (renameState p cursor.discovered) [] second.2 cursor.depth =
        Cursor.mk (renameState q cursor.discovered) [] second.2 cursor.depth
      rw [known]
  | cons selected rest =>
    have received : second.1 = renameEntry q selected :: rest.map (renameEntry q) := by
      simpa only [batch,List.map_cons] using found
    change PullRelated p live (finishProbe limit cursor (first.1,first.2))
      (finishProbe limit (cursor.renamed p supply) (second.1,second.2))
    rw [batch,received]
    by_cases limited : 0 < limit ∧ cursor.depth = limit
    · simp [finishProbe,Cursor.renamed,limited]
      refine preserve ?_ rfl rfl rfl ?_
      · intro name member
        apply List.mem_append_left
        exact oldKnown (by simpa [Result.names,Cursor.names,Stop.names,atomListVariables] using member)
      · simp only [Cursor.renamed,List.map_nil,known]
    · simp [finishProbe,Cursor.renamed,limited]
      refine preserve ?_ rfl rfl rfl ?_
      · intro name member
        rw [batch]
        simp only [Result.names,Cursor.names,Stop.names,afterRound,variables_append,List.mem_append] at member
        rcases member with ((older | new) | later) | chosen
        · exact List.mem_append_left _ (oldKnown older)
        · exact List.mem_append_right _ new
        · exact List.mem_append_right _ (SubtypeClosureCoordinates.variables_mono
            (fun _ present => List.mem_cons_of_mem _ present) later)
        · exact List.mem_append_right _ (variables_member List.mem_cons_self chosen)
      · simp only [Cursor.renamed,known,← after_round_renamed,List.map_cons,List.map_map,Function.comp_def,renameEntry]

theorem literal_pull_related (world : RetainedTypePayloads.ExternalView) (rows : List Atom)
    (safe : ScopedSubtypeReadSafety.RowsSafe rows) (base : String) (alpha : Atom → Atom → Bool)
    (equivariant : SubtypeClosureCoordinates.AlphaEquivariant alpha)
    (p : Equiv.Perm String) (live : List String) (limit : Nat) (cursor : Cursor) (other : Supply)
    (cursorSafe : SubtypeClosureRounds.Safe cursor.discovered) (covered : cursor.names ⊆ live)
    (firstKeeps : live ⊆ cursor.supply.used) (secondKeeps : live.map p ⊆ other.used) :
    PullRelated p live
      (run (sourceRead world rows base) (pull (.structural alpha) limit cursor)).answer
      (run (sourceRead world rows base) (pull (.structural alpha) limit (cursor.renamed p other))).answer := by
  cases waiting : cursor.pending with
  | cons first later =>
    have otherWaiting : (cursor.renamed p other).pending = renameAtom p first :: later.map (renameAtom p) := by
      simp only [Cursor.renamed,waiting,List.map_cons]
    rw [pull_pending_program _ _ _ waiting,pull_pending_program _ _ _ otherWaiting]
    exact pending_related p live cursor other covered firstKeeps secondKeeps waiting
  | nil =>
    have otherWaiting : (cursor.renamed p other).pending = [] := by simp only [Cursor.renamed,waiting,List.map_nil]
    rw [pull_empty_program _ _ _ waiting,pull_empty_program _ _ _ otherWaiting]
    simp only [run_map]
    apply finish_probe_related p live limit cursor other covered
    simp only [discover_exact,Cursor.renamed,frontier]
    exact ScopedSubtypeClosureCoordinates.round_discoveries_coordinates world rows safe base alpha equivariant
      p live cursor.discovered cursorSafe (fun _ member => covered (List.mem_append_left _ member))
      cursor.supply other firstKeeps secondKeeps

#print axioms pull_empty_program
#print axioms pending_related
#print axioms finish_probe_related
#print axioms literal_pull_related

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch
