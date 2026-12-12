module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch

/-!
# The live subtype search builds a well-founded ancestry

The adaptive search obtains its candidates from the actual read
responses. Regardless of their content, an admitted occurrence points
only to the earlier occurrence whose query produced it. Consequently
the finite ancestor walker is exact on all states the search reaches.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open SubtypeClosureRounds (Entry State ParentsBefore Comparisons accept append_parents start_parents)
open TypeReadSupply (Supply)

theorem discover_parent_bound (store : Key → Reply) (comparison : Comparisons) (before : State)
    (pending : List (Entry × Nat)) (names : Supply)
    (old : ∀ pair ∈ pending, pair.2 < before.known.length) :
    ∀ added ∈ (run store (discover comparison before pending names)).answer.1,
      ∃ parent < before.known.length, added.parent = some parent := by
  induction pending generalizing names with
  | nil => simp [discover,run]
  | cons pair rest ih =>
    rcases pair with ⟨entry,index⟩
    have tailBound : ∀ pair ∈ rest, pair.2 < before.known.length :=
      fun pair present => old pair (List.mem_cons_of_mem _ present)
    cases failed : entry.error with
    | true => simpa only [discover,failed,ite_true] using ih names tailBound
    | false =>
      intro added present
      simp only [discover,failed,Bool.false_eq_true,ite_false,run,run_map,List.mem_append] at present
      rcases present with localMatch | later
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp localMatch
        exact ⟨index,old (entry,index) (List.mem_cons_self ..),rfl⟩
      · exact ih _ tailBound added later

theorem frontier_discovery_parent_bound (store : Key → Reply) (comparison : Comparisons)
    (before : State) (names : Supply) :
    ∀ added ∈ (run store (discover comparison before (frontier before) names)).answer.1,
      ∀ parent, added.parent = some parent → parent < before.known.length := by
  have old : ∀ pair ∈ frontier before, pair.2 < before.known.length := by
    intro pair present
    simpa using (List.snd_lt_of_mem_zipIdx (List.mem_of_mem_drop present))
  intro added present parent linked
  obtain ⟨index,bound,reached⟩ := discover_parent_bound store comparison before _ names old added present
  exact (Option.some.inj (reached.symm.trans linked)) ▸ bound

theorem drive_parents {Witness : Type} (store : Key → Reply) (comparison : Comparisons)
    (limit : Nat) (demand : Atom → Option Witness) (probes : Nat) (cursor : Cursor)
    (valid : ParentsBefore cursor.discovered.known) :
    ParentsBefore (run store (drive comparison limit demand probes cursor)).answer.cursor.discovered.known := by
  induction probes generalizing cursor with
  | zero =>
    cases selected : cursor.pending.findSome? demand <;> simpa [drive,selected,run] using valid
  | succ probes ih =>
    simp only [drive]
    cases selected : cursor.pending.findSome? demand with
    | some witness => exact valid
    | none =>
      simp only [run_bind]
      generalize found : (run store (discover comparison cursor.discovered
        (frontier cursor.discovered) cursor.supply)).answer = response
      rcases response with ⟨returned,reached⟩
      cases returned with
      | nil => exact valid
      | cons first rest =>
        by_cases limited : 0 < limit ∧ cursor.depth = limit
        · simpa [limited,run] using valid
        · simp only [ite_eq_right limited]
          apply ih
          apply append_parents _ _ valid
          have all := frontier_discovery_parent_bound store comparison cursor.discovered cursor.supply
          rw [found] at all
          exact all

theorem reached_from_seeds_has_exact_ancestry {Witness : Type} (store : Key → Reply) (comparison : Comparisons)
    (limit : Nat) (demand : Atom → Option Witness) (probes : Nat) (seeds : List Atom) (names : Supply) :
    let reached := (run store (drive comparison limit demand probes (start seeds names))).answer.cursor.discovered
    ∀ parent < reached.known.length, ∀ candidate,
      accept comparison reached parent candidate = true ↔
        (¬ ∃ entry ∈ reached.known, comparison.literal entry.type_ candidate = true) ∧
          (¬ ∃ entry, SubtypeClosureRounds.Ancestor reached.known parent entry ∧ comparison.ancestor entry.type_ candidate = true) := by
  intro reached parent known candidate
  exact SubtypeClosureRounds.accept_exact comparison reached parent candidate
    (drive_parents store comparison limit demand probes (start seeds names) (start_parents seeds)) known

theorem pull_parents (store : Key → Reply) (comparison : Comparisons) (limit : Nat) (cursor : Cursor)
    (valid : ParentsBefore cursor.discovered.known) :
    ParentsBefore (run store (pull comparison limit cursor)).answer.cursor.discovered.known := by
  have inherited := drive_parents store comparison limit some 1 cursor valid
  simp only [pull,run_map]
  generalize (run store (drive comparison limit some 1 cursor)).answer = result at inherited ⊢
  rcases result with ⟨stop,after⟩
  cases stop <;> exact inherited

#print axioms discover_parent_bound
#print axioms drive_parents
#print axioms pull_parents
#print axioms reached_from_seeds_has_exact_ancestry

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeSearch
