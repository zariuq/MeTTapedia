module

public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Placement
public import Mettapedia.GSLT.Compilation.Hosting.Closing

/-!
# The block of a store read back

The translation of the restriction of a list of names over a process is a block of restrictions over the process
with the names closed (`piToPattern_nuList`, `closeNamesAt`). When the atoms are guards and every name is free in one
of them, the block of π's presentation reads the atoms back as its components, one restriction per name
(`decompose_heated`). Closing names commutes with communication: the received datum is closed with the rest
(`instantiate_closed_input`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Restriction

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar instantiateBVar)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex decompose decomposeList mentions decompose_bag
  decompose_unit decomposeList_append decomposeList_atoms par_nil decompose_restricts decompose_body
  decompose_restricts_atoms)
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name parList nuList)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piToPattern piPar piComponents piPar_components
  piComponents_non_bag freeVars_piToPattern piToPattern_instantiate_substitute)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks (piBlock)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm (piParList piToPattern_parList close_piParList)

/-! ## Closing a list of names over processes -/

theorem closeNamesAt_piParList (depth : ℕ) (names : List Name) (patterns : List Pattern) :
    closeNamesAt depth names (piParList patterns) =
      piParList (patterns.map fun pattern => closeNamesAt depth names pattern) := by
  induction names with
  | nil => simp [closeNamesAt]
  | cons name names ih => simp only [closeNamesAt, ih, close_piParList, List.map_map, Function.comp_def]

/-- **Every closed name that is free in an atom is mentioned** by the atom closed. -/
theorem used_of_free : ∀ {names : List Name}, names.Nodup → ∀ {atoms : List Process},
    (∀ n ∈ names, ∃ P ∈ atoms, n ∈ P.freeNames) →
      ∀ index < names.length, (atoms.map fun P => closeNamesAt 0 names (piToPattern P)).any (mentions index) = true
  | [], _, _, _, index, below => absurd below (Nat.not_lt_zero index)
  | head :: names, nodup, atoms, free, index, below => by
      have headOut : head ∉ names := (List.nodup_cons.mp nodup).1
      simp only [List.any_map, List.any_eq_true, Function.comp_apply]
      by_cases inner : index < names.length
      · have earlier := used_of_free (List.nodup_cons.mp nodup).2
          (fun n inNames => free n (List.mem_cons_of_mem _ inNames)) index inner
        simp only [List.any_map, List.any_eq_true, Function.comp_apply] at earlier
        obtain ⟨P, member, mentioned⟩ := earlier
        exact ⟨P, member, by
          simp only [closeNamesAt]
          exact mentions_closeFVar_of_mentions _ _ _ _ mentioned⟩
      · have outer : index = names.length := by
          simp only [List.length_cons] at below
          omega
        subst outer
        obtain ⟨P, member, inP⟩ := free head List.mem_cons_self
        refine ⟨P, member, ?_⟩
        simp only [closeNamesAt, Nat.zero_add]
        exact mentions_closeFVar_self _ _ _
          (mem_freeVars_closeNamesAt headOut ((freeVars_piToPattern P head).mpr inP))

/-! ## The block of a restriction of atoms -/

/-- **A restriction of names translates as a block** over the process with the names closed. -/
theorem piToPattern_nuList : ∀ (names : List Name) (process : Process),
    piToPattern (nuList names process) =
      Prenex.restricts piBlock names.length (closeNamesAt 0 names (piToPattern process))
  | [], _ => rfl
  | name :: names, process => by
      simp only [nuList, piToPattern]
      rw [piToPattern_nuList names process, closeFVar_restricts]
      simp only [closeNamesAt, Nat.zero_add, List.length_cons, Prenex.restricts_succ]

theorem decomposeList_piComponents (pattern : Pattern) :
    decomposeList piBlock (piComponents pattern) = decompose piBlock pattern := by
  by_cases bag : ∃ elements, pattern = .collection .hashBag elements none
  · obtain ⟨elements, rfl⟩ := bag
    simp [piComponents, decompose_bag]
  · rw [piComponents_non_bag pattern fun elements same => bag ⟨elements, same⟩]
    simp [decomposeList, par_nil]

/-- **The block of two processes in parallel** is their blocks side by side. -/
theorem decompose_piPar (first second : Pattern) :
    decompose piBlock (piPar first second) = (decompose piBlock first).par (decompose piBlock second) := by
  rw [piPar_components, decompose_bag, decomposeList_append, decomposeList_piComponents,
    decomposeList_piComponents]

theorem decompose_piParList : ∀ patterns : List Pattern,
    decompose piBlock (piParList patterns) = decomposeList piBlock patterns
  | [] => by
      simp only [piParList, decomposeList]
      exact decompose_unit piBlock
  | first :: rest => by
      rw [piParList, decompose_piPar, decompose_piParList rest]
      simp [decomposeList]

/-- **A block of atoms, every restriction used**, over a parallel list. -/
theorem decompose_restricts_piParList {components : List Pattern}
    (atomic : ∀ component ∈ components, decompose piBlock component = Prenex.atom component) (count : ℕ)
    (used : ∀ index < count, components.any (mentions index) = true) :
    decompose piBlock (Prenex.restricts piBlock count (piParList components)) = ⟨count, components⟩ := by
  have formed := decompose_restricts_atoms atomic count used
  rw [decompose_restricts, decompose_body atomic] at formed
  rw [decompose_restricts, decompose_piParList, decomposeList_atoms atomic, formed]

/-- A guard, closed, is its own block. -/
theorem closed_guard_atomic (depth : ℕ) (names : List Name) {P : Process} (guard : heat P = 0)
    (unreplicated : replicationFree P = true) :
    decompose piBlock (closeNamesAt depth names (piToPattern P)) =
      Prenex.atom (closeNamesAt depth names (piToPattern P)) := by
  cases P with
  | input x y R =>
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda]
      simp [decompose]
  | output x z =>
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil]
      simp [decompose]
  | nil | par | nu => simp [heat] at guard
  | replicate => simp [replicationFree] at unreplicated

/-- **The block of a heated store**: when the atoms are guards and every name is free in one of them, the atoms,
closed, are the components, under one restriction per name. -/
theorem decompose_heated {names : List Name} (nodup : names.Nodup) {atoms : List Process}
    (guards : ∀ P ∈ atoms, heat P = 0) (unreplicated : ∀ P ∈ atoms, replicationFree P = true)
    (free : ∀ n ∈ names, ∃ P ∈ atoms, n ∈ P.freeNames) :
    decompose piBlock (piToPattern (nuList names (parList atoms))) =
      ⟨names.length, atoms.map fun P => closeNamesAt 0 names (piToPattern P)⟩ := by
  simp only [piToPattern_nuList, piToPattern_parList, closeNamesAt_piParList, List.map_map, Function.comp_def]
  refine decompose_restricts_piParList (fun component member => ?_) names.length (used_of_free nodup free)
  obtain ⟨P, inOccurrences, rfl⟩ := List.mem_map.mp member
  exact closed_guard_atomic 0 names (guards P inOccurrences) (unreplicated P inOccurrences)

/-! ## Communication of closed atoms -/

/-- **A communication of closed atoms** receives the closed datum: the continuation of the input, closed, with the
datum substituted. -/
theorem instantiate_closed_input (names : List Name) (y z : Name) (R : Process) :
    instantiateBVar (closeNamesAt 0 names (.fvar z)) (closeNamesAt 1 names (closeFVar 0 y (piToPattern R))) =
      closeNamesAt 0 names (piToPattern (R.substitute y z)) := by
  rw [instantiate_closeNamesAt, piToPattern_instantiate_substitute]

#print axioms used_of_free
#print axioms piToPattern_nuList
#print axioms decompose_heated
