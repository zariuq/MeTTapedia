module

public import Mettapedia.Machines.TIsa.StoreInstructions.PackedIndex
public import Mettapedia.Machines.TIsa.Derivation.SymbolicIndexedPorts

/-!
# Packed postings for symbolic premises

The head/argument discriminator indexes snapshot
ordinals. The postings point back into the unmodified
occurrence array. An unknown remains a candidate when
the symbolic index cannot exclude it. The stored values
are never deduplicated to build this index.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Mettapedia.Machines.TIsa.StoreInstructions.IndexedPremisePostings

open Mettapedia.Logic.LP
open Derivation (Store)
open Derivation.FirstOrderTerms (Head)
open Derivation.SymbolicIndex (build lookup compatible lookup_perm_filter)
open PackedOccurrences (Codes)

variable {σ : LPSignature} {K : Type*} [BEq K] [Hashable K]

def positioned (source : Store (Term σ)) : List (ℕ × Term σ) :=
  source.occurrences.zipIdx.map fun p => (p.2, p.1.2)

def coordinates (encode : Head σ → K) (width : ℕ) (source : Store (Term σ))
    (queries : List (Term σ)) : List (List ℕ) :=
  let index := build encode width (positioned source)
  queries.map fun pattern => (lookup pattern encode width index).map Prod.fst

def pack (encode : Head σ → K) (width : ℕ) (source : Store (Term σ)) (queries : List (Term σ)) :
    Option PackedIndex.Layout :=
  PackedIndex.pack (coordinates encode width source queries)

private theorem mapM_perm {A B : Type*} (read : A → Option B) {left right : List A}
    (perm : left.Perm right) {wanted : List B} (decoded : right.mapM read = some wanted) :
    ∃ result, left.mapM read = some result ∧ result.Perm wanted := by
  induction perm generalizing wanted with
  | nil =>
    obtain rfl := Option.some.inj decoded
    exact ⟨[], rfl, .nil⟩
  | cons item _ ih =>
    rw [List.mapM_cons] at decoded
    obtain ⟨value, readHead, rest⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨more, readTail, exact⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := (Option.some.inj exact).symm
    obtain ⟨result, written, ordered⟩ := ih readTail
    exact ⟨value :: result, by simp [List.mapM_cons, readHead, written], ordered.cons value⟩
  | swap x y rest =>
    cases xRead : read x <;> cases yRead : read y <;> cases rRead : rest.mapM read <;>
      simp [List.mapM_cons, xRead, yRead, rRead] at decoded ⊢
    subst wanted
    exact List.Perm.swap _ _ _
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨middle, result, second⟩ := ih₂ decoded
    obtain ⟨last, placed, first⟩ := ih₁ result
    exact ⟨last, placed, first.trans second⟩

private theorem read_positions {A : Type*} (source : List A) (selection : List (A × ℕ))
    (kept : ∀ entry ∈ selection, entry ∈ source.zipIdx) :
    selection.mapM (fun entry => source[entry.2]?) = some (selection.map Prod.fst) := by
  induction selection with
  | nil => rfl
  | cons first later ih =>
    have known := List.mem_zipIdx_iff_getElem?.mp (kept first List.mem_cons_self)
    have rest := ih (fun e inside => kept e (List.mem_cons_of_mem _ inside))
    simp [List.mapM_cons, known, rest]

variable [LawfulBEq K]

theorem postings_decode (encode : Head σ → K) (width : ℕ) (source : Store (Term σ)) (pattern : Term σ) :
    ∃ answers,
      ((lookup pattern encode width (build encode width (positioned source))).map Prod.fst).mapM
        (fun i => source.occurrences[i]?) = some answers ∧
      answers.Perm (source.occurrences.filter fun entry => compatible encode width pattern entry.2) := by
  let test := fun entry : (ℕ × Term σ) × ℕ => compatible encode width pattern entry.1.2
  let read := fun coordinate : ℕ × Term σ => source.occurrences[coordinate.1]?
  have full : ((positioned source).filter (fun entry => compatible encode width pattern entry.2)).mapM read =
      some (source.occurrences.filter fun entry => compatible encode width pattern entry.2) := by
    have selected := read_positions source.occurrences (source.occurrences.zipIdx.filter test)
      (fun entry hit => (List.mem_filter.mp hit).1)
    rw [positioned, List.filter_map, List.mapM_map]
    change (source.occurrences.zipIdx.filter test).mapM (fun entry => source.occurrences[entry.2]?) = _
    rw [selected]
    have same := List.filter_map
      (l := source.occurrences.zipIdx) (f := Prod.fst) (p := fun entry => compatible encode width pattern entry.2)
    rw [List.zipIdx_map_fst] at same
    exact congrArg some same.symm
  obtain ⟨answers, decoded, perm⟩ := mapM_perm read (lookup_perm_filter pattern encode width (positioned source)) full
  refine ⟨answers, ?_, perm⟩
  rw [List.mapM_map]
  exact decoded

theorem candidates (encode : Head σ → K) (width : ℕ) (codes : Codes (Term σ))
    {source : Store (Term σ)} {store : PackedOccurrences.Layout} (storePacked : PackedOccurrences.pack codes source = some store)
    {queries : List (Term σ)} {index : PackedIndex.Layout} (indexPacked : pack encode width source queries = some index)
    {key : ℕ} {pattern : Term σ} (query : queries[key]? = some pattern) :
    ∃ answers, PackedIndex.candidates codes store index key = some answers ∧
      answers.Perm (source.occurrences.filter fun entry => compatible encode width pattern entry.2) := by
  rw [PackedIndex.candidates_exact codes storePacked indexPacked]
  simp only [coordinates, List.getElem?_map, query, Option.map_some]
  exact postings_decode encode width source pattern

namespace Examples

abbrev signature : LPSignature where
  vars := ℕ
  constants := Bool
  relationSymbols := Empty
  relationArity := fun _ => 0
  functionSymbols := Empty
  functionArity := fun _ => 0

def headKey : Head signature → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr symbol => nomatch symbol

def sample : Store (Term signature) :=
  ⟨[(7, .const true), (9, .const true), (10, .var 0), (11, .const false)], 12⟩

private theorem sample_coordinates : coordinates headKey 0 sample [.const true] = [[2, 0, 1]] := by
  have chosen : Derivation.SymbolicIndex.request headKey 0 (.const true) = some ⟨1, none⟩ := rfl
  simp only [coordinates, List.map_cons, List.map_nil, lookup, chosen, build,
    Derivation.OccurrencePostings.bucket_group, Function.comp_def]
  decide +kernel

theorem a_concrete_query_keeps_both_equal_atoms_and_the_unknown :
    ((pack headKey 0 sample [.const true]).bind fun index => PackedIndex.get? index 0) = some [2, 0, 1] := by
  rw [pack, sample_coordinates]
  decide +kernel

theorem it_excludes_the_known_conflicting_atom :
    3 ∉ ((pack headKey 0 sample [.const true]).bind fun index => PackedIndex.get? index 0).getD [] := by
  rw [a_concrete_query_keeps_both_equal_atoms_and_the_unknown]
  decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.IndexedPremisePostings
