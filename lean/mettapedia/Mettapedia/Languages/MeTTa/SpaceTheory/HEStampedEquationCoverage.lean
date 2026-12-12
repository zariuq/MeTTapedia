module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationPostings

/-!
# Convert stable candidate slots to a particular reader's equation ranks

Birth slots identify a declaration. Dense ranks describe one entry view.
A posted candidate must resolve to the original slot as well as the raw
declaration. Equal replacements and non-equation edits cannot authorize
using the rank mapping from a different view.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationCoverage

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier (asEquation)
open Mettapedia.Languages.MeTTa.HE.IndexedEquationFrontier (Shape posting queryKey)
open Mettapedia.Machines.Cursor.StampedSnapshots
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex (Index Valid)
open Mettapedia.Util.StableCandidatePostings (keep ordinal_order)
open HEStampedEquationOrigins (Entries entries space distinct_slots Offer)
open HEStampedEquationPostings (Bucket wanted encode probe_exact)
open HEAddressedEquationBranch (Call)
open EquationVisits

def proposals {n : Nat} (hash : Shape → Fin n) (es : Entries) (q : Atom) (d : Nat) : Entries :=
  es.filter (fun e => wanted hash (queryKey hash q d) e.2)

/-- The check visits the candidate slots, not unrelated positions.
It need not build the rank mapping; the caller can supply one already
provided by its ordered store or by the original event stream. -/
def checkRanks (es selected : Entries) (rank : Nat → Nat) : Bool :=
  selected.all (fun e => decide (es[rank e.1]? = some e))

def ord (es : Entries) (slot : Nat) : Nat := (es.map Prod.fst).idxOf slot

theorem ord_resolves (es : Entries) (unique : (es.map Prod.fst).Nodup) {e : Nat × Atom}
    (mem : e ∈ es) : es[ord es e.1]? = some e :=
  Mettapedia.Machines.Cursor.ProjectedStampedIndex.ordinal_resolves es unique mem

private theorem scan_positions {n : Nat} (hash : Shape → Fin n) (es : Entries) (q : Atom) (d : Nat) :
    HEIndexedEmissionVisit.required (IndexedEquationFrontier.compile hash (space es)) q d =
      ((es.zipIdx.filter (fun e => wanted hash (queryKey hash q d) e.1.2)).map Prod.snd) := by
  have order := (ordinal_order (space es).atoms).filter (fun a => (asEquation a.1).isSome)
  change (IndexedEquationFrontier.equations (space es)).Pairwise (fun a b => a.2 < b.2) at order
  unfold HEIndexedEmissionVisit.required IndexedEquationFrontier.compile
  rw [Mettapedia.Util.StableCandidatePostings.probe_exact _ _ _ order]
  have entries_map : (space es).atoms.zipIdx = es.zipIdx.map (fun p => (p.1.2,p.2)) := by
    change (es.map Prod.snd).zipIdx = _
    rw [List.zipIdx_map]
    apply List.map_congr_left
    rintro ⟨⟨_,_⟩,_⟩ _
    rfl
  simp only [IndexedEquationFrontier.equations,List.filter_filter,entries_map,List.filter_map,List.map_map]
  apply congrArg (List.map (Prod.snd : (Nat × Atom) × Nat → Nat))
  apply List.filter_congr
  intro item _
  exact Bool.and_comm _ _

theorem selected_ranks {n : Nat} (hash : Shape → Fin n) (es : Entries) (q : Atom) (d : Nat)
    (rank : Nat → Nat) (unique : (es.map Prod.fst).Nodup)
    (checked : checkRanks es (proposals hash es q d) rank = true) :
    (proposals hash es q d).map (fun e => rank e.1) =
      HEIndexedEmissionVisit.required (IndexedEquationFrontier.compile hash (space es)) q d := by
  rw [scan_positions]
  let keep_ (e : Nat × Atom) := wanted hash (queryKey hash q d) e.2
  let selected := es.zipIdx.filter (keep_ ∘ Prod.fst)
  have stated : selected.map Prod.fst = proposals hash es q d := by
    unfold selected proposals
    rw [← List.filter_map,List.zipIdx_map_fst]
  rw [← stated,List.map_map]
  apply List.map_congr_left
  intro candidate inside
  obtain ⟨⟨slot,raw⟩,i⟩ := candidate
  have original : es[i]? = some (slot,raw) := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp inside).1
  have included : (slot,raw) ∈ proposals hash es q d := by
    rw [← stated]
    exact List.mem_map_of_mem (f:=Prod.fst) inside
  have claimed : es[rank slot]? = some (slot,raw) := of_decide_eq_true (List.all_eq_true.mp checked _ included)
  have atI : (es.map Prod.fst)[i]? = some slot := by rw [List.getElem?_map,original]; rfl
  have atRank : (es.map Prod.fst)[rank slot]? = some slot := by rw [List.getElem?_map,claimed]; rfl
  exact (unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atI).1 (atI.trans atRank.symm)).symm

/-- This is the exhaustion path only. A stop uses its own original
prefix receipt. Missing coverage or a bad rank declines the comparison,
rather than inventing a miss or completing the unvisited suffix. -/
def close {n : Nat} (s : Store Atom) (idx : Index (Bucket n)) (r : Reader)
    (hash : Shape → Fin n) (c : Call) (visible : List String) (seed d : Nat)
    (rank : Nat → Nat) (visits : List Nat) : Status Offer :=
  let es := entries s r
  match HEStampedEquationPostings.query s idx r (queryKey hash c.original.erase d) with
  | none => .unchecked
  | some selected =>
    if checkRanks es selected rank then
      HEIndexedEmissionVisit.closeAtRanks (selected.map (fun e => rank e.1)) es c visible seed d visits
    else .unchecked

theorem close_exact {n : Nat} (s : Store Atom) (idx : Index (Bucket n)) (r : Reader)
    (hash : Shape → Fin n) (valid : Valid (encode hash s) idx) (covered : r.ceiling ≤ idx.coverage)
    (c : Call) (visible : List String) (seed d : Nat) (rank : Nat → Nat) (visits : List Nat)
    (checked : checkRanks (entries s r) (proposals hash (entries s r) c.original.erase d) rank = true) :
    close s idx r hash c visible seed d rank visits =
      assess (entries s r).length (HEIndexedEmissionVisit.matcher (entries s r) c visible seed d)
        (HEIndexedEmissionVisit.excludes hash (entries s r) c.original.erase d) visits .exhausted := by
  have selected : HEStampedEquationPostings.query s idx r (queryKey hash c.original.erase d) =
      some (proposals hash (entries s r) c.original.erase d) := by
    rw [HEStampedEquationPostings.query_exact hash s idx valid,ite_eq_left covered]
    rfl
  simp only [close,selected,checked,ite_true]
  rw [selected_ranks hash _ _ _ rank (distinct_slots s r) checked]
  exact HEIndexedEmissionVisit.close_exact hash (entries s r) c visible seed d visits

theorem close_reference {n : Nat} (s : Store Atom) (idx : Index (Bucket n)) (r : Reader)
    (hash : Shape → Fin n) (valid : Valid (encode hash s) idx) (covered : r.ceiling ≤ idx.coverage)
    (c : Call) (visible : List String) (seed d : Nat) (visits : List Nat) :
    let es := entries s r
    close s idx r hash c visible seed d (ord es) visits =
      assess es.length (HEIndexedEmissionVisit.matcher es c visible seed d)
        (HEIndexedEmissionVisit.excludes hash es c.original.erase d) visits .exhausted := by
  apply close_exact s idx r hash valid covered
  apply List.all_eq_true.mpr
  intro e mem
  exact decide_eq_true (ord_resolves _ (distinct_slots s r) (List.mem_filter.mp mem).1)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationCoverage
