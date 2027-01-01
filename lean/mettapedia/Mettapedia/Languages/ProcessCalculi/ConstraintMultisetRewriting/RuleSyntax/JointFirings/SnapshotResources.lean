module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SnapshotGuards
public import Mettapedia.Machines.Cursor.JointComponents
public import Mathlib.Data.List.Nodup

/-!
# The conflict graph at one cut

Vertices are occurrences of solutions. They may include the choice
of an occurrence inside a selected bag. A vertex is kept only after
its own guards and products have succeeded. Each retained vertex has
its own opening and each made occurrence has a separate identity.

Only overlap of a take with another take or explicit read gives an
edge. A test of absence, count or collection is a query on the cut,
not a reservation of the rows it sees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut

open OneFrame (Terms frames ext)
open MeTTaCalculus.OccurrenceCommits (Enabled rel_of_mem_of_pairwise)
open Mettapedia.Machines.Cursor.JointChoices (Plan)

universe u v w z a b

section Physical

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,a} Hom} {P : Program Tm} {frame : Obj}
    {x : E.Ext frame} {I : Type b} (matchAt : I → Member O E P x)
    {store : Finset O}

def takes (i : I) := (matchAt i).selection.taken
def reads (i : I) := (matchAt i).selection.read

def plan : Plan I where
  fits i j := i ≠ j ∧ (takes matchAt i).Disjoint (takes matchAt j) ∧
    (takes matchAt i).Disjoint (reads matchAt j) ∧
    (takes matchAt j).Disjoint (reads matchAt i)
  swap h := ⟨Ne.symm h.1,h.2.1.symm,h.2.2.2,h.2.2.1⟩
  once _ h := h.1 rfl

variable [DecidableEq O] [DecidableEq I] {ids : List I}

theorem feasible (taken : (Bag.mk x (ids.map matchAt)).selection.taken.Nodup)
    (enabled : Enabled (fun _ : O => ()) store
      ((Bag.mk x (ids.map matchAt)).selection.commit (T := Unit))) :
    (plan matchAt).Feasible ids.toFinset := by
  intro i hi j hj ne
  have separate (i : I) (hi : i ∈ ids) (j : I) (hj : j ∈ ids) :
      (takes matchAt i).Disjoint (reads matchAt j) := by
    intro o took read
    exact Finset.disjoint_left.mp enabled.apart
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hi,took⟩))
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hj,read⟩))
  have raw : ((ids.map matchAt).flatMap fun m => m.selection.taken).Nodup := taken
  have pairs := (List.nodup_flatMap.mp raw).2
  rw [List.pairwise_map] at pairs
  have left := List.mem_toFinset.mp hi
  have right := List.mem_toFinset.mp hj
  exact ⟨ne,rel_of_mem_of_pairwise (fun h => List.Disjoint.symm h) pairs left right ne,
    separate i left j right,separate j right i left⟩

theorem available (unique : ids.Nodup)
    (one : ∀ i ∈ ids, (matchAt i).selection.taken.Nodup ∧
      Enabled (fun _ : O => ()) store ((matchAt i).selection.commit (T := Unit)))
    (ok : (plan matchAt).Feasible ids.toFinset) :
    (Bag.mk x (ids.map matchAt)).selection.taken.Nodup ∧
    Enabled (fun _ : O => ()) store
      ((Bag.mk x (ids.map matchAt)).selection.commit (T := Unit)) := by
  constructor
  · change ((ids.map matchAt).flatMap fun m => m.selection.taken).Nodup
    rw [List.nodup_flatMap,List.pairwise_map]
    constructor
    · intro m inside
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inside
      exact (one i hi).1
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
      have diff : ids[i] ≠ ids[j] := List.pairwise_iff_getElem.mp unique i j hi hj lt
      exact (ok _ (List.mem_toFinset.mpr (List.getElem_mem hi))
        _ (List.mem_toFinset.mpr (List.getElem_mem hj)) diff).2.1
  · refine ⟨?_,?_,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,?_⟩
    · intro o picked
      obtain ⟨m,mem,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp picked)
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      exact (one i hi).2.taken_subset (List.mem_toFinset.mpr hit)
    · intro o picked
      obtain ⟨m,mem,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp picked)
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      exact (one i hi).2.kept_subset (List.mem_toFinset.mpr hit)
    · intro o t r
      obtain ⟨m,mem,took⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp t)
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      obtain ⟨m,mem,read⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp r)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      by_cases same : i = j
      · subst j
        exact Finset.disjoint_left.mp (one i hi).2.apart (List.mem_toFinset.mpr took)
          (List.mem_toFinset.mpr read)
      · exact (ok _ (List.mem_toFinset.mpr hi) _ (List.mem_toFinset.mpr hj) same).2.2.1 took read
    · intro o made present
      obtain ⟨m,mem,hit⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp made)
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      exact Finset.disjoint_left.mp (one i hi).2.fresh (List.mem_toFinset.mpr hit) present
    · intro q selected
      simp [Selection.commit] at selected

end Physical

variable {T : Type u} {S : Type v} {O : Type w} {I : Type z}
    {A : SubstitutionAction T S} {P : Program (Terms T)}
    {s : State (Terms T) O} (matchAt : I → OneMember A O P)
    [DecidableEq O] [DecidableEq I] {ids : List I}

theorem admitted_iff
    (fixed : ∀ t, s.Mentions t → ∀ σ : S, A.E (A.apply σ t) t)
    (live : ids ≠ []) (unique : ids.Nodup)
    (fresh : (bagOf A (ids.map matchAt)).Fresh (frames A) s)
    (made : (bagOf A (ids.map matchAt)).selection.made.Nodup) :
    (bagOf A (ids.map matchAt)).Admits (frames A) s ↔
      (∀ i ∈ ids, (matchAt i).firing.Admits (frames A) s) ∧
      (plan matchAt).Feasible ids.toFinset := by
  rw [snapshot_iff_members A fixed (by simpa)]
  constructor
  · rintro ⟨_,taken,_,enabled,localRows⟩
    exact ⟨fun i hi => localRows _ (List.mem_map_of_mem hi),feasible matchAt taken enabled⟩
  · rintro ⟨localRows,fit⟩
    obtain ⟨taken,enabled⟩ := available matchAt unique (store := s.present)
      (fun i hi => ⟨(localRows i hi).1.2.1,(localRows i hi).2.1⟩) fit
    refine ⟨fresh,taken,made,enabled,?_⟩
    intro m inside
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inside
    exact localRows _ hi

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Cut
