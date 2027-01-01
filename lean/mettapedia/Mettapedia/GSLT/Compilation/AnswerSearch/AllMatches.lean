module

public import Mettapedia.GSLT.Compilation.AnswerSearch.EndScope
public import Mathlib.Data.List.FinRange

/-!
# All matches of one clause in a private job

A job can have several matches even though it has one owner. A
consuming choice at that point would discard the other matches.
The enumeration phase instead consists of independent readers of
the same job at one cut. Each makes a separate row. Another reader
seals the job at that same cut. The next cut projects the sealed rows
and removes them. No read can be retried after sealing.

An index stands for an occurrence of a complete, jointly instantiated
match. Its payload can contain a higher-order continuation. The two
rounds below use snapshot guards. They must not be interleaved as
arbitrary individual firings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.AllMatches

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

inductive Slot (I : Type) where
  | request
  | marker
  | row (index : I)
  | output
  deriving DecidableEq

open Slot

variable {I : Type} [DecidableEq I]

def sealed : Slot I → Bool
  | .marker => true
  | _ => false

def hit : Slot I → Bool
  | .row _ => true
  | _ => false

def product : Option I → Slot I
  | none => marker
  | some i => row i

omit [DecidableEq I] in
theorem product_injective : Function.Injective (product (I := I)) := by
  rintro (_|i) (_|j) <;> simp [product]

def read (i : Option I) : Commit (Slot I) (Slot I) :=
  ⟨∅,{request},{product i},[⟨sealed,∅⟩]⟩

def batch (xs : List I) := (none :: xs.map some).map read
def rows (xs : List I) := xs.toFinset.image row
def ready (xs : List I) := insert request (insert marker (rows xs))

omit [DecidableEq I] in
theorem open_read (i : Option I) : Enabled id {request} (read i) where
  taken_subset := Finset.empty_subset _
  kept_subset := Finset.Subset.refl _
  apart := by simp [read]
  fresh := by cases i <;> simp [read,product]
  queries_hold := by
    intro q h
    obtain rfl := List.mem_singleton.mp h
    ext x
    rw [mem_regionOf]
    cases x <;> simp [sealed]

theorem batch_enabled {xs : List I} (distinct : xs.Nodup) :
    EveryEnabled id {request} (batch xs) := by
  rw [everyEnabled_iff,batch,List.pairwise_map]
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact open_read i
  · have all : (none :: xs.map some).Nodup := by
      exact List.nodup_cons.mpr ⟨by simp,distinct.map (fun _ _ h => Option.some.inj h)⟩
    apply all.imp
    intro i j ne
    simp [Clash,read,product_injective.ne ne]
  · intro c hc d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    simp [read]

theorem made (xs : List I) :
    fire {request} (amalgamate (batch xs)) = ready xs := by
  ext slot
  cases slot <;> simp [fire,amalgamate,batch,mem_takenOf,mem_madeOf,read,ready,rows,product]

theorem closed (xs : List I) (i : Option I) :
    ¬Enabled id (ready xs) (read i) := by
  intro enabled
  have empty : regionOf id (ready xs) sealed = ∅ :=
    enabled.queries_hold ⟨sealed,∅⟩ (by simp [read])
  have present : marker ∈ regionOf id (ready xs) sealed :=
    mem_regionOf.mpr ⟨by simp [ready],rfl⟩
  rw [empty] at present
  exact Finset.notMem_empty _ present

def project (xs : List I) : Commit (Slot I) (Slot I) :=
  ⟨{request,marker},∅,{output},[⟨hit,rows xs⟩]⟩

def retire (i : I) : Commit (Slot I) (Slot I) :=
  ⟨{row i},∅,∅,[⟨sealed,{marker}⟩]⟩

def finish (xs : List I) := project xs :: xs.map retire

theorem at_seal (xs : List I) : regionOf id (ready xs) sealed = {marker} := by
  ext s
  rw [mem_regionOf]
  cases s <;> simp [sealed,ready]

theorem all_rows (xs : List I) : regionOf id (ready xs) hit = rows xs := by
  ext s
  rw [mem_regionOf]
  cases s <;> simp [hit,ready,rows]

theorem projection (xs : List I) : Enabled id (ready xs) (project xs) where
  taken_subset := by simp [project,ready,Finset.insert_subset_iff]
  kept_subset := Finset.empty_subset _
  apart := by simp [project]
  fresh := by simp [project,ready,rows]
  queries_hold := by
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact all_rows _

theorem retirement {xs : List I} {i : I} (mem : i ∈ xs) :
    Enabled id (ready xs) (retire i) where
  taken_subset := by simp [retire,ready,rows,mem]
  kept_subset := Finset.empty_subset _
  apart := by simp [retire]
  fresh := by simp [retire]
  queries_hold := by
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact at_seal _

theorem finish_enabled {xs : List I} (distinct : xs.Nodup) :
    EveryEnabled id (ready xs) (finish xs) := by
  have unkept : ∀ c ∈ finish xs, c.kept = ∅ := by
    intro c mem
    rcases List.mem_cons.mp mem with rfl | m
    · rfl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  rw [everyEnabled_iff]
  refine ⟨?_,?_,fun c _ d hd => by rw [unkept _ hd]; simp⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | m
    · exact projection _
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp m
    exact retirement mem
  · rw [finish,List.pairwise_cons,List.pairwise_map]
    constructor
    · intro c member
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
      simp [Clash,project,retire]
    · exact distinct.imp fun {_ _} ne => by simp [Clash,retire,ne]

theorem retired (xs : List I) :
    fire (ready xs) (amalgamate (finish xs)) = {output} := by
  ext slot
  cases slot <;>
    simp [fire,amalgamate,finish,mem_takenOf,mem_madeOf,project,retire,ready,rows]

end Mettapedia.GSLT.Compilation.AnswerSearch.AllMatches
