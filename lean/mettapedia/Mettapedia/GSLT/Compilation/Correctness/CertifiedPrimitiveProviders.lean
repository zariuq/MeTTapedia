module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveImages

/-!
# Ordered providers with primitive provenance

One checked annotation per inference receipt preserves the complete
ordered provider. Asking for all annotations can multiply rows. It
preserves the set of supported tuples, with a record of the primitive
choices and original submission position on every row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax
open Paths (Mode)

abbrev Key (m : Mode) := Answer × Record m
abbrev Row (m : Mode) := Key m × Nat

def erase {m : Mode} (x : Row m) : Inference.Row :=
  ⟨x.1.1,x.2,x.1.2.receipt⟩

namespace Catalog

variable (a : Catalog)

def rows (ps : List (Record a.mode)) : List (Row a.mode) :=
  ps.zipIdx.filterMap fun v => (a.issue v.1).map (fun b => ((b,v.1),v.2))

def provider (ps : List (Record a.mode)) : Engine.RelationEnv where
  tuples name _ := ((a.rows ps).filter (fun x => x.1.1.head == name)).map fun x => x.1.1.tuple

def all (ps : List Receipt) := ps.flatMap a.expand

theorem rows_iff {ps : List (Record a.mode)} (x : Row a.mode) :
    x ∈ a.rows ps ↔ ps[x.2]? = some x.1.2 ∧ a.issue x.1.2 = some x.1.1 := by
  obtain ⟨⟨b,p⟩,i⟩ := x
  simp [rows,List.mem_filterMap,Option.map_eq_some_iff,List.mem_zipIdx_iff_getElem?]

theorem supplies {ps : List (Record a.mode)} {name : String} {args tuple : List Pattern} :
    tuple ∈ (a.provider ps).tuples name args ↔
      ∃ p ∈ ps, a.issue p = some ⟨name,tuple⟩ := by
  constructor
  · intro h
    obtain ⟨⟨⟨⟨head,ts⟩,p⟩,i⟩,hit,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hit
    obtain ⟨seen,checked⟩ := (a.rows_iff _).mp mem
    have same : head = name := beq_iff_eq.mp eq
    subst name
    exact ⟨p,List.mem_of_getElem? seen,checked⟩
  · rintro ⟨p,h,yes⟩
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp h
    exact List.mem_map.mpr ⟨((⟨name,tuple⟩,p),i),List.mem_filter.mpr
      ⟨(a.rows_iff _).mpr ⟨atIndex,yes⟩,beq_self_eq_true _⟩,rfl⟩

theorem all_iff {ps : List Receipt} {r : Record a.mode} :
    r ∈ a.all ps ↔ r.receipt ∈ ps ∧ (a.issue r).isSome := by
  constructor
  · intro h
    obtain ⟨p,mem,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨rfl,ok⟩ := (a.expand_iff ..).mp hit
    exact ⟨mem,ok⟩
  · rintro ⟨mem,ok⟩
    exact List.mem_flatMap.mpr ⟨_,mem,(a.expand_iff ..).mpr ⟨rfl,ok⟩⟩

theorem all_supplies (ps : List Receipt) (name : String) (args tuple : List Pattern) :
    tuple ∈ (a.provider (a.all ps)).tuples name args ↔
      tuple ∈ (a.family.provider ps).tuples name args := by
  rw [a.supplies,Family.supplies]
  constructor
  · rintro ⟨r,mem,hit⟩
    exact ⟨r.receipt,(a.all_iff.mp mem).1,((a.issue_iff ..).mp hit).2⟩
  · rintro ⟨p,mem,hit⟩
    obtain ⟨xs,read⟩ := (a.issued ..).mp hit
    exact ⟨⟨p,xs⟩,a.all_iff.mpr ⟨mem,Option.isSome_of_eq_some read⟩,read⟩

def Active (ps : List (Record a.mode)) : Prop := ∀ p ∈ ps, (a.issue p).isSome

theorem erasure {ps : List (Record a.mode)} (ok : a.Active ps) :
    (a.rows ps).map erase = a.family.rows (ps.map Record.receipt) := by
  rw [rows,List.map_filterMap,Family.rows,List.zipIdx_map,List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨p,i⟩ mem
  obtain ⟨b,seen⟩ := Option.isSome_iff_exists.mp (ok p (List.fst_mem_of_mem_zipIdx mem))
  have read := ((a.issue_iff ..).mp seen).2
  simp only [seen,read,Option.map_some,Function.comp_apply,Prod.map]
  rfl

theorem erase_provider {ps : List (Record a.mode)} (ok : a.Active ps) :
    a.provider ps = a.family.provider (ps.map Record.receipt) := by
  unfold provider Family.provider Family.table
  simp only [← a.erasure ok,List.filter_map,List.map_map]
  rfl

theorem lift {ps : List Receipt} (ok : ∀ p ∈ ps, (a.family.check p).isSome) :
    ∃ qs, a.Active qs ∧ qs.map Record.receipt = ps ∧ a.provider qs = a.family.provider ps := by
  induction ps with
  | nil => exact ⟨[],by simp [Active],rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨r,mem⟩ := (a.no_loss p).mpr (ok p List.mem_cons_self)
    obtain ⟨rfl,read⟩ := (a.expand_iff ..).mp mem
    obtain ⟨qs,active,rfl,_⟩ := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    have valid : a.Active (r :: qs) := List.forall_mem_cons.mpr ⟨read,active⟩
    exact ⟨r :: qs,valid,rfl,a.erase_provider valid⟩

end Catalog

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
