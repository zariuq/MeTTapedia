module

public import Mettapedia.Machines.BindingRepresentativePacked
public import Mathlib.Data.Finset.Sort

/-!
# Assembling a parent from independently packed fields

Each operand carries its own local scope and a canonical pair. The
parent support is the sorted union after removing the binder prefixes.
Renaming the dense child bodies along their edges then constructs the
dense parent directly. No original child tree is needed by assembly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns
open SharedTerms (freeAt fieldsFreeAt)
open Mettapedia.Machines.Places

variable {H : Type}

namespace Packed

abbrev Rows (H : Type) := List (Nat × Packed H)

def contributes (d : Nat) (x : Nat × Packed H) :=
  (x.2.live.filter (fun k => d+x.1 ≤ k)).map (fun k => k-(d+x.1))

def merge (d : Nat) (rows : Rows H) :=
  (rows.flatMap (contributes d)).toFinset.sort

def link (xs : List Nat) (d : Nat) : Rows H → Fields H
  | [] => .nil
  | (n,p) :: rest => .cons n (Term.renameMany (edge xs p.live (d+n)) p.body) (link xs d rest)

def assemble (d : Nat) (h : H) (rows : Rows H) : Packed H :=
  let names := merge d rows
  ⟨names,.node h (link names d rows)⟩

def children (fs : Fields H) : Rows H :=
  (Images.fields fs).map (fun (n,t) => (n,pack 0 t))

def decodeRows : Rows H → Fields H
  | [] => .nil
  | (n,p) :: rest => .cons n (decode 0 p) (decodeRows rest)

def Valid (rows : Rows H) : Prop := ∀ row ∈ rows, Canonical 0 row.2

variable {xs : List Nat} {d n i : Nat} {h : H} {p : Packed H} {rows : Rows H} {fs : Fields H}

theorem mem_contributes : i ∈ contributes d (n,p) ↔ i+d+n ∈ p.live := by
  simp only [contributes,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨k,⟨used,ge⟩,atSlot⟩
    rwa [show i+d+n = k by omega]
  · exact fun hit => ⟨i+d+n,⟨hit,by omega⟩,by omega⟩

theorem mem_merge : i ∈ merge d rows ↔
    ∃ n p, (n,p) ∈ rows ∧ i+d+n ∈ p.live := by
  simp only [merge,Finset.mem_sort,List.mem_toFinset,List.mem_flatMap,Prod.exists,
    mem_contributes]

theorem covered (hit : (n,p) ∈ rows) : Covers (merge d rows) (d+n) p.live := by
  intro i used outer
  exact mem_merge.mpr ⟨n,p,hit,by rwa [show i-(d+n)+d+n = i by omega]⟩

theorem merged (h : H) (d : Nat) (fs : Fields H) :
    Exact d (.node h fs) (merge d (children fs)) := by
  refine ⟨(Finset.sortedLT_sort _).pairwise,fun i => ?_⟩
  rw [mem_merge,SharedTerms.freeAt_node,used_in_fields]
  constructor
  · rintro ⟨n,p,member,used⟩
    obtain ⟨⟨k,t⟩,hit,equation⟩ := List.mem_map.mp member
    cases equation
    exact ⟨n,t,hit,by simpa only [Nat.add_zero] using ((exact_at 0 t).2 _).mp used⟩
  · rintro ⟨k,t,hit,used⟩
    exact ⟨k,pack 0 t,List.mem_map.mpr ⟨(k,t),hit,rfl⟩,
      ((exact_at 0 t).2 _).mpr (by simpa only [Nat.add_zero])⟩

theorem linked (xs : List Nat) (d : Nat) (fs : Fields H) :
    link xs d (children fs) = compressFields xs d fs := by
  have mapped : ∀ rows : Rows H, Images.fields (link xs d rows) =
      rows.map fun (n,p) => (n,Term.renameMany (edge xs p.live (d+n)) p.body) := by
    intro rows
    induction rows with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨n,p⟩ := x
      rw [link,Images.fields,List.map_cons,ih]
  apply Images.fields_injective
  rw [mapped,fields]
  simp only [children,List.map_map,Function.comp_def,pack,support_zero]

theorem assemble_children (d : Nat) (h : H) (fs : Fields H) :
    assemble d h (children fs) = pack d (.node h fs) := by
  rw [assemble,pack,← exact_iff.mp (merged h d fs),linked,at_node]

theorem children_valid (fs : Fields H) : Valid (children fs) := by
  intro row hit
  obtain ⟨⟨_,t⟩,_,rfl⟩ := List.mem_map.mp hit
  exact canonical 0 t

theorem Valid.children_decode (good : Valid rows) :
    children (decodeRows rows) = rows := by
  induction rows with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨n,p⟩ := x
    have first : Canonical 0 p := good _ List.mem_cons_self
    have later : Valid rest := fun row hit => good _ (.tail _ hit)
    rw [children,decodeRows,Images.fields,List.map_cons]
    change (n,pack 0 (decode 0 p)) :: children (decodeRows rest) = _
    rw [first.repack,ih later]

/-- This direction takes only the stored rows as premises, with
no witness supplying uncompressed subtrees. -/
theorem Valid.assemble_eq (good : Valid rows) (d : Nat) (h : H) :
    assemble d h rows = pack d (.node h (decodeRows rows)) := by
  rw [← assemble_children,good.children_decode]

theorem Valid.canonical (good : Valid rows) (d : Nat) (h : H) :
    Canonical d (assemble d h rows) := by
  rw [good.assemble_eq]
  exact Packed.canonical _ _

theorem Valid.read (good : Valid rows) (d : Nat) (h : H) (σ : Nat → Term H) :
    image d (assemble d h rows) σ = Representative.read d σ (.node h (decodeRows rows)) := by
  rw [good.assemble_eq,read_packed]

end Packed
end Mettapedia.Machines.Delayed.BindingTrees.Representative
