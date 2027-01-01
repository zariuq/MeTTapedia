module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Make
public import Mettapedia.Machines.ResourceTraceWork

/-!
# Tracing term records from all their holders

The trace worklist uses the record position for identity. Ordered
payload words remain distinct slots even when several of them point
to the same child. The graph edges are a set, used only for finding
which records to copy. Each reached record is expanded once.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Trace

open Mettapedia.Machines.ResourceOwnership (Cell Roots Live live_step live_of_root live_allocated)
open Mettapedia.Machines.ResourceOwnership.TraceWork

variable {K : Type} [DecidableEq K] {h : Records.Heap} {p n : Nat} {w : Word} {x : Payload}

/-- Only a valid expression reference contributes an edge. -/
def target (w : Word) := (index w).toNat

def fields (h : Records.Heap) (p : Nat) := (List.range (h.cells p).toNat).map (field h p)

def record (h : Records.Heap) (p : Nat) : Cell Nat (List Word) :=
  let slots := fields h p
  let pointers := slots.toFinset.filter (fun v => tag v = 3)
  ⟨slots,(pointers.image target) ∩ h.starts,8 * (2 + slots.length)⟩

def graph (h : Records.Heap) : Mettapedia.Machines.ResourceOwnership.Heap Nat (List Word) where
  allocated := h.starts
  lookup i := if i ∈ h.starts then some (record h i) else none
  allocated_iff := by intro i;by_cases hit : i ∈ h.starts <;> simp [hit]
  closed := by
    intro i c read j inRefs
    split at read
    · obtain rfl := Option.some.inj read
      exact (Finset.mem_inter.mp inRefs).2
    · contradiction

/-- Holders may include live parameters, external roots and all the
names kept in waiting stack entries. Their indices are unrestricted. -/
def anchors (roots : Roots K Word) : Roots K Nat :=
  (roots.filter (fun q => tag q.2 = 3)).image fun q => (q.1,target q.2)

def marked (h : Records.Heap) (roots : Roots K Word) :=
  (trace (graph h) (anchors roots)).expanded.toFinset

theorem reached (roots : Roots K Word) :
    p ∈ marked h roots ↔ Live (graph h) (anchors roots) p := by
  rw [marked,List.mem_toFinset,trace_expanded_iff_live]

theorem once (h : Records.Heap) (roots : Roots K Word) :
    let log := (trace (graph h) (anchors roots)).expanded
    log.Nodup ∧ log.length = (marked h roots).card := by
  have one := trace_expanded_nodup (graph h) (anchors roots)
  exact ⟨one,(List.toFinset_card_of_nodup one).symm⟩

def Included (live : Finset Nat) (w : Word) := tag w = 3 → target w ∈ live

theorem allocated (encoded : Holds h w x) : Included h.starts w := by
  intro expr
  cases encoded with
  | atom a => exact ((native a).1 expr).elim
  | foreign slot => rw [foreign_tag] at expr;contradiction
  | tuple row _ => rw [target,ptr_index row.base];exact row.start

theorem root {roots : Roots K Word} (encoded : Holds h w x) {k : K}
    (member : (k,w) ∈ roots) : Included (marked h roots) w := by
  intro expr
  apply (reached roots).mpr
  exact live_of_root _ _ (owner := k)
    (Finset.mem_image.mpr ⟨(k,w),Finset.mem_filter.mpr ⟨member,expr⟩,rfl⟩)
    (allocated encoded expr)

theorem marked_in (roots : Roots K Word) : marked h roots ⊆ h.starts :=
  fun _ mem => live_allocated _ _ ((reached roots).mp mem)

theorem next {roots : Roots K Word} (row : Row h p n) (active : p ∈ marked h roots)
    (i : Fin n) (encoded : Holds h (field h p i.val) x) :
    Included (marked h roots) (field h p i.val) := by
  intro expr
  apply (reached roots).mpr
  have found : (graph h).lookup p = some (record h p) := by simp [graph,row.start]
  refine live_step _ _ ((reached roots).mp active) found (Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨field h p i.val,Finset.mem_filter.mpr ⟨?_,expr⟩,rfl⟩,
      allocated encoded expr⟩)
  rw [List.mem_toFinset,fields,row.size]
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

end Trace

end Mettapedia.Machines.TIsa.EquationCompiler.Records
