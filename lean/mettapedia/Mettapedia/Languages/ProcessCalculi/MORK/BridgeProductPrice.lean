module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductSelectionMany
public import Mettapedia.GSLT.Memo.ReuseEconomics

/-!
# Pricing a guarded stitched traversal against two independent cursors

A nonempty leaf of the left factor is reused as the root of a right
traversal. Under the leaf hypothesis the stitched cursor needs exactly
two fewer structural polls per left entry. Both policies produce the
same tuple stream under the selection hypotheses.

An implementation can spend more on inspecting the factor, on decoding,
or on repeated navigation than it saves in polls. The final theorem
prices such extra work and the preparation of a reused view separately.
All costs in that theorem must be in a common unit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Price

open Mettapedia.OSLF.PathMap.Trie FTrie
open Mettapedia.GSLT.Compilation.BottomUp
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse
open ProductCursor (edges Edges graft graftEdges)
open ZipperPolling (forest nodes)

private theorem children (cs suffix : Edges)
    (ih : ∀ c ∈ cs, nodes (graft suffix c.2) =
      nodes c.2 + c.2.entries.length * forest suffix) :
    forest (graftEdges suffix cs) =
      forest cs + (entriesChildren cs).length * forest suffix := by
  induction cs with
  | nil => simp [graftEdges,forest,entriesChildren]
  | cons c cs rest =>
    obtain ⟨byte,t⟩ := c
    have top := ih (byte,t) List.mem_cons_self
    dsimp only at top
    have next := rest (fun c h => ih c (List.mem_cons_of_mem _ h))
    change nodes (graft suffix t) + forest (graftEdges suffix cs) = _
    rw [top,next,forest,entriesChildren,List.length_append,List.length_map,Nat.add_mul]
    omega

theorem size {l : FTrie Unit} (law : Leaves l) (suffix : Edges) :
    nodes (graft suffix l) = nodes l + l.entries.length * forest suffix := by
  induction law with
  | empty => simp [graft,entries]
  | tip => simp [graft,nodes,entries,entriesChildren,forest]
  | @fork h ts _ ih =>
    change 1 + forest (graftEdges suffix (h::ts)) =
      1 + forest (h::ts) + (entriesChildren (h::ts)).length * forest suffix
    rw [children _ _ ih,Nat.add_assoc]

variable {l : FTrie Unit} (r : FTrie Unit)

def via (l r : FTrie Unit) := 2 * nodes (stitched l r)

theorem saved (law : Leaves l) (proper : l.rootVal? = none) :
    ProductPorts.polls l r = via l r + 2 * l.entries.length := by
  have shape : stitched l r = graft (edges r) l := by
    cases law with
    | empty => rfl
    | tip => cases proper
    | fork => rfl
  have bytes : nodes r = 1 + forest (edges r) := by cases r <;> rfl
  rw [ProductPorts.polls,via,shape,size law,bytes]
  ring

/-- Two exhausted clients with the very same order and the matching
charge equations. This is independent of sortedness of the right tree. -/
theorem options (law : Leaves l) (proper : l.rootVal? = none) (sorted : l.Sorted) :
    let out := rows l.entries r.entries
    Reads (ProductPorts.pull r) .all (ProductPorts.root l)
        (via l r + 2 * l.entries.length) out .exhausted (.outer (.leave [])) ∧
    Reads (select (complete l r) ZipperPolling.pull) .all (ZipperPolling.start (stitched l r))
        (via l r) out .exhausted (.leave []) ∧
    ∀ d : Need, Preserves (ProductPorts.direct l r) (selected l r) d := by
  intro out
  have independent := ProductPorts.drain l r
  rw [← ProductPorts.flatten,saved r law proper] at independent
  exact ⟨independent,charged law proper sorted r,all_demands law proper sorted r⟩

/-- Charge a setup once and a per-scan premium for the guarded view.
If the premium exceeds the savings there is no profitable reuse count. -/
theorem wins_iff (law : Leaves l) (proper : l.rootVal? = none)
    (setup premium price repeats : Nat) :
    setup + repeats * (price * via l r + premium) <
      repeats * (price * ProductPorts.polls l r) ↔
      setup < repeats * (price * (2 * l.entries.length) - premium) := by
  rw [saved r law proper,Nat.mul_add price]
  by_cases le : premium ≤ price * (2 * l.entries.length)
  · have cmp := Mettapedia.GSLT.Memo.ReuseEconomics.constant_break_even
      0 setup repeats (price * via l r + price * (2 * l.entries.length))
      (price * via l r + premium) (Nat.add_le_add_left le _)
    simpa only [Nat.zero_add,Nat.add_sub_add_left] using cmp
  · have bad := Nat.mul_le_mul_left repeats (Nat.add_le_add_left (le_of_not_ge le) (price * via l r))
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge le),Nat.mul_zero]
    omega

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission.Price
