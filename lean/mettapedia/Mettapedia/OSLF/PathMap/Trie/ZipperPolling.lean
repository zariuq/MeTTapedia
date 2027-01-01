module

public import Mettapedia.OSLF.PathMap.Trie.CursorProtocol
public import Mettapedia.Machines.Cursor.PollingBounds

/-!
# Pulling a depth-first traversal from a finite PathMap focus

A Huet zipper remembers enough to reconstruct the parent when going
up. An iterator needs only the bytes of the path and the right siblings
it has not visited. Keep one frame per descent and retain the sibling
list by its tail. A poll examines one node, crosses one return edge,
or reports exhaustion. No call to entries, flattening or sorting occurs
in the transition. A key is built only at a stored value.

This enumerates stored (path,value) entries once in trie order. Repeated
payloads at different keys survive. A key representing a bucket with
several occurrences needs a separate expansion. Visiting one key once
does not reconstruct an arbitrary bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.Trie.ZipperPolling

open Mettapedia.Machines.Cursor.Polling

abbrev Path := List UInt8
abbrev Entry (V : Type) := Path × V
abbrev Children (V : Type) := List (UInt8 × FTrie V)
abbrev Trail (V : Type) := List (UInt8 × Children V)

inductive State (V : Type) where
  | enter (focus : FTrie V) (path : Trail V)
  | leave (path : Trail V)

variable {V : Type}

def start (tree : FTrie V) : State V := .enter tree []

def path (trail : Trail V) : Path := (trail.map Prod.fst).reverse

def below (trail : Trail V) : Children V → State V
  | [] => .leave trail
  | (key,t)::siblings => .enter t ((key,siblings)::trail)

def pull : Pull (State V) (Entry V)
  | .enter .empty trail => (.progress,.leave trail)
  | .enter (.node none cs) trail => (.progress,below trail cs)
  | .enter (.node (some v) cs) trail => (.item (path trail,v),below trail cs)
  | .leave [] => (.exhausted,.leave [])
  | .leave ((_,siblings)::trail) => (.progress,below trail siblings)

/-- Denotation of a suspended traversal. It completes the current focus
and then the unvisited siblings from the innermost parent outwards. -/
def remaining : Trail V → List (Entry V) → List (Entry V)
  | [],xs => xs
  | (b,rest)::trail,xs =>
      remaining trail (xs.map (fun v => (b::v.1,v.2)) ++ FTrie.entriesChildren rest)

def visible : State V → List (Entry V)
  | .enter tree trail => remaining trail tree.entries
  | .leave trail => remaining trail []

@[simp] theorem start_visible (tree : FTrie V) : visible (start tree) = tree.entries := rfl

theorem after_children (trail : Trail V) (cs : Children V) :
    visible (below trail cs) = remaining trail (FTrie.entriesChildren cs) := by
  cases cs with
  | nil => rfl
  | cons p cs => cases p; rfl

theorem prepend (trail : Trail V) (p : Path) (v : V) (xs : List (Entry V)) :
    remaining trail ((p,v)::xs) = (path trail ++ p,v) :: remaining trail xs := by
  induction trail generalizing p xs with
  | nil => rfl
  | cons h trail ih =>
    obtain ⟨byte,rest⟩ := h
    simp only [remaining,List.map_cons,List.cons_append,ih]
    simp [path]

theorem sound : Sound (pull (V := V)) visible := by
  constructor
  · intro s t h
    rcases s with ⟨_|⟨_|v,cs⟩,trail⟩ | (_|⟨⟨b,rest⟩,trail⟩)
    · cases h; rfl
    · cases h; exact (after_children ..).symm
    · cases h
    · cases h
    · cases h; exact (after_children ..).symm
  · intro s t a h
    rcases s with ⟨_|⟨_|v,cs⟩,trail⟩ | (_|⟨⟨b,rest⟩,trail⟩)
    · cases h
    · cases h
    · cases h
      rw [visible,FTrie.entries,List.singleton_append,prepend,List.append_nil,after_children]
    · cases h
    · cases h
  · intro s t h
    rcases s with ⟨_|⟨_|v,cs⟩,trail⟩ | (_|⟨⟨b,rest⟩,trail⟩) <;> cases h
    rfl

mutual
  /-- Count structural nodes, including empty child tries. -/
  def nodes : FTrie V → Nat
    | .empty => 1
    | .node _ cs => 1 + forest cs
  def forest : Children V → Nat
    | [] => 0
    | (_,t)::ts => nodes t + forest ts
end

def debt : Trail V → Nat
  | [] => 1
  | (_,rest)::trail => 1 + 2 * forest rest + debt trail

def cost : State V → Nat
  | .enter t trail => (2 * nodes t - 1) + debt trail
  | .leave trail => debt trail

@[simp] theorem nodes_pos (t : FTrie V) : 0 < nodes t := by
  cases t <;> simp [nodes]

theorem debt_pos (trail : Trail V) : 0 < debt trail := by
  cases trail with
  | nil => exact Nat.zero_lt_one
  | cons h tl => cases h; rw [debt]; omega

theorem cost_pos (s : State V) : 0 < cost s := by
  cases s with
  | enter t trail => have := debt_pos trail; rw [cost]; omega
  | leave trail => exact debt_pos _

theorem below_cost (trail : Trail V) (cs : Children V) :
    cost (below trail cs) = 2 * forest cs + debt trail := by
  cases cs with
  | nil => simp [below,cost,forest]
  | cons h ts =>
    obtain ⟨b,t⟩ := h
    rw [below,cost,debt,forest]
    have := nodes_pos t
    omega

/-- Each unfinished administrative step and each item costs exactly
one poll. The additional byte work for presenting keys is separate. -/
theorem transition (s : State V) :
    match pull s with
    | (.progress,t) | (.item _,t) => cost s = cost t + 1
    | (.exhausted,t) => cost s = 1 ∧ t = .leave []
    | (.failed _,_) => False := by
  rcases s with ⟨_|⟨_|v,cs⟩,trail⟩ | (_|⟨⟨b,rest⟩,trail⟩)
  · simp [pull,cost,nodes,Nat.add_comm]
  · simp only [pull,below_cost]
    rw [cost,nodes]
    omega
  · simp only [pull,below_cost]
    rw [cost,nodes]
    omega
  · exact ⟨rfl,rfl⟩
  · simp only [pull,below_cost]
    rw [cost,debt]
    omega

theorem live : Live (pull (V := V)) visible cost 0 where
  toSound := sound
  pay := by
    intro s t e
    have h := transition s
    rw [e] at h
    change cost s = cost t + 1 at h
    omega
  release := by
    intro s t a e
    have h := transition s
    rw [e] at h
    change cost s = cost t + 1 at h
    omega
  reliable := by
    intro s t r e
    have h := transition s
    rw [e] at h
    exact h

theorem exact_polls {s t : State V} {n : Nat} {xs : List (Entry V)}
    (h : Reads pull .all s n xs .exhausted t) : n = cost s ∧ t = .leave [] := by
  generalize first : Demand.all = d at h
  generalize why : Stop.exhausted = status at h
  induction h with
  | @empty _ s t e =>
    have step := transition s
    rw [e] at step
    exact ⟨step.1.symm,step.2⟩
  | fault | first => cases why
  | @progress _ s t u n _ _ e _ ih | @item s t u n _ _ _ e _ ih =>
    have step := transition s
    rw [e] at step
    change cost s = cost t + 1 at step
    obtain ⟨eq,rfl⟩ := ih first why
    exact ⟨by omega,rfl⟩

theorem drain (tree : FTrie V) :
    Reads pull .all (start tree) (2 * nodes tree) tree.entries .exhausted (.leave []) := by
  obtain ⟨n,t,h,_⟩ := live.drain (start tree)
  obtain ⟨e,rfl⟩ := exact_polls h
  have pos := nodes_pos tree
  simp only [start,cost,debt] at e
  have eq : n = 2 * nodes tree := by omega
  rw [← eq]
  exact h

end Mettapedia.OSLF.PathMap.Trie.ZipperPolling
