module

public import Mettapedia.Machines.RetainedImageCost

/-!
# How many comparison pairs must remain live?

Fix the order in which children are visited. The ideal request sequence
expands a comparison at its first occurrence and skips later occurrences.
At a cut, retain the charged keys occurring on both sides. A leaf may
be uncharged when only visits matter, as reopening it adds no requests.
The lower bound counts resident pair identities, independently of table
placement, and allows any replacement policy. It applies to exact keys.
A semantic key that identifies different pairs poses a different problem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {V T L State K : Type}

namespace History

def Exact (h : History V State) :=
  ∀ a b, (a, b) ∈ h.hits → a = b

/-- Count distinct stored keys. Allow a larger implementation to keep
unused bookkeeping or several copies of one key. -/
def Capacity (h : History V State) (cap : Nat) :=
  ∀ s, ∃ table : Finset (V × V), table.card ≤ cap ∧ ∀ p ∈ h.entries s, p ∈ table

end History

namespace Reuse

variable [DecidableEq K]

variable (charge : K → Bool)

def live (past : Finset K) (future : List K) := (past ∩ future.toFinset).filter (fun k => charge k)

@[simp] theorem mem_live {p : K} {past : Finset K} {future : List K} :
    p ∈ live charge past future ↔ (p ∈ past ∧ p ∈ future) ∧ charge p := by
  simp [live]

/-- At each visit charge the entries live just before that visit. -/
def width (past : Finset K) : List K → Nat
  | [] => 0
  | p :: rest => max (live charge past (p :: rest)).card (width (insert p past) rest)

/-- Every cut participates, including the cut before the first request. -/
theorem width_le {past : Finset K} {future : List K} {cap : Nat} :
    width charge past future ≤ cap ↔
      ∀ left right, future = left ++ right → (live charge (past ∪ left.toFinset) right).card ≤ cap := by
  induction future generalizing past with
  | nil =>
    simp [width,live]
  | cons p rest ih =>
    rw [width,max_le_iff,ih]
    constructor
    · rintro ⟨start,more⟩ left right eq
      cases left with
      | nil =>
        cases eq
        simpa using start
      | cons q left =>
        obtain ⟨rfl,joined⟩ := List.cons.inj eq
        simpa [Finset.insert_union,Finset.union_insert] using more left right joined
    · intro bound
      constructor
      · simpa using bound [] (p :: rest) rfl
      · intro left right eq
        simpa [Finset.insert_union,Finset.union_insert] using
          bound (p :: left) right (by simp [eq])

end Reuse

namespace Machine
open Reuse
variable (M : Machine T V L)

/-- Every nonterminal expansion incurs a positive charge. A skipped
leaf contributes no new comparisons, even if expanded again. -/
def FreeLeaves (charge : V × V → Bool) :=
  ∀ p : V × V, charge p = false → ∀ children, M.expand p.1 p.2 = some children → children = []

variable [DecidableEq V]

/-- Requests include the hits. Only the first occurrence of a key
contributes children to the request sequence. -/
inductive Requests : Finset (V × V) → List (V × V) → List (V × V) → Prop
  | empty (past) : Requests past [] []
  | hit {past p work rest} : p ∈ past → Requests past work rest →
      Requests past (p :: work) (p :: rest)
  | first {past p work rest children} : p ∉ past → M.expand p.1 p.2 = some children →
      Requests (insert p past) (children ++ work) rest → Requests past (p :: work) (p :: rest)

namespace Requests
variable {M} {past : Finset (V × V)} {work requests following : List (V × V)}

theorem unique (plan : M.Requests past work requests)
    (other : M.Requests past work following) : requests = following := by
  induction plan generalizing following with
  | empty => cases other; rfl
  | hit yes _ ih =>
    cases other with
    | hit _ rest => exact congrArg (_ :: ·) (ih rest)
    | first no => exact (no yes).elim
  | first no step _ ih =>
    cases other with
    | hit yes => exact (no yes).elim
    | first _ alt rest =>
      obtain rfl := Option.some.inj (step.symm.trans alt)
      exact congrArg (_ :: ·) (ih rest)

theorem exists_plan (valid : M.Matches work) (seen : Finset (V × V)) :
    ∃ qs, M.Requests seen work qs := by
  induction work using WellFounded.induction (measure M.cost).wf generalizing seen with
  | h work ih =>
    cases work with
    | nil => exact ⟨_, .empty _⟩
    | cons p rest =>
      obtain ⟨head,tail⟩ := M.cons.mp valid
      by_cases yes : p ∈ seen
      · have decrease : M.cost rest < M.cost (p :: rest) := by
          rw [cost_cons]
          have := M.positive p.1
          omega
        obtain ⟨_,next⟩ := ih rest decrease tail seen
        exact ⟨_,.hit yes next⟩
      obtain ⟨children, step⟩ := M.expand_complete head
      obtain ⟨ok, smaller⟩ := M.expand_valid step
      have decrease : M.cost (children ++ rest) < M.cost (p :: rest) := by
        rw [cost_append,cost_cons]
        exact Nat.add_lt_add_right smaller _
      obtain ⟨_,next⟩ := ih _ decrease (M.append.mpr ⟨ok.mpr head, tail⟩) (insert p seen)
      exact ⟨_,.first yes step next⟩

end Requests
end Machine
end Mettapedia.Machines.ImageAgreement
