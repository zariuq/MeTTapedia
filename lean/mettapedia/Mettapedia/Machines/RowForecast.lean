module

public import Mettapedia.Machines.RowBatches
public import Mettapedia.Machines.DecimalMentions

/-!
# Numbered source rows backed by a bounded last-mention scan

Explicit references appear in the suffix as decimal runs. Implicit
uses, such as a future projection reading the stored type of its
constructor, require a retained root. Integer fields that are not
references may cause extra retention. They cannot establish a binding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DecimalMentions

theorem suffix {cut i : Nat} (pre : List Run) (r : Run) (post : List Run) (line : Nat)
    (late : cut < finish line pre) (ref : r.names (finish line pre) i) :
    mentions i cut line (pre ++ r :: post) := by
  induction pre generalizing line with
  | nil => exact Or.inl ⟨late,ref⟩
  | cons a rest ih =>
    rw [List.cons_append,mentions]
    exact Or.inr (ih _ late ref)

/-- A reference can be evident from a later digit run or supplied
as an implicit dependency. The row number bound follows from the
cut, which has read at least one source line per existing address. -/
def Protected (pin : Finset Nat) (rs : List Run) (cut i : Nat) :=
  i ∈ pin ∨ ∃ pre r post, rs = pre ++ r :: post ∧ cut < finish 1 pre ∧
    r.digits ≠ [] ∧ r.number = i

/-- Zero is the unknown last use. Retain every untracked address. -/
def forecast (B : Nat) (parts : List (List Symbol)) (pin : Finset Nat)
    (cut pc n : Nat) :=
  (Finset.Ico pc (pc+n)).filter fun i =>
    i ∈ pin ∨ index B parts i = 0 ∨ cut < index B parts i

variable {B cut pc : Nat} {parts : List (List Symbol)} {rs : List Run}
    {pin : Finset Nat}

theorem protect (wide : 9 ≤ B) (fits : finish 1 rs ≤ B)
    (stream : parts.flatten = rs.flatMap Run.symbols)
    {i n : Nat} (through : pc + n ≤ cut) (within : i ∈ Finset.Ico pc (pc+n))
    (safe : Protected pin rs cut i) :
    i ∈ forecast B parts pin cut pc n := by
  refine Finset.mem_filter.mpr ⟨within,?_⟩
  rcases safe with h | ⟨pre,r,post,eq,late,used,num⟩
  · exact Or.inl h
  · refine Or.inr (Or.inr ((exact_index wide fits stream i cut).mpr ?_))
    rw [eq]
    exact suffix pre r post 1 late
      ⟨used,num,lt_trans (lt_of_lt_of_le (Finset.mem_Ico.mp within).2 through) late⟩

end Mettapedia.Machines.DecimalMentions

namespace Mettapedia.Machines.RowRetirement

open Mettapedia.Logic.TierZero.ChronologicalClosure
open DecimalMentions

variable {α V : Type*} {pc cut B : Nat} {xs ys : List α} {p q : α → List Nat}
    {roots pin : Finset Nat} {parts : List (List Symbol)} {rs : List Run}

/-- Only the roots actually required by the client and links from
reachable suffix rows need to be accounted for. A hidden dependency
must be pinned if no future numeral protects it. -/
theorem forecast_safe (ok : Earlier p pc (xs ++ ys)) (estimate : Earlier q pc xs)
    (edges : ∀ a, p a ⊆ q a)
    (wide : 9 ≤ B) (fits : finish 1 rs ≤ B)
    (stream : parts.flatten = rs.flatMap Run.symbols)
    (through : pc + xs.length ≤ cut)
    (requested : ∀ i ∈ Finset.Ico pc (pc + xs.length),
      i ∈ roots → Protected pin rs cut i)
    (referenced : ∀ i ∈ Finset.Ico pc (pc + xs.length),
      ∀ j, Accessible p roots (pc + xs.length) ys j →
      Edge p (pc + xs.length) ys j i → Protected pin rs cut i)
    (store : Nat → Option V) :
    Preserves store p roots pc (xs ++ ys)
      (online p q roots (forecast B parts pin cut pc xs.length) pc xs ys) := by
  apply online_safe ok estimate edges _ store
  intro i within hit
  apply protect wide fits stream through within
  cases (reaches_iff (earlier_append.mp ok).2).mp hit with
  | root h => exact requested _ within h
  | step path e => exact referenced _ within _ path e

end Mettapedia.Machines.RowRetirement
