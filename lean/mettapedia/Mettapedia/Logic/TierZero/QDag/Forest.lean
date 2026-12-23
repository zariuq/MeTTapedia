module

public import Mettapedia.Logic.TierZero.QDag.Storage

/-!
# Cutting a finite dependency graph at shared outputs

Each wire has a list of consumers, with one entry per operand occurrence.
A pinned result (including a result that crosses a world boundary) is a
root even if consumed only once. The graph is ranked in the direction of
consumption. A node left uncut has exactly one successor, so each node has
a unique owner. Dead results are roots as well: discarding their value
does not by itself give permission to skip their computation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag

structure Uses (ι : Type) where
  consumers : ι → List ι
  pinned : ι → Bool
  remaining : ι → Nat
  later : ∀ i j, j ∈ consumers i → remaining j < remaining i

namespace Uses
variable {ι : Type} (g : Uses ι)

def parent (i : ι) : Option ι :=
  if g.pinned i then none else
    match g.consumers i with
    | [j] => some j
    | _ => none

theorem parent_iff {i j : ι} :
    g.parent i = some j ↔ g.pinned i = false ∧ g.consumers i = [j] := by
  unfold parent
  split
  · simp_all
  · split <;> simp_all

theorem decreases {i j : ι} (step : g.parent i = some j) :
    g.remaining j < g.remaining i :=
  g.later i j (by simp [(g.parent_iff.mp step).2])

/-- The path stops at the first cut. The proof only needs a decreasing
rank, so it applies to any finite topologically numbered segment. -/
def owner (i : ι) : ι :=
  match _h : g.parent i with
  | none => i
  | some j => owner j
termination_by g.remaining i
decreasing_by exact g.decreases (by assumption)

inductive Path : ι → ι → Prop
  | root {i} (cut : g.parent i = none) : Path i i
  | next {i j r} (edge : g.parent i = some j) (tail : Path j r) : Path i r

theorem owns (i : ι) : g.Path i (g.owner i) := by
  rw [owner]
  split
  · exact .root ‹_›
  · exact .next ‹_› (owns _)
termination_by g.remaining i
decreasing_by exact g.decreases (by assumption)

theorem path_iff {i r : ι} : g.Path i r ↔ g.owner i = r := by
  constructor
  · intro p
    induction p with
    | root h => rw [owner]; split <;> simp_all
    | next h _ ih => rw [owner]; split <;> simp_all
  · rintro rfl
    exact g.owns i

theorem cut (i : ι) : g.parent (g.owner i) = none := by
  have terminal : ∀ {a r}, g.Path a r → g.parent r = none := by
    intro a r p
    induction p with
    | root h => exact h
    | next _ _ ih => exact ih
  exact terminal (g.owns i)

theorem disjoint {i r s : ι} (hr : g.Path i r) (hs : g.Path i s) : r = s :=
  (g.path_iff.mp hr).symm.trans (g.path_iff.mp hs)

theorem repeated {i j : ι} (h : g.consumers i = [j, j]) : g.owner i = i := by
  rw [owner]
  have : g.parent i = none := by simp [parent, h]
  split <;> simp_all

end Uses
end Mettapedia.Logic.TierZero.QDag
