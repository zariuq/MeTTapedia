module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionEquations

/-!
# The branch selected by a recursor record

A right side binds the parameters, motives, minor premises and fields.
The head of its body is the corresponding minor premise. The ordinal is
global to the mutual block, including its auxiliary types. Looking only
at the number of fields would miss an equation copied from a sibling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Recursors

open Lean4Lean Expr

/-- Recover the variable selected by the body at the expected binder depth.
The domains are deliberately left to the separate typing check. -/
def selected (binders : Nat) (rhs : Expr) : Option Nat := do
  let (_, body) ← peelLam binders rhs
  let .bvar index := (unApp body).1 | none
  return index

theorem selected_application (binders args : List Expr) (i : Nat) :
    selected binders.length (lamTel binders (appN (.bvar i) args)) = some i := by
  rw [selected, peelLam_lamTel]
  simp [unApp_appN, unApp]

variable (d : InductDecl) (q : Policy)

theorem Policy.prefix_length :
    (q.prefixTel d).length = d.nparams + d.ntypes + d.nminors := by
  simp [Policy.prefixTel, Policy.motives, InductDecl.nparams, InductDecl.nminors, Nat.add_assoc]

def binderCount (nfields : Nat) : Nat := d.nparams + d.ntypes + d.nminors + nfields

def minorIndex (m nfields : Nat) : Nat := nfields + (d.nminors - 1 - m)

/-- The policy changes the types of the binders, leaving this observation
invariant. This applies both to inferred and declared eliminators. -/
theorem Policy.selected_rhs (m : Nat) (c : Constructor) :
    selected (binderCount d c.fields.length) (q.rhs d m c) =
      some (minorIndex d m c.fields.length) := by
  unfold rhs binderCount
  let fs := liftTel (d.ntypes + d.nminors) 0 (c.fields.map fun f => q.liftLevels d f.type)
  have size : (q.prefixTel d ++ fs).length = d.nparams + d.ntypes + d.nminors + c.fields.length := by
    simp [prefix_length, fs]
  rw [← size]
  exact selected_application _ _ _

/-- The selected premise occurs at the actual constructor position in
the block, even when the recursor has only a subset of its equations. -/
theorem Policy.selected_rule {j : Nat} {r : RecRule} (present : r ∈ q.rules d j) :
    ∃ (m : Nat) (c : Constructor), d.ctors[m]? = some (j,c) ∧ c.name = r.ctor ∧
      c.fields.length = r.nfields ∧
      selected (binderCount d r.nfields) r.rhs = some (minorIndex d m r.nfields) := by
  unfold rules at present
  split at present
  · obtain ⟨⟨⟨k,c⟩,m⟩, kept, rfl⟩ := List.mem_map.mp present
    obtain ⟨inside, test⟩ := List.mem_filter.mp kept
    obtain rfl : k = j := of_decide_eq_true test
    exact ⟨m, c, List.mem_zipIdx_iff_getElem?.mp inside, rfl, rfl, q.selected_rhs d m c⟩
  · contradiction

/-- For distinct in-range minor premises the binder observations cannot
agree. The range conditions matter because subtraction is truncated. -/
theorem minorIndex_injective {m k : Nat} (hm : m < d.nminors) (hk : k < d.nminors) (fields : Nat) :
    minorIndex d m fields = minorIndex d k fields ↔ m = k := by
  unfold minorIndex
  omega

theorem Policy.wrong_branch {m k : Nat} (hm : m < d.nminors) (hk : k < d.nminors)
    (different : m ≠ k) (c : Constructor) :
    selected (binderCount d c.fields.length) (q.rhs d k c) ≠ some (minorIndex d m c.fields.length) := by
  rw [q.selected_rhs, ne_eq, Option.some.injEq, minorIndex_injective d hk hm]
  exact Ne.symm different

/-- Three binders for a two-way case split with no parameters or fields.
The second branch must select the innermost binder. -/
theorem branch_controls (motive left right : Expr) :
    selected 3 (lamTel [motive,left,right] (.bvar 0)) = some 0 ∧
    selected 3 (lamTel [motive,left,right] (.bvar 1)) ≠ some 0 ∧
    selected 3 (lamTel [motive,left] (.bvar 0)) = none :=
  ⟨rfl, (by intro h; cases h), rfl⟩

end Mettapedia.Languages.Lean.Spec.Recursors
