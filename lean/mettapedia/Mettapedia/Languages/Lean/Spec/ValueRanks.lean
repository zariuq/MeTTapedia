module

public import Mettapedia.Languages.Lean.Spec.ValueContexts
public import Mettapedia.Machines.ScopedOrdinals

/-!
# Numbering variables by the current value of their type

The ordinal counts older variables carrying the same type in the
shared vocabulary. A local definition with that type binds a value,
so it does not reserve a variable number. When type names are stored
as codes, the only collisions relevant to the next allocation are
collisions with the type being requested.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ValueContexts

open OpenTerms
open Mettapedia.Machines.ScopedOrdinals

/-- Collect the types of ordinary variables strictly outside index i.
The order is innermost first, as in the local context. -/
def domains (rows : Nat → Option Meaning) (i n : Nat) :=
  (List.range n).filterMap fun j =>
    if i < j then match rows j with
      | some (A,none) => some A
      | _ => none
    else none

theorem counted {rows : Nat → Option Meaning} {i : Nat} {A : Expr}
    (variableAt : rows i = some (A,none)) (n : Nat) :
    copies rows i n = counts (domains rows i n) A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,variableAt,ih]
    simp only [counts,domains,List.range_succ,List.filterMap_append,List.count_append]
    by_cases earlier : i < n
    · cases h : rows n with
      | none => simp [earlier,h]
      | some item =>
        obtain ⟨B,value⟩ := item
        cases value with
        | some => simp [earlier,h]
        | none =>
          by_cases same : A = B
          · simp [earlier,h,same]
          · simp [earlier,h,same,Ne.symm same]
    · simp [earlier]

variable {r : Registry} {Γ : List LocalDecl} {ρ : Nat → Nat} {i : Nat} {A : Expr}

def active (ρ : Nat → Nat) (Γ : List LocalDecl) (i : Nat) :=
  domains (opened ρ Γ) i Γ.length

theorem coordinate (assignment : Assigned r Γ ρ)
    (entry : opened ρ Γ i = some (A,none)) :
    issue A (counts (active ρ Γ i)) = (A,r.ordinal (ρ i)) := by
  have inside : i < Γ.length := by
    by_contra outside
    simp [opened,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at entry
  rw [assignment.number _ inside,counted entry]
  rfl

theorem encoded_iff {K : Type} [DecidableEq K] (code : Expr → K)
    (assignment : Assigned r Γ ρ) (entry : opened ρ Γ i = some (A,none)) :
    issue (code A) (counts ((active ρ Γ i).map code)) = (code A,r.ordinal (ρ i)) ↔
      ∀ B ∈ active ρ Γ i, code B = code A → B = A := by
  have ord := congrArg Prod.snd (coordinate assignment entry)
  change counts (active ρ Γ i) A = r.ordinal (ρ i) at ord
  rw [← ord,issue,Prod.mk.injEq,eq_self,true_and,relabel]

theorem unused (assignment : Assigned r Γ ρ) (entry : opened ρ Γ i = some (A,none)) :
    (A,r.ordinal (ρ i)) ∉ names (active ρ Γ i) := by
  rw [← coordinate assignment entry]
  exact fresh _ _

/-- A name protects every live occurrence with the same type,
including a binder introduced only for a comparison. -/
theorem sibling {j : Nat} (assignment : Assigned r Γ ρ) (before : i < j)
    (first : opened ρ Γ i = some (A,none)) (second : opened ρ Γ j = some (A,none)) :
    (A,r.ordinal (ρ j)) ∈ names (active ρ Γ i) ∧ r.ordinal (ρ j) < r.ordinal (ρ i) := by
  have bound : j < Γ.length := by
    by_contra outside
    simp [opened,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at second
  have less : r.ordinal (ρ j) < r.ordinal (ρ i) := by
    rw [assignment.number _ bound,assignment.number _ (Nat.lt_trans before bound)]
    exact (earlier before (first.trans second.symm) Γ.length).2 bound
  refine ⟨(issued ..).mpr ?_,less⟩
  rw [active,← counted first,← assignment.number _ (Nat.lt_trans before bound)]
  exact less

theorem withLet :
    let t := Expr.sort .zero
    let ctx := [LocalDecl.cdecl t,.ldecl t (.bvar 0),.cdecl t,.cdecl t]
    active id ctx 0 = [t,t] ∧ (register ctx).ordinal 0 = 2 ∧
    (register ctx).ordinal 2 = 1 ∧ (register ctx).ordinal 3 = 0 := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.ValueContexts
