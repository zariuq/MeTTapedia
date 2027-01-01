module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedTemplates

/-!
# Counting answers without building the boards

The consumer asks for a total or the number of boards with a blank at a
specified position. The slow query inspects actual outputs of the named
program. The other query inspects just the declared positions in its
source. A row is identified by its occurrence, even when two rows
have identical text.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.TileCounts

open NamedTemplates TileLayouts
open scoped Classical

variable {K R : Type} {n : ℕ} (q : Question K R n)
    (code : R → Fin (n+1) → Fin (n+1))

abbrev Request (n : ℕ) := Option (Fin (n+1))

def sees (ask : Request n) (e : Witness q) : Prop :=
  ∀ p, ask = some p → result q e p = 0

def selects (ask : Request n) (r : R) : Prop :=
  ∀ p, ask = some p → (q.rows r).position = p

theorem at_row (ok : Check q code) (ask : Request n) (e : Witness q) :
    sees q ask e ↔ selects q ask e.1 := by
  unfold sees selects
  rw [commutes q code ok.toScope ok.resolved e,
      (lower q code).correspondence (checked q code ok)]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  change board (q.rows e.1).position e.2.val p = 0 ↔ (q.rows e.1).position = p
  rw [at_blank, eq_comm]

/-- Every selected row has a whole copy of the permutation type.
The inverse reconstructs the named assignment, including the row identity. -/
noncomputable def factor (ok : Check q code) (ask : Request n) :
    {e // sees q ask e} ≃ {r // selects q ask r} × Equiv.Perm (Fin n) :=
  let all := (witnesses q code ok.toScope).trans
    ((lower q code).matchesEquiv (checked q code ok))
  { toFun := fun e => (⟨e.val.1, (at_row q code ok ask _).mp e.property⟩, (all e.val).2)
    invFun := fun x => ⟨all.symm (x.1.val, x.2), (at_row q code ok ask _).mpr x.1.property⟩
    left_inv := fun e => Subtype.ext (all.symm_apply_apply e.val)
    right_inv := fun x => Prod.ext rfl
      (congrArg (fun z : R × Equiv.Perm (Fin n) => z.2) (all.apply_symm_apply (x.1.val, x.2))) }

variable [Fintype R]

noncomputable def enumerate (ask : Request n) : ℕ :=
  Fintype.card {e // sees q ask e}

noncomputable def count (ask : Request n) : ℕ :=
  Fintype.card {r // selects q ask r} * n.factorial

theorem equality (ok : Check q code) (ask : Request n) :
    enumerate q ask = count q ask := by
  rw [enumerate, count, Fintype.card_congr (factor q code ok ask),
      Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

/-- The order and repetitions of the questions survive the optimization. -/
theorem batch (ok : Check q code) (asks : List (Request n)) :
    asks.map (enumerate q) = asks.map (count q) := by
  rw [funext (equality q code ok)]

theorem occurrences (ok : Check q code) :
    Fintype.card (Witness q) = Fintype.card R * n.factorial := by
  let all := (witnesses q code ok.toScope).trans
    ((lower q code).matchesEquiv (checked q code ok))
  rw [Fintype.card_congr all, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

/-- Comparing one scan per request. Include the price of reading and
checking the source once and the per-query cost of arithmetic. -/
theorem cheaper (ok : Check q code) (asks : List (Request n))
    (setup rowCost boardCost arithmetic : ℕ) :
    setup + asks.length * (Fintype.card R * rowCost + arithmetic) <
      asks.length * (Fintype.card (Witness q) * boardCost) ↔
    setup < asks.length * (Fintype.card R * n.factorial * boardCost -
      (Fintype.card R * rowCost + arithmetic)) := by
  rw [occurrences q code ok, Nat.mul_sub]
  omega

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.TileCounts
