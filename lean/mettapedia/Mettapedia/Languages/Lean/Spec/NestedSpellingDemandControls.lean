module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingDemandBlock
public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordBoundary
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Exact admission for a shared spelling flag

A conservative positive flag can select a more detailed comparison than
necessary. A negative flag is valid exactly when the generated record
is reconstructible from its computational form. This is a uniform test
for all possible submissions, including a change to just one clause.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

variable (p : Plan) (risk : Bool) {j : Nat}

theorem projection_iff (inside : j < p.block.ntypes) (flag : Bool) :
    (p.publicAt risk j).map (Term.readAs flag) = (p.publicAt risk j).map Term.alpha ↔
      (p.needs false = true → flag = true) := by
  constructor
  · intro projected
    have same := congrArg Public.signature projected
    change (p.signature j).readAs flag = (p.signature j).alpha at same
    rw [Term.readAs_iff, p.signature_note false inside] at same
    exact same
  · intro safe
    simp only [Public.map, Plan.publicAt, Public.mk.injEq, true_and]
    constructor
    · rwa [Term.readAs_iff, p.signature_note false inside]
    · apply List.map_congr_left
      intro r member
      have eq : r.rhs.readAs flag = r.rhs.alpha := by
        rwa [Term.readAs_iff, p.rule_note false member]
      simp only [Clause.map, eq]

def withFlag (flag : Bool) (index : Nat) (r : Public Term) : Bool :=
  decide ((p.publicAt risk index).map (Term.readAs flag) = r.project true)

/-- Necessity follows by submitting the correctly generated record
itself. Sufficiency covers every altered signature and clause. -/
theorem admissible_iff (inside : j < p.block.ntypes) (flag : Bool) :
    (∀ r, withFlag p risk flag j r = check (p.publicAt risk j) r) ↔
      (p.needs false = true → flag = true) := by
  rw [← projection_iff p risk inside flag]
  constructor
  · intro correct
    have yes := correct (p.publicAt risk j)
    simpa [withFlag, Public.project_eq, check] using yes
  · intro eq r
    rw [withFlag, eq, Public.project_eq, check]

theorem conservative (inside : j < p.block.ntypes) :
    p.needs false = true → p.needs true = true :=
  (projection_iff p false inside _).mp (generated_view p false true inside)

theorem supplied_exact (inside : j < p.block.ntypes) (flag : Bool)
    (safe : p.needs true = true → flag = true) (r : Public Term) :
    withFlag p risk flag j r = check (p.publicAt risk j) r :=
  (admissible_iff p risk inside flag).mpr (fun h => safe (conservative p inside h)) r

namespace Series

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Labels can change discovery without giving public replay any
extra work. Metadata in a saved argument has a different effect. -/
theorem demand (v : Revision) :
    (model v .plain).needs true = false ∧
    (model v .binder).needs true = false ∧
    (model v .metadata).needs false = true := by
  cases v <;> decide +kernel

theorem extra_signature (v : Revision) (idx : Nat) (hit : idx < 2) :
    withFlag (model v .plain) risk false idx
      { (model v .plain).publicAt risk idx with signature := (model v .metadata).signature idx } =
        false := by
  have inside : idx < (model v .plain).block.ntypes := by rwa [(count v .plain).2.1]
  rw [supplied_exact _ _ inside _ (by simp [(demand v).1])]
  exact one_signature v risk idx

theorem extra_rhs (v : Revision) (idx i : Nat) (hit : idx < 2)
    (within : i < ((model v .plain).publicAt risk idx).rules.length) :
    ∃ row, ((model v .metadata).publicAt risk idx).rules[i]? = some row ∧
      withFlag (model v .plain) risk false idx
        (edit ((model v .plain).publicAt risk idx) i within row.rhs) = false := by
  obtain ⟨row, found, bad⟩ := one_right_side v risk idx i within
  have inside : idx < (model v .plain).block.ntypes := by rwa [(count v .plain).2.1]
  refine ⟨row, found, ?_⟩
  rw [supplied_exact _ _ inside _ (by simp [(demand v).1]), bad]

theorem cannot_drop (v : Revision) (idx : Nat) (hit : idx < 2) :
    withFlag (model v .metadata) risk false idx ((model v .metadata).publicAt risk idx) =
      false := by
  have inside : idx < (model v .metadata).block.ntypes := by rwa [(count v .metadata).2.1]
  apply Bool.eq_false_iff.mpr
  intro allowed
  rw [withFlag, Public.project_eq, decide_eq_true_eq, projection_iff _ _ inside] at allowed
  exact Bool.false_ne_true (allowed (demand v).2.2)

end Series

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
