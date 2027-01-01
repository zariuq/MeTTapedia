module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingDemandFold

/-!
# One spelling decision for all generated recursors of a block

Every public signature mentions the common telescope. So does every
generated right side, including the clause of an empty constructor.
The final type of a signature only repeats sources already used in its
motive. The final call in a rule repeats sources in its minor premise.
Consequently a single summary computed from the actual domains and
the copied arguments is exact for all of them.

A supplied signature or clause still has its own spelling. A mark there
cannot be inferred from what the declaration was expected to generate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

open InductDecl
open Term (noted note_lam note_prod note_liftTel note_indep note_args note_vars lift_clear)

namespace Plan

variable (p : Plan) (a : Bool)

/-- No signature, motive, minor or recursor body is constructed here. -/
def needs :=
  (domains p.sites.parameters).any (noted a) ||
    (List.range p.block.ntypes).any (p.noteMotive a) ||
    p.block.ctors.any (fun x => p.noteMinor a x.1 x.2)

theorem front_note : p.front.any (noted a) = p.needs a := by
  simp [front, needs, sites_note, note_indep, motive_note, minor_note,
    Function.comp_def, Bool.or_assoc]

theorem signature_note {j : Nat} (inside : j < p.block.ntypes) :
    (p.signature j).noted a = p.needs a := by
  have required : p.noteMotive a j = true → p.needs a = true := by
    intro used
    have mem := List.any_eq_true.mpr ⟨j, List.mem_range.mpr inside, used⟩
    simp [needs, mem]
  have idem : (p.needs a || p.noteMotive a j) = p.needs a := by
    cases h : p.noteMotive a j with
    | false => simp
    | true => simp [required h]
  simpa [signature, noteMotive, note_prod, note_liftTel, sites_note, note_args, noted,
    note_vars, level_note, applied_note, front_note, Bool.or_assoc] using idem

theorem rhs_note {j : Nat} {c : Constructor} (found : (j,c) ∈ p.block.ctors) (m : Nat) :
    (p.rhs m j c).noted a = p.needs a := by
  let fields := (domains (p.sites.fields j c.name)).any (noted a)
  let calls := (recFields c.fields).any (p.noteRecursive a j c)
  have required : (fields || calls) = true → p.needs a = true := by
    intro used
    have here : p.noteMinor a j c = true := by
      change ((fields || calls) || _ || _) = true
      simp [used]
    have mem : p.block.ctors.any (fun x => p.noteMinor a x.1 x.2) = true :=
      List.any_eq_true.mpr ⟨(j,c), found, here⟩
    simp [needs, mem]
  have idem : (p.needs a || (fields || calls)) = p.needs a := by
    cases h : fields || calls with
    | false => simp
    | true => simp [required h]
  simpa [rhs, binders, note_lam, note_liftTel, sites_note, note_args, noted, note_vars,
    front_note, recursive_note, Function.comp_def, Bool.or_assoc, fields, calls] using idem

theorem rule_note {j : Nat} {r : Clause Term} (member : r ∈ p.rules j) :
    r.rhs.noted a = p.needs a := by
  unfold rules at member
  split at member
  · obtain ⟨⟨⟨k,c⟩,m⟩, hit, rfl⟩ := List.mem_map.mp member
    have used := (List.mem_filter.mp hit).1
    have declared : (k,c) ∈ p.block.ctors :=
      List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp used)
    exact p.rhs_note a declared m
  · contradiction

end Plan

/-- Only marked roots need their written presentation. -/
def Public.project (r : Public Term) (a : Bool) :=
  r.map fun t => t.readAs (t.noted a)

theorem Public.project_eq (r : Public Term) (a : Bool) :
    r.project a = r.map Term.alpha := by
  unfold Public.project
  rw [show (fun t : Term => t.readAs (t.noted a)) = Term.alpha from
    funext (Term.by_summary a)]

/-- Use the block summary for generation and independent root summaries
for the offered signature and each offered clause. -/
def compareAt (p : Plan) (risk : Bool) (j : Nat) (a : Bool) (r : Public Term) :=
  decide ((p.publicAt risk j).map (Term.readAs (p.needs a)) = r.project a)

theorem generated_view (p : Plan) (risk : Bool) (a : Bool) {j : Nat}
    (inside : j < p.block.ntypes) :
    (p.publicAt risk j).map (Term.readAs (p.needs a)) =
      (p.publicAt risk j).map Term.alpha := by
  simp only [Public.map, Plan.publicAt, Public.mk.injEq, true_and]
  constructor
  · rw [← p.signature_note a inside, Term.by_summary]
  · apply List.map_congr_left
    intro r member
    simp only [Clause.map, ← p.rule_note a member, Term.by_summary]

theorem compareAt_exact (p : Plan) (risk : Bool) {j : Nat} (inside : j < p.block.ntypes)
    (a : Bool) (r : Public Term) :
    compareAt p risk j a r = check (p.publicAt risk j) r := by
  rw [compareAt, generated_view p risk a inside, Public.project_eq, check]

theorem negative_iff (p : Plan) (risk : Bool) {j : Nat} (inside : j < p.block.ntypes)
    (a : Bool) (r : Public Term) :
    compareAt p risk j a r = false ↔ Discrepancy (p.publicAt risk j) r := by
  rw [compareAt_exact p risk inside, refused]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
