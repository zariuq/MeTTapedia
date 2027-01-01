module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordErase

/-!
# Naturality of the public record comparison

Removing binder labels from the retained rows and inputs has exactly
the same effect on each generated record and each equation as removing
them after generation. The rows themselves are held fixed here.
Changing the comparison used during discovery can change their number.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record.Plan

open InductDecl

variable (p : Plan) (v : Revision)

theorem compare_level (t : Term) :
    (p.level t).compareAs v = (p.compareAs v).level (t.compareAs v) := Term.compare_instL ..

theorem compare_locals (xs : List Term) :
    (p.localTypes xs).map (Term.compareAs v) =
      (p.compareAs v).localTypes (xs.map (Term.compareAs v)) := by
  rw [localTypes,localTypes,← compare_domains,List.map_map,List.map_map]
  simp only [Function.comp_def,compare_level]

theorem compare_head (j k : Nat) :
    (p.head j k).compareAs v = (p.compareAs v).head j k := by
  simp only [head,Term.compare_appN,Term.compareAs,List.map_append,Term.compare_vars]
  rfl

theorem compare_motive (j : Nat) :
    (p.motive j).compareAs v = (p.compareAs v).motive j := by
  have move := p.compare_locals v (p.sites.indices j)
  have size := congrArg List.length move
  rw [List.length_map] at size
  simp only [motive,Term.compare_forallTel,Term.compareAs,compare_level,compare_applied,
    Term.compare_vars,move,size]
  cases h : p.policy.large <;> simp only [h,ite_true,Bool.false_eq_true,ite_false,Term.compareAs,
    compareAs,retainLabel] <;> cases v <;> rfl

theorem compare_recursive (j : Nat) (c : Constructor) (call : Bool) (r : RecursiveField) :
    (p.recursive j c call r).compareAs v = (p.compareAs v).recursive j c call r := by
  have move := p.compare_locals v (p.sites.hypotheses j c.name r.1)
  have size := congrArg List.length move
  rw [List.length_map] at size
  cases call <;>
    simp only [recursive,ite_true,Bool.false_eq_true,ite_false,
      Term.compare_lamTel,Term.compare_forallTel,Term.compareAs,Term.compare_appN,Term.compare_vars,
      Term.compare_liftTel,move,size,compare_head] <;>
    simp only [List.map_map,Function.comp_def,Term.compare_lift,compare_level,compareAs,
      Sites.compareAs]

theorem compare_minor (j : Nat) (c : Constructor) :
    (p.minor j c).compareAs v = (p.compareAs v).minor j c := by
  simp only [minor,Term.compare_forallTel,List.map_append,Term.compare_liftTel,compare_locals,
    Term.compare_indepTel,Term.compareAs,Term.compare_appN,Term.compare_vars,compare_level,
    compare_applied]
  simp only [List.map_map,Function.comp_def,Term.compare_lift,compare_level,compare_recursive,
    compareAs,Sites.compareAs]

theorem compare_front : p.front.map (Term.compareAs v) = (p.compareAs v).front := by
  simp only [front,List.map_append,compare_locals,Term.compare_indepTel,List.map_map,
    Function.comp_def,compare_motive,compare_minor]
  rfl

theorem compare_signature (j : Nat) :
    (p.signature j).compareAs v = (p.compareAs v).signature j := by
  have move := p.compare_locals v (p.sites.indices j)
  have size := congrArg List.length move
  rw [List.length_map] at size
  simp only [signature,Term.compare_forallTel,List.map_append,compare_front,Term.compare_liftTel,
    Term.compareAs,compare_level,compare_applied,Term.compare_vars,Term.compare_appN,move,size]
  cases v <;> rfl

theorem compare_binders (j : Nat) (c : Constructor) :
    (p.binders j c).map (Term.compareAs v) = (p.compareAs v).binders j c := by
  simp only [binders,List.map_append,compare_front,Term.compare_liftTel,compare_locals]
  rfl

theorem compare_rhs (m j : Nat) (c : Constructor) :
    (p.rhs m j c).compareAs v = (p.compareAs v).rhs m j c := by
  simp only [rhs,Term.compare_lamTel,compare_binders,Term.compare_appN,Term.compareAs,
    Term.compare_vars,List.map_append,List.map_map,Function.comp_def,compare_recursive]
  rfl

theorem compare_rules (j : Nat) :
    (p.rules j).map (Clause.map (Term.compareAs v)) = (p.compareAs v).rules j := by
  unfold rules
  change _ = if p.policy.computes then
    (p.block.ctors.zipIdx.filter fun x => decide (x.1.1 = j)).map fun x =>
      Clause.mk x.1.2.name x.1.2.fields.length ((p.compareAs v).rhs x.2 x.1.1 x.1.2)
    else []
  split
  · simp only [List.map_map,Function.comp_def,Clause.map,compare_rhs]
  · rfl

theorem compare_public (risk : Bool) (j : Nat) :
    (p.publicAt risk j).map (Term.compareAs v) = (p.compareAs v).publicAt risk j := by
  simp only [Public.map,publicAt,compare_signature,compare_rules]
  rfl

theorem compare_equation (risk : Bool) (m j : Nat) (c : Constructor) :
    (p.equation risk m j c).map (Term.compareAs v) =
      (p.compareAs v).equation risk m j c := by
  simp only [equation,Law.map,Term.compare_lamTel,Term.compare_forallTel,compare_binders,
    compare_rhs,Term.compareAs,Term.compare_appN,compare_head,
    compare_level,compare_applied,Term.compare_vars]
  simp only [List.map_map,Function.comp_def,Term.compare_lift,compare_level,
    compareAs,Sites.compareAs]

theorem compare_records (risk : Bool) :
    (p.records risk).map (Public.map (Term.compareAs v)) = (p.compareAs v).records risk := by
  simp only [records,List.map_map,Function.comp_def,compare_public]
  rfl

theorem compare_equations (risk : Bool) :
    (p.equations risk).map (Law.map (Term.compareAs v)) = (p.compareAs v).equations risk := by
  unfold equations
  cases h : p.policy.computes <;>
    simp only [show (p.compareAs v).policy = p.policy from rfl,h,ite_true,
      Bool.false_eq_true,ite_false,List.map_nil,List.map_map,Function.comp_def,compare_equation]
  rfl

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record.Plan
