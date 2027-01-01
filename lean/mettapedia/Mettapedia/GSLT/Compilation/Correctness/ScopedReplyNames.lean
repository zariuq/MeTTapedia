module

public import Mettapedia.GSLT.Compilation.Correctness.NamedRuleExecution
public import Mettapedia.GSLT.Compilation.Correctness.RelationReads

/-!
# Reading a finite supply of replies modulo binder spelling

A table indexed by literal requests is generally sensitive to spelling,
even when the judgment being asked is invariant. Index its rows by
the α-class of the request. Each match keeps the original result, in
the original order, and can be traced to its supplied row.

The finite-support step is unchanged for permissions invariant under
that change of address. This condition is needed for the permissions,
not for every finite table used in a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RelationReads

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open BinderProjection (tuple Independent observations rule witness)

def Use.SameQuery (x y : Use) : Prop :=
  x.relation = y.relation ∧ tuple x.request = tuple y.request ∧ x.result = y.result

def Stable (allow : Use → Prop) : Prop :=
  ∀ ⦃x y⦄, x.SameQuery y → allow x → allow y

def lookup (env : RelationEnv) (rows : List Use) : RelationEnv where
  tuples n xs := env.tuples n xs ++ rows.filterMap fun row =>
    if row.relation = n ∧ tuple row.request = tuple xs then some row.result else none

variable {env : RelationEnv} {l : LanguageDef.Source} {s t : Pattern} {w : Witness}
  {allow : Use → Prop} {T : Setoid Pattern}

theorem lookup_iff (rows : List Use) (u : Use) :
    Available l (lookup env rows) u ↔ Available l env u ∨ ∃ x ∈ rows, x.SameQuery u := by
  simp only [Available,lookup,Use.SameQuery,List.mem_append,List.mem_filterMap,ite_eq_iff,
    Option.some.injEq,reduceCtorEq,and_false,or_false,or_assoc,and_assoc]

theorem lookup_independent (ok : Independent env) (rows : List Use) :
    Independent (lookup env rows) := by
  intro n ps
  have eq : tuple (tuple ps) = tuple ps := by
    simp only [tuple,List.map_map,Function.comp_def,Pattern.eraseBinderMetadata_idempotent]
  simp only [lookup,List.map_append,eq,ok n ps]

theorem reuse_at_names {rows : List Use} {trace}
    (run : Executes T l (extend env rows) s w t trace) :
    ∃ other, Executes T l (lookup env rows) s w t other ∧ reads other = reads trace := by
  refine (reuse run ?_).2
  intro u mem
  apply (lookup_iff rows u).mpr
  exact ((extend_iff rows u).mp (used run u mem)).imp_right fun h => ⟨u,h,rfl,rfl,rfl⟩

theorem supported_at_names (stable : Stable allow) :
    Supplied env allow l T s w t ↔
      ∃ rows, (∀ u ∈ rows, allow u) ∧ StepValid (lookup env rows) l s w t (.equational T) := by
  constructor
  · rintro ⟨rows,permits,checked⟩
    obtain ⟨_,run⟩ := executes_iff.mpr checked
    obtain ⟨other,same,_⟩ := reuse_at_names run
    exact ⟨rows,permits,executes_iff.mp ⟨other,same⟩⟩
  · rintro ⟨rows,permits,checked⟩
    obtain ⟨trace,run⟩ := executes_iff.mpr checked
    refine supplied_iff.mpr ⟨_,trace,run,?_⟩
    intro u mem
    apply Or.imp_right _ ((lookup_iff rows u).mp (used run u mem))
    rintro ⟨x,h,same⟩
    exact stable same (permits x h)

theorem lift_named (ok : Independent env) (stable : Stable allow)
    {k : LanguageDef.Source} (rules : l.rewrites.map rule = k.rewrites.map rule)
    {u : Pattern} (same : s.AlphaEquiv u) (seen : Supplied env allow l ⊥ s w t) :
    ∃ d z, Supplied env allow k ⊥ u d z ∧ witness w = witness d ∧ t.AlphaEquiv z := by
  obtain ⟨rows,permits,step⟩ := (supported_at_names stable).mp seen
  have valid := stepValid_presentation_of_equational (fun _ _ => Iff.rfl) w step
  obtain ⟨d,z,fired,issued,answer⟩ := BinderProjection.literal
    (lookup_independent ok rows) rules same valid
  exact ⟨d,z,(supported_at_names stable).mpr
    ⟨rows,permits,stepValid_equational_of_presentation ⊥ d fired⟩,issued,answer⟩

/-- Equality of the entire set of displayed proof trees and results
modulo α, even if different finite supports are needed at each spelling. -/
theorem named_observations (ok : Independent env) (stable : Stable allow)
    {k : LanguageDef.Source} (rules : l.rewrites.map rule = k.rewrites.map rule)
    {u : Pattern} (same : s.AlphaEquiv u) :
    observations (Supplied env allow l ⊥ s) = observations (Supplied env allow k ⊥ u) := by
  ext pair
  constructor
  · rintro ⟨w,z,seen,rfl⟩
    obtain ⟨d,t,offered,issued,reply⟩ := lift_named ok stable rules same seen
    exact ⟨d,t,offered,congrArg₂ Prod.mk issued.symm (Eq.symm reply)⟩
  · rintro ⟨w,z,seen,rfl⟩
    obtain ⟨d,t,offered,issued,reply⟩ := lift_named ok stable rules.symm (Eq.symm same) seen
    exact ⟨d,t,offered,congrArg₂ Prod.mk issued.symm (Eq.symm reply)⟩

#print axioms lookup_independent
#print axioms reuse_at_names
#print axioms supported_at_names
#print axioms named_observations

end Mettapedia.GSLT.Compilation.Correctness.RelationReads
