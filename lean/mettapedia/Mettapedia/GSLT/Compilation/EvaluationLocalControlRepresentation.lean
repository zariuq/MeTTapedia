module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
public import Mettapedia.GSLT.Compilation.EvaluationControlRowTyping
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation

/-! # First-order instructions in a grammar with binding constructors

A typing derivation records the representation required at each operand.
Consequently a first-order operand tree can visit only simple fields. The
surrounding grammar may have abstraction fields in other constructors.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Machine)
open LanguageDef.ModuleSource
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open SourceInventory
open private Unchanged Unchanged.mk Unchanged.slots Unchanged.eta Unchanged.names
  Unchanged.explicit Unchanged.kind slots_children scope_children kind_children node_unchanged
  from Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open private params_found from Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames

private theorem argument_forms {sig : LanguageDef} {mc : MetaContext} {bound : List TypeExpr}
    {xs : List Pattern} {ps : List TermParam} (typed : ScopedArgumentsHaveTypes sig mc bound xs ps)
    (forms : ∀ x ∈ xs, FirstOrder x)
    (visit : ∀ x ∈ xs, ∀ {ty}, ScopedHasType sig mc bound x ty → Unchanged sig x) :
    (∀ x ∈ xs, Unchanged sig x) ∧ slotArguments sig ps xs = [] ∧ etaArguments sig [] ps xs = xs := by
  induction xs generalizing ps with
  | nil => cases typed; exact ⟨by simp,rfl,rfl⟩
  | cons x xs ih =>
    cases typed with
    | @cons _ _ _ p ps _ repr _ head rest =>
      have stable := visit x List.mem_cons_self head
      have form := forms x List.mem_cons_self
      obtain ⟨others,slots,eta⟩ := ih rest (fun y mem => forms y (List.mem_cons_of_mem _ mem))
        (fun y mem => visit y (List.mem_cons_of_mem _ mem))
      refine ⟨List.forall_mem_cons.mpr ⟨stable,others⟩,?_⟩
      cases p with
      | abstractionNamed => cases form <;> cases repr
      | multiAbstractionNamed => cases form <;> cases repr
      | simple name ty =>
        constructor
        · simp only [slotArguments,slotDepth,(Unchanged.slots stable),List.nil_append,slots]
        · cases ty <;> cases form <;> simp only [etaArguments,slotDepth,(Unchanged.eta stable),eta]

private theorem typed_form {sig : LanguageDef} (unique : (sig.terms.map GrammarRule.label).Nodup)
    {p : Pattern} (ordinary : FirstOrder p) {mc : MetaContext} {bound : List TypeExpr} :
    ∀ {ty}, ScopedHasType sig mc bound p ty → Unchanged sig p := by
  induction ordinary with
  | metavariable x => intro _ _; exact Unchanged.mk rfl rfl rfl rfl rfl (fun _ _ => rfl)
  | constructor h xs children ih =>
    intro t ht
    cases ht with
    | constructor mem _ args =>
      have lookup := params_found unique mem
      obtain ⟨all,sl,eta⟩ := argument_forms args children ih
      have ls := (slots_children xs fun x m => (Unchanged.slots (all x m))).1
      have scope := scope_children xs fun x m => (Unchanged.eta (all x m))
      have names : xs.map (bindNames []) = xs := List.map_eq_self_iff.mpr (fun x mem => (Unchanged.names (all x mem)))
      have exp : xs.map explicitSubst = xs := List.map_eq_self_iff.mpr (fun x mem => (Unchanged.explicit (all x mem)))
      refine Unchanged.mk (FirstOrder.constructor _ xs children).binderFree ?_ ?_ ?_ ?_ ?_
      · simp [slotDepths,lookup,ls,sl]
      · simp [etaLong,lookup,scope,eta]
      · simp [bindNames,names]
      · simp [explicitSubst,exp,node_unchanged _ xs children]
      · intro lang wanted
        exact congrArg (Pattern.apply _) (kind_children lang xs (fun x mem => (Unchanged.kind (all x mem)) lang) _)

/-- The four syntax passes preserve any premise-free, typed first-order
schema in a grammar with unique constructor labels. Each side may use a
different scoped metavariable context. -/
theorem represent_typed_first_order {sig : LanguageDef} (unique : (sig.terms.map GrammarRule.label).Nodup)
    (r : RewriteRule) (quiet : r.premises = []) (left : FirstOrder r.left) (right : FirstOrder r.right)
    {mc₁ mc₂ : MetaContext} {bound₁ bound₂ : List TypeExpr} {s₁ s₂ : TypeExpr}
    (lt : ScopedHasType sig mc₁ bound₁ r.left s₁) (rt : ScopedHasType sig mc₂ bound₂ r.right s₂) :
    representRow sig r = r := by
  have a := typed_form unique left lt
  have b := typed_form unique right rt
  have restore : {r with premises := []} = r := by rw [←quiet]
  simp [representRow,etaLongRule,bindNamesRule,explicitSubstRule,CollectionLiteralKinds.rekindRule,quiet,
    Unchanged.slots a,Unchanged.eta a,Unchanged.eta b,Unchanged.names a,Unchanged.names b,
    Unchanged.explicit a,Unchanged.explicit b,Unchanged.kind a,Unchanged.kind b,restore]

/-- Every control instruction for this ordinary constructor survives the
binding-aware reader. The strict-position list has no ordering condition. -/
theorem represent_local_control {m : Machine} {c : Code} (em : emit m = .ok c) {g : GrammarRule}
    (source : g ∈ m.language.terms) (base : ∀ p ∈ g.params, ∃ name sort, p = .simple name (.base sort))
    {r : RewriteRule} (member : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) :
    representRow (rowPresentation m.language m.spec) r = r := by
  obtain ⟨_,_,typed⟩ := (control_witness_at em source base member).typable
  obtain ⟨_,quiet,left,right⟩ := ordinary_controls _ _ _ _ member
  exact represent_typed_first_order (DeclarationKeys.distinct_term_headers _ _ m.admitted.valid) r quiet
    left right typed.left typed.right

#print axioms represent_typed_first_order
#print axioms represent_local_control
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
