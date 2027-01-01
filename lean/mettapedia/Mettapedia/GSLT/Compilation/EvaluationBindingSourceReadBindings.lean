module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadSorts

/-! # Public binding installation on a generated declared contraction

An indexed guest row can carry its full binding declaration explicitly.
The reader checks the added continuation dependency and both new occurrences
and keeps the entire declaration, including every direction-specific use.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction RuleBinding
open Control.AuthoredEvaluation (Spec)
open SourceInventory
open LanguageDef.ModuleSource

private theorem type_inclusion (l : LanguageDef.Source) (s : Spec) :
    l.typeNames ⊆ (rowPresentation l s).typeNames := by
  intro t h
  change t ∈ (((DeclarationKeys.allTypes l) ++ _).map TypeDecl.name)
  simp only [DeclarationKeys.allTypes,List.map_append,List.mem_append]
  exact .inl (.inl h)

theorem install_contraction {l : LanguageDef.Source} (s : Spec) (r : RewriteRule) {d : RuleBindingSpec}
    (given : r.bindings = some d) (admitted : admittedFor r d = true)
    (declaredTypes : dependencySortsDeclared l d = true) (canonical : r.eraseBinderMetadata = r)
    (idx : Nat) (root : String) (sigs : List LogicRelationDecl) {sig : LanguageDef.Source}
    (sorts : sig.typeNames = (rowPresentation l s).typeNames) :
    let n := layout l
    let w := contractionRule n r idx root (n.wrapperName r)
    CheckedBindingRead.rewrite sigs sig w = .ok w := by
  let n := layout l
  let k := n.wrapperName r
  let w := contractionRule n r idx root k
  let d' := completedBindings k d
  have bound : w.bindings = some d' := by simp [w,d',contractionRule,given]
  have L := congrArg RewriteRule.left canonical
  have R := congrArg RewriteRule.right canonical
  have Q := congrArg RewriteRule.premises canonical
  change r.left.eraseBinderMetadata = r.left at L
  change r.right.eraseBinderMetadata = r.right at R
  change r.premises.map Premise.eraseBinderMetadata = r.premises at Q
  have erased : w.eraseBinderMetadata = w := by
    change {w with
      premises := r.premises.map Premise.eraseBinderMetadata
      left := .apply (n.reduce root) [r.left.eraseBinderMetadata,.fvar k]
      right := .apply (n.eval root) [r.right.eraseBinderMetadata,.fvar k]} = w
    rw [L,R,Q]
    rfl
  have specified : CheckedBindingRead.alreadySpecified w = true := by simp [CheckedBindingRead.alreadySpecified,erased,bound]
  have structurally := contraction_admitted n r idx root d given admitted
  change admittedFor w d' = true at structurally
  have deps : dependencySortsDeclared sig d' = true := by
    simp only [dependencySortsDeclared,List.all_eq_true,decide_eq_true_eq] at declaredTypes ⊢
    intro dep mem ty inside name present
    change dep ∈ d.dependencies ++ [(k,[])] at mem
    rcases List.mem_append.mp mem with old | new_
    · rw [sorts]
      exact type_inclusion l s (declaredTypes dep old ty inside name present)
    · obtain rfl := List.mem_singleton.mp new_
      cases inside
  have restore : {w with bindings := some d'} = w := by rw [←bound]
  change CheckedBindingRead.rewrite sigs sig w = .ok w
  simp [CheckedBindingRead.rewrite,CheckedBindingRead.declaration,specified,CheckedBindingRead.valid,bound,structurally,deps,restore,
    bind,Except.bind,pure,Except.pure]

/-- At every located guest sort the real inference call and binding
installation both accept this explicit rule. The input variable context and
binding declaration survive both passes in the generated grammar. -/
theorem qualified_contraction {l : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (r : RewriteRule) {d : RuleBindingSpec} (given : r.bindings = some d)
    (admitted : admittedFor r d = true) (declaredTypes : dependencySortsDeclared l d = true)
    (canonical : r.eraseBinderMetadata = r) (quiet : r.premises = [])
    (left : LocatedSyntax l r.left) (right : LocatedSyntax l r.right)
    (idx : Nat) (root : String) (decl : root ∈ l.typeNames) (vars : SuppliedSorts l r root) :
    let sig := rowPresentation l s
    let n := layout l
    let w := contractionRule n r idx root (n.wrapperName r)
    inferRuleSort sig [] w = .ok w ∧ CheckedBindingRead.rewrite [] (canonicalGrammar sig) w = .ok w :=
  ⟨infer_contraction l s valid r quiet left right idx root decl vars,
    install_contraction s r given admitted declaredTypes canonical idx root [] rfl⟩

#print axioms qualified_contraction
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
