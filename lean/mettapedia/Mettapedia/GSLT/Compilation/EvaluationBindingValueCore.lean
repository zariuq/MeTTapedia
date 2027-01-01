module

public import Mettapedia.GSLT.Compilation.EvaluationBindingValueDeclaration

/-! # The named-row reader on the generated unary binding-value rule

The administrative wrapper preserves its two operands. Reading its body
at the inner port records the binder domain, while reading its continuation
at the outer port records an empty telescope.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueDeclaration
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open LanguageDef.ModuleSource
open LanguageDef.WellSorted (FreeTypeContext parameterType?)
open LanguageDef.EquationSortInference (rootSorts constructorRule? Occurrence)
open LanguageDef.SchemaSortInference (inferRuleTypeContext)

def authored (label source target head x k : String) (cod kont : TypeExpr) : AuthoredRule :=
  ⟨label,context x k cod kont,[],side source head x k,side target head x k,.rewrite⟩

private theorem fixed_side (l : LanguageDef.Source) (op head x k sort kont : String) (keep : op ≠ Pattern.evalHead)
    (user : head ≠ Pattern.evalHead) (control : paramsOf l op = [baseParam "term" sort,baseParam "kont" kont])
    {p : TermParam} (arg : paramsOf l head = [p]) (depth : slotDepth p = 1) (seen : List (String × Nat)) :
    coreSpelling l seen (side op head x k) = side op head x k := by
  have zero (n t : String) : slotDepth (baseParam n t) = 0 := rfl
  cases outer : (bareLabels l).lookup op <;> cases inner : (bareLabels l).lookup head <;>
    simp [coreSpelling,side,etaLong,etaArguments,control,arg,depth,zero,wrapBinders,
      keep,user,betaNormal,unwrap,inner,outer]

private theorem resolved (op head x k : String) (outer : op ≠ Pattern.evalHead) (inner : head ≠ Pattern.evalHead) :
    resolve [] (side op head x k) = side op head x k := by
  simp [resolve,side,bindNames,explicitSubst,applicationOf,outer,inner]

private theorem found_sites (site : RulePatternSite) (op head x k : String) :
    sites site [] [] (side op head x k) =
      [⟨x,site,[0,0,0],[none]⟩,⟨k,site,[1],[]⟩] := by
  simp [sites,siteList,side]

private theorem core_read {x k : String} (apart : x ≠ k) (l : LanguageDef.Source) (label source target head : String)
    (dom cod kont : TypeExpr) (left : source ≠ Pattern.evalHead) (right : target ≠ Pattern.evalHead) (user : head ≠ Pattern.evalHead)
    (L : ∀ seen, coreSpelling l seen (side source head x k) = side source head x k)
    (R : ∀ seen, coreSpelling l seen (side target head x k) = side target head x k)
    (body : bindingAt l (context x k cod kont) [] [] (side source head x k) ⟨x,.left,[0,0,0],[none]⟩ =
      some ⟨x,[none],[dom],cod⟩)
    (tail : bindingAt l (context x k cod kont) [] [] (side source head x k) ⟨k,.left,[1],[]⟩ = some ⟨k,[],[],kont⟩) :
    coreAt l (authored label source target head x k cod kont) (context x k cod kont) = .ok
      ⟨context x k cod kont,[],side source head x k,side target head x k,spec x k dom⟩ := by
  dsimp only [context] at body tail
  have reverse := Ne.symm apart
  have neq₁ : (k == x) = false := beq_eq_false_iff_ne.mpr reverse
  have neq₂ : (x == k) = false := beq_eq_false_iff_ne.mpr apart
  simp [coreAt,authored,L,R,found_sites,supportTest,resolved _ _ _ _ left user,resolved _ _ _ _ right user,
    coreAt.lowerPremises,body,tail,
    List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,neq₁,neq₂,arguments,excluded,BinderPositions.arguments,BinderPositions.select,
    BinderPositions.named,BinderPositions.slot,spec,context,
    bind,Except.bind,pure,Except.pure,Option.orElse]

/-- The two actual lookups needed to read the administrative constructor.
The names of unused constructors and the rest of the grammar are arbitrary. -/
theorem checked_binding {l : LanguageDef.Source} (sigs : List LogicRelationDecl)
    (label source target head x k sort kont state : String) (apart : x ≠ k)
    (left : source ≠ Pattern.evalHead) (right : target ≠ Pattern.evalHead) (user : head ≠ Pattern.evalHead)
    {src dst guest : GrammarRule} (getL : constructorRule? l source = some src)
    (getR : constructorRule? l target = some dst) (getG : constructorRule? l head = some guest)
    (lp : src.params = [baseParam "term" sort,baseParam "kont" kont])
    (rp : dst.params = [baseParam "term" sort,baseParam "kont" kont])
    {p : TermParam} (gp : guest.params = [p]) (depth : slotDepth p = 1)
    {dom cod : TypeExpr} (param : parameterType? p = some (.arrow dom cod))
    (top : rootSorts l (context x k cod (.base kont)) (side source head x k) = some [.base state])
    (typed : inferRuleTypeContext l sigs (row label source target head x k cod (.base kont)) = .ok (context x k cod (.base kont)))
    (scope : ∀ name ∈ dom.baseNames, name ∈ l.typeNames) :
    CheckedBindingRead.rewrite sigs l (row label source target head x k cod (.base kont)) =
      .ok (row label source target head x k cod (.base kont)) := by
  let r := row label source target head x k cod (.base kont)
  let a := authored label source target head x k cod (.base kont)
  let d := spec x k dom
  have ctor {op : String} {g : GrammarRule} (hit : constructorRule? l op = some g) : paramsOf l op = g.params :=
    by change (Option.map _ (constructorRule? l op)).getD [] = _; rw [hit]; rfl
  have L := fixed_side l source head x k sort kont left user ((ctor getL).trans lp) ((ctor getG).trans gp) depth
  have R := fixed_side l target head x k sort kont right user ((ctor getR).trans rp) ((ctor getG).trans gp) depth
  have reverse := Ne.symm apart
  have simple (a b : String) : parameterType? (baseParam a b) = some (.base b) := rfl
  have body : bindingAt l (context x k cod (.base kont)) [] [] (side source head x k) ⟨x,.left,[0,0,0],[none]⟩ =
      some ⟨x,[none],[dom],cod⟩ := by
    rw [bindingAt,top]
    simp [bindingAtSort,LanguageDef.EquationSortInference.occurrenceAt?,side,getL,lp,getG,gp,param,
      simple,context,reverse,FreeTypeContext.ofList,excluded,bind,Option.bind,pure,guard]
  have tail : bindingAt l (context x k cod (.base kont)) [] [] (side source head x k) ⟨k,.left,[1],[]⟩ =
      some ⟨k,[],[],.base kont⟩ := by
    rw [bindingAt,top]
    simp [bindingAtSort,LanguageDef.EquationSortInference.occurrenceAt?,side,getL,lp,simple,
      context,FreeTypeContext.ofList,excluded,bind,Option.bind,pure,guard]
  have normalized : coreRow l a = r := by
    simp [a,r,coreRow,authored,L,R,row,controlRule,resolved _ _ _ _ left user,resolved _ _ _ _ right user]
  have core := core_read apart l label source target head dom cod (.base kont) left right user L R body tail
  have read : CheckedBindingRead.namedRow .rewrite sigs l r = .ok {r with bindings := some d} := by
    change (do
      let c ← reduceRule l (inferRuleTypeContext l sigs) a
      pure (⟨r.name,c.typeContext,c.premises,c.left,c.right,some c.bindings⟩ : RewriteRule)) = _
    change inferRuleTypeContext l sigs r = .ok (context x k cod (.base kont)) at typed
    simp only [reduceRule,normalized,typed,Except.mapError,bind,Except.bind]
    rw [show coreAt l a _ = _ from core]
    rfl
  have ok : CheckedBindingRead.valid l {r with bindings := some d} (some d) = true := by
    have ad := admitted apart label source target head dom cod (.base kont)
    have de : RuleBinding.dependencySortsDeclared l d = true := by
      simpa [RuleBinding.dependencySortsDeclared,d,spec] using scope
    exact Bool.and_eq_true_iff.mpr ⟨ad,de⟩
  have canon : CaptureBindingSpec.canonicalDeclaration {r with bindings := some d} = none := by
    have same := capture apart label source target head dom cod (.base kont)
    exact ite_eq_left same
  have named : CheckedBindingRead.alreadySpecified r ≠ true := by
    simp [CheckedBindingRead.alreadySpecified,r,row,side,controlRule,Match.binderFree,Match.binderFreeList]
  have decl : CheckedBindingRead.declaration .rewrite sigs l r =
      .ok (CaptureBindingSpec.canonicalDeclaration {r with bindings := some d}) := by
    have issued : CheckedBindingRead.valid l r (CaptureBindingSpec.canonicalDeclaration {r with bindings := some d}) := by
      rw [canon]; rfl
    rw [←CheckedBindingRead.fromCore_admitted issued named]
    apply CheckedBindingRead.declaration_iff.mpr
    exact .named _ named read ok rfl (by rwa [CheckedBindingRead.fromCore_admitted issued named])
  change CheckedBindingRead.rewrite sigs l r = .ok r
  rw [canon] at decl
  unfold CheckedBindingRead.rewrite
  rw [decl]
  rfl

#print axioms checked_binding
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ValueDeclaration
