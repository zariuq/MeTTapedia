module

public import Mettapedia.GSLT.Compilation.EvaluationControlRowTyping
import all Mettapedia.GSLT.Compilation.EvaluationControlRowTyping
public import Mettapedia.GSLT.Compilation.EvaluationGuestRuleTyping
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering
import all Mettapedia.GSLT.Compilation.EvaluationOrdinarySchemaTyping

/-! # The source typings of the halt and contraction rows -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.EquationSemantics (BinderScope)
open private ordinary_scoped from Mettapedia.GSLT.Compilation.EvaluationOrdinarySchemaTyping
open private fixed_binary from Mettapedia.GSLT.Compilation.EvaluationControlRowTyping
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

private theorem append_context {l : LanguageDef.Source} {p : Pattern} (fo : FirstOrder p) {ty : TypeExpr} {ctx : List (String × TypeExpr)}
    (typed : HasType l (FreeTypeContext.ofList ctx) [] p ty) (rest : List (String × TypeExpr)) :
    HasType l (FreeTypeContext.ofList (ctx ++ rest)) [] p ty := by
  let old : MetaContext := fun _ => FreeTypeContext.ofList ctx
  let larger : MetaContext := fun _ => FreeTypeContext.ofList (ctx ++ rest)
  have oldTyped := ordinary_scoped (mc := old) rfl fo typed
  have monotone : ∀ bs n y, old bs n = some y → larger bs n = some y := by
    intro bs n y ok
    simp [larger,LanguageDef.EquationSortInference.ofList_append,show FreeTypeContext.ofList ctx n = some y from ok]
  exact (ScopedHasType.forget (free := FreeTypeContext.ofList (ctx ++ rest)) (metaContext := larger) (fun _ _ _ h => h) (oldTyped.mono monotone)).forget

theorem halt_witness {l : LanguageDef.Source} {s : Spec} {ty : String} (known : ty ∈ l.typeNames) :
    RowWitness (rowPresentation l s) (.base (layout l).state) (haltRule (layout l) ty) := by
  let n := layout l
  let sig := rowPresentation l s
  let v := n.haltVariable
  let ctx := [(v,TypeExpr.base ty)]
  have hasV : HasType sig (FreeTypeContext.ofList ctx) [] (.fvar v) (.base ty) := .fvar (by simp [ctx,FreeTypeContext.ofList])
  have k : constructorRow (n.halt ty) (n.kont ty) [] ∈ sig.terms := fixed_member known (by simp [n,sortCtors])
  have d : constructorRow (n.done_ ty) n.state [baseParam "term" ty] ∈ sig.terms := fixed_member known (by simp [n,sortCtors])
  have halt : HasType sig (FreeTypeContext.ofList ctx) [] (.apply (n.halt ty) []) (.base (n.kont ty)) :=
    .constructor k (by simp [UsesBareCollection,GrammarRule.bareParams,constructorRow]) .nil
  have done_ : HasType sig (FreeTypeContext.ofList ctx) [] (.apply (n.done_ ty) [.fvar v]) (.base n.state) :=
    .constructor d (by simp [UsesBareCollection,GrammarRule.bareParams,constructorRow,baseParam]) (.cons trivial rfl hasV .nil)
  refine ⟨List.nodup_singleton _,by simp [haltRule,controlRule,Pattern.freeFvarNames],by simp [haltRule,controlRule,value,Pattern.freeFvarNames],ctx,fun _ _ h => h,?_⟩
  apply ruleTyping_of_ordinary rfl _ _ (fixed_binary known _ (.inr (.inl rfl)) hasV halt) done_
  · apply FirstOrder.constructor; simp [FirstOrder.metavariable,FirstOrder.constructor]
  · apply FirstOrder.constructor; simp [FirstOrder.metavariable]

theorem contraction_witness {m : Machine} {guest : ModuleProgram.Entry} {supply : List String}
    (admission : SortedExecution.guestChecks m guest supply = true) (canonical : guest.language.eraseBinderMetadata = m.language)
    (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language) {r : RewriteRule} (source : r ∈ m.language.rewrites)
    (i : Nat) (ty : String) (atSort : .base ty ∈ Uniform.WellFormedCheck.ruleSorts m.language r) :
    let n := layout m.language
    RowWitness (rowPresentation m.language m.spec) (.base n.state) (contractionRule n r i ty (n.wrapperName r)) := by
  let n := layout m.language
  let sig := rowPresentation m.language m.spec
  let k := n.wrapperName r
  let more := [(k,TypeExpr.base (n.kont ty))]
  let ctx := r.typeContext ++ more
  obtain ⟨distinct,ins,ta,tb,known⟩ := guest_rule_typed admission canonical ordinary fo source atSort
  obtain ⟨q,a,b⟩ := fo r source
  have used := rhs_bound m.admitted.valid source q
  have fresh : k ∉ r.typeContext.map Prod.fst := fun mem => n.wrapperName_fresh r (by simp [ruleNames,mem,k])
  have clear : FreeTypeContext.ofList r.typeContext k = none := by
    cases h : FreeTypeContext.ofList r.typeContext k with
    | none => rfl
    | some sort => exact (fresh (List.mem_map.mpr ⟨(k,sort),mem_of_ofList_eq_some h,rfl⟩)).elim
  have kty : HasType sig (FreeTypeContext.ofList ctx) [] (.fvar k) (.base (n.kont ty)) :=
    .fvar (by simp [ctx,LanguageDef.EquationSortInference.ofList_append,clear,more,FreeTypeContext.ofList])
  have weak : m.language.terms ⊆ sig.terms := fun _ mem => original_member mem
  have left := fixed_binary (s := m.spec) known _ (.inr (.inr rfl)) (append_context a (ta.of_terms_subset weak) more) kty
  have right := fixed_binary (s := m.spec) known _ (.inl rfl) (append_context b (tb.of_terms_subset weak) more) kty
  have two {h : String} {p : Pattern} (tree : FirstOrder p) : FirstOrder (.apply h [p,.fvar k]) :=
    .constructor _ _ (by simp [tree,FirstOrder.metavariable])
  refine ⟨?_,?_,?_,ctx,fun _ _ h => h,ruleTyping_of_ordinary q (two a) (two b) left right⟩
  · simp [contractionRule,wrapRule,List.nodup_append,distinct]
    intro a t mem same
    exact fresh (List.mem_map.mpr ⟨(a,t),mem,same⟩)
  · intro x mem
    simp [contractionRule,wrapRule,Pattern.freeFvarNames] at mem ⊢
    exact mem.imp (fun ⟨t,inCtx⟩ => ins (List.mem_map.mpr ⟨_,inCtx,rfl⟩)) id
  · intro x mem
    simp [contractionRule,wrapRule,Pattern.freeFvarNames] at mem ⊢
    exact mem.imp (fun hx => used hx) id

#print axioms halt_witness
#print axioms contraction_witness
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
