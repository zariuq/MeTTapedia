module

public import Mettapedia.GSLT.Compilation.EvaluationConstructorTyping
import all Mettapedia.GSLT.Compilation.EvaluationConstructorTyping
public import Mettapedia.GSLT.Compilation.EvaluationPublicSourceTyping
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Declarative typings for every generated administrative rule -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.WellSorted
open LanguageDef.EquationSemantics (BinderScope)
open Administration (operands kont vars_rows)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (BaseParams)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (var_)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (app)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)
open private ordinary_gate from Mettapedia.GSLT.Compilation.EvaluationConstructorTyping
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)

private theorem fixed_binary {l : LanguageDef.Source} {s : Spec} {ty : String} {free : FreeTypeContext}
    (known : ty ∈ l.typeNames) (h : String) (control : h = (layout l).eval ty ∨ h = (layout l).ret ty ∨ h = (layout l).reduce ty)
    {a b : Pattern} (arg : HasType (rowPresentation l s) free [] a (.base ty))
    (context : HasType (rowPresentation l s) free [] b (.base ((layout l).kont ty))) :
    HasType (rowPresentation l s) free [] (.apply h [a,b]) (.base (layout l).state) := by
  let row := constructorRow h (layout l).state [baseParam "term" ty,baseParam "kont" ((layout l).kont ty)]
  have found : row ∈ sortCtors (layout l) ty := by
    rcases control with rfl | rfl | rfl <;> simp [row,sortCtors]
  exact .constructor (fixed_member known found) (by simp [row,UsesBareCollection,GrammarRule.bareParams,constructorRow])
    (.cons trivial rfl arg (.cons trivial rfl context .nil))

private theorem selected {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    {g : GrammarRule} (source : g ∈ l.terms) {p : OperandSlot} (inside : p ∈ slots s g) :
    ∃ nm, g.params[p.index]? = some (.simple nm (.base p.sort)) := by
  obtain ⟨i,inOrder,rfl⟩ := List.mem_map.mp inside
  obtain ⟨n,t,pos⟩ := ((emitFor_coverage l s false).mp ⟨_,em⟩).1 _ source _ inOrder
  exact ⟨n,by simp [SortedExecution.argumentSort,readSlot,pos,Except.toOption]⟩

private theorem names_whole (head control : String) (as_ : List Pattern) (k : Pattern) (x : String) :
    x ∈ (Pattern.apply control [.apply head as_,k]).freeFvarNames ↔
      x ∈ Pattern.freeFvarNamesList as_ ∨ x ∈ k.freeFvarNames := by simp [Pattern.freeFvarNames]

private theorem names_focused (head control : String) (as_ : List Pattern) (k : Pattern) (i : Nat) (inside : i < as_.length) (x : String) :
    x ∈ (Pattern.apply control [as_[i],.apply head (as_.eraseIdx i ++ [k])]).freeFvarNames ↔
      x ∈ Pattern.freeFvarNamesList as_ ∨ x ∈ k.freeFvarNames := by
  have perm := List.Perm.flatMap_right Pattern.freeFvarNames (List.getElem_cons_eraseIdx_perm (l := as_) inside)
  rw [Pattern.freeFvarNamesList_eq_flatMap,←perm.mem_iff]
  simp [Pattern.freeFvarNames,or_assoc]

/-- Every administrative row for every ordinary constructor and every
admitted strict order has one mathematical typing, including arbitrarily
many differently sorted continuation frames. -/
theorem control_witness_at {m : Machine} {c : Code} (em : emit m = .ok c)
    {g : GrammarRule} (source : g ∈ m.language.terms) (base : ∀ p ∈ g.params, ∃ name sort, p = .simple name (.base sort)) {r : RewriteRule}
    (member : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) :
    RowWitness (rowPresentation m.language m.spec) (.base (layout m.language).state) r := by
  let l := m.language
  let n := layout l
  let s := m.spec
  let sig := rowPresentation l s
  let ctx := localContext n g
  let free := FreeTypeContext.ofList ctx
  let k := kont n.forbidden g.params.length
  let as_ := List.ofFn (@operands g.params.length n.forbidden)
  let valid := fun x : String => x ∈ Pattern.freeFvarNamesList as_ ∨ x ∈ k.freeFvarNames
  let shape := fun p : Pattern => HasType sig free [] p (.base n.state) ∧ ∀ x, x ∈ p.freeFvarNames ↔ valid x
  have gKnown := LanguageDef.Source.termCategory_mem_of_validate_eq_nil l m.admitted.valid g source
  change r ∈ controlRules n s g (slots s g) at member
  have both := (ordinary_controls n s g (slots s g) member).2.2
  have whole (h : String) (gate : h = n.eval g.category ∨ h = n.ret g.category ∨ h = n.reduce g.category) :
      shape (.apply h [.apply g.label as_,k]) :=
    ⟨fixed_binary gKnown h gate (local_object source base) (local_kont sig n g),names_whole g.label h as_ k⟩
  let x := fun i : Nat => Pattern.fvar (register n.forbidden g.params.length (argName i))
  have focused (h : String) (p : OperandSlot) (j : Nat) (pos : (slots s g)[j]? = some p)
      (gate : h = n.eval p.sort ∨ h = n.ret p.sort ∨ h = n.reduce p.sort) :
      shape (.apply h [x p.index,packFrame n g.label j (as_.eraseIdx p.index) k]) := by
    obtain ⟨nm,field⟩ := selected em source (List.mem_iff_getElem?.mpr ⟨j,pos⟩)
    obtain ⟨idx,at_⟩ := List.getElem?_eq_some_iff.mp field
    have sortKnown := LanguageDef.Source.termParam_baseName_mem_of_validate_eq_nil l m.admitted.valid _ source _
      (List.mem_iff_getElem?.mpr ⟨p.index,field⟩) p.sort (by simp [TermParam.typeExpr,TypeExpr.baseNames])
    have arg := local_operand sig n g ⟨p.index,idx⟩
    simp only [Fin.getElem_fin,at_,TermParam.typeExpr] at arg
    refine ⟨fixed_binary sortKnown h gate arg (local_frame source base pos),?_⟩
    intro name
    have ix : p.index < as_.length := by simpa [as_] using idx
    have read : as_[p.index] = x p.index := by simp [as_,x,operands]
    rw [←read]
    exact names_focused (n.frame g.label j) h as_ k p.index ix name
  have certify (name : String) {a b : Pattern} (left : FirstOrder a) (right : FirstOrder b)
      (one : shape a) (two : shape b) :
      RowWitness sig (.base n.state) (controlRule name [(register n.forbidden g.params.length "continuation",.base (n.kont g.category))] a b) := by
    constructor
    · exact List.nodup_singleton _
    · intro z inz
      obtain rfl := List.mem_singleton.mp inz
      apply (one.2 _).mpr; right; exact List.mem_singleton_self _
    · intro z used; exact (one.2 z).mpr ((two.2 z).mp used)
    · refine ⟨ctx,?_,ruleTyping_of_ordinary rfl left right one.1 two.1⟩
      intro z ty known
      change FreeTypeContext.ofList [(register n.forbidden g.params.length "continuation",.base (n.kont g.category))] z = some ty at known
      simp only [FreeTypeContext.ofList] at known
      split at known
      · rename_i same; subst z; obtain rfl := Option.some.inj known
        simp [ctx,localContext,FreeTypeContext.ofList]
      · cases known
  have replace : (List.range g.params.length).map x = as_ := (vars_rows _ _).symm
  by_cases val : g.label ∈ s.values
  · simp only [controlRules,val,↓reduceIte,Id.run_pure,List.mem_singleton] at member
    subst r; apply certify _ both.1 both.2
    · simpa only [controlRule,app,var_,←replace,x,k,kont] using whole _ (.inl rfl)
    · simpa only [controlRule,app,var_,←replace,x,k,kont] using whole _ (.inr (.inl rfl))
  · cases ss : slots s g with
    | nil =>
      simp only [controlRules,val,↓reduceIte,ss,List.head?_nil,Id.run_pure,List.mem_singleton] at member
      subst r; apply certify _ both.1 both.2
      · simpa only [controlRule,app,var_,←replace,x,k,kont] using whole _ (.inl rfl)
      · simpa only [controlRule,app,var_,←replace,x,k,kont] using whole _ (.inr (.inr rfl))
    | cons h tail =>
      simp only [controlRules,val,↓reduceIte,ss,List.head?_cons,Id.run_pure,List.mem_cons] at member
      rcases member with rfl | after_
      · apply certify _ both.1 both.2
        · simpa only [controlRule,app,var_,←replace,x,k,kont] using whole _ (.inl rfl)
        · simpa only [controlRule,app,var_,←replace,x,k,kont] using focused _ h 0 (by rw [ss]; rfl) (.inl rfl)
      · obtain ⟨⟨p,j⟩,at_,rfl⟩ := List.mem_map.mp after_
        apply certify _ both.1 both.2
        · simpa only [controlRule,app,var_,←replace,x,k,kont] using focused _ p j (by rw [ss]; exact List.mk_mem_zipIdx_iff_getElem?.mp at_) (.inr (.inl rfl))
        · cases nx : (h::tail)[j+1]? with
          | none => simpa only [controlRule,app,var_,nx,Option.elim_none,←replace,x,k,kont] using whole _ (.inr (.inr rfl))
          | some q => simpa only [controlRule,app,var_,nx,Option.elim_some,←replace,x,k,kont] using focused _ q (j+1) (by rwa [ss]) (.inl rfl)

theorem control_witness {m : Machine} (ordinary : OrdinarySource m.language) {c : Code} (em : emit m = .ok c)
    {g : GrammarRule} (source : g ∈ m.language.terms) {r : RewriteRule}
    (member : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) :
    RowWitness (rowPresentation m.language m.spec) (.base (layout m.language).state) r :=
  control_witness_at em source (emitted_base_params m.language m.spec ordinary g (original_member source)) member

#print axioms control_witness
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
