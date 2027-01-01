module

public import Mettapedia.GSLT.Compilation.EvaluationFormationSignature
public import Mettapedia.GSLT.Compilation.EvaluationPublicSourceTyping
public import Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation

/-! # Formation of first-order rewrite rows from their typing and name hygiene -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.RewriteValidationCertificate
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (BaseParams)

protected theorem ref_head (h : String) (ps : List Pattern) :
    (Pattern.apply h ps).constructorRefs ⊆ (h,ps.length) :: Pattern.constructorRefsList ps := by
  intro ref mem
  unfold Pattern.constructorRefs at mem
  split at mem <;> first | exact mem | exact List.mem_cons_of_mem _ mem
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ref_head)

protected theorem no_binders {p : Pattern} (ordinary : FirstOrder p) : LanguageDef.Source.patternBinderNames p = [] := by
  induction ordinary with
  | metavariable x => rfl
  | constructor h xs children ih =>
    change LanguageDef.Source.patternBinderNamesList xs = []
    clear children
    induction xs with
    | nil => rfl
    | cons x xs rec_ => rw [LanguageDef.Source.patternBinderNamesList,ih _ List.mem_cons_self,rec_ (fun y mem => ih y (List.mem_cons_of_mem _ mem))]; rfl
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (no_binders)

private structure Formation (l : LanguageDef.Source) (free : FreeTypeContext) (p : Pattern) : Prop where
  heads : p.constructorRefs ⊆ constructorSignatures l
  freeSorts : ∀ x ∈ p.freeFvarNames, ∃ t, free x = some t ∧ t.baseNames ⊆ l.typeNames

private theorem spine {l : LanguageDef.Source} {free : FreeTypeContext} {xs : List Pattern} {ps : List TermParam}
    (typed : ArgumentsHaveTypes l free [] xs ps) (base : BaseParams ps) (known : ∀ p ∈ ps, p.typeExpr.baseNames ⊆ l.typeNames)
    (ih : ∀ x ∈ xs, ∀ {ty : TypeExpr}, HasType l free [] x ty → ty.baseNames ⊆ l.typeNames → Formation l free x) :
    Pattern.constructorRefsList xs ⊆ constructorSignatures l ∧
      ∀ x ∈ Pattern.freeFvarNamesList xs, ∃ t, free x = some t ∧ t.baseNames ⊆ l.typeNames := by
  induction xs generalizing ps with
  | nil => exact ⟨List.nil_subset _,fun _ mem => nomatch mem⟩
  | cons x xs rec_ =>
    cases typed with
    | cons repr sort ht tail =>
      rename_i p ps ty
      obtain ⟨nm,ty,rfl⟩ := base p List.mem_cons_self
      cases sort
      have h := ih x List.mem_cons_self ht (known _ List.mem_cons_self)
      have rest := rec_ tail (fun p mem => base p (List.mem_cons_of_mem _ mem)) (fun p mem => known p (List.mem_cons_of_mem _ mem))
        (fun p mem => ih p (List.mem_cons_of_mem _ mem))
      exact ⟨fun _ mem => (List.mem_append.mp mem).elim (fun inside => h.heads inside) (fun inside => rest.1 inside),
        fun z mem => (List.mem_append.mp mem).elim (h.freeSorts z) (rest.2 z)⟩

private theorem formation {l : LanguageDef.Source} (base : BaseGrammar l)
    (declared : ∀ g ∈ l.terms, ∀ p ∈ g.params, p.typeExpr.baseNames ⊆ l.typeNames)
    {free : FreeTypeContext} {p : Pattern} (ordinary : FirstOrder p) :
    ∀ {ty : TypeExpr}, HasType l free [] p ty → ty.baseNames ⊆ l.typeNames → Formation l free p := by
  induction ordinary with
  | metavariable n =>
    intro t ht valid
    cases ht with
    | fvar ok => exact ⟨List.nil_subset _,fun _ mem => (List.mem_singleton.mp mem) ▸ ⟨t,ok,valid⟩⟩
  | constructor h xs _ children =>
    intro t ht _
    cases ht with
    | @constructor _ g _ inside _ args =>
      have subs := spine args (base g inside) (declared g inside) children
      refine ⟨?_,subs.2⟩
      intro ref mem
      rcases List.mem_cons.mp (ref_head g.label xs mem) with eq | small
      · exact eq ▸ List.mem_map.mpr ⟨g,inside,by simp [args.length_eq]⟩
      · exact subs.1 small

/-- Distinct constructor labels, a represented sort for each parameter,
and ordinary typing discharge all structural checks for a rewrite. -/
theorem valid_row_of_typing {l : LanguageDef.Source} (base : BaseGrammar l)
    (declared : ∀ g ∈ l.terms, ∀ p ∈ g.params, p.typeExpr.baseNames ⊆ l.typeNames)
    (unique : (l.terms.map GrammarRule.label).Nodup) {r : RewriteRule} {ty : TypeExpr}
    (tyOk : ty.baseNames ⊆ l.typeNames) (w : RowWitness l ty r) (quiet : r.premises = [])
    (left : FirstOrder r.left) (right : FirstOrder r.right)
    (hygiene : ∀ x ∈ r.left.freeFvarNames, x ∉ r.typeContext.map Prod.fst → x ∉ constructorLabels l) : LanguageDef.Source.validateRewrite l r = [] := by
  obtain ⟨ctx,keeps,typed⟩ := w.typable
  have context : instanceContext {r with typeContext := ctx} = ctx := by simp [instanceContext,premiseContext,bodyLocalNames,quiet]
  have a := (typed.left.forget captureContext_sound).forget
  have b := (typed.right.forget ruleUseContext_sound).forget
  rw [context] at a b
  have src := formation base declared left a tyOk
  have result := formation base declared right b tyOk
  apply validateRewrite_eq_nil unique
  constructor
  · intro e mem
    obtain ⟨t,lookup,sort⟩ := src.freeSorts e.1 (w.declared (List.mem_map_of_mem (f := Prod.fst) mem))
    have given := ofList_eq_some_of_mem w.names (show (e.1,e.2) ∈ r.typeContext from mem)
    exact (Option.some.inj (lookup.symm.trans (keeps _ _ given))) ▸ sort
  · simp [quiet]
  · exact src.heads
  · exact result.heads
  · simp [quiet]
  · have aScoped : r.left.isWellScopedAt 0 = true := a.isWellScopedAt
    have bScoped : r.right.isWellScopedAt 0 = true := b.isWellScopedAt
    simp [quiet,Pattern.isWellScoped,aScoped,bScoped]
  · intro x mem
    simp [LanguageDef.Source.patternFvarNames,quiet] at mem
    exact hygiene x (mem.elim id (fun hit => w.uses hit))
  · simp [quiet,no_binders left,no_binders right]
  · intro e mem unused
    apply False.elim
    apply unused
    have occurs := w.declared (List.mem_map_of_mem (f := Prod.fst) mem)
    simp [LanguageDef.Source.patternFvarNames,occurs]
  · intro x mem
    simp [LanguageDef.Source.patternFvarNames,quiet] at mem ⊢
    exact w.uses mem

#print axioms valid_row_of_typing
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
