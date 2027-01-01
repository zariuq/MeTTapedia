module

public import Mettapedia.GSLT.Compilation.EvaluationReaderInventory
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection

/-! # The ordinary representation pass on first-order source rows

On a grammar of ordinary base parameters, a constructor/metavariable tree
has no abstraction slot to expand, binder to capture, substitution redex,
or collection literal to rekind. These are properties of the input syntax;
they do not require running the target control-table checker.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open CoreReduction
open LanguageDef.ModuleSource

abbrev BaseParams (ps : List TermParam) :=
  ∀ p ∈ ps, ∃ name sort, p = TermParam.simple name (.base sort)

def BaseGrammar (l : LanguageDef.Source) := ∀ g ∈ l.terms, BaseParams g.params

def FirstOrderRows (l : LanguageDef.Source) := ∀ r ∈ l.rewrites, r.premises = [] ∧ FirstOrder r.left ∧ FirstOrder r.right

private theorem params_base {l : LanguageDef.Source} (base : BaseGrammar l) (head : String) : BaseParams (paramsOf l head) := by
  unfold paramsOf
  cases h : l.terms.find? (fun row => row.label == head) with
  | none => simp [BaseParams]
  | some g => exact base g (List.mem_of_find?_eq_some h)

private theorem canonical {l : LanguageDef.Source} (base : BaseGrammar l) : canonicalGrammar l = l := by
  have same : l.terms.map canonicalGrammarRule = l.terms := by
    apply List.map_eq_self_iff.mpr
    intro g mem
    have ps : g.params.map canonicalParam = g.params.map (fun p => (p,[])) := by
      apply List.map_congr_left
      intro p inside
      obtain ⟨nm,ty,rfl⟩ := base g mem p inside
      rfl
    have dropped : ((g.params.map canonicalParam).flatMap (·.2)) = [] := by
      rw [ps]
      apply List.flatMap_eq_nil_iff.mpr
      intro entry present
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
      rfl
    rw [canonicalGrammarRule_eq,dropped,pruneItems_nil,ps]
    simp [Function.comp_def]
  simp [canonicalGrammar,same]

private theorem slots_children {l : LanguageDef.Source} (xs : List Pattern) (all : ∀ t ∈ xs, slotDepths l 0 t = []) :
    slotList l xs = [] ∧ ∀ ps, BaseParams ps → slotArguments l ps xs = [] := by
  induction xs with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨list,rest⟩ := ih (fun x mem => all x (List.mem_cons_of_mem _ mem))
    have head := all t List.mem_cons_self
    refine ⟨by simp [slotList,head,list],?_⟩
    intro ps base
    cases ps with
    | nil => exact (by simpa only [slotArguments,head,List.nil_append] using rest [] (by simp [BaseParams]))
    | cons p ps =>
      obtain ⟨nm,ty,rfl⟩ := base p List.mem_cons_self
      simpa only [slotArguments,slotDepth,head,List.nil_append] using rest ps (fun q mem => base q (List.mem_cons_of_mem _ mem))

private theorem eta_children {l : LanguageDef.Source} (xs : List Pattern) (all : ∀ t ∈ xs, etaLong l [] 0 t = t) :
    etaList l [] xs = xs ∧ ∀ ps, BaseParams ps → etaArguments l [] ps xs = xs := by
  induction xs with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨list,rest⟩ := ih (fun x mem => all x (List.mem_cons_of_mem _ mem))
    have head := all t List.mem_cons_self
    refine ⟨by simp [etaList,head,list],?_⟩
    intro ps base
    cases ps with
    | nil => simp only [etaArguments,head,rest [] (by simp [BaseParams])]
    | cons p ps =>
      obtain ⟨nm,ty,rfl⟩ := base p List.mem_cons_self
      simp only [etaArguments,slotDepth,head,rest ps (fun q mem => base q (List.mem_cons_of_mem _ mem))]

private theorem scope_children {l : LanguageDef.Source} (xs : List Pattern) (all : ∀ t ∈ xs, etaLong l [] 0 t = t) :
    etaScope l [] xs = xs := by
  cases xs with
  | nil => rfl
  | cons t ts =>
    have first := all t List.mem_cons_self
    have tail := (eta_children ts (fun x mem => all x (List.mem_cons_of_mem _ mem))).1
    cases t <;> simp only [etaScope,tail,first,List.lookup_nil,Option.getD_none,wrapBinders]

private theorem kind_children (l : LanguageDef.Source) (xs : List Pattern)
    (all : ∀ t ∈ xs, ∀ wanted, CollectionLiteralKinds.rekind l wanted t = t) :
    ∀ ps, CollectionLiteralKinds.rekindArguments l ps xs = xs := by
  induction xs with
  | nil => intro ps; rfl
  | cons t ts ih =>
    intro ps
    simp only [CollectionLiteralKinds.rekindArguments,all t List.mem_cons_self,ih (fun x mem => all x (List.mem_cons_of_mem _ mem))]

private theorem node_unchanged (head : String) (xs : List Pattern) (ts : ∀ p ∈ xs, FirstOrder p) :
    applicationOf head xs = .apply head xs := by
  unfold applicationOf
  split
  · cases xs with
    | nil => rfl
    | cons t ts' =>
      have first := ts t List.mem_cons_self
      cases ts' with
      | nil => rfl
      | cons u tail =>
        cases tail with
        | cons => rfl
        | nil => cases first <;> rfl
  · rfl

private structure Unchanged (l : LanguageDef.Source) (p : Pattern) : Prop where
  free : Match.binderFree p = true
  slots : slotDepths l 0 p = []
  eta : etaLong l [] 0 p = p
  names : bindNames [] p = p
  explicit : explicitSubst p = p
  kind : ∀ k wanted, CollectionLiteralKinds.rekind k wanted p = p

private theorem all_unchanged {l : LanguageDef.Source} (base : BaseGrammar l) {p : Pattern} (ordinary : FirstOrder p) :
    Unchanged l p := by
  induction ordinary with
  | metavariable x => exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | constructor h xs children ih =>
    have sl := slots_children xs (fun x mem => (ih x mem).slots)
    have eta := eta_children xs (fun x mem => (ih x mem).eta)
    have names : xs.map (bindNames []) = xs := List.map_eq_self_iff.mpr (fun x mem => (ih x mem).names)
    have exp : xs.map explicitSubst = xs := List.map_eq_self_iff.mpr (fun x mem => (ih x mem).explicit)
    have free : Match.binderFreeList xs = true := by
      have all : ∀ x ∈ xs, Match.binderFree x = true := fun x mem => (ih x mem).free
      clear children ih sl eta names exp
      induction xs with
      | nil => rfl
      | cons t ts other => exact Bool.and_eq_true_iff.mpr ⟨all _ List.mem_cons_self,other (fun x mem => all x (List.mem_cons_of_mem _ mem))⟩
    refine ⟨free,?_,?_,?_,?_,?_⟩
    · simp [slotDepths,sl.1,sl.2 _ (params_base base h)]
    · simp [etaLong,scope_children xs (fun x mem => (ih x mem).eta),eta.2 _ (params_base base h)]
    · simp [bindNames,names]
    · simp [explicitSubst,exp,node_unchanged h xs children]
    · intro k wanted
      exact congrArg (Pattern.apply h) (kind_children k xs (fun x mem => (ih x mem).kind k) _)

/-- The four syntax transformations that follow flattening leave every raw
rewrite unchanged on this first-order, ordinary-parameter fragment. -/
theorem represented_eq_flatten (name : String) (v : Value) (base : BaseGrammar (flatten name v))
    (ordinary : FirstOrderRows (flatten name v)) :
    (represent name v).rewrites = (flatten name v).rewrites := by
  let l := flatten name v
  have stable (r : RewriteRule) (mem : r ∈ l.rewrites) :
      etaLongRule l r = r ∧ bindNamesRule r = r ∧ explicitSubstRule r = r ∧ ∀ k, CollectionLiteralKinds.rekindRule k r = r := by
    obtain ⟨empty,a,b⟩ := ordinary r mem
    have left := all_unchanged base a
    have right := all_unchanged base b
    change Unchanged l r.left at left
    change Unchanged l r.right at right
    have restore : {r with premises := []} = r := by rw [←empty]
    simp [etaLongRule,bindNamesRule,explicitSubstRule,CollectionLiteralKinds.rekindRule,empty,left.slots,left.eta,
      right.eta,left.names,right.names,left.explicit,right.explicit,left.kind,right.kind,restore]
  have e := List.map_eq_self_iff.mpr (fun r mem => (stable r mem).1)
  have n := List.map_eq_self_iff.mpr (fun r mem => (stable r mem).2.1)
  have a := List.map_eq_self_iff.mpr (fun r mem => (stable r mem).2.2.1)
  have kinds (k : LanguageDef.Source) := List.map_eq_self_iff.mpr (fun r mem => (stable r mem).2.2.2 k)
  unfold represent normalizeSyntax
  rw [canonical base]
  change (((l.rewrites.map (etaLongRule l)).map bindNamesRule).map explicitSubstRule).map _ = _
  rw [e,n,a,kinds]

theorem specified_of_first_order {l : LanguageDef.Source} (base : BaseGrammar l) (ordinary : FirstOrderRows l) :
    l.rewrites.all CheckedBindingRead.alreadySpecified = true := by
  apply List.all_eq_true.mpr
  intro r mem
  obtain ⟨empty,a,b⟩ := ordinary r mem
  have lf := (all_unchanged base a).free
  have rf := (all_unchanged base b).free
  have restore : {r with premises := []} = r := by rw [←empty]
  have canonicalRow : r.eraseBinderMetadata = r := by
    simp [RewriteRule.eraseBinderMetadata,empty,Pattern.eraseBinderMetadata_of_binderFree lf,Pattern.eraseBinderMetadata_of_binderFree rf,restore]
  simp [CheckedBindingRead.alreadySpecified,canonicalRow,lf,rf,empty]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
