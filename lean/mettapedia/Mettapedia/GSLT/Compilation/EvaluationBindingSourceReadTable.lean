module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadRows
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceTable
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceTable
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadRepresentation
import all Mettapedia.GSLT.Compilation.EvaluationSourceContractions

/-! # Exact contraction selection after the public module reader

The selected guest names and occurrence declarations are already explicit.
Other control rows may acquire their declarations from binder names.
Filtering the actually read module retains precisely the ordered guest
contractions, including different results from overlapping source rows.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource
open SourceInventory
open Administration (operationalRow rawRows ControlShape possibleHead)
open private ordinary_control from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadRepresentation
open private control_head headers_ne from Mettapedia.GSLT.Compilation.EvaluationSourceContractions
open private contraction_law from Mettapedia.GSLT.Compilation.EvaluationBindingSourceTable

structure SettledRow (l : LanguageDef.Source) (r : RewriteRule) : Prop where
  specified : CheckedBindingRead.alreadySpecified r = true
  left : LocatedSyntax l r.left
  right : LocatedSyntax l r.right
  leftForm : RepresentedGuest l r.left
  rightForm : RepresentedGuest l r.right

private theorem outer_head (l : LanguageDef.Source) (r : RewriteRule) {h : String} {xs : List Pattern}
    (shape : r.left = .apply h xs) (ordinary : h ≠ Pattern.evalHead) :
    ∃ ys, (representRow l r).left.eraseBinderMetadata = .apply h ys := by
  simp [representRow,CollectionLiteralKinds.rekindRule,explicitSubstRule,bindNamesRule,etaLongRule,shape,
    etaLong,ordinary,bindNames,explicitSubst,applicationOf,CollectionLiteralKinds.rekind,Pattern.eraseBinderMetadata]

private def pick (q : ControlShape) (r : RewriteRule) :=
  if q.admits r.left then some (operationalRow r) else none

private theorem list_pick (q : ControlShape) (rs : List RewriteRule) :
    rs.filterMap (pick q) = (rs.filter (fun r => q.admits r.left)).map operationalRow := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : q.admits r.left <;> simp [h,pick,ih]

private theorem dismiss {head sort h : String} (n : Layout) (different : h ≠ n.reduce sort) (xs : List Pattern) :
    (ControlShape.first (n.reduce sort) head).admits (.apply h xs) = false := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys => cases ys <;> simp [ControlShape.admits,different]

private theorem transport (q : ControlShape) (sig : LanguageDef.Source) (xs ys : List RewriteRule)
    (read : List.Forall₂ ReadRow (xs.map (representRow sig)) ys)
    (row : ∀ a ∈ xs, ∀ b, ReadRow (representRow sig a) b → pick q b = pick q a) :
    ys.filterMap (pick q) = xs.filterMap (pick q) := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons a xs ih =>
    cases read with
    | cons here rest =>
      simp only [List.filterMap_cons,row a List.mem_cons_self _ here]
      rw [ih _ rest (fun v mem => row v (List.mem_cons_of_mem _ mem))]

private theorem read_table {l : LanguageDef.Source} {s : Spec} {c : Code} {e : ModuleProgram.Entry}
    (valid : l.validate = []) (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    (regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead) (quiet : ∀ r ∈ l.rewrites, r.premises = [])
    (settled : ∀ r ∈ l.rewrites, SettledRow l r)
    (place : ∀ r ∈ l.rewrites, ∀ sort, .base sort ∈ Uniform.WellFormedCheck.ruleSorts l r → sort ∈ l.typeNames)
    (em : emitFor l s false = .ok c)
    (read : List.Forall₂ ReadRow ((rawRows c).map (representRow (rowPresentation l s))) e.language.eraseBinderMetadata.rewrites)
    (sort head : String) :
    let q := ControlShape.first ((layout l).reduce sort) head
    (e.language.eraseBinderMetadata.rewrites.filter (fun r => q.admits r.left)).map operationalRow =
      ((rawRows c).filter (fun r => q.admits r.left)).map operationalRow := by
  let n := layout l
  let sig := rowPresentation l s
  let q := ControlShape.first (n.reduce sort) head
  dsimp only
  rw [←list_pick,←list_pick]
  apply transport _ _ _ _ read
  intro r inside target pair
  have other {h xs} (shape : r.left = .apply h xs) (ordinary : h ≠ Pattern.evalHead) (ne : h ≠ n.reduce sort) :
      pick q target = pick q r := by
    obtain ⟨ys,form⟩ := outer_head sig r shape ordinary
    have hd : target.left = .apply h ys := pair.left.trans form
    simp [q,pick,hd,shape,dismiss n ne]
  rw [emitted_rows em] at inside
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at inside
  rcases inside with (controls | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp controls
    obtain ⟨ty,xs,h | h⟩ := control_head n s g (slots s g) ins
    · exact other h (ordinary_control _ (by simp [Layout.eval,String.toList_append])) (headers_ne n _ _ _ _ (by simp))
    · exact other h (ordinary_control _ (by simp [Layout.ret,String.toList_append])) (headers_ne n _ _ _ _ (by simp))
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt
    exact other (h := n.ret ty) rfl (ordinary_control _ (by simp [Layout.ret,String.toList_append])) (headers_ne n _ _ _ _ (by simp))
  · obtain ⟨⟨old,i⟩,atRule,one⟩ := List.mem_flatMap.mp wrap
    have mem := List.fst_mem_of_mem_zipIdx atRule
    obtain ⟨t,slot,rfl⟩ := List.mem_map.mp one
    obtain ⟨ty,it,eq⟩ := List.mem_filterMap.mp slot
    have there : t ∈ l.typeNames := by
      cases ty <;> try contradiction
      obtain rfl := Option.some.inj eq
      exact place old mem _ it
    have ok := settled old mem
    have norm := represent_contraction s valid params regular old (quiet old mem) ok.left ok.right ok.leftForm ok.rightForm i t there
    dsimp only at norm
    rw [norm] at pair
    have fields := pair.specified (specified_contraction n old i t ok.specified)
    have lhs := congrArg RewriteRule.left fields
    change target.left = (contractionRule (layout l) old i t ((layout l).wrapperName old)).left at lhs
    simp [pick,lhs,fields]

/-- Every public entry returned by the reader of a generated module has the
exact guest contraction relation at this head. Code emission and its checked
representation stage are obtained from the source conditions. -/
theorem public_contractions_iff {l : LanguageDef.Source} {s : Spec} (valid : l.validate = []) (empty : l.equations = [])
    (quiet : ∀ r ∈ l.rewrites, r.premises = []) (arity : BinderArity.first? l = none)
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    (regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead)
    (settled : ∀ r ∈ l.rewrites, SettledRow l r)
    (place : ∀ r ∈ l.rewrites, ∀ sort, .base sort ∈ Uniform.WellFormedCheck.ruleSorts l r → sort ∈ l.typeNames)
    (base : BaseSlotsFor l s) (located : LocatedRootsFor l) (heads : ∀ r ∈ l.rewrites, ∃ h args, r.left = .apply h args)
    (scopes : ResolvedSource l)
    {g : GrammarRule} (inLang : g ∈ l.terms)
    (qualify : ∀ r ∈ l.rewrites, possibleHead g.label r.left = true → contractionClass r = true)
    (aligned : Administration.Selected.check (layout l) l g.category g.label) :
    let n := layout l
    ∃ c repr, emitFor l s false = .ok c ∧ withEntry [] c.module_ CheckedViews.rows = .ok repr ∧
      ∀ e : ModuleProgram.Entry, ModuleProgram.read [] c.module_ = .ok e →
      ∀ (src dst : Engine.RelationEnv) (xs : List Pattern) (k out : Pattern),
        (ReferenceStep.Step dst e.language.eraseBinderMetadata (.apply (n.reduce g.category) [.apply g.label xs,k]) out ↔
          ∃ t, ReferenceStep.Step src l (.apply g.label xs) t ∧ out = .apply (n.eval g.category) [t,k]) ∧
        (ReferenceStep.Fixed.Step dst e.language.eraseBinderMetadata (.apply (n.reduce g.category) [.apply g.label xs,k]) out ↔
          ∃ t, ReferenceStep.Fixed.Step src l (.apply g.label xs) t ∧ out = .apply (n.eval g.category) [t,k]) := by
  obtain ⟨c,repr,em,stage,_,eqs,inv⟩ := binding_representation valid empty quiet arity params base located
  refine ⟨c,repr,em,stage,?_⟩
  intro e found src dst xs k out
  have direct := resolved_rows scopes quiet eqs (inv.trans (congrArg _ (emitted_rows em)))
  have table := read_table valid params regular quiet settled place em (inv ▸ reader_rows stage direct found) g.category g.label
  have candidates := SourceInventory.contraction_candidates em heads inLang
  let n := layout l
  let selected := l.rewrites.zipIdx.filter (fun ri => possibleHead g.label ri.1.left)
  let wrap := fun ri : RewriteRule × Nat => contractionRule n ri.1 ri.2 g.category (n.wrapperName ri.1)
  have checked : Administration.checkedTable n l e.language.eraseBinderMetadata g.category g.label (fun r _ => contractionClass r) = true := by
    change (selected.all (fun e => contractionClass e.1) &&
      (e.language.eraseBinderMetadata.rewrites.filter (fun r => (ControlShape.first (n.reduce g.category) g.label).admits r.left)).map operationalRow ==
        selected.map (fun p => operationalRow (wrap p))) = true
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact List.all_eq_true.mpr (fun ri hit => qualify ri.1 (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hit).1) (List.mem_filter.mp hit).2)
    · dsimp only at table candidates
      rw [table,candidates]
      simp [selected,wrap,n,List.map_map,Function.comp_def]
  exact ⟨Administration.Selected.contracts checked (contraction_law n g.category)
    aligned dst src xs k out (by simp) (by simp),
    Administration.checkedTable_step_iff checked (contraction_law n g.category) dst src xs k out⟩

#print axioms public_contractions_iff
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
