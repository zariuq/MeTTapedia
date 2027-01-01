module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReadBindings
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Representing a guest contraction under the generated control tags

A guest whose binder positions are already filled, whose names are
resolved, and whose applications use their explicit-substitution form
retains its operational row when embedded under the machine constructor.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open SourceInventory
open LanguageDef.ModuleSource
open private params_found from Mettapedia.GSLT.Compilation.EvaluationBindingSourceFrames
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

/-- Fixed points of the three guest spelling passes. This tests the source
pattern against its own signature, before it acquires a machine address. -/
def RepresentedGuest (l : LanguageDef.Source) (x : Pattern) : Prop :=
  etaLong l [] 0 x = x ∧ bindNames [] x = x ∧ explicitSubst x = x

private theorem eta_extension {l : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    (regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead) {x : Pattern} (formed : LocatedSyntax l x) :
    ∀ seen depth, etaLong (rowPresentation l s) seen depth x = etaLong l [] depth x := by
  induction formed with
  | fvar | bvar => intros; rfl
  | lam b _ ih => intro seen depth; simp [etaLong,ih]
  | multi a ns _ ih => intro seen depth; simp [etaLong,ih]
  | subst _ _ ih iv => intro seen depth; simp [etaLong,ih,iv]
  | app g mem xs children ih =>
    intro seen depth
    have old := params_found (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid) mem
    have new_ := params_found (DeclarationKeys.distinct_term_headers l s valid) (original_member mem)
    simp only [etaLong,beq_eq_false_iff_ne.mpr (regular g mem),Bool.false_eq_true,↓reduceIte,old,new_,Pattern.apply.injEq,true_and]
    suffices ∀ ps, (∀ p ∈ ps, BindingParameter p) →
        etaArguments (rowPresentation l s) seen ps xs = etaArguments l [] ps xs from this _ (params g mem)
    clear children
    induction xs with
    | nil => intro _ _; rfl
    | cons x xs rec_ =>
      intro ps good
      have tail := rec_ (fun t h => ih t (List.mem_cons_of_mem _ h))
      cases ps with
      | nil => simp only [etaArguments,ih x List.mem_cons_self,tail [] (by simp)]
      | cons p ps =>
        have head := good p List.mem_cons_self
        have rest := tail ps (fun z hz => good z (List.mem_cons_of_mem _ hz))
        cases p with
        | simple name ty => cases ty <;> first | contradiction | simp only [etaArguments,ih x List.mem_cons_self,rest]
        | abstractionNamed => simp only [etaArguments,ih x List.mem_cons_self,rest]
        | multiAbstractionNamed => contradiction

private theorem rekind_settled {l : LanguageDef.Source} {x : Pattern} (formed : LocatedSyntax l x) :
    ∀ sig wanted, CollectionLiteralKinds.rekind sig wanted x = x := by
  induction formed with
  | fvar | bvar => intros; rfl
  | lam b _ ih => intro sig wanted; simp [CollectionLiteralKinds.rekind,ih]
  | multi a bs _ ih => intro sig wanted; simp [CollectionLiteralKinds.rekind,ih]
  | subst _ _ ih iv => intro sig wanted; simp [CollectionLiteralKinds.rekind,ih,iv]
  | app g _ xs children ih =>
    intro sig wanted
    change .apply g.label (CollectionLiteralKinds.rekindArguments sig _ xs) = Pattern.apply g.label xs
    congr 1
    generalize paramsOf sig g.label = ps
    clear children
    induction xs generalizing ps with
    | nil => rfl
    | cons x xs rec_ => simp only [CollectionLiteralKinds.rekindArguments,ih x List.mem_cons_self,
        rec_ (fun t ht => ih t (List.mem_cons_of_mem _ ht))]

private theorem ordinary_control (h : String) (inside : '_' ∈ h.toList) : h ≠ Pattern.evalHead := by
  intro eq
  rw [eq] at inside
  exact (by decide : '_' ∉ Pattern.evalHead.toList) inside

theorem represent_contraction {l : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p)
    (regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead)
    (r : RewriteRule) (quiet : r.premises = []) (left : LocatedSyntax l r.left) (right : LocatedSyntax l r.right)
    (leftForm : RepresentedGuest l r.left) (rightForm : RepresentedGuest l r.right)
    (idx : Nat) (root : String) (decl : root ∈ l.typeNames) :
    let n := layout l
    let w := contractionRule n r idx root (n.wrapperName r)
    representRow (rowPresentation l s) w = w := by
  let n := layout l
  let k := n.wrapperName r
  let w := contractionRule n r idx root k
  let sig := rowPresentation l s
  let row := fun h => constructorRow h n.state [baseParam "term" root,baseParam "kont" (n.kont root)]
  have fixed (h) (inside : h ∈ [n.reduce root,n.eval root]) :
      paramsOf sig h = [baseParam "term" root,baseParam "kont" (n.kont root)] := by
    have member : row h ∈ sig.terms := fixed_member decl (by
      simp at inside; rcases inside with rfl | rfl <;> simp [row,sortCtors,n])
    exact params_found (DeclarationKeys.distinct_term_headers l s valid) member
  have notSpecial (h) (inside : h ∈ [n.reduce root,n.eval root]) : h ≠ Pattern.evalHead := by
    simp at inside
    rcases inside with rfl | rfl
    · exact ordinary_control _ (by simp [Layout.reduce,String.toList_append])
    · exact ordinary_control _ (by simp [Layout.eval,String.toList_append])
  have wrapped (h) (inside : h ∈ [n.reduce root,n.eval root]) (x : Pattern) (good : LocatedSyntax l x)
      (stable : RepresentedGuest l x) (seen : List (String × Nat)) :
      let p := Pattern.apply h [x,.fvar k]
      CollectionLiteralKinds.rekind sig none (explicitSubst (bindNames [] (etaLong sig seen 0 p))) = p := by
    have eta : etaLong sig seen 0 x = x := (eta_extension s valid params regular good seen 0).trans stable.1
    simp [etaLong,etaArguments,notSpecial h inside,fixed h inside,baseParam,slotDepth,wrapBinders,eta,
      bindNames,stable.2.1,explicitSubst,applicationOf,stable.2.2,CollectionLiteralKinds.rekind,
      CollectionLiteralKinds.rekindArguments,rekind_settled good]
  have atLeft := wrapped _ List.mem_cons_self r.left left leftForm (slotDepths sig 0 w.left)
  have atRight := wrapped (n.eval root) (by simp) r.right right rightForm (slotDepths sig 0 w.left)
  change CollectionLiteralKinds.rekind sig none (explicitSubst (bindNames [] (etaLong sig (slotDepths sig 0 w.left) 0 w.left))) = w.left at atLeft
  change CollectionLiteralKinds.rekind sig none (explicitSubst (bindNames [] (etaLong sig (slotDepths sig 0 w.left) 0 w.right))) = w.right at atRight
  have no : w.premises = [] := quiet
  change representRow sig w = w
  simp only [representRow,CollectionLiteralKinds.rekindRule,explicitSubstRule,bindNamesRule,etaLongRule,atLeft,atRight,no,List.map_nil]
  rw [←no]

#print axioms represent_contraction
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
