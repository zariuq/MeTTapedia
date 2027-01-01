module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance

/-!
# Collection operations in an open typing context

The applied grammar gives each operation its own head. At a bare
declaration a collection argument written out in full can be stored
without that head. This section characterizes the image on typed terms,
including binder parameters and remainders. There can be several lifts
of the same term. A lifted term records which operation actually formed
it. No rule here chooses the first lift.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSpelling

open Mettapedia.OSLF.MeTTaIL Syntax
open CoreReduction (unwrap bareLabels unwrap_apply_collection)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling

variable {l : LanguageDef.Source} {r : GrammarRule} {k : CollType} {a : CollectionAlgebra}

abbrev named (r : GrammarRule) := {r with collectionRepresentation := CollectionRepresentation.wrapped}

theorem member (declared : r ∈ l.terms) : named r ∈ (wrappedGrammar l).terms :=
  List.mem_map_of_mem declared

theorem applied (r : GrammarRule) : ¬ UsesBareCollection (named r) := by
  simp [UsesBareCollection,GrammarRule.bareParams]

theorem lookup (valid : l.validate = []) (declared : r ∈ l.terms) {n : String} {t : TypeExpr}
    (shape : r.bareParams = [.simple n (.collection k t)]) :
    (bareLabels l).lookup r.label = some k := by
  cases h : (bareLabels l).lookup r.label with
  | some j => rw [bareLabels_lookup_eq_some valid declared shape h]
  | none =>
    have listed : (r.label,k) ∈ bareLabels l := List.mem_filterMap.mpr ⟨r,declared,by simp [shape]⟩
    have := List.lookup_eq_none_iff.mp h _ listed
    simp at this

theorem leaves_head (valid : l.validate = []) (declared : r ∈ l.terms)
    (ordinary : ¬ UsesBareCollection r) (xs : List Pattern) :
    unwrap (bareLabels l) (.apply r.label xs) = .apply r.label (xs.map (unwrap (bareLabels l))) := by
  rw [unwrap, bareLabels_lookup_eq_none valid declared ordinary,CoreReduction.unwrapList_eq_map]

theorem leaves_binding {p : TermParam} {x : Pattern} {keys : List (String × CollType)}
    (form : MatchesParameterRepresentation p (unwrap keys x)) :
    MatchesParameterRepresentation p x := by
  cases x with
  | apply =>
    rw [unwrap] at form
    split at form
    · split at form <;> cases p <;> simp [MatchesParameterRepresentation] at form ⊢
    · cases p <;> simp [MatchesParameterRepresentation] at form ⊢
  | _ => cases p <;> simp [unwrap,MatchesParameterRepresentation] at form ⊢

mutual
/-- Each typed term admits an applied spelling. The lifting follows
the actual constructor chosen in its derivation. -/
theorem lift_term (valid : l.validate = []) {F : FreeTypeContext} {Γ : List TypeExpr}
    {x : Pattern} {t : TypeExpr} (h : HasType l F Γ x t) :
    ∃ y, HasType (wrappedGrammar l) F Γ y t ∧ unwrap (bareLabels l) y = x := by
  cases h with
  | bvar seen => exact ⟨_,.bvar seen,unwrap_bvar ..⟩
  | fvar seen => exact ⟨_,.fvar seen,unwrap_fvar ..⟩
  | @constructor _ r _ declared ordinary args =>
    obtain ⟨ys,forms,rfl⟩ := lift_args valid args
    exact ⟨_,.constructor (rule := named r) (member declared) (applied _) forms,leaves_head valid declared ordinary ys⟩
  | lambda body =>
    obtain ⟨_,formed,rfl⟩ := lift_term valid body
    exact ⟨_,.lambda formed,unwrap_lambda ..⟩
  | multiLambda body =>
    obtain ⟨_,formed,rfl⟩ := lift_term valid body
    exact ⟨_,.multiLambda formed,unwrap_multiLambda ..⟩
  | subst body arg =>
    obtain ⟨_,b,rfl⟩ := lift_term valid body
    obtain ⟨_,u,rfl⟩ := lift_term valid arg
    exact ⟨_,.subst b u,unwrap_subst ..⟩
  | collection elems =>
    obtain ⟨_,forms,rfl⟩ := lift_elements valid elems
    exact ⟨_,.collection forms,unwrap_collection ..⟩
  | @collectionConstructor _ r name k _ rest ty declared shape elems =>
    obtain ⟨ys,forms,rfl⟩ := lift_elements valid elems
    refine ⟨.apply r.label [.collection k ys rest],.constructor (rule := named r) (member declared) (applied _) ?_,
      unwrap_apply_collection (lookup valid declared shape) (kind := k) ?_⟩
    · change ArgumentsHaveTypes _ _ _ _ r.params
      rw [((GrammarRule.bareParams_cons_iff _ _ _).mp shape).2]
      exact .cons (by simp [MatchesParameterRepresentation]) rfl (.collection forms) .nil
    · simp only [List.map_cons,List.map_nil,unwrap_collection]
termination_by sizeOf x

theorem lift_args (valid : l.validate = []) {F : FreeTypeContext} {Γ : List TypeExpr}
    {xs : List Pattern} {ps : List TermParam} (h : ArgumentsHaveTypes l F Γ xs ps) :
    ∃ ys, ArgumentsHaveTypes (wrappedGrammar l) F Γ ys ps ∧
      ys.map (unwrap (bareLabels l)) = xs := by
  cases h with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons shape ty head tail =>
    obtain ⟨_,x,rfl⟩ := lift_term valid head
    obtain ⟨_,ys,rfl⟩ := lift_args valid tail
    exact ⟨_,.cons (leaves_binding shape) ty x ys,rfl⟩
termination_by sizeOf xs

theorem lift_elements (valid : l.validate = []) {F : FreeTypeContext} {Γ : List TypeExpr}
    {xs : List Pattern} {t : TypeExpr} (h : ElementsHaveType l F Γ xs t) :
    ∃ ys, ElementsHaveType (wrappedGrammar l) F Γ ys t ∧
      ys.map (unwrap (bareLabels l)) = xs := by
  cases h with
  | nil => exact ⟨[],.nil _ _,rfl⟩
  | cons head tail =>
    obtain ⟨_,x,rfl⟩ := lift_term valid head
    obtain ⟨_,ys,rfl⟩ := lift_elements valid tail
    exact ⟨_,.cons x ys,rfl⟩
termination_by sizeOf xs
end

/-- A bare label applied to an unknown whole collection cannot yet be
omitted. A written literal, including one with a remainder, can. -/
abbrev projects (l : LanguageDef.Source) (x : Pattern) :=
  appliesBare (bareLabels l) (unwrap (bareLabels l) x) = false

mutual
theorem project_term (valid : l.validate = []) {F : FreeTypeContext} {Γ : List TypeExpr}
    {x : Pattern} {t : TypeExpr} (h : HasType (wrappedGrammar l) F Γ x t) (ok : projects l x) :
    HasType l F Γ (unwrap (bareLabels l) x) t := by
  unfold projects at ok
  cases h with
  | bvar seen => rw [unwrap_bvar]; exact .bvar seen
  | fvar seen => rw [unwrap_fvar]; exact .fvar seen
  | @constructor _ op args decl _ terms =>
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp decl
    dsimp only at ok terms ⊢
    by_cases bare : UsesBareCollection r
    · obtain ⟨name,k,t,shape⟩ := bare
      have tag := lookup valid mem shape
      rw [((GrammarRule.bareParams_cons_iff _ _ _).mp shape).2] at terms
      cases terms with
      | cons _ typed field tail =>
        cases tail
        simp only [parameterType?,Option.some.injEq] at typed
        subst_vars
        cases field with
        | @collection _ k xs rest t elems =>
          have image := unwrap_apply_collection (arguments := [.collection k xs rest])
            (kind := k) (elements := xs.map (unwrap (bareLabels l))) (rest := rest)
            tag (by simp only [List.map_cons,List.map_nil,unwrap_collection])
          rw [image] at ok ⊢
          exact .collectionConstructor mem shape (project_elements valid elems ok)
        | bvar _ | fvar _ | subst =>
          simp [unwrap,tag,appliesBare] at ok
    · rw [leaves_head valid mem bare] at ok ⊢
      have clean := (Bool.or_eq_false_iff.mp ok).2
      exact .constructor mem bare (project_args valid terms clean)
  | lambda body =>
    rw [unwrap_lambda] at ok ⊢
    exact .lambda (project_term valid body ok)
  | multiLambda body =>
    rw [unwrap_multiLambda] at ok ⊢
    exact .multiLambda (project_term valid body ok)
  | subst body arg =>
    rw [unwrap_subst] at ok ⊢
    simp only [appliesBare,Bool.or_eq_false_iff] at ok
    exact .subst (project_term valid body ok.1) (project_term valid arg ok.2)
  | collection elems =>
    rw [unwrap_collection] at ok ⊢
    exact .collection (project_elements valid elems ok)
  | collectionConstructor mem shape _ =>
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    simp [GrammarRule.bareParams] at shape
termination_by sizeOf x

theorem project_args (valid : l.validate = []) {F : FreeTypeContext} {Γ : List TypeExpr}
    {xs : List Pattern} {ps : List TermParam} (h : ArgumentsHaveTypes (wrappedGrammar l) F Γ xs ps)
    (ok : appliesBareList (bareLabels l) (xs.map (unwrap (bareLabels l))) = false) :
    ArgumentsHaveTypes l F Γ (xs.map (unwrap (bareLabels l))) ps := by
  cases h with
  | nil => exact .nil
  | cons shape ty head tail =>
    simp only [List.map_cons,appliesBareList,Bool.or_eq_false_iff] at ok ⊢
    exact .cons (matchesParameterRepresentation_unwrap shape) ty (project_term valid head ok.1)
      (project_args valid tail ok.2)
termination_by sizeOf xs

theorem project_elements (valid : l.validate = []) {F : FreeTypeContext} {Γ : List TypeExpr}
    {xs : List Pattern} {t : TypeExpr} (h : ElementsHaveType (wrappedGrammar l) F Γ xs t)
    (ok : appliesBareList (bareLabels l) (xs.map (unwrap (bareLabels l))) = false) :
    ElementsHaveType l F Γ (xs.map (unwrap (bareLabels l))) t := by
  cases h with
  | nil => exact .nil _ _
  | cons head tail =>
    simp only [List.map_cons,appliesBareList,Bool.or_eq_false_iff] at ok ⊢
    exact .cons (project_term valid head ok.1) (project_elements valid tail ok.2)
termination_by sizeOf xs
end

theorem typing_iff (valid : l.validate = []) {F : FreeTypeContext} {Γ : List TypeExpr}
    {x : Pattern} {t : TypeExpr} :
    HasType l F Γ x t ↔
      ∃ y, HasType (wrappedGrammar l) F Γ y t ∧ projects l y ∧ unwrap (bareLabels l) y = x := by
  constructor
  · intro h
    obtain ⟨y,formed,e⟩ := lift_term valid h
    exact ⟨y,formed,by rw [projects,e]; exact hasType_appliesBare valid h,e⟩
  · rintro ⟨_,h,ok,rfl⟩
    exact project_term valid h ok

#print axioms typing_iff

end Mettapedia.GSLT.Compilation.Correctness.CollectionSpelling
