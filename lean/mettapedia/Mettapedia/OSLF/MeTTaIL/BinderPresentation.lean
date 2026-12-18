module

public import Mettapedia.OSLF.MeTTaIL.CoreReductionRows
public import Mettapedia.OSLF.MeTTaIL.ScopedStepPremise

/-!
# Lexical binding and the comparison of presentations

A spelling may be changed uniformly provided the free names stay
fixed. Lookup still chooses the nearest binder, including in a group
with repeated labels. The resulting terms agree up to alpha-renaming
even after application, explicit substitution and use in an open
context. Constructor labels and collection tails are never looked up
as names of binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax
open ContextSubstitution (Assignment substitute)

abbrev Labels := List (Option String)

theorem nearest {x : String} (inner outer : Labels) (outside : some x ∉ inner) :
    resolve (inner ++ some x :: outer) (.fvar x) = .bvar inner.length := by
  have found : (inner ++ some x :: outer).findIdx? (· == some x) = some inner.length := by
    induction inner with
    | nil => simp [List.findIdx?_cons]
    | cons h t ih =>
      have first : h ≠ some x := fun eq => outside (eq ▸ List.mem_cons_self)
      have rest : some x ∉ t := fun mem => outside (List.mem_cons_of_mem _ mem)
      simp [List.findIdx?_cons,first,ih rest]
  rw [resolve_fvar,found]

theorem not_bound {x : String} (names : Labels) (missing : some x ∉ names) :
    resolve names (.fvar x) = .fvar x := by
  have absent : names.findIdx? (· == some x) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro label mem
    simp
    exact fun eq => missing (eq ▸ mem)
  rw [resolve_fvar,absent]

theorem resolve_twice (names : Labels) (p : Pattern) :
    resolve names (resolve names p) = resolve names p := by
  unfold resolve
  rw [BinderReading.bindNames_explicitSubst _ (BinderReading.bindNames_bindNames p names),
    ExplicitSubstitution.explicitSubst_explicitSubst]

theorem applicationSubst_projection : ∀ f a : Pattern,
    (applicationSubst? f a).map Pattern.eraseBinderMetadata =
      applicationSubst? f.eraseBinderMetadata a.eraseBinderMetadata
  | .lambda ..,_ => rfl
  | .multiLambda 0 ..,_ => rfl
  | .multiLambda 1 ..,_ => rfl
  | .multiLambda (_+2) ..,_ => rfl
  | .subst f t,a => by
    have body := applicationSubst_projection f (Substitution.liftBVars 0 1 a)
    rw [eraseBinderMetadata_liftBVars] at body
    simp only [applicationSubst?,Pattern.eraseBinderMetadata,← body,Option.map_map]
    rfl
  | .apply ..,_ | .collection ..,_ | .fvar ..,_ | .bvar ..,_ => rfl

theorem application_projection (label : String) (ps : List Pattern) :
    (applicationOf label ps).eraseBinderMetadata =
      applicationOf label (ps.map Pattern.eraseBinderMetadata) := by
  by_cases head : label = Pattern.evalHead
  · subst label
    match ps with
    | [] | [_] | _::_::_::_ => simp [applicationOf,Pattern.eraseBinderMetadata]
    | [f,a] =>
      simp only [List.map_cons,List.map_nil,applicationOf_evalHead,← applicationSubst_projection]
      cases applicationSubst? f a <;> rfl
  · simp [applicationOf,head,Pattern.eraseBinderMetadata]

theorem explicit_projection (p : Pattern) :
    (explicitSubst p).eraseBinderMetadata = explicitSubst p.eraseBinderMetadata := by
  induction p using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rfl
  | happly label args ih =>
    simp only [explicitSubst,application_projection,Pattern.eraseBinderMetadata,
      Pattern.eraseBinderMetadataList_eq_map,explicitSubstList_eq_map,List.map_map]
    exact congrArg (applicationOf label) (List.map_congr_left ih)
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [explicitSubst,Pattern.eraseBinderMetadata,ih]
  | hsubst _ _ left right =>
    simp only [explicitSubst,Pattern.eraseBinderMetadata,left,right]
  | hcollection k es tail ih =>
    simp only [explicitSubst,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      explicitSubstList_eq_map,List.map_map]
    exact congrArg (fun xs => Pattern.collection k xs tail) (List.map_congr_left ih)

theorem resolve_projection (names : Labels) (p : Pattern) :
    (resolve names p).eraseBinderMetadata = explicitSubst (bindNames names p).eraseBinderMetadata :=
  explicit_projection _

mutual
def relabel (f : String → String) : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar (f x)
  | .apply op args => .apply op (relabelList f args)
  | .lambda label p => .lambda (label.map f) (relabel f p)
  | .multiLambda n labels p => .multiLambda n (labels.map f) (relabel f p)
  | .subst p t => .subst (relabel f p) (relabel f t)
  | .collection k xs rest => .collection k (relabelList f xs) rest

def relabelList (f : String → String) : List Pattern → List Pattern
  | [] => []
  | p :: ps => relabel f p :: relabelList f ps
end

theorem relabelList_map (f : String → String) (ps : List Pattern) :
    relabelList f ps = ps.map (relabel f) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp only [relabelList,List.map_cons,ih]

variable {f : String → String}

theorem lookup_relabel (one : Function.Injective f) (names : Labels) (x : String) :
    (names.map (Option.map f)).findIdx? (· == some (f x)) =
      names.findIdx? (· == some x) := by
  induction names with
  | nil => rfl
  | cons head _ ih =>
    cases head <;> simp [List.findIdx?_cons,ih,one.eq_iff]

theorem opened_relabel (f : String → String) (n : Nat) (xs : List String) (p : Pattern) :
    opened (.multiLambda n (xs.map f) (relabel f p)) =
      (opened (.multiLambda n xs p)).map (Option.map f) := by
  simp only [opened,List.length_map]
  split <;> simp [List.map_reverse,Function.comp_def]

theorem bind_relabel (one : Function.Injective f) (p : Pattern) (names : Labels) :
    bindNames (names.map (Option.map f)) (relabel f p) = relabel f (bindNames names p) := by
  induction p using Pattern.inductionOn generalizing names with
  | hbvar => rfl
  | hfvar x =>
    simp only [relabel,bindNames,lookup_relabel one]
    split <;> rfl
  | happly op args ih =>
    simp only [relabel,bindNames,bindNamesList_eq_map,relabelList_map,List.map_map]
    exact congrArg (Pattern.apply op) (List.map_congr_left (fun x mem => ih x mem _))
  | hlambda name _ ih =>
    exact congrArg (Pattern.lambda (name.map f)) (ih (name::names))
  | hmultiLambda n xs p ih =>
    simp only [relabel,bindNames,opened_relabel,← List.map_append]
    exact congrArg (Pattern.multiLambda n (xs.map f)) (ih _)
  | hsubst _ _ lhs rhs =>
    exact congrArg₂ Pattern.subst (lhs (none::names)) (rhs names)
  | hcollection k _ tail ih =>
    simp only [relabel,bindNames,bindNamesList_eq_map,relabelList_map,List.map_map]
    exact congrArg (fun xs => Pattern.collection k xs tail)
      (List.map_congr_left (fun x mem => ih x mem _))

theorem alpha_relabel (p : Pattern) (free : ∀ x ∈ p.freeFvarNames, f x = x) :
    (relabel f p).AlphaEquiv p := by
  unfold Pattern.AlphaEquiv
  induction p using Pattern.inductionOn with
  | hbvar => rfl
  | hfvar x => exact congrArg Pattern.fvar (free x (by simp [Pattern.freeFvarNames]))
  | happly op args ih =>
    simp only [relabel,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      relabelList_map,List.map_map]
    apply congrArg (Pattern.apply op)
    apply List.map_congr_left
    intro t member
    refine ih t member (fun x inside => free x ?_)
    rw [Pattern.freeFvarNames,Pattern.freeFvarNamesList_eq_flatMap]
    exact List.mem_flatMap.mpr ⟨t,member,inside⟩
  | hlambda _ _ ih => exact congrArg (Pattern.lambda none) (ih free)
  | hmultiLambda n _ _ ih => exact congrArg (Pattern.multiLambda n []) (ih free)
  | hsubst p t lhs rhs =>
    exact congrArg₂ Pattern.subst (lhs fun x h => free x (List.mem_append_left _ h))
      (rhs fun x h => free x (List.mem_append_right _ h))
  | hcollection k xs tail ih =>
    simp only [relabel,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      relabelList_map,List.map_map]
    apply congrArg (fun ys => Pattern.collection k ys tail)
    apply List.map_congr_left
    intro t member
    refine ih t member (fun x inside => free x ?_)
    rw [Pattern.freeFvarNames,Pattern.freeFvarNamesList_eq_flatMap]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,member,inside⟩)

theorem resolve_alpha (one : Function.Injective f) (p : Pattern) (names : Labels)
    (free : ∀ x ∈ (bindNames names p).freeFvarNames, f x = x) :
    (resolve (names.map (Option.map f)) (relabel f p)).AlphaEquiv (resolve names p) := by
  rw [Pattern.AlphaEquiv,resolve_projection,resolve_projection,bind_relabel one]
  exact congrArg explicitSubst (alpha_relabel _ free)

theorem substitution_alpha (one : Function.Injective f) (p : Pattern) (names : Labels)
    (free : ∀ x ∈ (bindNames names p).freeFvarNames, f x = x)
    (first second : Assignment) (actual : ∀ i, (first i).AlphaEquiv (second i)) :
    (substitute first (resolve (names.map (Option.map f)) (relabel f p))).AlphaEquiv
      (substitute second (resolve names p)) := by
  unfold Pattern.AlphaEquiv at *
  rw [eraseBinderMetadata_substitute,eraseBinderMetadata_substitute,funext actual]
  exact congrArg (substitute _) (resolve_alpha one p names free)

end Mettapedia.OSLF.MeTTaIL.CoreReduction

#print axioms Mettapedia.OSLF.MeTTaIL.CoreReduction.nearest
#print axioms Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve_twice
#print axioms Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve_alpha
#print axioms Mettapedia.OSLF.MeTTaIL.CoreReduction.substitution_alpha
