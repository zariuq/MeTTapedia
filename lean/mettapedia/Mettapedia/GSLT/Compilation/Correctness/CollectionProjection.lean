module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionSpelling
public import Mathlib.Data.List.Perm.Basic

/-!
# Collection equations and applied spelling

The unit and the nested operation in a law belong to the same declaration
as its head. Removing an authorized head is compatible with every law.
Conversely every generator on a compact representation has an applied
witness, with the same unit, permutation or occurrence of a nested operation.
This image statement does not assert uniqueness of the recovered head.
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
  {Γ : List TypeExpr} {t : TypeExpr} {x y : Pattern} {xs : List Pattern}

theorem algebra_iff : AlgebraRule (wrappedGrammar l) r k a ↔
    ∃ op, AlgebraRule l op k a ∧ r = named op := by
  constructor
  · intro h
    obtain ⟨op,declared,rfl⟩ := List.mem_map.mp h.authored
    refine ⟨op,⟨declared, h.declared, h.selfSorted, ?_⟩,rfl⟩
    intro u unit
    obtain ⟨_,mem,label,sort,params⟩ := h.unitAuthored u unit
    obtain ⟨d,p,rfl⟩ := List.mem_map.mp mem
    exact ⟨d,p,label,sort,params⟩
  · rintro ⟨_,h,rfl⟩
    refine ⟨member h.authored,h.declared,h.selfSorted,?_⟩
    intro u unit
    obtain ⟨d,p,label,sort,params⟩ := h.unitAuthored u unit
    exact ⟨_,member p,label,sort,params⟩

theorem named_algebra (h : AlgebraRule l r k a) :
    AlgebraRule (wrappedGrammar l) (named r) k a :=
  algebra_iff.mpr ⟨r,h,rfl⟩

theorem operation (valid : l.validate = []) (law : AlgebraRule l r k a) (xs : List Pattern) :
    unwrap (bareLabels l) (collectionValue (named r) k xs) =
      collectionValue r k (xs.map (unwrap (bareLabels l))) := by
  rw [collectionValue_wrapped rfl]
  change unwrap _ (.apply r.label _) = _
  cases mode : r.collectionRepresentation with
  | bare =>
    obtain ⟨n,shape⟩ := law.selfSorted
    have declared := lookup valid law.authored (n := n) (k := k) (t := .base r.category)
      (by rw [GrammarRule.bareParams_of_bare _ mode,shape])
    rw [collectionValue_bare mode]
    exact unwrap_apply_collection (kind := k) declared (by simp only [List.map_cons,List.map_nil,unwrap_collection])
  | wrapped =>
    have ordinary : ¬ UsesBareCollection r := by simp [UsesBareCollection,GrammarRule.bareParams,mode]
    rw [collectionValue_wrapped mode,leaves_head valid law.authored ordinary]
    simp only [List.map_cons,List.map_nil,unwrap_collection]

theorem constant (u : String) : unwrap (bareLabels l) (.apply u []) = .apply u [] := by
  rw [unwrap_apply_other (by simp)]; rfl

theorem elements_project (valid : l.validate = []) (law : AlgebraRule l r k a)
    (ok : projects l (collectionValue (named r) k xs)) :
    appliesBareList (bareLabels l) (xs.map (unwrap (bareLabels l))) = false := by
  rw [projects, operation valid law] at ok
  cases h : r.collectionRepresentation <;>
    simp [collectionValue,h,appliesBare,appliesBareList] at ok
  · exact ok
  · exact ok.2

private theorem typed_lift (valid : l.validate = []) (typed : CollectionTypedAt l r k xs) :
    ∃ ys, CollectionTypedAt (wrappedGrammar l) (named r) k ys ∧ ys.map (unwrap (bareLabels l)) = xs := by
  obtain ⟨p,m,u,seen,F,d,h⟩ := typed
  cases h with
  | collection elems =>
    obtain ⟨ys,b,e⟩ := lift_elements valid elems
    exact ⟨ys,⟨p,m,u,seen,F,d,.collection b⟩,e⟩

private theorem lifted_perm {f : Pattern → Pattern} {ys : List Pattern}
    (h : (xs.map f).Perm ys) : ∃ zs : List Pattern, ys = zs.map f ∧ zs.Perm xs := by
  change Relation.Comp (· = List.map f ·) List.Perm ys xs
  rw [List.eq_map_comp_perm]
  exact h.symm

theorem lift_law (valid : l.validate = []) (h : SortedDerivedInstance l Γ t x y) :
    ∃ u v, SortedDerivedInstance (wrappedGrammar l) Γ t u v ∧
      unwrap (bareLabels l) u = x ∧ unwrap (bareLabels l) v = y := by
  cases h with
  | bagPerm d formed perm =>
    obtain ⟨us,b,rfl⟩ := typed_lift valid formed
    obtain ⟨vs,rfl,order⟩ := lifted_perm perm
    exact ⟨_,_,.bagPerm (member d) b order.symm, unwrap_collection .., unwrap_collection ..⟩
  | setPerm d formed perm =>
    obtain ⟨us,b,rfl⟩ := typed_lift valid formed
    obtain ⟨vs,rfl,order⟩ := lifted_perm perm
    exact ⟨_,_,.setPerm (member d) b order.symm, unwrap_collection .., unwrap_collection ..⟩
  | setDedup d formed =>
    obtain ⟨p,m,u,seen,F,scope,h⟩ := formed
    cases h with
    | collection elems =>
      cases elems with
      | cons hd tl =>
        cases tl with
        | cons _ rest =>
          obtain ⟨v,item,rfl⟩ := lift_term valid hd
          obtain ⟨vs,tail,rfl⟩ := lift_elements valid rest
          refine ⟨_,_,.setDedup (element := v) (elements := vs) (member d)
            ⟨p,m,u,seen,F,scope,.collection (.cons item (.cons item tail))⟩,?_,?_⟩ <;>
            simp only [unwrap_collection,List.map_cons]
  | @flatten r _ _ _ _ _ law active elems =>
    obtain ⟨_,typed,image⟩ := lift_elements valid elems
    obtain ⟨_,post,rfl,front,rfl⟩ := List.map_eq_append_iff.mp image
    obtain ⟨pre,inner,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp front
    refine ⟨_,_,.flatten (rule := named r) (pre := pre) (inner := inner) (post := post)
      (named_algebra law) active typed,?_,?_⟩ <;>
      simp only [operation valid law,List.map_append,List.map_cons]
  | @singleton r _ _ _ law active h =>
    obtain ⟨v,item,rfl⟩ := lift_term valid h
    exact ⟨_,_,.singleton (rule := named r) (named_algebra law) active item, operation valid law [v],rfl⟩
  | @unitElim r _ _ _ _ _ law declared elems =>
    obtain ⟨_,typed,image⟩ := lift_elements valid elems
    obtain ⟨pre,post,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp image
    refine ⟨_,_,.unitElim (rule := named r) (pre := pre) (post := post) (named_algebra law) declared typed,?_,?_⟩ <;>
      simp only [operation valid law,List.map_append,List.map_cons,constant]
  | @emptyUnit r _ _ _ law declared =>
    exact ⟨_,_,.emptyUnit (rule := named r) (named_algebra law) declared, operation valid law [],constant _⟩

private theorem typed_project (valid : l.validate = [])
    (typed : CollectionTypedAt (wrappedGrammar l) (named r) k xs)
    (ok : projects l (.collection k xs none)) :
    CollectionTypedAt l r k (xs.map (unwrap (bareLabels l))) := by
  obtain ⟨p,m,u,seen,F,d,h⟩ := typed
  exact ⟨p,m,u,seen,F,d,by simpa only [unwrap_collection] using project_term valid h ok⟩

/-- Each generator projects through its own head. In particular a
flattening with two named occurrences uses the same declaration twice. -/
theorem project_law (valid : l.validate = [])
    (h : SortedDerivedInstance (wrappedGrammar l) Γ t x y)
    (left : projects l x) (right : projects l y) :
    SortedDerivedInstance l Γ t (unwrap (bareLabels l) x) (unwrap (bareLabels l) y) := by
  cases h with
  | bagPerm d formed perm =>
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp d
    rw [unwrap_collection,unwrap_collection]
    exact .bagPerm mem (typed_project valid formed left) (perm.map _)
  | setPerm d formed perm =>
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp d
    rw [unwrap_collection,unwrap_collection]
    exact .setPerm mem (typed_project valid formed left) (perm.map _)
  | setDedup d formed =>
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp d
    simp only [unwrap_collection,List.map_cons]
    exact .setDedup mem (typed_project valid formed left)
  | flatten h active elems =>
    obtain ⟨r,law,rfl⟩ := algebra_iff.mp h
    have mapped := project_elements valid elems (elements_project valid law right)
    simp only [operation valid law,List.map_append,List.map_cons] at mapped ⊢
    exact .flatten (rule := r) law active mapped
  | singleton h active item =>
    obtain ⟨r,law,rfl⟩ := algebra_iff.mp h
    rw [operation valid law]
    exact .singleton (rule := r) law active (project_term valid item right)
  | unitElim h unit elems =>
    obtain ⟨r,law,rfl⟩ := algebra_iff.mp h
    have mapped := project_elements valid elems (elements_project valid law right)
    simp only [operation valid law,List.map_append,List.map_cons,constant] at mapped ⊢
    exact .unitElim (rule := r) law unit mapped
  | emptyUnit h unit =>
    obtain ⟨r,law,rfl⟩ := algebra_iff.mp h
    rw [operation valid law,constant]
    exact .emptyUnit (rule := r) law unit

/-- Exact image of the sorted generators at a typed source. The
existentials retain the particular applied occurrence, even if a
different occurrence has the same compact spelling. -/
theorem laws_iff (valid : l.validate = [])
    (source : HasType l FreeTypeContext.empty Γ x t) :
    SortedDerivedInstance l Γ t x y ↔
      ∃ u v, SortedDerivedInstance (wrappedGrammar l) Γ t u v ∧
        projects l u ∧ projects l v ∧ unwrap (bareLabels l) u = x ∧ unwrap (bareLabels l) v = y := by
  constructor
  · intro step
    obtain ⟨u,v,law,left,right⟩ := lift_law valid step
    refine ⟨u,v,law,?_,?_,left,right⟩
    · rw [projects,left]; exact hasType_appliesBare valid source
    · rw [projects,right]; exact hasType_appliesBare valid (step.target_typed source)
  · rintro ⟨_,_,law,left,right,rfl,rfl⟩
    exact project_law valid law left right

#print axioms operation
#print axioms lift_law
#print axioms project_law
#print axioms laws_iff

end Mettapedia.GSLT.Compilation.Correctness.CollectionSpelling
