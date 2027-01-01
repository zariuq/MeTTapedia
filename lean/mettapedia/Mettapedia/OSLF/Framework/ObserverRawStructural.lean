module

public import Mettapedia.OSLF.Framework.ObserverStructuralProfile

/-!
# Inversion and fresh challenges in the structural profile

Only the representation of unordered collections and the spelling of
display names may vary here. In particular no class changes a head,
changes the width of a binder, or captures a name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Raw

open CanonicalBags DerivedContexts

local infix:50 " ≃ₛ " => structural.r

theorem fill (ctx : OneHoleContext) (h : p ≃ₛ q) : ctx.fill p ≃ₛ ctx.fill q := by
  rw [structural_iff] at h
  induction h with
  | rel l r step =>
    rcases step with a | b
    · change l.eraseBinderMetadata = r.eraseBinderMetadata at a
      apply structural_iff.mpr
      refine .rel _ _ (.inl ?_)
      change (ctx.fill l).eraseBinderMetadata = (ctx.fill r).eraseBinderMetadata
      induction ctx <;>
        simp_all only [OneHoleContext.fill,Pattern.eraseBinderMetadata,
          Pattern.eraseBinderMetadataList_eq_map,List.map_append,List.map_cons]
    · exact structural_iff.mpr (.rel _ _ (.inr (b.fill ctx)))
  | refl => exact structural.refl _
  | symm _ _ _ ih => exact structural.symm ih
  | trans _ _ _ _ _ ih jh => exact structural.trans ih jh

theorem bound_inv {n : ℕ} (h : .bvar n ≃ₛ q) : q = .bvar n := by
  cases q <;> simp_all [structural_normal,normal,Pattern.eraseBinderMetadata,canon]

theorem parameter_inv {x : String} (h : .fvar x ≃ₛ q) : q = .fvar x := by
  cases q <;> simp_all [structural_normal,normal,Pattern.eraseBinderMetadata,canon]

theorem normal_apply (c : String) (xs : List Pattern) :
    normal (.apply c xs) = .apply c (xs.map normal) := by
  simp only [normal,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,canon_apply,
    List.map_map]
  rfl

theorem list_iff : List.Forall₂ structural.r xs ys ↔ xs.map normal = ys.map normal := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,structural_normal.mp h,ih]
  · intro h
    apply List.forall₂_of_length_eq_of_get
    · simpa only [List.length_map] using congrArg List.length h
    · intro i hi hj
      have eq := congrArg (·[i]?) h
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj] at eq
      exact Option.some.inj eq

theorem app_inv {c : String} (h : .apply c xs ≃ₛ q) :
    ∃ ys, q = .apply c ys ∧ List.Forall₂ structural.r xs ys := by
  rw [structural_normal,normal_apply] at h
  cases q with
  | apply d ys =>
    rw [normal_apply] at h
    obtain ⟨rfl,e⟩ := Pattern.apply.inj h
    exact ⟨ys,rfl,list_iff.mpr e⟩
  | _ => simp [normal,Pattern.eraseBinderMetadata,canon] at h

theorem unary_inv {a : Option String} (h : .lambda a p ≃ₛ q) :
    ∃ b t, q = .lambda b t ∧ p ≃ₛ t := by
  cases q <;> simp_all [structural_normal,normal,Pattern.eraseBinderMetadata,canon]

theorem many_inv {n : ℕ} {a : List String} (h : .multiLambda n a p ≃ₛ q) :
    ∃ b t, q = .multiLambda n b t ∧ p ≃ₛ t := by
  cases q <;> simp_all [structural_normal,normal,Pattern.eraseBinderMetadata,canon]

theorem bag_inv (h : bag xs ≃ₛ q) : ∃ ys, q = bag ys ∧ (xs.map normal).Perm (ys.map normal) := by
  cases q with
  | collection kind ys tail =>
    have e := structural_normal.mp h
    simp only [normal,bag,Pattern.eraseBinderMetadata,canon_collection] at e
    obtain ⟨rfl,_,rfl⟩ := Pattern.collection.inj e
    exact ⟨_,rfl,structural_bag.mp h⟩
  | _ => simp [structural_normal,normal,bag,Pattern.eraseBinderMetadata,canon] at h

theorem erase_close (p : Pattern) (k : ℕ) (x : String) :
    (closeFVar k x p).eraseBinderMetadata = closeFVar k x p.eraseBinderMetadata := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar => simp [closeFVar,Pattern.eraseBinderMetadata]
  | hfvar y =>
    simp only [closeFVar,Pattern.eraseBinderMetadata]
    split <;> rfl
  | happly c xs ih | hcollection c xs _ ih =>
    simp only [closeFVar,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      List.map_map]
    congr 1
    exact List.map_congr_left fun p h => ih p h k
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [closeFVar,Pattern.eraseBinderMetadata,ih]
  | hsubst _ _ h g => simp only [closeFVar,Pattern.eraseBinderMetadata,h,g]

theorem bagStep_close (h : BagStep p q) (k : ℕ) (x : String) :
    BagStep (closeFVar k x p) (closeFVar k x q) := by
  induction h generalizing k with
  | permute unordered perm =>
    simp only [closeFVar]
    exact .permute unordered (perm.map _)
  | members same =>
    simp only [closeFVar]
    exact .members (members_map same _)
  | apply _ ih =>
    simp only [closeFVar,List.map_append,List.map_cons]
    exact .apply (ih _)
  | lambda _ ih =>
    simp only [closeFVar]
    exact .lambda (ih _)
  | multiLambda _ ih =>
    simp only [closeFVar]
    exact .multiLambda (ih _)
  | substBody _ ih =>
    simp only [closeFVar]
    exact .substBody (ih _)
  | substReplacement _ ih =>
    simp only [closeFVar]
    exact .substReplacement (ih _)
  | element _ ih =>
    simp only [closeFVar,List.map_append,List.map_cons]
    exact .element (ih _)

theorem close (k : ℕ) (x : String) (h : p ≃ₛ q) : closeFVar k x p ≃ₛ closeFVar k x q := by
  change Same (Pattern.eraseBinderMetadata _) (Pattern.eraseBinderMetadata _)
  rw [erase_close,erase_close]
  exact same_map (fun t => same_of_bagStep (bagStep_close t _ _)) h

/-- A fresh probe reflects the class, even in a nonempty ambient context. -/
theorem probe_iff (p q : Pattern) :
    (instantiateBVar (.fvar (probe p q)) p ≃ₛ instantiateBVar (.fvar (probe p q)) q) ↔
      p ≃ₛ q := by
  constructor
  · intro h
    have e : rebind (probe p q) (instantiateBVar (.fvar (probe p q)) p) ≃ₛ
        rebind (probe p q) (instantiateBVar (.fvar (probe p q)) q) :=
      close _ _ (structural_lift 0 1 h)
    rwa [rebind_fresh (probe_fresh p q).1, rebind_fresh (probe_fresh p q).2] at e
  · exact structural_instantiate (structural.refl _)

theorem probes_iff (n : ℕ) (p q : Pattern) :
    (Many.instantiate p 0 (Many.probes n p q) ≃ₛ Many.instantiate q 0 (Many.probes n p q)) ↔
      p ≃ₛ q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [Many.probes,Many.append_fresh,Many.append_fresh,ih,probe_iff]

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

