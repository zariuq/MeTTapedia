module

public import Mettapedia.OSLF.Framework.ObserverInvolutionFinite
public import Mettapedia.OSLF.MeTTaIL.ContextSubstitution

/-!
# Involution classes under binding and substitution

Normalization commutes with weakening. Simultaneous capture-avoiding
substitution respects the quotient in each argument. For a template
without F, normalizing the images suffices to normalize the entire
instance, including its occurrences below binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Unary

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts

variable {f c : String} {p q t : Pattern} {xs ys : List Pattern}

open ContextSubstitution Substitution

variable {σ τ : Assignment}

theorem argument_lift (f : String) (d k : ℕ) (p : Pattern) :
    argument f (liftBVars d k p) = (argument f p).map (liftBVars d k) := by
  cases p with
  | bvar => rw [liftBVars]; split <;> rfl
  | apply c xs =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => by_cases h : c = f <;> simp [h,argument,liftBVars]
      | cons => rfl
  | _ => rfl

theorem toggle_lift (f : String) (d k : ℕ) (p : Pattern) :
    toggle f (liftBVars d k p) = liftBVars d k (toggle f p) := by
  unfold toggle
  rw [argument_lift]
  cases argument f p <;> rfl

theorem fold_lift (f : String) (d k : ℕ) (p : Pattern) :
    foldRoot f (liftBVars d k p) = liftBVars d k (foldRoot f p) := by
  unfold foldRoot
  rw [argument_lift]
  cases argument f p with
  | none => rfl
  | some => exact toggle_lift _ _ _ _

theorem normal_lift (f : String) (d k : ℕ) (p : Pattern) :
    normal f (liftBVars d k p) = liftBVars d k (normal f p) := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar => simp only [normal,liftBVars]; split <;> rfl
  | hfvar => rfl
  | happly c xs ih =>
    rw [liftBVars,normal,normal,← fold_lift,liftBVars]
    simp only [list_eq,liftBVarsList_eq_map,List.map_map]
    congr 2
    exact List.map_congr_left fun p h => ih p h d
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [normal,liftBVars,ih]
  | hsubst _ _ h g => simp only [normal,liftBVars,h,g]
  | hcollection k xs r ih =>
    simp only [liftBVars,normal,list_eq,liftBVarsList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left fun p h => ih p h d

theorem lift_assignment (f : String) (n : ℕ) (σ : Assignment) :
    normal f ∘ lift n σ = lift n (normal f ∘ σ) := by
  funext i
  simp only [Function.comp_apply,lift]
  split
  · rfl
  · exact normal_lift _ _ _ _

theorem normal_substitute (f : String) (p : Pattern) (σ : Assignment) :
    normal f (substitute σ p) = normal f (substitute (normal f ∘ σ) p) := by
  induction p using Pattern.inductionOn generalizing σ with
  | hbvar => exact (normal_idempotent _ _).symm
  | hfvar => rfl
  | happly c xs ih =>
    simp only [substitute,normal,list_eq,substituteList_eq_map,List.map_map]
    congr 2
    exact List.map_congr_left fun p h => ih p h σ
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [substitute,normal,← lift_assignment]
    exact congrArg _ (ih _)
  | hsubst _ _ h g =>
    simp only [substitute,normal,← lift_assignment]
    exact congrArg₂ _ (h _) (g _)
  | hcollection k xs r ih =>
    simp only [substitute,normal,list_eq,substituteList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left fun p h => ih p h σ

theorem images (p : Pattern) (h : ∀ i, (theory f).r (σ i) (τ i)) :
    (theory f).r (substitute σ p) (substitute τ p) := by
  have same : normal f ∘ σ = normal f ∘ τ := funext fun i => sound (h i)
  rw [equivalent_iff,normal_substitute f p σ,same,← normal_substitute]

theorem context_substitute (ctx : OneHoleContext) (σ : Assignment)
    (h : ∀ τ, (theory f).r (substitute τ p) (substitute τ q)) :
    (theory f).r (substitute σ (ctx.fill p)) (substitute σ (ctx.fill q)) := by
  induction ctx generalizing σ with
  | hole => exact h _
  | apply c l _ r ih =>
    simp only [OneHoleContext.fill,substitute,substituteList_eq_map,List.map_append,List.map_cons]
    exact fill (.apply c _ .hole _) (ih _)
  | lambda a _ ih => exact fill (.lambda a .hole) (ih _)
  | multiLambda n as _ ih => exact fill (.multiLambda n as .hole) (ih _)
  | substBody _ _ ih => exact fill (.substBody .hole _) (ih _)
  | substReplacement _ _ ih => exact fill (.substReplacement _ .hole) (ih _)
  | collection k _ _ _ rest ih =>
    simp only [OneHoleContext.fill,substitute,substituteList_eq_map,List.map_append,List.map_cons]
    exact fill (.collection k _ .hole _ rest) (ih _)


theorem substitute_congr (σ : Assignment) (h : (theory f).r p q) :
    (theory f).r (substitute σ p) (substitute σ q) := by
  change Relation.EqvGen (Step f) _ _ at h
  induction h with
  | rel _ _ step =>
    cases step with
    | cancel c t =>
      exact context_substitute c σ
        (fun τ => cancel f (substitute τ t))
  | refl => exact (theory f).refl _
  | symm _ _ _ ih => exact (theory f).symm ih
  | trans _ _ _ _ _ ih jh => exact (theory f).trans ih jh

theorem instantiate_congr {a b : Pattern} (arg : (theory f).r a b) (body : (theory f).r p q) :
    (theory f).r (instantiateBVar a p) (instantiateBVar b q) := by
  rw [← substitute_single_eq_instantiateBVar,← substitute_single_eq_instantiateBVar]
  refine (theory f).trans (substitute_congr _ body) (images q ?_)
  intro n
  cases n with
  | zero => exact arg
  | succ => exact (theory f).refl _

def Avoids (f : String) (p : Pattern) := ∀ t ∈ entries p, ∀ xs, t ≠ .apply f xs

theorem Avoids.child (h : Avoids f p) (m : q ∈ children p) : Avoids f q :=
  fun _ inside => h _ (entries_iff.mpr (.inr ⟨_,m,inside⟩))

theorem Avoids.normal_instance (h : Avoids f p) (σ : Assignment) :
    normal f (substitute σ p) = substitute (normal f ∘ σ) p := by
  induction p using Pattern.inductionOn generalizing σ with
  | hbvar | hfvar => rfl
  | happly c xs ih =>
    have diff : c ≠ f := by rintro rfl; exact h _ (root _) xs rfl
    have e := (ordinary_iff (xs := xs.map (substitute σ)) (p := .apply c (xs.map (substitute σ)))
      diff).mp ((theory f).refl _)
    simp only [substitute,substituteList_eq_map]
    rw [e,List.map_map]
    congr 1
    exact List.map_congr_left fun p m => ih p m (h.child m) σ
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [substitute,normal,← lift_assignment]
    exact congrArg _ (ih (h.child (List.mem_singleton_self _)) _)
  | hsubst _ _ left right =>
    simp only [substitute,normal,← lift_assignment]
    exact congrArg₂ _ (left (h.child (.head _)) _) (right (h.child (.tail _ (.head _))) _)
  | hcollection k xs rest ih =>
    simp only [substitute,normal,list_eq,substituteList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left fun p m => ih p m (h.child m) σ

end Mettapedia.OSLF.Framework.ObserverExtension.Unary

