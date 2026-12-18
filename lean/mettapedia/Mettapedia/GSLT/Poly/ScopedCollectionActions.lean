module

public import Mettapedia.GSLT.Poly.ScopedCollectionSyntax

/-!
# Changing the scope of a collection term

The variable case looks up an environment. A lambda extends that
environment by one position. Application uses the ordinary collection
map. This one fold implements renaming and substitution and factors
through every quotient used by the scoped syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Poly.CollectionInitial.ScopedSyntax

open _root_.CategoryTheory
open scoped _root_.CategoryTheory.Prod
open Mettapedia.TypeTheory.IndexedPolynomial
open ListExpansion ListExpansion.Examples.Scoped
open CollectionLanguage Controls

noncomputable section

/-- An assignment and its extension under one more binder. -/
structure Action (Env : Nat → Nat → Type) where
  value : ∀ {n m}, Env n m → Fin n → Tm m
  lift : ∀ {n m}, Env n m → Env (n+1) (m+1)

namespace Action

variable {Env : Nat → Nat → Type} (a : Action Env)

abbrev FunctionSpace (Env : Nat → Nat → Type) (Y : Nat → Type) (n : Nat) :=
  ∀ m, Env n m → Y m

def algebra : Endofunctor.Algebra (nested signature arguments) where
  a _ := FunctionSpace Env Tm
  str := fun _ _ => ↾(fun z m ρ =>
    match z with
    | ⟨.var i,_⟩ => a.value ρ i
    | ⟨.lam,k⟩ => lam (k () (m+1) (a.lift ρ))
    | ⟨.app,k⟩ => app ((k ()).map (fun h => h m ρ)))

variable {n m : Nat}

def act (ρ : Env n m) (t : Tm n) : Tm m :=
  ((initialNested signature arguments).to a.algebra).f () n t m ρ

theorem atShape (ρ : Env n m) (z : Shape n) :
    let f := ((initialNested signature arguments).to a.algebra).f
    a.act ρ ((nestedAlgebra signature arguments).str () n z) =
      a.algebra.str () n ((F signature arguments).map (f ×ₘ listsMap f) () n z) m ρ := by
  let f := (initialNested signature arguments).to a.algebra
  have h := f.h.symm
  change _ = (F signature arguments).map
    (f.f ×ₘ (Mettapedia.CategoryTheory.Bekic.helper _ (listAlgebra signature arguments)
      (listInitial signature arguments)).map f.f) ≫ _ at h
  erw [helper_map] at h
  exact congrArg (fun k => k () n z m ρ) h

@[simp] theorem act_var (ρ : Env n m) (i : Fin n) : a.act ρ (var i) = a.value ρ i := by
  rw [← build_var, atShape]
  rfl

@[simp] theorem act_lam (ρ : Env n m) (x : Tm (n+1)) :
    a.act ρ (lam x) = lam (a.act (a.lift ρ) x) := by
  rw [← build_lam, atShape]
  rfl

@[simp] theorem act_app (ρ : Env n m) (xs : List (Tm n)) :
    a.act ρ (app xs) = app (xs.map (a.act ρ)) := by
  rw [← build_app, atShape]
  let f := ((initialNested signature arguments).to a.algebra).f
  exact congrArg (@app m) (List.map_map (l := xs) (f := f () n)
    (g := fun h : FunctionSpace Env Tm n => h m ρ))

variable (M : Type → Type) [q : QPF.{0,0,0} M] (e : q.P = listPolynomial)

abbrev Q := fields M signature arguments
abbrev V (k : Nat) := (model M e signature arguments).a () k

def target : Endofunctor.Algebra (Q M) where
  a _ := FunctionSpace Env (V M e)
  str := fun _ _ => ↾(fun z m ρ =>
    match z with
    | ⟨.var i,_⟩ => image M e (a.value ρ i)
    | ⟨.lam,k⟩ => (model M e signature arguments).str () m
        ⟨Constructor.lam,fun _ => k () (m+1) (a.lift ρ)⟩
    | ⟨.app,k⟩ => (model M e signature arguments).str () m
        ⟨Constructor.app,fun _ => (fun h => h m ρ) <$> k ()⟩)

def onClasses (ρ : Env n m) (v : V M e n) : V M e m :=
  ((CollectionInitial.initial M e signature arguments).to (a.target M e)).f () n v m ρ

theorem imageShape (z : Shape n) :
    image M e ((nestedAlgebra signature arguments).str () n z) =
      (model M e signature arguments).str () n
        ((Q M).map (read M e signature arguments) () n
          ((comparison M e signature arguments).app _ () n z)) :=
  congrArg (fun k => k () n z)
    (FamilyQuotient.project_commutes (initialNested signature arguments)
      (comparison M e signature arguments) (covers M e signature arguments)).symm

theorem onShape (ρ : Env n m) (z : Shape n) :
    let f := ((CollectionInitial.initial M e signature arguments).to (a.target M e)).f
    a.onClasses M e ρ (image M e ((nestedAlgebra signature arguments).str () n z)) =
      (a.target M e).str () n ((Q M).map (read M e signature arguments ≫ f) () n
        ((comparison M e signature arguments).app _ () n z)) m ρ := by
  let f := (CollectionInitial.initial M e signature arguments).to (a.target M e)
  have h := f.h
  rw [imageShape]
  have step := congrArg (fun k => k () n ((comparison M e signature arguments).app _ () n z))
    (congrArg (fun k => k ≫ (a.target M e).str)
      ((Q M).map_comp (read M e signature arguments) f.f))
  rw [Category.assoc,h] at step
  exact congrArg (fun h : FunctionSpace Env (V M e) n => h m ρ) step.symm

theorem commutes (t : Tm n) (ρ : Env n m) :
    a.onClasses M e ρ (image M e t) = image M e (a.act ρ t) := by
  refine ScopedSyntax.induction
    (motive := fun n t => ∀ m (ρ : Env n m), a.onClasses M e ρ (image M e t) =
      image M e (a.act ρ t)) ?_ ?_ ?_ n t m ρ
  · intro n i m ρ
    rw [act_var,← build_var, onShape]
    rfl
  · intro n x ih m ρ
    rw [act_lam,← build_lam,← build_lam,onShape,imageShape]
    change (model M e signature arguments).str () m
        ⟨Constructor.lam,fun _ => a.onClasses M e (a.lift ρ) (image M e x)⟩ =
      (model M e signature arguments).str () m
        ⟨Constructor.lam,fun _ => image M e (a.act (a.lift ρ) x)⟩
    exact congrArg (fun z : V M e (m+1) =>
      (model M e signature arguments).str () m ⟨Constructor.lam,fun _ => z⟩) (ih _ _)
  · intro n xs ih m ρ
    rw [act_app,← build_app,← build_app,onShape,imageShape]
    let f (z : Tm n) : FunctionSpace Env (V M e) n :=
      fun k σ => a.onClasses M e σ (image M e z)
    let atEnv (h : FunctionSpace Env (V M e) n) := h m ρ
    change (model M e signature arguments).str () m
        ⟨Constructor.app,fun _ => atEnv <$> (f <$> collect M e xs)⟩ =
      (model M e signature arguments).str () m
        ⟨Constructor.app,fun _ => (image M e) <$> collect M e (xs.map (a.act ρ))⟩
    have mapped : xs.map (atEnv ∘ f) = (xs.map (a.act ρ)).map (image M e) := by
      rw [List.map_map,List.map_inj_left]
      exact fun t ht => ih t ht _ ρ
    have same := congrArg (collect M e) mapped
    rw [collect_map,collect_map,QPF.comp_map] at same
    exact congrArg (fun zs : M (V M e m) =>
      (model M e signature arguments).str () m ⟨Constructor.app,fun _ => zs⟩) same

theorem respects (ρ : Env n m) {x y : Tm n} (same : image M e x = image M e y) :
    image M e (a.act ρ x) = image M e (a.act ρ y) := by
  rw [← commutes,← commutes, same]

/-- Fusion reduces to extension under a binder and action on a variable. -/
theorem fusion {D R : Nat → Nat → Type} (b : Action D) (c : Action R)
    (join : ∀ {i j k}, Env i j → D j k → R i k)
    (extend : ∀ {i j k} (ρ : Env i j) (σ : D j k),
      join (a.lift ρ) (b.lift σ) = c.lift (join ρ σ))
    (lookup : ∀ {i j k} (ρ : Env i j) (σ : D j k) (p : Fin i),
      b.act σ (a.value ρ p) = c.value (join ρ σ) p)
    {k : Nat} (ρ : Env n m) (σ : D m k) (t : Tm n) :
    b.act σ (a.act ρ t) = c.act (join ρ σ) t := by
  refine ScopedSyntax.induction
    (motive := fun i u => ∀ j k (r : Env i j) (s : D j k),
      b.act s (a.act r u) = c.act (join r s) u) ?_ ?_ ?_ n t m k ρ σ
  · intro i p j k r s
    rw [act_var,act_var,lookup]
  · intro i u ih j k r s
    rw [act_lam,act_lam,act_lam,ih,extend]
  · intro i xs ih j k r s
    rw [act_app,act_app,act_app,List.map_map]
    exact congrArg app (List.map_inj_left.mpr fun x hx => ih x hx j k r s)

end Action

variable {n m k : Nat}

def under (r : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (r i).succ)

def renameAction : Action (fun n m => Fin n → Fin m) where
  value r i := var (r i)
  lift := under

abbrev rename (r : Fin n → Fin m) := renameAction.act r

theorem rename_id (t : Tm n) : rename id t = t := by
  refine ScopedSyntax.induction (motive := fun i u => rename id u = u) ?_ ?_ ?_ _ t
  · exact fun _ i => renameAction.act_var id i
  · intro i u ih
    have same : under (id : Fin i → Fin i) = id := by
      funext j
      cases j using Fin.cases <;> rfl
    change renameAction.act id (lam u) = _
    rw [Action.act_lam,show renameAction.lift (id : Fin i → Fin i) = id from same]
    exact congrArg lam ih
  · intro i xs ih
    rw [rename, Action.act_app]
    exact congrArg app (((List.map_inj_left (g := id)).mpr ih).trans (List.map_id xs))

theorem rename_comp (r : Fin n → Fin m) (s : Fin m → Fin k) (t : Tm n) :
    rename s (rename r t) = rename (s ∘ r) t := by
  refine renameAction.fusion renameAction renameAction (fun r s => s ∘ r) ?_ ?_ r s t
  · intro i j k r s
    funext p
    cases p using Fin.cases <;> rfl
  · intro i j k r s p
    exact renameAction.act_var s (r p)

/-- Substitution fixes the new variable and weakens every replacement. -/
def extend (σ : Fin n → Tm m) : Fin (n+1) → Tm (m+1) :=
  Fin.cases (var 0) (fun i => rename Fin.succ (σ i))

def substitution : Action (fun n m => Fin n → Tm m) where
  value σ := σ
  lift := extend

abbrev subst (σ : Fin n → Tm m) := substitution.act σ

theorem subst_var (t : Tm n) : subst var t = t := by
  refine ScopedSyntax.induction (motive := fun i u => subst var u = u) ?_ ?_ ?_ _ t
  · exact fun _ i => substitution.act_var var i
  · intro i u ih
    have same : extend (@var i) = var := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact renameAction.act_var Fin.succ j
    rw [subst,Action.act_lam,show substitution.lift (@var i) = var from same]
    exact congrArg lam ih
  · intro i xs ih
    rw [subst,Action.act_app]
    exact congrArg app (((List.map_inj_left (g := id)).mpr ih).trans (List.map_id xs))

theorem subst_rename (r : Fin n → Fin m) (σ : Fin m → Tm k) (t : Tm n) :
    subst σ (rename r t) = subst (σ ∘ r) t := by
  refine renameAction.fusion substitution substitution (fun r σ => σ ∘ r) ?_ ?_ r σ t
  · intro i j k r σ
    funext p
    cases p using Fin.cases <;> rfl
  · intro i j k r σ p
    exact substitution.act_var σ (r p)

theorem rename_subst (σ : Fin n → Tm m) (r : Fin m → Fin k) (t : Tm n) :
    rename r (subst σ t) = subst (rename r ∘ σ) t := by
  refine substitution.fusion renameAction substitution (fun σ r => rename r ∘ σ) ?_ ?_ σ r t
  · intro i j k σ r
    funext p
    cases p using Fin.cases with
    | zero => exact renameAction.act_var (under r) 0
    | succ p =>
      change rename (under r) (rename Fin.succ (σ p)) = rename Fin.succ (rename r (σ p))
      rw [rename_comp,rename_comp]
      rfl
  · exact fun _ _ _ => rfl

theorem subst_comp (σ : Fin n → Tm m) (τ : Fin m → Tm k) (t : Tm n) :
    subst τ (subst σ t) = subst (subst τ ∘ σ) t := by
  refine substitution.fusion substitution substitution (fun σ τ => subst τ ∘ σ) ?_ ?_ σ τ t
  · intro i j k σ τ
    funext p
    cases p using Fin.cases with
    | zero => exact substitution.act_var (extend τ) 0
    | succ p =>
      change subst (extend τ) (rename Fin.succ (σ p)) = rename Fin.succ (subst τ (σ p))
      rw [subst_rename,rename_subst]
      rfl
  · exact fun _ _ _ => rfl

variable (M : Type → Type) [q : QPF.{0,0,0} M] (e : q.P = listPolynomial)

theorem subst_congr {σ τ : Fin n → Tm m} {x y : Tm n}
    (values : ∀ j, image M e (σ j) = image M e (τ j))
    (same : image M e x = image M e y) :
    image M e (subst σ x) = image M e (subst τ y) := by
  refine (substitution.respects M e σ same).trans ?_
  refine ScopedSyntax.induction
    (motive := fun i u => ∀ k (f g : Fin i → Tm k), (∀ j, image M e (f j) = image M e (g j)) →
      image M e (subst f u) = image M e (subst g u)) ?_ ?_ ?_ _ y m σ τ values
  · intro i p k f g h
    rw [subst,subst,Action.act_var,Action.act_var]
    exact h p
  · intro i u ih k f g h
    rw [subst,subst,Action.act_lam,Action.act_lam,abstraction_iff]
    apply ih
    intro p
    cases p using Fin.cases with
    | zero => rfl
    | succ p => exact renameAction.respects M e Fin.succ (h p)
  · intro i xs ih k f g h
    rw [subst,subst,Action.act_app,Action.act_app,application_iff,List.map_map,List.map_map]
    exact congrArg (collect M e) (List.map_inj_left.mpr fun p hp => ih p hp k f g h)

/-- A replacement for the outer variable remains outside the lambda. -/
theorem capture_avoided :
    image M e (subst (fun _ : Fin 1 => var (0 : Fin 1)) (lam (var (1 : Fin 2)))) ≠
      image M e (lam (var (0 : Fin 2))) := by
  rw [subst, Action.act_lam, Action.act_var, Ne, abstraction_iff]
  change image M e (rename Fin.succ (var (0 : Fin 1))) ≠ image M e (var (0 : Fin 2))
  rw [rename, Action.act_var]
  exact (variable_iff M e (1 : Fin 2) 0).not.mpr (by decide)


/-- A change of scope preserves every quotient with the chosen local
collection law, including changes identifying variables. -/
theorem rename_congr (kind : Mettapedia.OSLF.MeTTaIL.Syntax.CollType)
    (rep : Patterns.Represents M e kind) (r : Fin n → Fin m) {x y : Tm n}
    (h : CollectionIndexed.PatternCong (showTerm kind x) (showTerm kind y)) :
    CollectionIndexed.PatternCong (showTerm kind (rename r x)) (showTerm kind (rename r y)) :=
  (layout.agrees M e kind arguments rep () m _ _).mpr
    (renameAction.respects M e r ((layout.agrees M e kind arguments rep () n _ _).mp h))

/-- The order on the two elements is irrelevant under a binder even
after renaming the ambient variables. Their multiplicities remain. -/
theorem renamed_swap (r : Fin n → Fin m) (x y : Tm (n+1)) :
    image Multiset rfl (rename r (lam (app [x,y]))) =
      image Multiset rfl (lam (app [rename (under r) y,rename (under r) x])) := by
  rw [rename,Action.act_lam,Action.act_app,abstraction_iff,application_iff,bag_read,bag_read]
  exact Quot.sound (List.Perm.swap _ _ _)

/-- Substitution on quotient terms is independent of every chosen representative. -/
def substitute (σ : Fin n → Action.V M e m) (v : Action.V M e n) : Action.V M e m :=
  substitution.onClasses M e (fun i => (read_onto M e signature arguments () m (σ i)).choose) v

theorem substitute_image (σ : Fin n → Tm m) (x : Tm n) :
    substitute M e (image M e ∘ σ) (image M e x) = image M e (subst σ x) := by
  rw [substitute, Action.commutes]
  exact subst_congr M e (fun j => (read_onto M e signature arguments () m (image M e (σ j))).choose_spec) rfl

theorem substitute_identity (x : Action.V M e n) :
    substitute M e (image M e ∘ var) x = x := by
  obtain ⟨t,rfl⟩ := read_onto M e signature arguments () n x
  exact (substitute_image M e _ _).trans (congrArg (image M e) (subst_var t))

theorem substitute_compose (σ : Fin n → Action.V M e m) (τ : Fin m → Action.V M e k)
    (x : Action.V M e n) :
    substitute M e τ (substitute M e σ x) = substitute M e (substitute M e τ ∘ σ) x := by
  obtain ⟨t,ht⟩ := read_onto M e signature arguments () n x
  let f (i : Fin n) := (read_onto M e signature arguments () m (σ i)).choose
  let g (i : Fin m) := (read_onto M e signature arguments () k (τ i)).choose
  have sf : image M e ∘ f = σ :=
    funext fun i => (read_onto M e signature arguments () m (σ i)).choose_spec
  have sg : image M e ∘ g = τ :=
    funext fun i => (read_onto M e signature arguments () k (τ i)).choose_spec
  have composite : substitute M e (image M e ∘ g) ∘ (image M e ∘ f) =
      image M e ∘ (subst g ∘ f) := funext fun i => substitute_image M e g (f i)
  change image M e t = x at ht
  rw [← sf,← sg,← ht,composite,substitute_image,substitute_image,substitute_image,subst_comp]

end
end Mettapedia.GSLT.Poly.CollectionInitial.ScopedSyntax
