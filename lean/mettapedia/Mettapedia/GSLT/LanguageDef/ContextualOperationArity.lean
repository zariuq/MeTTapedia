module

public import Mettapedia.TypeTheory.ContextualSchemaTelescopes

/-! # Dependent contextual arities

A metavariable may depend on the variables of its own telescope. Its
result type lives at the end of that telescope. Evaluation at the generic
substitution represents all of its substitution-natural instances by one
body. Application to explicit typed arguments uses iterated comprehension.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ContextualOperationArity

open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.TypeTheory.ContextualSchemaTelescopes

universe u v w z
variable {C : Cwf.{u,v,w,z}} {Γ : C.Ctx}

structure Arity (C : Cwf.{u,v,w,z}) (Γ : C.Ctx) where
  locals : Extension C Γ
  result : C.Ty locals.target

namespace Arity
variable (a : Arity C Γ)

abbrev Body := C.Tm a.locals.target a.result

/-- An interpretation at every substitution, commuting with a further
change of context. -/
@[ext] structure Family where
  atSub : ∀ {X}, (σ : C.Sub X a.locals.target) → C.Tm X (C.tySub a.result σ)
  natural : ∀ {X Y} (σ : C.Sub X a.locals.target) (τ : C.Sub Y X),
    HEq (atSub (C.compS σ τ)) (C.tmSub (atSub σ) τ)

def instances (b : a.Body) : a.Family where
  atSub := C.tmSub b
  natural := TypeOver.tmSub_comp_heq b

def genericBody (f : a.Family) : a.Body :=
  cast (congrArg (C.Tm _) (C.tySub_id a.result)) (f.atSub (C.idS _))

theorem generic_instances (b : a.Body) : a.genericBody (a.instances b) = b := by
  apply eq_of_heq
  exact (cast_heq _ _).trans ((heq_of_eq (C.tmSub_id b)).trans (cast_heq _ _))

theorem instances_generic (f : a.Family) : a.instances (a.genericBody f) = f := by
  apply Family.ext
  funext X σ
  apply eq_of_heq
  have moved := TypeOver.tmSub_heq (C.tySub_id a.result).symm
    (show HEq (a.genericBody f) (f.atSub (C.idS _)) from cast_heq _ _) σ
  have natural := f.natural (C.idS _) σ
  rw [C.id_comp] at natural
  exact moved.trans natural.symm

def bodyEquiv : a.Body ≃ a.Family where
  toFun := a.instances
  invFun := a.genericBody
  left_inv := a.generic_instances
  right_inv := a.instances_generic

def applyArgs (b : a.Body) {X} (args : a.locals.Assignment X) :
    C.Tm X (C.tySub a.result (a.locals.assemble args.1 args.2)) :=
  C.tmSub b (a.locals.assemble args.1 args.2)

theorem applyArgs_precompose (b : a.Body) {X Y} (args : a.locals.Assignment X) (τ : C.Sub Y X) :
    HEq (a.applyArgs b (a.locals.precompose args τ)) (C.tmSub (a.applyArgs b args) τ) := by
  unfold applyArgs
  rw [a.locals.assemble_precompose]
  exact TypeOver.tmSub_comp_heq _ _ _

end Arity

namespace Tabulation

abbrev model := familiesCwf.{0}

/-- In the ambient context n : Nat, bind a local index i : Fin n.
The return type of the supplied body itself depends on i. -/
def element : Arity model Nat where
  locals := .cons (fun n => Fin n) (.nil _)
  result := fun p => Fin (p.2.val + 1)

def family (n : Nat) := (i : Fin n) → Fin (i.val + 1)

/-- This operation takes a binding argument and discharges its local index. -/
def tabulate (body : element.Body) : model.Tm Nat family :=
  fun n i => body ⟨n,i⟩

theorem apply_tabulate (body : element.Body) {X : Type} (size : X → Nat)
    (index : (x : X) → Fin (size x)) (x : X) :
    element.applyArgs body ⟨size, index, PUnit.unit⟩ x = tabulate body (size x) (index x) := rfl

theorem recover (body : element.Body) : (fun p : element.locals.target => tabulate body p.1 p.2) = body := by
  funext p
  cases p
  rfl

def useIndex : element.Body := fun p => ⟨p.2.val, Nat.lt_succ_self _⟩

/-- A binder-blind implementation returning one value for each size
cannot tabulate even this single admissible body. -/
theorem cannot_erase_index :
    ¬ ∃ f : Nat → Nat, ∀ n (i : Fin n), (tabulate useIndex n i).val = f n := by
  rintro ⟨f, holds⟩
  have h₀ := holds 2 ⟨0, by decide⟩
  have h₁ := holds 2 ⟨1, by decide⟩
  change 0 = f 2 at h₀
  change 1 = f 2 at h₁
  omega

end Tabulation
end Mettapedia.GSLT.LanguageDef.ContextualOperationArity
