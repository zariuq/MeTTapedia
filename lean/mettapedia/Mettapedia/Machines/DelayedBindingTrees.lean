module

public import Mettapedia.Machines.DelayedArguments
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

/-!
# Delayed opening of Transform binding trees

Application and abstraction are recognized by the declared head and
the binder arity of each operand. Other constructors are inert at the
head but their children still participate in capture-avoiding readback.

`Term.instantiateAt` supplies the source contraction. The simultaneous
substitution in the result agrees with the existing contextual graft
on bodies supported by their parameter slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.GraftSemantics

variable {H : Type}

/-- An environment replaces its innermost variables and drops the
corresponding binders, leaving any surrounding names free. -/
def slots (ρ : List (Term H)) (i : Nat) : Term H :=
  ρ[i]?.getD (.idx (i - ρ.length))

def fill (ρ : List (Term H)) (depth : Nat) (t : Term H) :=
  Term.substituteMany (underBinders depth (slots ρ)) t

theorem empty (t : Term H) : fill [] 0 t = t := by
  have none : slots ([] : List (Term H)) = Term.idx := by funext i; simp [slots]
  simp [fill,none]

private theorem single_after_lift (a t : Term H) :
    Term.substituteMany (singleEnvironment 0 a) (Term.lift 0 1 t) = t := by
  rw [lift_zero_eq_renameMany,Term.substituteMany_rename]
  have drop : (fun i => singleEnvironment 0 a (1 + i)) = Term.idx := by
    funext i
    simp [singleEnvironment,Term.instantiateAt,Nat.add_comm]
  rw [drop,Term.substituteMany_ids]

theorem extend (a : Term H) (ρ : List (Term H)) (b : Term H) :
    fill (a :: ρ) 0 b = Term.instantiateAt 0 a (fill ρ 1 b) := by
  rw [instantiateAt_parallel,fill,underBinders_zero,fill,Term.substituteMany_comp]
  congr 1
  funext i
  cases i with
  | zero =>
    simp [slots,underBinders_eq,singleEnvironment,Term.instantiateAt,
      lift_zero_eq_renameMany,show (fun i : Nat => i) = id from rfl]
  | succ i =>
    simp [slots,underBinders_eq,single_after_lift]

/-- At the full arity the machine's readback is the scoped application,
even when the arguments mention one another's index numbers. -/
theorem fill_graft (ρ : List (Term H)) (t : Term H)
    (support : Term.supportedAt ρ.length t = true) :
    graft ρ.length ρ t = some (fill ρ 0 t) := by
  simp only [graft,support,and_self,ite_true,fill,underBinders_zero]
  congr 1
  apply Term.substituteMany_congr_scoped _ t support
  intro i hi
  simp [argumentAt,slots,List.getElem?_eq_getElem hi]

inductive Role
  | application
  | abstraction
  | definition
  | other

structure Signature (H : Type) where
  role : H → Role
  app : H
  uniqueApp : ∀ h, role h = .application ↔ h = app

namespace Signature

variable (S : Signature H)

def apply (f a : Term H) : Term H := .node S.app (.cons 0 f (.cons 0 a .nil))

def asView : Role → Fields H → View (Term H)
  | .application, .cons 0 f (.cons 0 a .nil) => .app f a
  | .abstraction, .cons 1 b .nil => .lam b
  | .definition, .cons 0 v (.cons 1 b .nil) => .letE v b
  | _, _ => .other

def inspect : Term H → View (Term H)
  | .idx i => .var i
  | .node h fs => asView (S.role h) fs

variable {S} {t f x b : Term H}

private theorem application (h : S.inspect t = .app f x) : t = S.apply f x := by
  cases t with
  | idx => contradiction
  | node head fs =>
    rw [inspect, asView.eq_def] at h
    split at h <;> try contradiction
    rename_i op
    cases h
    rw [(S.uniqueApp _).mp op]
    rfl

private theorem index {i : Nat} (h : S.inspect t = .var i) : t = .idx i := by
  cases t with
  | idx => cases h; rfl
  | node => rw [inspect,asView.eq_def] at h; split at h <;> contradiction

def translateView (ρ : List (Term H)) : View (Term H) → View (Term H)
  | .app f a => .app (fill ρ 0 f) (fill ρ 0 a)
  | .lam b => .lam (fill ρ 1 b)
  | .letE x b => .letE (fill ρ 0 x) (fill ρ 1 b)
  | v => v

private theorem shape (role : Role) (ρ : List (Term H)) (fs : Fields H) :
    asView role (substituteFields (slots ρ) fs) = translateView ρ (asView role fs) := by
  rcases fs with _ | ⟨_|(_|n),x,_|⟨_|(_|m),y,_|_⟩⟩ <;> cases role <;>
    simp only [substitute_fields_cons,substitute_fields_nil,asView,translateView,fill,underBinders_zero]

theorem placed (ρ : List (Term H)) {v : View (Term H)}
    (nonVar : ∀ i, v ≠ .var i) (h : S.inspect t = v) :
    S.inspect (fill ρ 0 t) = translateView ρ v := by
  cases t with
  | idx i => exact (nonVar i h.symm).elim
  | node head fs =>
    rw [← h,fill,underBinders_zero,substitute_node,inspect,inspect,shape]

def language [SizeOf H] (S : Signature H) : Language (Term H) where
  view := S.inspect
  apply := S.apply
  openBody b a := Term.instantiateAt 0 a b
  fill := fill
  app_view f a := by rw [apply,inspect,(S.uniqueApp S.app).mpr rfl]; rfl
  app_size := by
    intro t f a h
    rw [application h,apply]
    simp
    omega
  empty := empty
  extend := extend
  hit := by
    intro t i ρ a h atIndex
    simp [index h,fill,slots,atIndex]
  miss := by
    intro t i ρ h atIndex
    simp [index h,fill,slots,atIndex,inspect]
  application := by
    intro t f x ρ h
    simp only [application h,apply,fill,underBinders_zero,substitute_node,
      substitute_fields_cons,substitute_fields_nil]
  abstraction := fun ρ h => placed ρ (by simp) h
  definition := fun ρ h => placed ρ (by simp) h
  inert := fun ρ h => placed ρ (by simp) h

/-- Repeated native abstractions at an application boundary. -/
def binders (lam : H) (b : Term H) : Nat → Term H
  | 0 => b
  | n+1 => .node lam (.cons 1 (binders lam b n) .nil)

theorem opens {lam : H} (tag : S.role lam = .abstraction) (b : Term H) (n : Nat) :
    Opens S.inspect n (binders lam b n) b := by
  induction n with
  | zero => exact .body _
  | succ n ih =>
    refine .binder ?_ ih
    rw [binders,inspect,tag]
    rfl

/-- The order differs at the interface. Contextual graft names slot
zero first. Currying supplies the outermost slot first. -/
theorem graft_at_body [SizeOf H] {lam : H} (tag : S.role lam = .abstraction)
    (arguments : List (Term H)) (body : Term H)
    (support : Term.supportedAt arguments.length body = true) :
    ∃ t, advance S.inspect (arguments.length + arguments.length)
      (load (S.language.spine (binders lam body arguments.length) arguments.reverse)) = some t ∧
        graft arguments.length arguments body = some (S.language.readback t) := by
  refine ⟨residual body arguments.reverse,?_,?_⟩
  · have steps := S.language.telescope arguments.reverse
      (S.opens tag body arguments.reverse.length)
    rw [List.length_reverse] at steps
    exact steps
  · rw [Language.residual_read,List.reverse_reverse]
    exact fill_graft _ _ support

end Signature

end Mettapedia.Machines.Delayed.BindingTrees
