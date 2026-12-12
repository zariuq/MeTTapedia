module

public import Mettapedia.Logic.TierZero.ScopedFlat
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.LocallyNameless

/-! # Scoped typing with a fresh name per lambda premise

The guest uses the existing locally nameless terms, context lookup, and opening
operation. A rule witness proposes a name. The kernel checks freshness for both
the caller and the body before opening the latter. The reference typing relation
independently states its variable, application and abstraction rules.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Binders
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT (Ty)
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.LocallyNameless
open Mettapedia.Logic.TierZero

def free (a : Nat) : Tm → Bool
  | .bvar _ => false
  | .fvar b => decide (b = a)
  | .app f e => free a f || free a e
  | .lam _ t => free a t

theorem free_iff (a : Nat) (t : Tm) : free a t = true ↔ Tm.FreeIn a t := by
  induction t <;> simp [free, Tm.FreeIn, *]

inductive Rule where
  | app (f e : Tm) (domain codomain : Ty)
  | lam (body : Tm) (domain codomain : Ty) (name : Nat)
  deriving DecidableEq

abbrev theory : Theory where
  Decl := Nat × Ty
  J := Tm × Ty
  Rule := Rule
  lookupLocal Γ a := (Γ.lookup a).map fun ty => (.fvar a,ty)
  instanceAt Γ
    | .app f e A B => some ([([],(f,.arr A B)),([],(e,A))],(.app f e,B))
    | .lam body A B a =>
      if a ∈ Ctx.names Γ ∨ free a body then none else
        some ([([(a,A)],(Tm.openAt 0 a body,B))],(.lam A body,.arr A B))

theorem derives_iff_typing (Γ : Ctx) (t : Tm) (A : Ty) :
    Derives theory [] (Γ,(t,A)) ↔ Typing Γ t A := by
  constructor
  · intro h
    refine Derives.rec (T := theory) (lib := [])
      (motive := fun s _ => Typing s.1 s.2.1 s.2.2)
      (fun m => False.elim (List.not_mem_nil m)) ?_ ?_ h
    · intro ctx a j hit
      cases read : ctx.lookup a with
      | none => simp [theory,read] at hit
      | some ty =>
        simp [theory,read] at hit
        subst j
        exact .fvar read
    · intro ctx rule ps c hit _ ih
      cases rule with
      | app f e A B =>
        obtain ⟨rfl,rfl⟩ := Option.some.inj hit |> Prod.mk.inj
        exact .app (ih ([],(f,Ty.arr A B)) (by simp)) (ih ([],(e,A)) (by simp))
      | lam body A B a =>
        by_cases bad : a ∈ Ctx.names ctx ∨ free a body = true
        · simp [theory,bad] at hit
        · simp [theory,bad] at hit
          obtain ⟨rfl,rfl⟩ := hit
          exact .lam a (fun h => bad (.inl h)) (fun h => bad (.inr ((free_iff a body).mpr h)))
            (ih ([(a,A)],(Tm.openAt 0 a body,B)) (by simp))
  · intro h
    induction h with
    | @fvar Γ a A hit =>
      exact .localAt (i := a) (by simp [theory,hit])
    | @app Γ f e A B _ _ hf he =>
      refine .applyRule (r := Rule.app f e A B) rfl ?_
      intro p hp
      rcases List.mem_cons.mp hp with rfl | rest
      · exact hf
      · obtain rfl := List.mem_singleton.mp rest
        exact he
    | @lam Γ A B body a freshCtx freshBody _ ih =>
      have good : ¬ (a ∈ Ctx.names Γ ∨ free a body = true) :=
        fun bad => bad.elim freshCtx (fun h => freshBody ((free_iff a body).mp h))
      refine .applyRule (r := Rule.lam body A B a)
        (ps := [([(a,A)],(Tm.openAt 0 a body,B))]) (by simp [theory,good]) ?_
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ih

def identity : Graph theory :=
  [(.localAt 7,[(7,.atom)],[]),(.applyRule (.lam (.bvar 0) .atom .atom 7),[],[.node 0])]

theorem identity_checked :
    checkGraph [] identity (.node 1) ([],(.lam .atom (.bvar 0),.arr .atom .atom)) = true := by decide

/-- The body proof remains a local theorem even after it has supplied a closed abstraction. -/
theorem escaped_root_refused :
    checkGraph [] identity (.node 0) ([],(.fvar 7,.atom)) = false := by decide

theorem capture_refused :
    theory.instanceAt [] (.lam (.fvar 7) .atom .atom 7) = none := by decide

/-- No classifier of only (term,type) can preserve and reflect all open judgments. -/
theorem erasing_scope_impossible :
    ¬ ∃ classify : Tm × Ty → Prop, ∀ (Γ : Ctx) t A, classify (t,A) ↔ Derives theory [] (Γ,(t,A)) := by
  rintro ⟨classify,ok⟩
  have allowed : Typing [(7,Ty.atom)] (.fvar 7) Ty.atom := .fvar rfl
  have shared := (ok _ _ _).mpr ((derives_iff_typing _ _ _).mpr allowed)
  have impossible := (derives_iff_typing [] _ _).mp ((ok [] _ _).mp shared)
  cases impossible with
  | fvar h => contradiction

end Mettapedia.Logic.TierZero.Scoped.Binders
