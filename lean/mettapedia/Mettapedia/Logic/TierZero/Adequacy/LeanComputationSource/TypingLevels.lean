module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingExposed

/-!
# Changing the universe expressions of a typed term

Equivalent universe vectors may produce syntactically different
types for the very same constant. Structural generation lets us
change every level of an endpoint while retaining the type of the
other endpoint, including under local definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y T : Expr} {P : Name → Prop} {ls ms ns : List VLevel}

theorem vectors (left : List.Forall₂ (· ≈ ·) ls ms) (right : List.Forall₂ (· ≈ ·) ms ns) :
    List.Forall₂ (· ≈ ·) ls ns := by
  induction left generalizing ns with
  | nil => exact right
  | cons h _ ih =>
    cases right with
    | cons h' tail => exact .cons (h.trans h') (ih tail)

theorem common (left : List.Forall₂ (· ≈ ·) ls ns) (right : List.Forall₂ (· ≈ ·) ms ns) :
    List.Forall₂ (· ≈ ·) ls ms := by
  induction left generalizing ms with
  | nil => cases right; exact .nil
  | cons h _ ih =>
    cases right with
    | cons h' tail => exact .cons (h.trans h'.symm) (ih tail)

theorem equivalent_instances (same : List.Forall₂ (· ≈ ·) ls ms) (e : Expr) :
    EqUpToLevels (e.instL ls) (e.instL ms) := by
  induction e with
  | bvar => exact .bvar _
  | sort => exact .sort (VLevel.inst_congr rfl same)
  | const n us =>
    apply EqUpToLevels.const
    induction us with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (VLevel.inst_congr rfl same) ih
  | app _ _ f a => exact .app f a
  | lam _ _ dom body => exact .lam dom body
  | forallE _ _ dom body => exact .forallE dom body
  | letE _ _ _ dom val body => exact .letE dom val body
  | lit => exact .lit _
  | proj _ _ _ obj => exact .proj _ _ obj

theorem Generation.variant (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (same : EqUpToLevels x y) (scope : y.LevelWF U) (typed : Revision.Derives t U s Γ x x T) :
    Revision.Derives t U s Γ x y T := by
  induction same generalizing Γ T with
  | bvar | lit => exact typed
  | sort eq =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | sort wf => exact path.cast (.sortDF wf scope eq)
  | const n eq =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | constant hit safe levels wf left size before =>
      have first := Revision.Derives.constDF (Γ := Γ) hit safe levels wf left size before
      exact path.cast (first.symm.trans (.constDF hit safe levels wf scope size (vectors before eq)))
  | app _ _ fn arg =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | apply f a => exact path.cast (.appDF (fn ctx scope.1 f) (arg ctx scope.2 a))
  | lam _ _ domain body =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | lambda a b => exact path.cast (.lamDF (domain ctx scope.1 a) (body (.formed ctx a) scope.2 b))
  | forallE _ _ domain body =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | product a b => exact path.cast (.forallEDF (domain ctx scope.1 a) (body (.formed ctx a) scope.2 b))
  | letE _ _ _ domain value body =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | define a v b =>
      exact path.cast (.letDF (domain ctx scope.1 a) (value ctx scope.2.1 v) (body (.defined ctx v) scope.2.2 b))
  | proj _ _ _ ih =>
    obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
    cases shape with
    | projection pick => exact path.cast (pick.congruent (ih ctx scope pick.subject))

theorem Generation.instances (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
    (same : List.Forall₂ (· ≈ ·) ls ms) (wf : ∀ l ∈ ms, l.WF U)
    (typed : Revision.Derives t U s Γ (x.instL ls) (x.instL ls) T) :
    Revision.Derives t U s Γ (x.instL ls) (x.instL ms) T :=
  ok.variant ctx (equivalent_instances same x) (Expr.LevelWF.instL wf _) typed

theorem Regular.variant (ok : Regular t s) (ctx : Entered .introduced U P t s Γ)
    (same : EqUpToLevels x y) (scope : y.LevelWF U) (typed : Revision.Derives t U s Γ x x T) :
    Revision.Derives t U s Γ x y T :=
  ok.generation.variant ctx same scope typed

theorem Regular.instances (ok : Regular t s) (ctx : Entered .introduced U P t s Γ)
    (same : List.Forall₂ (· ≈ ·) ls ms) (wf : ∀ l ∈ ms, l.WF U)
    (typed : Revision.Derives t U s Γ (x.instL ls) (x.instL ls) T) :
    Revision.Derives t U s Γ (x.instL ls) (x.instL ms) T :=
  ok.generation.instances ctx same wf typed

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
