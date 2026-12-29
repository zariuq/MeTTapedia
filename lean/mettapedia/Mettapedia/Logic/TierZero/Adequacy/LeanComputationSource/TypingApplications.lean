module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingUniqueness

/-!
# Using structural typings without type uniqueness

A typed application can be changed at precisely the types of its
operands. Variables, constants and literals each have a fixed
initial type. This makes conversion to one of these forms sufficient
for its use as a replacement in any application spine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open TypedSpine (Replaces)
open NatLitArith (litE natE)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {P : Name → Prop}
    {x y f g A T : Expr} {i : Nat} {n : Name} {ci : ConstInfo} {ls : List VLevel}

section

variable (ok : Generation t s) (ctx : Entered .introduced U P t s Γ)
include ok ctx

theorem Generation.constant (hit : t.visible.lookup n = some ci)
    (typed : Revision.Derives t U s Γ (.const n ls) y T) :
    constAllowed s ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars ∧
    Path t U s Γ (ci.type.instL ls) T := by
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape with
  | constant found safe scope wf actual size eq =>
    obtain rfl := Option.some.inj (found.symm.trans hit)
    obtain ⟨_,formed⟩ := TypeFormation.outside ok.closed (ok.types.constant hit safe wf size)
      ((ok.closed.type_closed hit).instL _) Γ
    exact ⟨safe,scope,actual,eq.length_eq.symm.trans size,
      (Path.one (ok.instances ctx eq actual formed).symm).trans path⟩

theorem Generation.application (typed : Revision.Derives t U s Γ (.app f x) y T) :
    ∃ D B, Revision.Derives t U s Γ f f (.forallE D B) ∧ Revision.Derives t U s Γ x x D ∧
      Path t U s Γ (B.inst x) T := by
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape with
  | apply fn arg => exact ⟨_,_,fn,arg,path⟩

theorem Generation.projection (typed : Revision.Derives t U s Γ (.proj n i x) y T) :
    ∃ S A, Selection t U s Γ n i x S A ∧ Path t U s Γ A T := by
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape with
  | projection pick => exact ⟨_,_,pick,path⟩

theorem Generation.replace_app (fn : Replaces t U s Γ f g) (arg : Replaces t U s Γ x y) :
    Replaces t U s Γ (.app f x) (.app g y) := by
  intro T typed
  obtain ⟨_,_,function,operand,path⟩ := ok.application ctx typed
  exact path.cast (Revision.Derives.appDF (fn function).symm (arg operand).symm).symm

theorem Generation.replace_spine (fn : Replaces t U s Γ f g) {xs ys : List Expr}
    (args : List.Forall₂ (Replaces t U s Γ) xs ys) :
    Replaces t U s Γ (f.appN xs) (g.appN ys) := by
  induction args generalizing f g with
  | nil => exact fn
  | cons first _ ih => exact ih (ok.replace_app ctx fn first)

end

variable (ok : Regular t s) (ctx : Entered .introduced U P t s Γ)
include ok ctx

theorem Regular.constant (hit : t.visible.lookup n = some ci)
    (typed : Revision.Derives t U s Γ (.const n ls) y T) :
    constAllowed s ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars ∧
    Path t U s Γ (ci.type.instL ls) T :=
  ok.generation.constant ctx hit typed

theorem Regular.application (typed : Revision.Derives t U s Γ (.app f x) y T) :
    ∃ D B, Revision.Derives t U s Γ f f (.forallE D B) ∧ Revision.Derives t U s Γ x x D ∧
      Path t U s Γ (B.inst x) T :=
  ok.generation.application ctx typed

theorem Regular.no_projection : ¬ Revision.Derives t U s Γ (.proj n i x) y T := by
  intro typed
  obtain ⟨_,_,pick,_⟩ := ok.generation.projection ctx typed
  exact pick.inactive ok.quiet

theorem Regular.replace_var (lookup : LocalTyLookup Γ i A)
    (eq : Revision.Derives t U s Γ x (.bvar i) A) : Replaces t U s Γ x (.bvar i) := by
  intro T typed
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape with
  | variableAt other =>
    obtain rfl := one_type lookup other
    exact path.cast eq

theorem Regular.replace_const (hit : t.visible.lookup n = some ci)
    (eq : Revision.Derives t U s Γ x (.const n ls) (ci.type.instL ls)) :
    Replaces t U s Γ x (.const n ls) := by
  intro T typed
  exact (ok.constant ctx hit typed).2.2.2.2.cast eq

theorem Regular.replace_number (eq : Revision.Derives t U s Γ x (litE i) natE) :
    Replaces t U s Γ x (litE i) := by
  intro T typed
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape
  exact path.cast eq

theorem Regular.replace_app (fn : Replaces t U s Γ f g) (arg : Replaces t U s Γ x y) :
    Replaces t U s Γ (.app f x) (.app g y) :=
  ok.generation.replace_app ctx fn arg

theorem Regular.replace_spine (fn : Replaces t U s Γ f g) {xs ys : List Expr}
    (args : List.Forall₂ (Replaces t U s Γ) xs ys) :
    Replaces t U s Γ (f.appN xs) (g.appN ys) :=
  ok.generation.replace_spine ctx fn args

theorem Regular.argument {j : Nat} {z : Expr}
    (first : Revision.Derives t U s Γ x (litE i) natE)
    (second : Revision.Derives t U s Γ y (litE j) natE)
    (typed : Revision.Derives t U s Γ (f.appN [litE i,litE j]) z T) :
    Revision.Derives t U s Γ (f.appN [x,y]) z T :=
  (ok.replace_spine ctx (.same f)
    (.cons (ok.replace_number ctx first) (.cons (ok.replace_number ctx second) .nil))).use typed

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
