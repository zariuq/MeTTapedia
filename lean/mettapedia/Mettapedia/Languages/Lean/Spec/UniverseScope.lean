module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Universe scope of a typed judgment

A term may be well scoped as a de Bruijn expression and still mention
a universe outside the declaration. Track both endpoints and their
common type together. This gives the domain required by beta and
the binder annotation introduced by eta, even when the body does
not mention that binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Expr Lean4Lean

def LocalDecl.LevelWF (U : Nat) : LocalDecl → Prop
  | .cdecl A => A.LevelWF U
  | .ldecl A v => A.LevelWF U ∧ v.LevelWF U

variable {U : Nat} {Γ : List LocalDecl} {i : Nat} {v A x y : Expr}

theorem LocalTyLookup.levelScope (h : LocalTyLookup Γ i A) (ctx : ∀ d ∈ Γ, LocalDecl.LevelWF U d) :
    A.LevelWF U := by
  induction h with
  | zeroC => exact (levelWF_liftN _ _ _).mpr (ctx _ List.mem_cons_self)
  | zeroL => exact (levelWF_liftN _ _ _).mpr (ctx _ List.mem_cons_self).1
  | succ _ ih => exact (levelWF_liftN _ _ _).mpr (ih fun d m => ctx d (.tail _ m))

theorem LocalValLookup.levelScope (h : LocalValLookup Γ i v A) (ctx : ∀ d ∈ Γ, LocalDecl.LevelWF U d) :
    v.LevelWF U ∧ A.LevelWF U := by
  induction h with
  | zero =>
    have entry := ctx _ List.mem_cons_self
    exact ⟨(levelWF_liftN _ _ _).mpr entry.2,(levelWF_liftN _ _ _).mpr entry.1⟩
  | succ _ ih =>
    have prev := ih fun d m => ctx d (.tail _ m)
    exact ⟨(levelWF_liftN _ _ _).mpr prev.1,(levelWF_liftN _ _ _).mpr prev.2⟩

theorem TypedDefEq.levelScope {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    (h : TypedDefEq ext pg E eqs U s Γ x y A) (ctx : ∀ d ∈ Γ, LocalDecl.LevelWF U d) :
    x.LevelWF U ∧ y.LevelWF U ∧ A.LevelWF U := by
  induction h with
  | bvar atIndex => exact ⟨trivial,trivial,atIndex.levelScope ctx⟩
  | symm _ ih =>
    obtain ⟨a,b,t⟩ := ih ctx
    exact ⟨b,a,t⟩
  | trans _ _ left right => exact ⟨(left ctx).1,(right ctx).2⟩
  | sortDF wf wf' _ => exact ⟨wf,wf',wf⟩
  | constDF _ _ _ left right _ _ => exact ⟨left,right,LevelWF.instL left _⟩
  | appDF _ _ fn arg =>
    obtain ⟨f,g,_,body⟩ := fn ctx
    obtain ⟨a,b,_⟩ := arg ctx
    exact ⟨⟨f,a⟩,⟨g,b⟩,body.inst a 0⟩
  | lamDF _ _ dom body =>
    obtain ⟨a,b,_⟩ := dom ctx
    obtain ⟨x,y,t⟩ := body (List.forall_mem_cons.mpr ⟨a,ctx⟩)
    exact ⟨⟨a,x⟩,⟨b,y⟩,⟨a,t⟩⟩
  | forallEDF _ _ dom body =>
    obtain ⟨a,b,u⟩ := dom ctx
    obtain ⟨x,y,v⟩ := body (List.forall_mem_cons.mpr ⟨a,ctx⟩)
    exact ⟨⟨a,x⟩,⟨b,y⟩,⟨u,v⟩⟩
  | defeqDF _ _ types terms =>
    exact ⟨(terms ctx).1,(terms ctx).2.1,(types ctx).2.1⟩
  | beta _ _ body arg =>
    obtain ⟨x,_,a⟩ := arg ctx
    obtain ⟨b,_,t⟩ := body (List.forall_mem_cons.mpr ⟨a,ctx⟩)
    exact ⟨⟨⟨a,b⟩,x⟩,b.inst x 0,t.inst x 0⟩
  | eta _ fn =>
    obtain ⟨f,_,pi⟩ := fn ctx
    exact ⟨⟨pi.1,(levelWF_liftN _ _ _).mpr f,trivial⟩,f,pi⟩
  | proofIrrel _ _ _ _ lhs rhs => exact ⟨(lhs ctx).1,(rhs ctx).2⟩
  | delta _ _ _ _ _ levels _ => exact ⟨levels,LevelWF.instL levels _,LevelWF.instL levels _⟩
  | extra _ _ _ _ _ levels _ =>
    exact ⟨LevelWF.instL levels _,LevelWF.instL levels _,LevelWF.instL levels _⟩
  | bvarZeta _ atIndex => exact ⟨trivial,atIndex.levelScope ctx⟩
  | letDF _ _ _ _ dom val body =>
    obtain ⟨a,b,_⟩ := dom ctx
    obtain ⟨x,y,_⟩ := val ctx
    obtain ⟨l,r,t⟩ := body (List.forall_mem_cons.mpr ⟨⟨a,x⟩,ctx⟩)
    exact ⟨⟨a,x,l⟩,⟨b,y,r⟩,t.inst x 0⟩
  | zeta _ _ _ val body =>
    obtain ⟨x,_,a⟩ := val ctx
    obtain ⟨b,_,t⟩ := body (List.forall_mem_cons.mpr ⟨⟨a,x⟩,ctx⟩)
    exact ⟨⟨a,x,b⟩,b.inst x 0,t.inst x 0⟩
  | natLitDF _ _ _ ih | strLitDF _ _ _ ih => exact ⟨trivial,(ih ctx).2⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ subject _ field =>
    exact ⟨(subject ctx).1,(subject ctx).2.1,(field ctx).1⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ project value =>
    exact ⟨(project ctx).1,(value ctx).2⟩
  | structEta _ _ _ _ _ _ _ _ obj fields => exact ⟨(obj ctx).1,(fields ctx).2⟩

theorem TypedDefEq.closedLevels {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    (h : TypedDefEq ext pg E eqs U s [] x y A) :
    x.LevelWF U ∧ y.LevelWF U ∧ A.LevelWF U :=
  h.levelScope (by simp)

theorem level_escape (U : Nat) :
    (Expr.sort (.param U)).ClosedN 0 ∧ ¬ (Expr.sort (.param U)).LevelWF U :=
  ⟨trivial,Nat.lt_irrefl _⟩

end Mettapedia.Languages.Lean.Spec
