module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EmbeddingRules

/-!
# Reopening a position and all of its bound scopes

The outer rule and its child need different embeddings when a
field binds variables. Compute the child embedding by recursion on
the width of that field. Keep the order of the other arguments.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open DependentJudgments
open Motion (Endpoint AtPoint Query observe Goal Point Sequent)
open FormationSensitive (ContextFormation)
open FamilyReading.Receiving
open PathPremises (Shape)

variable {P : Program} {n m k : Nat} {q r : Query P.root}
  {Γ : Context n} {hs : List (Call P.root.judgments n)} (f : Reopening P)

def fields (e : Embedding P Γ) (xs : Assignment k n) : Assignment k e.size :=
  fun i => subst e.sub (xs i)

theorem read (e : Embedding P Γ) {i : ConstructorNames.Interpretation}
    {σ : Assignment i.before.arity n} {t : Term n} (seen : unpack i t = some σ) :
    unpack i (subst e.sub t) = some (fields e σ) := by
  rw [← unpack_head _ _ _ seen,substitute_constructor,unpack_apply]
  rfl

theorem off (e : Embedding P Γ) {σ τ : Assignment k n} {j : Nat}
    (other : (forward σ).eraseIdx j = (forward τ).eraseIdx j) :
    (forward (fields e σ)).eraseIdx j = (forward (fields e τ)).eraseIdx j := by
  have act (xs : Assignment k n) : forward (fields e xs) = (forward xs).map (subst e.sub) := by
    simp [forward,fields,List.map_ofFn,Function.comp_def]
  rw [act,act,List.eraseIdx_map,List.eraseIdx_map,other]

theorem lift_sub (e : Embedding P Γ) (A : Term n) :
    (e.lift A).sub = liftSub e.sub := (liftSub_renSub e.names).symm

theorem call_weaken {ds : DependentJudgments.Signature} :
    (Call.atSub (ds := ds) (fun i : Fin n => .var (wk i))) = Call.weaken := by
  funext c
  change Call.atSub (renSub wk) c = _
  simp [Call.atSub,Call.weaken]

theorem beneath (k : Nat) {s t : Endpoint n}
    (openAt : under k Γ hs s t = some q) :
    ∃ g : Reopening P, under k (f.atContext Γ).target ((f.atContext Γ).assumptions hs)
      (s.atSub (f.atContext Γ).sub) (t.atSub (f.atContext Γ).sub) = some (g.sequent q) := by
  induction k generalizing n f with
  | zero => cases openAt; exact ⟨f,rfl⟩
  | succ k ih =>
    obtain ⟨A,B,C,x,y,rfl,rfl,rest⟩ := under_succ.mp openAt
    obtain ⟨g,inside⟩ := ih f.lift rest
    let e := f.atContext Γ
    refine ⟨g,under_succ.mpr ⟨subst e.sub A,subst (liftSub e.sub) B,subst (liftSub e.sub) C,
      subst (liftSub e.sub) x,subst (liftSub e.sub) y,rfl,rfl,?_⟩⟩
    simp only [lift,call_weaken,Embedding.beneath,lift_sub,Endpoint.atSub] at inside
    rw [call_weaken]
    exact inside

theorem atPort {p : Port} {s : MovementTelescopes.Site} {x y : Endpoint n}
    (go : p.child P.root s ⟨_,Γ,hs,.step x y⟩ = some q) :
    ∃ g : Reopening P, p.child P.root s (f.sequent ⟨_,Γ,hs,.step x y⟩) = some (g.sequent q) := by
  obtain ⟨i,j,σ,τ,port,l,r,elsewhere,inner⟩ := Port.child_step.mp go
  obtain ⟨g,next⟩ := f.beneath _ inner
  let e := f.atContext Γ
  refine ⟨g,Port.child_step.mpr ⟨_,_,_,_,port,read e l,read e r,off e elsewhere,?_⟩⟩
  simpa only [Endpoint.atSub,fields,e,subst_comp] using! next

theorem position {i : Nat} (go : P.child (.inl i) q = some r) :
    ∃ g : Reopening P, P.child (.inl i) (f.sequent q) = some (g.sequent r) := by
  obtain ⟨s,p,here,active,_,_,child⟩ := P.at_position go
  rcases q with ⟨n,Γ,hs,v⟩
  simp only [Program.child,here,active,bind,Option.bind_some]
  cases v with
  | step => exact f.atPort child
  | equation t x y =>
    obtain ⟨m,Δ,ks,b,c,one,same,rfl⟩ := Port.child_equation.mp child
    obtain ⟨g,seen⟩ := f.atPort one
    let e := g.atContext Δ
    exact ⟨g,Port.child_equation.mpr ⟨_,_,_,b.atSub e.sub,c.atSub e.sub,seen,
      congrArg (subst e.sub) same,rfl⟩⟩
  | _ => simp [Port.child] at child

theorem field (inside : Column.Inside P.root q r) :
    ∃ g : Reopening P, Column.Inside P.root (f.sequent q) (g.sequent r) := by
  cases inside with
  | @binder n Γ hs a b x y =>
    let e := f.atContext Γ
    refine ⟨f.lift,?_⟩
    simp only [sequent,lift,Goal.atSub,subst]
    rw [e.beneath,lift_sub]
    exact .binder ..
  | @field n Γ hs t x y c mem σ τ l r elsew m Δ ks b u v opened =>
    obtain ⟨g,next⟩ := f.beneath _ opened
    let e := f.atContext Γ
    let j := g.atContext Δ
    refine ⟨g,.field _ _ _ _ _ c mem _ _ (read e l) (read e r) (off e elsew) _ _
      (subst j.sub b) (subst j.sub u) (subst j.sub v) ?_⟩
    simpa only [sequent,Goal.atSub,Endpoint.atSub,fields,e,j,subst_comp] using! next

#print axioms position
#print axioms field

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Reopening
