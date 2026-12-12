module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgePublication

/-! # Independence of two live knowledge requests
Disjoint data writes do not establish joint consistency. Start from two
individually licensed requests and a model of their joint information.
Their guards remain entailed at either declared residual cut and the two
terminal theories admit exactly the same subsequent assignments. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Cut
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualResidual (Problem Models)
open History (Batch Book facts)
open SetStore (AskTiming)
variable {S : Signature} {V : Type} {d : V → MetaArity S}

def Refines (new old : Facts d) := ∀ {Y : Type} (t : Y → MetaArity S) (h : Assignment d t), Holds h new → Holds h old
def Equivalent (one two : Facts d) := Refines one two ∧ Refines two one

theorem feasible_under {new old : Facts d} (restrict : Refines new old) (yes : Feasible new) : Feasible old := by
  obtain ⟨Y,t,h,ok⟩ := yes; exact ⟨Y,t,h,restrict t h ok⟩

theorem granted_under {new old : Facts d} (restrict : Refines new old) (q : Query d) (m : Mode)
    (allowed : Grants old q m) (live : Feasible new) : Grants new q m := by
  have restricts (b : Bool) : Possible new q b → Possible old q b := by
    rintro ⟨Y,t,h,holds,v⟩; exact ⟨Y,t,h,restrict t h holds,v⟩
  obtain ⟨Y,t,h,sol⟩ := live
  by_cases eq : Fits h q
  · have yes : Possible new q true := ⟨Y,t,h,sol,⟨fun _ => rfl,fun _ => eq⟩⟩
    cases m with
    | equal => exact ⟨yes,fun bad => allowed.2 (restricts false bad)⟩
    | different => exact False.elim (allowed.2 (restricts true yes))
  · have no : Possible new q false := ⟨Y,t,h,sol,by simpa using eq⟩
    cases m with
    | equal => exact False.elim (allowed.2 (restricts false no))
    | different => exact ⟨no,fun bad => allowed.2 (restricts true bad)⟩

theorem full_refines_ask (K : Facts d) (req : Request d) : Refines (full K req) (ask K req) := by
  rcases req with ⟨matching,tells,timing,checks⟩
  cases timing with
  | beforeTells => exact fun _ h done_ => ((holds_add h _ _).mp done_).1
  | afterTells => exact fun _ _ done_ => done_

theorem ask_after (K : Facts d) (a b : Request d) : Refines (ask (full K a) b) (ask K b) := by
  rcases b with ⟨matching,tells,timing,checks⟩
  cases timing <;> intro Y t h known <;> simp only [ask,full,holds_add] at known ⊢ <;> tauto

theorem exchange_models (K : Facts d) (a b : Request d) : Equivalent (full (full K a) b) (full (full K b) a) := by
  constructor <;> intro Y t h known <;> simp only [full,holds_add] at known ⊢ <;> tauto

theorem residual (K : Facts d) (a b : Request d) (old : Licensed K b)
    (joint : Feasible (full (full K a) b)) : Licensed (full K a) b :=
  ⟨joint,fun g mem => granted_under (ask_after K a b) g.2 g.1 (old.2 g mem)
    (feasible_under (full_refines_ask (full K a) b) joint)⟩

theorem diamond (K : Facts d) (a b : Request d) (ga : Licensed K a) (gb : Licensed K b)
    (joint : Feasible (full (full K a) b)) :
    Licensed (full K a) b ∧ Licensed (full K b) a ∧ Equivalent (full (full K a) b) (full (full K b) a) := by
  have same := exchange_models K a b
  exact ⟨residual K a b gb joint,residual K b a ga (feasible_under same.1 joint),same⟩

set_option backward.isDefEq.respectTransparency false in
/-- An ask in this fragment has the original separating-frame meaning. -/
theorem grants_iff_ask (K : Facts d) (q : Query d) (m : Mode) (frameOK : Keeps (generator d) K.apart) :
    Grants K q m ↔ Feasible K ∧ (DisequalityFrames.frames (Interface.Frames.contextual S)).Entails
      (a:=⟨⟨V,d⟩,K.apart,frameOK⟩) K.equal (fun _ f => if m=.equal then Fits f.1 q else ¬Fits f.1 q) := by
  rw [DisequalityFrames.entails_iff (X:=Interface.Frames.contextual S) (D:=⟨⟨V,d⟩,K.apart,frameOK⟩) K.equal (observation:=fun b (h : Assignment d b.arity) =>
    if m=.equal then Fits h q else ¬Fits h q)]
  cases m with
  | equal =>
    constructor
    · rintro ⟨⟨Y,t,h,sol,_⟩,no⟩
      exact ⟨⟨Y,t,h,sol⟩,fun ⟨Y,t⟩ h p n => by
        simp only [ite_true]; by_contra neq
        exact no ⟨Y,t,h,⟨p,n⟩,by simpa using neq⟩⟩
    · rintro ⟨⟨Y,t,h,p,n⟩,all⟩
      refine ⟨⟨Y,t,h,⟨p,n⟩,⟨fun _ => rfl,fun _ => all ⟨Y,t⟩ h p n⟩⟩,?_⟩
      rintro ⟨Y,t,h,⟨p,n⟩,neq⟩
      exact Bool.noConfusion (neq.mp (all ⟨Y,t⟩ h p n))
  | different =>
    constructor
    · rintro ⟨⟨Y,t,h,sol,_⟩,no⟩
      exact ⟨⟨Y,t,h,sol⟩,fun ⟨Y,t⟩ h p n => by
        change ¬ Fits h q; intro eq; exact no ⟨Y,t,h,⟨p,n⟩,⟨fun _ => rfl,fun _ => eq⟩⟩⟩
    · rintro ⟨⟨Y,t,h,p,n⟩,all⟩
      have neq : ¬ Fits h q := all ⟨Y,t⟩ h p n
      refine ⟨⟨Y,t,h,⟨p,n⟩,by simpa using neq⟩,?_⟩
      rintro ⟨Y,t,h,⟨p,n⟩,yes⟩
      exact (show ¬ Fits h q from all ⟨Y,t⟩ h p n) (yes.mpr rfl)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Cut
