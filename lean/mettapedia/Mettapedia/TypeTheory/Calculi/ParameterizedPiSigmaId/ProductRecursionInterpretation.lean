module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionReduction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstantExpansion

/-!
# Interpreting arithmetic under open signature assignments

The source uses three computational names. A receiving calculus
may give them different names, and interpret all other constants
by terms in its own open context. Reduction is preserved when the
natural recursor has its two computation rules there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion

open TypedEquality.Normalization ConstantSubstitution

variable {H : Type} {m n : Nat} {level : Nat → H} {v : Values H m}

def send (level : Nat → H) (v : Values H m) (σ : Sub H n m) (t : Tm Nat n) :=
  interpret v σ (t.mapHead level)

structure Names (v : Values H m) (z s recName : DeclName) : Prop where
  zero : v `zero = .const z
  succ : v `succ = .const s
  recursor : v `IndG = .const recName

variable {z s r : DeclName} (respect : Names v z s r)

theorem Names.lift (ok : Names v z s r) : Names (liftValues v) z s r where
  zero := by rw [liftValues,ok.zero]; rfl
  succ := by rw [liftValues,ok.succ]; rfl
  recursor := by rw [liftValues,ok.recursor]; rfl

def recRoot (H : Type) (z s r : DeclName) : RootComputation H :=
  iotaComputation r [(z,[]),(s,[.recursive])]

include respect in
theorem root_action (level : Nat → H) (σ : Sub H n m) {a b : Tm Nat n}
    (h : root.step a b) :
    (recRoot H z s r).step (send level v σ a) (send level v σ b) := by
  obtain ⟨p,methods,i,key,fs,args,method,size,tag,arity,choice,rfl,rfl⟩ := h
  obtain ⟨d,k,rfl⟩ := List.length_eq_two.mp size
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at tag choice
    obtain ⟨rfl,rfl⟩ := tag
    subst method
    obtain rfl := List.length_eq_zero_iff.mp arity
    refine ⟨send level v σ p,[send level v σ d,send level v σ k],0,z,[],[],
      send level v σ d,rfl,rfl,rfl,rfl,?_,rfl⟩
    simp [send,recApp,appSpine,Tm.mapHead,interpret,respect.recursor,respect.zero]
  | 1 =>
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at tag choice
    obtain ⟨rfl,rfl⟩ := tag
    subst method
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp arity
    refine ⟨send level v σ p,[send level v σ d,send level v σ k],1,s,[.recursive],[send level v σ x],
      send level v σ k,rfl,rfl,rfl,rfl,?_,?_⟩ <;>
      simp [send,recApp,appSpine,recArgs,Tm.mapHead,interpret,respect.recursor,respect.succ]
  | i+2 => simp at tag

variable {R : RootComputation H} {headEq : H → H → Prop}

include respect in
theorem movement (admitRoot : ∀ {k} {x y : Tm H k},
    (recRoot H z s r).step x y → R.step x y) (level : Nat → H) (σ : Sub H n m)
    {a b : Tm Nat n} (h : StepCore root (fun _ _ => False) a b) :
    StepCore R headEq (send level v σ a) (send level v σ b) := by
  induction h generalizing m with
  | betaPi t x =>
    simp only [send,Tm.mapHead,Tm.mapHead_inst0,interpret,interpret_inst0]
    exact .betaPi _ _
  | betaSigmaFst => exact .betaSigmaFst _ _
  | betaSigmaSnd => exact .betaSigmaSnd _ _
  | head h => contradiction
  | root h => exact .root (admitRoot (root_action respect level σ h))
  | congPiDom _ ih => exact .congPiDom (ih respect σ)
  | congPiCod _ ih => exact .congPiCod (ih respect.lift (liftSub σ))
  | congSigmaDom _ ih => exact .congSigmaDom (ih respect σ)
  | congSigmaCod _ ih => exact .congSigmaCod (ih respect.lift (liftSub σ))
  | congIdTy _ ih => exact .congIdTy (ih respect σ)
  | congIdLeft _ ih => exact .congIdLeft (ih respect σ)
  | congIdRight _ ih => exact .congIdRight (ih respect σ)
  | congLam _ ih => exact .congLam (ih respect.lift (liftSub σ))
  | congAppFun _ ih => exact .congAppFun (ih respect σ)
  | congAppArg _ ih => exact .congAppArg (ih respect σ)
  | congPairFst _ ih => exact .congPairFst (ih respect σ)
  | congPairSnd _ ih => exact .congPairSnd (ih respect σ)
  | congFst _ ih => exact .congFst (ih respect σ)
  | congSnd _ ih => exact .congSnd (ih respect σ)
  | congRefl _ ih => exact .congRefl (ih respect σ)

include respect in
theorem steps (admitRoot : ∀ {k} {x y : Tm H k},
    (recRoot H z s r).step x y → R.step x y) (level : Nat → H)
    {a b : Plain} (h : Reduces a b) :
    Relation.ReflTransGen (StepCore R headEq) (send level v Fin.elim0 a)
      (send level v Fin.elim0 b) :=
  h.lift (send level v Fin.elim0) (fun _ _ => movement respect admitRoot level _)

theorem substitute (v : Values H m) (level : Nat → H) (σ : Sub Nat n 0) (t : Tm Nat n) :
    send level v Fin.elim0 (subst σ t) = send level v (fun i => send level v Fin.elim0 (σ i)) t := by
  rw [send, Tm.mapHead_subst, interpret_subst]
  rfl

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion
