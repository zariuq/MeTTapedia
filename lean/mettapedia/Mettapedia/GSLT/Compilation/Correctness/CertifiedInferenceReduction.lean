module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationActions

/-!
# Reduction equations for nested declaration readers

Some of the readers recurse through a list under a binder. Open as many
layers of their defining equations as needed for closed computation.
At the boundary the original function applies. Every layer is proved
equal to that function on arbitrary input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Reduction

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Call)
open LbnfDecode (Decode)
open InterpretationAgreement (specPattern planArgAction)
open SignatureInterpretation (ReplacementPlan)

def layers {α : Type*} (step : α → α) (f : α) : Nat → α
  | 0 => f
  | n+1 => step (layers step f n)

theorem fixed {α : Type*} {step : α → α} {f : α} (eq : f = step f) (n : Nat) :
    f = layers step f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact eq.trans (congrArg step ih)

abbrev Prem := Judgments.Premise

def resolve (next : List String → List String → Prem → Prem)
    (visible bound : List String) : Prem → Prem
  | .call c => .call (Lexical.call visible bound c)
  | .fresh x a body => .fresh x a (body.map (next visible (x :: bound)))
  | .assuming h body => .assuming (Lexical.call visible bound h) (body.map (next visible bound))
  | .proving k a b x y => .proving k a b (Lexical.term visible bound x) (Lexical.term visible bound y)

theorem resolve_eq (n : Nat) : Lexical.premise = layers resolve Lexical.premise n := by
  apply fixed
  funext visible bound p
  cases p <;> rw [Lexical.premise] <;> rfl

def uses (next : Prem → ConstructorOccurrences.Uses) : Prem → ConstructorOccurrences.Uses
  | .call q => Lexical.references q
  | .fresh _ _ ps => ps.flatMap next
  | .assuming h ps => Lexical.references h ++ ps.flatMap next
  | .proving _ _ _ a b => a.constructorRefs ++ b.constructorRefs

theorem uses_eq (n : Nat) : Lexical.uses = layers uses Lexical.uses n := by
  apply fixed
  funext p
  cases p <;> rw [Lexical.uses] <;> rfl

def move (next : Change → Prem → Prem) (f : Change) : Prem → Prem
  | .call c => .call (f.call c)
  | .fresh x a ps => .fresh x (f.sort a) (ps.map (next f))
  | .assuming h ps => .assuming (f.call h) (ps.map (next f))
  | .proving k a b x y => .proving k (f.sort a) (f.sort b) (f.term x) (f.term y)

theorem move_eq (n : Nat) : Change.premise = layers move Change.premise n := by
  apply fixed
  funext f p
  cases p <;> rw [Change.premise] <;> rfl

def movedPattern {old new : GrammarRule} (p : ReplacementPlan old new)
    (next : Pattern → Pattern) : Pattern → Pattern
  | .fvar x => .fvar x
  | .bvar i => .bvar i
  | .apply label args =>
    let inner := args.map next
    if label = old.label then .apply new.label (planArgAction p inner)
    else .apply label inner
  | .lambda name body => .lambda name (next body)
  | .multiLambda n names body => .multiLambda n names (next body)
  | .subst body replacement => .subst (next body) (next replacement)
  | .collection k xs rest => .collection k (xs.map next) rest

theorem change_eq {old new : GrammarRule} (p : ReplacementPlan old new) (n : Nat) :
    specPattern p = layers (movedPattern p) (specPattern p) n := by
  apply fixed
  funext t
  cases t <;> rw [specPattern] <;> rfl

def view (next : LanguageDef.Source → Prem → List Prem) (l : LanguageDef.Source) : Prem → List Prem
  | .call c => (JudgmentViews.call l c).map .call
  | .fresh x a body => (body.mapM (next l)).map (.fresh x a)
  | .assuming h body => (JudgmentViews.call l h).flatMap fun c => (body.mapM (next l)).map (.assuming c)
  | .proving k a b x y =>
    (CollectionViews.term (JudgmentViews.views l) x).flatMap fun u =>
      (CollectionViews.term (JudgmentViews.views l) y).map fun v => .proving k a b u v

theorem view_eq (n : Nat) : JudgmentViews.premise = layers view JudgmentViews.premise n := by
  apply fixed
  funext l p
  cases p <;> rw [JudgmentViews.premise] <;> rfl

def hypothesis (next : Prem → ParametricDecode.Hypothesis TypeExpr) :
    Prem → ParametricDecode.Hypothesis TypeExpr
  | .call c => .call c
  | .fresh x a ps => .fresh x a (ps.map next)
  | .assuming h ps => .assuming h (ps.map next)
  | .proving c a b l r => .proving c [] (some (a,b)) l r

theorem hypothesis_eq (n : Nat) :
    JudgmentFormation.premise = layers hypothesis JudgmentFormation.premise n := by
  apply fixed
  funext p
  cases p <;> rw [JudgmentFormation.premise] <;> rfl

abbrev Convert := {A B : Type} → (A → Decode B) →
    ParametricDecode.Hypothesis A → Decode (ParametricDecode.Hypothesis B)

def convert (next : Convert) {A B : Type} (f : A → Decode B) :
    ParametricDecode.Hypothesis A → Decode (ParametricDecode.Hypothesis B)
  | .call fact => return .call fact
  | .absent x t => return .absent x t
  | .each c x p => return .each c x (← next f p)
  | .fresh x a body => return .fresh x (← f a) (← body.mapM (next f))
  | .assuming fact body => return .assuming fact (← body.mapM (next f))
  | .proving c bs ends l r => do
    let ends ← ends.mapM fun pair => do return (← f pair.1,← f pair.2)
    return .proving c (← bs.mapM f) ends l r

theorem convert_eq (n : Nat) : @ParametricDeclarations.hypothesis =
    @layers Convert convert (@ParametricDeclarations.hypothesis) n := by
  apply fixed
  funext A B f p
  cases p <;> rw [ParametricDeclarations.hypothesis] <;> rfl

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Reduction
