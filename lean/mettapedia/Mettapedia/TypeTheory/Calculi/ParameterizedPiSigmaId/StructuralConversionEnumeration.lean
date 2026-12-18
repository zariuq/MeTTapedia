module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PresentationEnumeration
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionCode

/-!
# All finite structural conversion evidence

A presentation supplies its own root evidence at every object scope.
The enumeration constructs the original indexed steps and composition
trees directly. Distinct ways to prove the same conversion remain
available independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration

open Mettapedia.Computability.PrefixEnumeration
open StructuralConversionCode (StepCode Code)

variable {H : Type} {R : Nat → Type} (heads : Enumeration H)
  (roots : ∀ n, Enumeration (R n))

def reductions (d n : Nat) (child : ∀ k, Reader (StepCode H R k)) :
    List (Reader (StepCode H R n)) :=
  [value StepCode.betaPi ⋆ (terms heads (n+1)).read d ⋆ (terms heads n).read d,
   value StepCode.betaSigmaFst ⋆ (terms heads n).read d ⋆ (terms heads n).read d,
   value StepCode.betaSigmaSnd ⋆ (terms heads n).read d ⋆ (terms heads n).read d,
   value StepCode.head ⋆ heads.read d ⋆ heads.read d,
   value StepCode.root ⋆ (roots n).read d,
   value StepCode.congPiDom ⋆ child n ⋆ (terms heads (n+1)).read d,
   value StepCode.congPiCod ⋆ (terms heads n).read d ⋆ child (n+1),
   value StepCode.congSigmaDom ⋆ child n ⋆ (terms heads (n+1)).read d,
   value StepCode.congSigmaCod ⋆ (terms heads n).read d ⋆ child (n+1),
   value StepCode.congIdTy ⋆ child n ⋆ (terms heads n).read d ⋆ (terms heads n).read d,
   value StepCode.congIdLeft ⋆ (terms heads n).read d ⋆ child n ⋆ (terms heads n).read d,
   value StepCode.congIdRight ⋆ (terms heads n).read d ⋆ (terms heads n).read d ⋆ child n,
   value StepCode.congLam ⋆ child (n+1),
   value StepCode.congAppFun ⋆ child n ⋆ (terms heads n).read d,
   value StepCode.congAppArg ⋆ (terms heads n).read d ⋆ child n,
   value StepCode.congPairFst ⋆ child n ⋆ (terms heads n).read d,
   value StepCode.congPairSnd ⋆ (terms heads n).read d ⋆ child n,
   value StepCode.congFst ⋆ child n,
   value StepCode.congSnd ⋆ child n,
   value StepCode.congRefl ⋆ child n]

def stepsAt : Nat → ∀ n, Reader (StepCode H R n)
  | 0,_,_ => none
  | d+1,n,word => branch (reductions heads roots d n (stepsAt d)) word

abbrev stepFamily (n : Nat) : Family (StepCode H R n) := fun d => stepsAt heads roots d n

theorem step_branch (n d : Nat) :
    stepFamily heads roots n (d+1) = branch (reductions heads roots d n (stepsAt heads roots d)) := rfl

def steps (n : Nat) : Enumeration (StepCode H R n) where
  read := stepFamily heads roots n
  complete k := by
    induction k with
    | betaPi x1 x2 =>
      exact offers.select (step_branch heads roots _) 0 (((offers.single _).app ((terms heads (_+1)).complete x1)).app ((terms heads _).complete x2))
    | betaSigmaFst x1 x2 =>
      exact offers.select (step_branch heads roots _) 1 (((offers.single _).app ((terms heads _).complete x1)).app ((terms heads _).complete x2))
    | betaSigmaSnd x1 x2 =>
      exact offers.select (step_branch heads roots _) 2 (((offers.single _).app ((terms heads _).complete x1)).app ((terms heads _).complete x2))
    | head x1 x2 =>
      exact offers.select (step_branch heads roots _) 3 (((offers.single _).app (heads.complete x1)).app (heads.complete x2))
    | root x1 => exact offers.select (step_branch heads roots _) 4 ((offers.single _).app ((roots _).complete x1))
    | congPiDom _ x2 h1 =>
      exact offers.select (step_branch heads roots _) 5 (((offers.single _).app h1).app ((terms heads (_+1)).complete x2))
    | congPiCod x1 _ h2 =>
      exact offers.select (step_branch heads roots _) 6 (((offers.single _).app ((terms heads _).complete x1)).app h2)
    | congSigmaDom _ x2 h1 =>
      exact offers.select (step_branch heads roots _) 7 (((offers.single _).app h1).app ((terms heads (_+1)).complete x2))
    | congSigmaCod x1 _ h2 =>
      exact offers.select (step_branch heads roots _) 8 (((offers.single _).app ((terms heads _).complete x1)).app h2)
    | congIdTy _ x2 x3 h1 =>
      exact offers.select (step_branch heads roots _) 9 ((((offers.single _).app h1).app ((terms heads _).complete x2)).app ((terms heads _).complete x3))
    | congIdLeft x1 _ x3 h2 =>
      exact offers.select (step_branch heads roots _) 10 ((((offers.single _).app ((terms heads _).complete x1)).app h2).app ((terms heads _).complete x3))
    | congIdRight x1 x2 _ h3 =>
      exact offers.select (step_branch heads roots _) 11 ((((offers.single _).app ((terms heads _).complete x1)).app ((terms heads _).complete x2)).app h3)
    | congLam _ h1 => exact offers.select (step_branch heads roots _) 12 ((offers.single _).app h1)
    | congAppFun _ x2 h1 =>
      exact offers.select (step_branch heads roots _) 13 (((offers.single _).app h1).app ((terms heads _).complete x2))
    | congAppArg x1 _ h2 =>
      exact offers.select (step_branch heads roots _) 14 (((offers.single _).app ((terms heads _).complete x1)).app h2)
    | congPairFst _ x2 h1 =>
      exact offers.select (step_branch heads roots _) 15 (((offers.single _).app h1).app ((terms heads _).complete x2))
    | congPairSnd x1 _ h2 =>
      exact offers.select (step_branch heads roots _) 16 (((offers.single _).app ((terms heads _).complete x1)).app h2)
    | congFst _ h1 => exact offers.select (step_branch heads roots _) 17 ((offers.single _).app h1)
    | congSnd _ h1 => exact offers.select (step_branch heads roots _) 18 ((offers.single _).app h1)
    | congRefl _ h1 => exact offers.select (step_branch heads roots _) 19 ((offers.single _).app h1)

def recipes (n d : Nat) (child : Reader (Code H R n)) : List (Reader (Code H R n)) :=
  [value Code.single ⋆ (steps heads roots n).read d,
   value Code.refl ⋆ (terms heads n).read d,
   value Code.symm ⋆ child,
   value Code.trans ⋆ child ⋆ child]

def codes (n : Nat) : Family (Code H R n)
  | 0,_ => none
  | d+1,word => branch (recipes heads roots n d (codes n d)) word

def conversions (n : Nat) : Enumeration (Code H R n) where
  read := codes heads roots n
  complete k := by
    have split (d) : codes heads roots n (d+1) =
        branch (recipes heads roots n d (codes heads roots n d)) := rfl
    induction k with
    | single s => exact offers.select split 0 ((offers.single _).app ((steps heads roots n).complete s))
    | refl t => exact offers.select split 1 ((offers.single _).app ((terms heads n).complete t))
    | symm _ h => exact offers.select split 2 ((offers.single _).app h)
    | trans _ _ h g => exact offers.select split 3 (((offers.single _).app h).app g)

#print axioms steps
#print axioms conversions

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration
