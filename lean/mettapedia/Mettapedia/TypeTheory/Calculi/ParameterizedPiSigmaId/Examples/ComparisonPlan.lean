module

import all Init.Prelude
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ComparisonPlan
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.ObservedRevision

/-!
# Comparing a function while reusing its dependent proof
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.CheckedPackage

open NumbersWithIdentity (Levels rules setting facts heads roots algebra)
open ReadingExample (N Z next curve origin advance rise flat)
open ComparisonPlan

variable {n : Nat} {Γ : Ctx Tower.Head n}
variable (lv : Levels)
local notation "R" => rules lv
abbrev Fn : Tm Tower.Head n := .pi N N
abbrev cert : Tm Tower.Head (n+1) := .id Fn (.var 0) (.var 0)
abbrev Pack : Tm Tower.Head n := .sigma Fn cert
def expand (f : Tm Tower.Head n) := Tm.lam (atVar f)
def replace (p : Tm Tower.Head n) := Tm.pair (expand (.fst p)) (.snd p)

theorem beta (f : Tm Tower.Head n) :
    Reduces R (atVar (expand f)) (atVar f) := by
  have step : Reduces R (atVar (expand f))
      (inst0 (.var 0) (rename (liftRen wk) (atVar f))) := .single (.betaPi _ _)
  rwa [inst0_var_rename_liftRen_wk] at step

theorem form : IsType R (Γ := Γ) Pack := by
  exact ⟨_,.sort _,.sigmaForm (curve lv) (.sort _)
    (.idForm (curve lv) (.sort _) (.var 0) (.var 0)) (.sort _) (.sorts _ _)⟩

theorem expanded {f : Tm Tower.Head n} (tf : Typed R Γ f Fn) :
    Typed R Γ (expand f) Fn :=
  .lamIntro (curve lv) (.sort _) (fresh tf)

theorem function {f : Tm Tower.Head n} (formed : CtxFormed R Γ)
    (tf : Typed R Γ f Fn) : Equal R Γ f (expand f) Fn :=
  (ComparisonPlan.compare (S := setting lv) (facts lv) (roots lv) (heads lv)
    (leaf_sound (S := setting lv) (facts lv) (roots lv) (heads lv) (algebra lv))
    (.function .stop) formed tf (expanded lv tf)).1 (.inl ⟨_,.refl,beta lv f⟩)

theorem replaced {p : Tm Tower.Head n} (formed : CtxFormed R Γ) (tp : Typed R Γ p Pack) :
    Typed R Γ (replace p) Pack := by
  obtain ⟨_,hu,carrier⟩ := form lv (Γ := Γ)
  obtain ⟨_,v,hv,dep⟩ := IsType.sigma_parts (form lv (Γ := Γ))
  have tf : Typed R Γ (.fst p) Fn := .fstElim tp
  have change := TypeEq.of_instantiateEq dep hv tf (function lv formed tf)
  exact .pairIntro carrier hu (expanded lv tf) (Typed.convType (.sndElim tp) change)


theorem compare_package {p : Tm Tower.Head n}
    (formed : CtxFormed R Γ) (tp : Typed R Γ p Pack) :
    Equal R Γ p (replace p) Pack := by
  let d : Plan R Pack p (replace p) := .pair
    (.reduce .refl .refl (.single (.betaSigmaFst (expand (.fst p)) (.snd p)))
      (.function .stop))
    .stop
  apply (ComparisonPlan.compare (S := setting lv) (facts lv) (roots lv) (heads lv)
    (leaf_sound (S := setting lv) (facts lv) (roots lv) (heads lv) (algebra lv))
    d formed tp (replaced lv formed tp)).1
  exact ⟨.inl ⟨_,.refl,beta lv (.fst p)⟩, .inl ⟨_,.refl,.single (.betaSigmaSnd _ _)⟩⟩

theorem at_unknown :
    Equal R (.snoc .nil Pack) (.var 0) (replace (.var 0)) Pack :=
  compare_package lv (.snoc .nil (form lv)) (.var 0)

/-- At the closed number one the readings agree. No successful
comparison plan at the whole function type can be assembled. -/
theorem one_sample :
    Equal R .nil (.app rise (next Z)) (.app flat (next Z)) N ∧
    ∀ d : Plan R Fn rise flat, ¬ d.all (Leaf R) .nil := by
  refine ⟨ReadingExample.at_one lv .nil,?_⟩
  intro d done
  apply ReadingExample.different_curves lv .nil
  exact (ComparisonPlan.compare (S := setting lv) (facts lv) (roots lv) (heads lv)
    (leaf_sound (S := setting lv) (facts lv) (roots lv) (heads lv) (algebra lv))
    d .nil (ReadingExample.rising lv) (ReadingExample.constant lv)).1 done


def level : Levels := ⟨.const 0,.const 0,.const 0⟩

def accepts (fuel depth : Nat) (x y T : ATm Tower.Head 0) : Bool :=
  (ComparisonPlan.check (setting level) (facts level) (roots level) (heads level) (algebra level)
    (NumbersWithIdentity.formed level) (ExecutableNumbersWithIdentity.choices level)
    (ExecutableNumbersWithIdentity.reducer level) introductions fuel depth .nil x y T).isSome

def pkg : ATm Tower.Head 0 := ATm.ofTm Pack
def same : ATm Tower.Head 0 := .lamTyped pkg (.var 0)
def view : ATm Tower.Head 0 := .lamTyped pkg (ATm.ofTm (replace (.var 0)))
def wrong : ATm Tower.Head 0 := .lamTyped (ATm.ofTm N) (.var 0)
def identityType : ATm Tower.Head 0 := .pi pkg (ATm.ofTm Pack)

theorem wrong_domain : same.erase = wrong.erase ∧
    accepts 64 3 same wrong identityType = false := by
  exact ⟨rfl,by decide +kernel⟩

theorem observed :
    accepts 64 3 same view identityType = true ∧
    accepts 64 0 same view identityType = true ∧
    accepts 0 3 same same identityType = false := by decide +kernel


theorem accepts_sound {fuel depth : Nat} {x y T : ATm Tower.Head 0}
    (yes : accepts fuel depth x y T = true) :
    ExecutableWrittenChecking.Agreement (rules level) .nil x y T := by
  obtain ⟨cert,_⟩ := Option.isSome_iff_exists.mp yes
  exact cert.down

theorem checked :
    ExecutableWrittenChecking.Agreement (rules level) .nil same view identityType :=
  accepts_sound observed.1

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.CheckedPackage
