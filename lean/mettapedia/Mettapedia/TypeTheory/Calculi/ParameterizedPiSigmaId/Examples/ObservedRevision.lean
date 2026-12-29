module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ObservedRevision
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentity

/-!
# A change of curve visible at exactly the other points

The old curve takes the successor and the new one always returns two.
Conversion of their values holds precisely at arguments convertible to
one, including arguments in open contexts. It does not imply conversion
of the functions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality.Normalization.ReadingExample

open TowerNumbersModel (num zero succ u num_typed declaredNum declaredZero declaredSucc mem_zero mem_succ)
open NumbersWithIdentity hiding numbers

variable {n : Nat} {Γ : Ctx Tower.Head n}
abbrev N : Tm Tower.Head n := .const num
abbrev Z : Tm Tower.Head n := .const zero
def next (a : Tm Tower.Head n) := Tm.app (.const succ) a
def rise : Tm Tower.Head n := .lam (next (.var 0))
def flat : Tm Tower.Head n := .lam (next (next Z))

variable (lv : Levels)
local notation "R" => rules lv

theorem numbers : Typed R Γ N (.head u) :=
  num_typed LevelTower.HeadTyping.sort LevelTower.IsUniverse.sort
    ((NumbersWithIdentity.numbers lv).constantType (declaredNum lv.number))

theorem origin : Typed R Γ Z N :=
  .const ((NumbersWithIdentity.numbers lv).constantType (declaredZero lv.number)) (numbers lv) (.sort _)

theorem curve : Typed R Γ (.pi N N) (.head (.sort (.max (.const 0) (.const 0)))) :=
  .piForm (numbers lv) (.sort _) (numbers lv) (.sort _) (.sorts _ _)

theorem advance {a : Tm Tower.Head n} (ta : Typed R Γ a N) : Typed R Γ (next a) N :=
  .appElim (.const ((NumbersWithIdentity.numbers lv).constantType (declaredSucc lv.number)) (curve lv) (.sort _)) ta

theorem rising : Typed R Γ rise (.pi N N) :=
  .lamIntro (curve lv) (.sort _) (advance lv (.var 0))

theorem constant : Typed R Γ flat (.pi N N) :=
  .lamIntro (curve lv) (.sort _) (advance lv (advance lv (origin lv)))

theorem reading_iff (formed : CtxFormed R Γ) {a : Tm Tower.Head n}
    (arg : Typed R Γ a N) :
    Equal R Γ (.app rise a) (.app flat a) N ↔ Equal R Γ a (next Z) N := by
  have left : Equal R Γ (.app rise a) (next a) N :=
    .betaPi (curve lv) (.sort _) (advance lv (.var 0)) arg
  have right : Equal R Γ (.app flat a) (next (next Z)) N :=
    .betaPi (curve lv) (.sort _) (advance lv (advance lv (origin lv))) arg
  constructor
  · intro eq
    obtain ⟨_, _, fields⟩ := Equal.ctor_injective (S := setting lv) (laws lv)
      (constants lv) formed numbers_role mem_succ mem_succ (as := [a]) (bs := [next Z])
        (.trans (.symm left) (.trans eq right))
    cases fields with
    | cons h _ => exact h
  · intro same
    have step : Typed R Γ (.const succ) (.pi N N) :=
      .const ((NumbersWithIdentity.numbers lv).constantType (declaredSucc lv.number)) (curve lv) (.sort _)
    exact .trans left (.trans (.appCong (.refl step) same) (.symm right))

theorem at_one (formed : CtxFormed R Γ) :
    Equal R Γ (.app rise (next Z)) (.app flat (next Z)) N :=
  (reading_iff lv formed (advance lv (origin lv))).mpr (.refl (advance lv (origin lv)))

theorem not_at_zero (formed : CtxFormed R Γ) :
    ¬ Equal R Γ (.app rise Z) (.app flat Z) N :=
  fun eq => Equal.ctor_discrimination (S := setting lv) (laws lv) (constants lv)
    formed numbers_role mem_zero mem_succ TowerNumbersModel.zero_ne_succ
    (as := []) (bs := [Z]) ((reading_iff lv formed (origin lv)).mp eq)

theorem different_curves (formed : CtxFormed R Γ) :
    ¬ Equal R Γ rise flat (.pi N N) :=
  fun eq => not_at_zero lv formed (.appCong eq (.refl (origin lv)))

/-- Clients see a reading, with evidence that the reading is two.
They are not given the curve. -/
def sample : Ctx Tower.Head 2 :=
  .snoc (.snoc .nil N) (.id N (.var 0) (next (next Z)))

def send (f : Tm Tower.Head n) : ATm.ASub Tower.Head 2 n :=
  Fin.cases (.refl (ATm.ofTm (next (next Z))))
    (Fin.cases (ATm.ofTm (.app f (next Z))) Fin.elim0)

theorem sample_formed : CtxFormed R sample :=
  .snoc (.snoc .nil ⟨u, .sort _, numbers lv⟩)
    ⟨u, .sort _, .idForm (numbers lv) (.sort _) (.var 0) (advance lv (advance lv (origin lv)))⟩

theorem send_typed {f : Tm Tower.Head n} (fn : Typed R Γ f (.pi N N))
    (ok : Equal R Γ (.app f (next Z)) (next (next Z)) N) :
    ASubstMor R sample Γ (send f) := by
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
  · have two := advance lv (advance lv (origin lv (Γ := Γ)))
    have eq := Derivable.idCong (.refl (numbers lv)) (.sort _) (.symm ok) (.refl two)
    change ATyped R Γ (send f 0)
      (.id N (ATm.ofTm (.app f (next Z))).erase (next (next Z)))
    rw [ATm.erase_ofTm]
    exact ATyped.ofTyped (.conv (.reflIntro two) eq (.sort _))
  · exact ATyped.ofTyped (.appElim fn (advance lv (origin lv)))

/-- Even clients that can use path induction cannot separate the two
samples. Their common evidence here is the same proof at two convertible
types; this argument makes no assertion about arbitrary proofs. -/
theorem same_for_sample_clients (formed : CtxFormed R Γ) :
    PreservesClients R sample Γ (send rise) (send flat) := by
  have one := advance lv (origin lv (Γ := Γ))
  have before : Equal R Γ (.app rise (next Z)) (next (next Z)) N :=
    .betaPi (curve lv) (.sort _) (advance lv (.var 0)) one
  have after : Equal R Γ (.app flat (next Z)) (next (next Z)) N :=
    .betaPi (curve lv) (.sort _) (advance lv (advance lv (origin lv))) one
  have first := send_typed lv (rising lv) before
  have second := send_typed lv (constant lv) after
  apply (preservesClients_iff (S := setting lv) (facts lv) (roots lv) (heads lv)
    (sample_formed lv) formed first second).mpr
  refine ⟨first.erase, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
  · exact .refl (first 0).erase
  · exact at_one lv formed

/-- Giving the client the whole curve instead changes the verdict. -/
theorem not_for_curve_clients (formed : CtxFormed R Γ) :
    ¬ PreservesClients R (.snoc .nil (.pi N N)) Γ
      (fun _ => ATm.ofTm rise) (fun _ => ATm.ofTm flat) := by
  intro stable
  apply different_curves lv formed
  simpa only [ATm.subst, ATm.erase_ofTm, Ctx.lookup_snoc_zero, N, rename, subst]
    using (stable (.var 0) .refl .refl).2.2

end TypedEquality.Normalization.ReadingExample
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
