module

public import Mettapedia.GSLT.Scope.UpdateSquares
public import Mettapedia.Logic.Institution

/-!
# The satisfaction condition and commuting update squares on the same raw maps

Two laws can govern a change of language between models: the satisfaction
condition of an institution (Goguen and Burstall, JACM 1992) and the
requirement that an update descend along an abstraction (the commuting square
of `UpdateSquares`).  This module compares them on the same raw data, before
any structure is bundled: sentences `Sen` and `Sen'`, models `Mod` and `Mod'`,
satisfaction relations, a sentence translation `translate : Sen → Sen'` and a
model map `reduce : Mod' → Mod`.  The abstractions compared are the theory maps
`theory sat : Mod → Set Sen`.

* **Satisfaction is a square whose factor is the preimage of the translation**
  (`satisfaction_iff_preimage`): the condition holds exactly when the theory of
  each reduced model is the preimage of the theory of the model.
* **With theory maps, satisfaction implies the commuting square**
  (`squareCloses_of_satisfaction`).
* **Not conversely.**  Swapping two models that one sentence separates makes
  the square of theory maps commute, and no translation satisfies the
  condition (`Swap.squareCloses`, `Swap.no_satisfying_translation`).
* **For abstractions other than theory maps the two laws are independent.**
  The identity translation and model map satisfy the condition, while the
  square from an abstraction coarser than the theories does not commute
  (`Coarse.satisfies`, `Coarse.not_squareCloses`).
* **Bundled.**  In an `Institution` the satisfaction field holds by definition,
  so every reduct makes the square of theory maps commute
  (`institution_reduct_squareCloses`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.SatisfactionSquares

open Mettapedia.GSLT.Scope

universe uSen uSen' uMod uMod'

section Raw

variable {Sen : Type uSen} {Sen' : Type uSen'} {Mod : Type uMod} {Mod' : Type uMod'}

/-- The theory of a model: the sentences it satisfies. -/
def theory (sat : Mod → Sen → Prop) (model : Mod) : Set Sen := {φ | sat model φ}

/-- **The satisfaction condition** on raw maps. -/
def SatisfactionCondition (sat : Mod → Sen → Prop) (sat' : Mod' → Sen' → Prop)
    (translate : Sen → Sen') (reduce : Mod' → Mod) : Prop :=
  ∀ model' φ, sat' model' (translate φ) ↔ sat (reduce model') φ

/-- **Satisfaction is a square whose factor is the preimage of the
translation.** -/
theorem satisfaction_iff_preimage (sat : Mod → Sen → Prop) (sat' : Mod' → Sen' → Prop)
    (translate : Sen → Sen') (reduce : Mod' → Mod) :
    SatisfactionCondition sat sat' translate reduce ↔
      ∀ model', theory sat (reduce model') = translate ⁻¹' theory sat' model' := by
  constructor
  · intro condition model'
    ext φ
    exact (condition model' φ).symm
  · intro preimage model' φ
    exact (Set.ext_iff.mp (preimage model') φ).symm

/-- **With theory maps, satisfaction implies the update law**: the preimage of
the translation is the abstract update. -/
theorem squareCloses_of_satisfaction {sat : Mod → Sen → Prop} {sat' : Mod' → Sen' → Prop}
    {translate : Sen → Sen'} {reduce : Mod' → Mod}
    (condition : SatisfactionCondition sat sat' translate reduce) :
    SquareCloses (theory sat') (theory sat) reduce :=
  ⟨fun sentences => translate ⁻¹' sentences, fun model' =>
    ((satisfaction_iff_preimage sat sat' translate reduce).mp condition model').symm⟩

end Raw

/-! ### Control: the update law without satisfaction -/

namespace Swap

/-- One sentence and two models; the model `true` satisfies it. -/
abbrev sat : Bool → Unit → Prop := fun model _ => model = true

/-- **Swapping the models makes the square of theory maps commute**: the theory map
is injective, so an abstract update exists. -/
theorem squareCloses : SquareCloses (theory sat) (theory sat) not :=
  ⟨fun sentences => {u | () ∉ sentences}, fun model => by
    ext u
    cases model <;> simp [theory]⟩

/-- **No translation satisfies the condition along the swap.** -/
theorem no_satisfying_translation (translate : Unit → Unit) :
    ¬ SatisfactionCondition sat sat translate not := fun condition =>
  absurd ((condition true ()).mp rfl) (by decide)

end Swap

/-! ### Control: satisfaction without the update law for a coarser view -/

namespace Coarse

/-- The abstraction that forgets the model. -/
def blind : Bool → Unit := fun _ => ()

/-- **The identity translation and model map satisfy the condition.** -/
theorem satisfies : SatisfactionCondition Swap.sat Swap.sat id id := fun _ _ => Iff.rfl

/-- **The square from the constant abstraction to the theory map does not commute.** -/
theorem not_squareCloses : ¬ SquareCloses blind (theory Swap.sat) id := fun closes => by
  have same := closes.constant (x := true) (y := false) rfl
  have member := congrArg (() ∈ ·) same
  simp [theory] at member

end Coarse

/-! ## Bundled: the satisfaction field of an institution -/

section Bundled

open CategoryTheory

universe uSignature uSignatureHom uSentence uModel uModelHom

variable {Signature : Type uSignature} [Category.{uSignatureHom} Signature]
  (institution : Mettapedia.Logic.Institution.{uSignature, uSignatureHom, uSentence,
    uModel, uModelHom} Signature)

/-- **In an institution every reduct makes the square of theory maps commute**, since
the satisfaction field holds by definition. -/
theorem institution_reduct_squareCloses {source target : Signature}
    (translation : source ⟶ target) :
    SquareCloses (theory (institution.satisfies target))
      (theory (institution.satisfies source)) (institution.reduct translation) :=
  squareCloses_of_satisfaction fun targetModel sourceSentence =>
    institution.satisfaction_condition translation targetModel sourceSentence

end Bundled

end Mettapedia.GSLT.Scope.SatisfactionSquares
