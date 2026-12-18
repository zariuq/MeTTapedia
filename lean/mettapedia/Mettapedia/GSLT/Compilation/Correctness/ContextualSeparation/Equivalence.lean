module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Experiments
public import Mettapedia.GSLT.Logic.ImageFinitenessNecessary

/-!
# What an unanswered search does not prove

A search that has not separated certifies nothing. Two obligations stand between "no listed
experiment separates" and an equivalence, and a third makes the equivalence a bisimilarity.

* **Coverage**: the listing contains every experiment of the class.
* **Answers**: every listed experiment has answered alike on both programs, with receipts. Over an
  infinite listing no finite run of the search meets this obligation, so a finite run that has
  not separated leaves the question open.
* **Finite branching** of the theory up to its equations.

With coverage and answers the programs are contextually equivalent (`equivalent_of_answered`);
with finite branching as well they are contextually bisimilar (`bisimilar_of_answered`).

Each obligation is needed. Coverage: the identity context alone misses the parallel partner of
the motivating pair (`Controls.Motivating.contextual_question_adds`). Finite branching: in the
infinitely branching system of `HennessyMilner.ImageFinitenessNecessary`, read with the identity
as the only context, two states agree on every experiment and are not contextually bisimilar,
and that theory is not finitely branching up to its equations (`coinduction_needed`, the
contextual reading of `adequacy_needs_image_finiteness`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Coinduction

open HennessyMilner (Formula)
open HennessyMilner.ImageFinitenessNecessary (St sys hm)
open IndexedOperational (logic)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open ModalReceipts (Question Readings Receipt)

universe u v

/-! ## Coverage and answers give equivalence -/

section Answered

variable {S : GSLT.{0}} {Atom : Type u} {A : ContextAction S} {R : Readings.{u,v} S Atom}
  {i : A.Interface} {x y : S.Term}

/-- **Coverage and answers give contextual equivalence.** -/
theorem equivalent_of_answered {listing : ℕ → Option (Experiment A Atom i)}
    (covers : ∀ e, ∃ n, listing n = some e) (left : A.admits i x) (right : A.admits i y)
    (answered : ∀ n e, listing n = some e → ∃ b,
      Nonempty (Receipt R e.test (A.plug e.context x) b) ∧
        Nonempty (Receipt R e.test (A.plug e.context y) b)) :
    ContextuallyEquivalent A R.valuation i x y := by
  refine ⟨left, right, fun e => ?_⟩
  obtain ⟨n, listed⟩ := covers e
  obtain ⟨b, ⟨first⟩, ⟨second⟩⟩ := answered n e listed
  exact first.sound.trans second.sound.symm

/-- **With finite branching, coverage and answers give contextual bisimilarity.** -/
theorem bisimilar_of_answered (finite : (logic R.valuation).ImageFiniteModulo)
    {listing : ℕ → Option (Experiment A Atom i)}
    (covers : ∀ e, ∃ n, listing n = some e) (left : A.admits i x) (right : A.admits i y)
    (answered : ∀ n e, listing n = some e → ∃ b,
      Nonempty (Receipt R e.test (A.plug e.context x) b) ∧
        Nonempty (Receipt R e.test (A.plug e.context y) b)) :
    ContextBisimilar A R.valuation i x y :=
  contextBisimilar_of_contextuallyEquivalent R.valuation finite
    (equivalent_of_answered covers left right answered)

end Answered

/-! ## Finite branching is needed -/

/-- The identity context as the only experiment context. -/
def identityOnly (S : GSLT.{0}) : ContextAction S where
  Interface := Unit
  Context _ _ := Unit
  admits _ _ := True
  plug _ x := x
  hole _ := ()
  comp _ _ := ()
  plug_hole _ := rfl
  plug_comp _ _ _ := rfl
  plug_admits _ _ admitted := admitted
  plug_equiv _ _ _ same := same

/-- No atoms. -/
abbrev none : PEmpty → EquationPredicate sys := fun a => a.elim

def toLabelled : Question PEmpty → Formula hm.Atom hm.Label
  | .top => .top
  | .atom a => a.elim
  | .conj p q => .conj (toLabelled p) (toLabelled q)
  | .neg p => .neg (toLabelled p)
  | .dia () p => .dia () (toLabelled p)

theorem sat_toLabelled : ∀ (p : Question PEmpty) (x : St),
    (logic none).sat p x ↔ hm.sat (toLabelled p) x
  | .top, _ => Iff.rfl
  | .atom a, _ => a.elim
  | .conj p q, x => and_congr (sat_toLabelled p x) (sat_toLabelled q x)
  | .neg p, x => not_congr (sat_toLabelled p x)
  | .dia () p, _ => exists_congr fun y => and_congr Iff.rfl (sat_toLabelled p y)

theorem bisimilar_of_logic {x y : St} (bisimilar : (logic none).Bisimilar x y) :
    hm.Bisimilar x y := by
  obtain ⟨relation, ⟨forward, backward, _⟩, related⟩ := bisimilar
  exact ⟨relation, ⟨fun _ _ hit _ _ step => forward hit () step,
    fun _ _ hit _ _ step => backward hit () step, fun _ _ _ atom => atom.elim⟩, related⟩

/-- **Finite branching is needed**: agreement on every experiment does not give contextual
bisimilarity in a theory that is not finitely branching up to its equations. -/
theorem coinduction_needed :
    ContextuallyEquivalent (identityOnly sys) none () St.left St.right ∧
      ¬ ContextBisimilar (identityOnly sys) none () St.left St.right ∧
      ¬ (logic none).ImageFiniteModulo := by
  refine ⟨⟨trivial, trivial, fun e => ?_⟩, fun ⟨_, _, bisimilar⟩ => ?_, fun finite => ?_⟩
  · exact (sat_toLabelled e.test St.left).trans
      ((HennessyMilner.ImageFinitenessNecessary.logically_equivalent (toLabelled e.test)).trans
        (sat_toLabelled e.test St.right).symm)
  · exact HennessyMilner.ImageFinitenessNecessary.not_bisimilar
      (bisimilar_of_logic (bisimilar () ()))
  · exact HennessyMilner.ImageFinitenessNecessary.not_imageFinite finite

#print axioms equivalent_of_answered
#print axioms bisimilar_of_answered
#print axioms coinduction_needed

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Coinduction
