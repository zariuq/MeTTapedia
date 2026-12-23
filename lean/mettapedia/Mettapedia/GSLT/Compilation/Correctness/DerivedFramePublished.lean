module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameEvidence

/-!
# From the two source texts to a live receiving script

The chosen route, index and submitted equation certificate are separate
observations. The observation forgetting the index has one answer.
The receipt checker has two, and rejects substitution of another
justification under the wrong index.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Shop

open Ordered.ConvertedJobs (old new)
open Prefixes Independent

theorem same_client : old.compatible source := by
  apply (old.compatible_iff _).mpr
  rw [← old.source,← old.vocabulary]
  exact Projection.Side.client.comparison_iff

theorem same_server : new.compatible target := by
  apply (new.compatible_iff _).mpr
  rw [← new.source,← new.vocabulary]
  exact Projection.Side.server.comparison_iff

theorem complete : Menu.issue menu request = [([0],result),([2],result)] := by
  have yes : Menu.play menu request [0] = some result :=
    (Menu.issued_iff ..).mp ((receipt ..).mpr ⟨.inl rfl,rfl⟩)
  have also : Menu.play menu request [2] = some result :=
    (Menu.issued_iff ..).mp ((receipt ..).mpr ⟨.inr rfl,rfl⟩)
  have options : Menu.choices menu (authentic request.block.val) = [[0],[2]] :=
    (Menu.exact_addresses menu request).symm.trans selectors
  unfold Menu.issue
  rw [options]
  simp [yes,also]

theorem precisely (is : List ℕ) (q : History target) :
    Menu.verify menu request is q = true ↔ (is = [0] ∨ is = [2]) ∧ q = result := by
  refine (Menu.verify_iff ..).trans ?_
  rw [complete]
  simp [or_and_right]

theorem forged :
    Menu.verify menu request [1] result = false ∧
    Menu.verify menu request [3] result = false ∧
    Menu.verify menu request [4] result = false ∧
    Menu.verify menu request [2,0] result = false := by
  simp [Bool.eq_false_iff,precisely]

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

theorem live {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G) (q : History target) :
    Live.translates X a prior (lift (Menu.permits menu))
        (Live.encode X a prior ⟨source⟩ request) (Live.encode X a prior ⟨target⟩ q) ↔ q = result := by
  refine (Menu.live menu X a prior request q).trans ?_
  rw [complete]
  simp [exists_or]

end Shop

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
