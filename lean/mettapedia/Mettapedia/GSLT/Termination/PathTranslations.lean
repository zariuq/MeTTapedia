module

public import Mettapedia.GSLT.Termination.Controls
public import Mettapedia.GSLT.Core.OperationalPathColimits
public import Mettapedia.GSLT.Core.OperationalNormalizationControls

/-!
# Path-preserving translations and termination

A path-preserving translation (`IndexedOperational.PathTranslation`) sends every source step to a
finite target path, up to the target's equations. Such a path may be empty.

* **May-termination is preserved exactly when the image of every source normal form may
  terminate** (`weaklyNormalizing_preserved_iff`). A forward path map alone does not give this: a
  target can add a move at the image of a normal form (`added_move`).
* **Nonempty blocks** (`NonemptyBlocks`): every source step to a target path of at least one
  step. Then divergence is preserved and strong normalization reflected
  (`diverges_preserved_of_nonemptyBlocks`, `stronglyNormalizing_reflected_of_nonemptyBlocks`).
  Without them a loop can be sent to empty paths (`erased_loop`).
* Weak and strong normalization are invariant under the equations of a system
  (`weaklyNormalizing_resp`, `stronglyNormalizing_resp`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.PathTranslations

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Relation (TransGen ReflTransGen)

universe u v

/-! ## Termination up to equations -/

section Equations

variable {S : GSLT.{u}}

theorem multiStep_resp_left {x y x' : S.Term} (path : S.MultiStep x y) (same : S.Equiv x x') :
    ∃ y', S.MultiStep x' y' ∧ S.Equiv y y' := by
  induction path generalizing x' with
  | refl => exact ⟨x', .refl _, same⟩
  | step first _ ih =>
      obtain ⟨next', step', nextSame⟩ := S.rewrites_resp_left same first
      obtain ⟨y', path', endSame⟩ := ih nextSame
      exact ⟨y', .step step' path', endSame⟩

theorem transGen_resp_left {x y x' : S.Term} (path : TransGen S.Step x y) (same : S.Equiv x x') :
    ∃ y', TransGen S.Step x' y' ∧ S.Equiv y y' := by
  obtain ⟨middle, first, rest⟩ := Relation.TransGen.head'_iff.mp path
  obtain ⟨middle', first', middleSame⟩ := S.rewrites_resp_left same first
  obtain ⟨y', rest', endSame⟩ := multiStep_resp_left (multiStep_of_reflTransGen rest) middleSame
  exact ⟨y', Relation.TransGen.head' first' (reflTransGen_of_multiStep rest'), endSame⟩

theorem isNormalForm_resp {x x' : S.Term} (same : S.Equiv x x') (normal : S.IsNormalForm x) :
    S.IsNormalForm x' := by
  rintro ⟨v, step⟩
  obtain ⟨v', step', _⟩ := S.rewrites_resp_left (S.equations.iseqv.symm same) step
  exact normal ⟨v', step'⟩

theorem weaklyNormalizing_resp {x x' : S.Term} (same : S.Equiv x x')
    (normalizing : WeaklyNormalizing S x) : WeaklyNormalizing S x' := by
  obtain ⟨n, path, normal⟩ := normalizing
  obtain ⟨n', path', nSame⟩ := multiStep_resp_left path same
  exact ⟨n', path', isNormalForm_resp nSame normal⟩

theorem stronglyNormalizing_resp {x x' : S.Term} (same : S.Equiv x x')
    (normalizing : StronglyNormalizing S x) : StronglyNormalizing S x' := by
  induction normalizing generalizing x' with
  | intro x _ ih =>
      refine Acc.intro x' fun v step => ?_
      obtain ⟨v', step', vSame⟩ := S.rewrites_resp_left (S.equations.iseqv.symm same) step
      exact ih v' step' (S.equations.iseqv.symm vSame)

end Equations

/-! ## Path-preserving translations -/

section Translations

variable {A : GSLT.{u}} {B : GSLT.{v}} (f : PathTranslation A B)

/-- A target state equal, up to the target's equations, to the image of a source state. -/
def imageRelated (a : A.Term) (t : B.Term) : Prop := B.Equiv (f.mapTerm a) t

/-- A source run is sent to a target run ending at a state equal to the image of its end. -/
theorem image_multiStep {a a' : A.Term} (path : A.MultiStep a a') :
    ∃ t, B.MultiStep (f.mapTerm a) t ∧ B.Equiv t (f.mapTerm a') :=
  f.mapPath ⟨a', path, A.equations.iseqv.refl _⟩

/-- **May-termination is preserved exactly when the images of source normal forms may terminate.** -/
theorem weaklyNormalizing_preserved_iff :
    (∀ a, WeaklyNormalizing A a → WeaklyNormalizing B (f.mapTerm a)) ↔
      ∀ n, A.IsNormalForm n → WeaklyNormalizing B (f.mapTerm n) := by
  constructor
  · intro preserved n normal
    exact preserved n (weaklyNormalizing_of_isNormalForm normal)
  · rintro atNormal a ⟨n, path, normal⟩
    obtain ⟨t, targetPath, same⟩ := image_multiStep f path
    exact weaklyNormalizing_of_multiStep targetPath
      (weaklyNormalizing_resp (B.equations.iseqv.symm same) (atNormal n normal))

/-- **Nonempty blocks**: every source step is sent to a target path of at least one step. -/
def NonemptyBlocks : Prop :=
  ∀ {a b : A.Term}, A.Step a b →
    ∃ reached, TransGen B.Step (f.mapTerm a) reached ∧ B.Equiv reached (f.mapTerm b)

theorem positive_of_nonemptyBlocks (blocks : NonemptyBlocks f) :
    PositiveImplementation (imageRelated f) := by
  intro a b t here step
  obtain ⟨reached, path, same⟩ := blocks step
  obtain ⟨reached', path', reachedSame⟩ := transGen_resp_left path here
  exact ⟨reached', path', B.equations.iseqv.trans (B.equations.iseqv.symm same) reachedSame⟩

/-- **With nonempty blocks divergence is preserved.** -/
theorem diverges_preserved_of_nonemptyBlocks (blocks : NonemptyBlocks f) {a : A.Term}
    (diverges : Diverges A a) : Diverges B (f.mapTerm a) :=
  diverges_preserved
    (PositiveImplementation.measured (positive_of_nonemptyBlocks f blocks) (fun _ => (0 : ℕ)))
    (B.equations.iseqv.refl (f.mapTerm a)) diverges

/-- **With nonempty blocks strong normalization is reflected.** -/
theorem stronglyNormalizing_reflected_of_nonemptyBlocks (blocks : NonemptyBlocks f) {a : A.Term}
    (normalizing : StronglyNormalizing B (f.mapTerm a)) : StronglyNormalizing A a :=
  stronglyNormalizing_reflected
    (PositiveImplementation.measured (positive_of_nonemptyBlocks f blocks) (fun _ => (0 : ℕ)))
    (B.equations.iseqv.refl (f.mapTerm a)) normalizing

end Translations

/-! ## Controls -/

section Controls

open Controls
open Mettapedia.GSLT.IndexedOperational.OperationalNormalizationControls (target)

/-- The clock's tick sent to the empty path of the system without steps. -/
def erasingPath : PathTranslation GSLT.tickSystem target where
  mapTerm := id
  mapEquiv := fun _ => Subsingleton.elim _ _
  mapStep := fun _ => GSLT.closure_step_refl (S := target) ()

/-- **A loop sent to empty paths**: the source diverges, its image is normal, and no block is
nonempty. -/
theorem erased_loop :
    Diverges GSLT.tickSystem () ∧ target.IsNormalForm (erasingPath.mapTerm ()) ∧
      ¬ NonemptyBlocks erasingPath := by
  refine ⟨⟨fun _ => (), rfl, fun _ => trivial⟩, fun ⟨_, impossible⟩ => impossible,
    fun blocks => ?_⟩
  obtain ⟨_, path, _⟩ := blocks (a := ()) (b := ()) trivial
  obtain ⟨_, impossible, _⟩ := Relation.TransGen.head'_iff.mp path
  exact impossible

/-- A normal form sent to a state with a loop. -/
def loopingImage : PathTranslation AdministrativeLoop.quiet AdministrativeLoop.spinning where
  mapTerm := id
  mapEquiv := fun same => same
  mapStep := fun impossible => False.elim impossible

/-- **A forward path map lets the target add a move**: the source normal form may terminate, its
image may not. Blocks are nonempty, vacuously. -/
theorem added_move :
    WeaklyNormalizing AdministrativeLoop.quiet () ∧
      ¬ WeaklyNormalizing AdministrativeLoop.spinning (loopingImage.mapTerm ()) ∧
      NonemptyBlocks loopingImage :=
  ⟨AdministrativeLoop.adds_divergence.2.2.1, AdministrativeLoop.adds_divergence.2.2.2.2,
    fun impossible => False.elim impossible⟩

end Controls

#print axioms weaklyNormalizing_resp
#print axioms stronglyNormalizing_resp
#print axioms weaklyNormalizing_preserved_iff
#print axioms diverges_preserved_of_nonemptyBlocks
#print axioms stronglyNormalizing_reflected_of_nonemptyBlocks
#print axioms erased_loop
#print axioms added_move

end Mettapedia.GSLT.Termination.PathTranslations
