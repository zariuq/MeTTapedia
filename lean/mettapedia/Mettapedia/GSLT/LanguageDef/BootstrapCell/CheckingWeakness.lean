module

public import Mettapedia.GSLT.LanguageDef.BootstrapCell.ReplayCalculus
public import Mettapedia.Logic.TheoryModel.Weakness

/-!
# The weakest kernel

The theory–model Galois connection, read at the level of checking.

* A **sentence** is a checking fact: a calculus of a presented family, a goal
  of that calculus, and a raw certificate.
* A **model** is a kernel: a Boolean checker for every calculus of the family.
* A kernel **satisfies** a checking fact when it accepts the certificate for
  the goal.
* A class of kernels is **admissible** when every kernel in it accepts every
  derivable fact, that is, every certificate that some derivation erases to.

The theory of a single kernel is the set of facts it accepts; such a theory
is always closed (`consequences_acceptance`).

**Main theorem** (`isWeakestAdmissible_iff_faithful`).  The theory of a kernel
is the weakest admissible theory exactly when the kernel is faithful: it
accepts precisely the derivable facts.  Admissibility is completeness, and
weakness is soundness.

**Instances.**
* The replay kernel of any family is faithful, so its theory is the weakest
  admissible one (`replayKernel_isWeakestAdmissible`).  By W3's
  `isWeakestAdmissible_iff`, its model class, the class of all complete
  kernels, is the largest admissible elementary class.
* For validated calculi, the replay kernel is the generic inference checker
  (`checkRawKernel_isWeakestAdmissible`).

Concrete admissibility and rejection controls for a selected checking package
are supplied separately in `PrimeComparisons.BootstrapCell.ReplayCalculusCalibration`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.BootstrapCell.CheckingWeakness

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.Logic.TheoryModel

universe u

variable {Index : Type} (calculus : Index → ReplaySignature.{u})

/-- A checking fact: a calculus, a goal of it, and a raw certificate. -/
structure CheckingFact where
  index : Index
  goal : (calculus index).Goal
  certificate : RawProof

/-- A kernel checks every calculus of the family. -/
abbrev Kernel := (index : Index) → (calculus index).Goal → RawProof → Bool

/-- A kernel satisfies a checking fact when it accepts the certificate for the
goal. -/
def Accepts (kernel : Kernel calculus) (fact : CheckingFact calculus) : Prop :=
  kernel fact.index fact.goal fact.certificate = true

/-- The facts that some derivation erases to. -/
def Derivable : Set (CheckingFact calculus) :=
  {fact | ∃ derivation : (calculus fact.index).Deriv fact.goal,
    derivation.erase = fact.certificate}

/-- Admissible classes of kernels: every kernel of the class accepts every
derivable fact. -/
def Admissible : Set (Set (Kernel calculus)) :=
  entailing (Accepts calculus) (Derivable calculus)

/-- The facts a kernel accepts. -/
def acceptedFacts (kernel : Kernel calculus) : Set (CheckingFact calculus) :=
  {fact | Accepts calculus kernel fact}

/-- A kernel is faithful when it accepts exactly the derivable facts. -/
def Faithful (kernel : Kernel calculus) : Prop :=
  ∀ fact, Accepts calculus kernel fact ↔ fact ∈ Derivable calculus

/-- The replay kernel of the family. -/
def replayKernel : Kernel calculus := fun index => (calculus index).replay

theorem replayKernel_faithful : Faithful calculus (replayKernel calculus) :=
  fun fact => ReplaySignature.replay_iff fact.goal fact.certificate

variable {calculus}

/-- The theory of one kernel is the set of facts it accepts. -/
theorem theoryOf_singleton (kernel : Kernel calculus) :
    theoryOf (Accepts calculus) {kernel} = acceptedFacts calculus kernel := by
  ext fact
  exact ⟨fun holds => holds rfl, fun accepted _ member => member ▸ accepted⟩

/-- **Acceptance theories are closed.**  Everything entailed by the facts a
kernel accepts is accepted by that kernel. -/
theorem consequences_acceptance (kernel : Kernel calculus) :
    theoryOf (Accepts calculus) (models (Accepts calculus) (acceptedFacts calculus kernel)) =
      acceptedFacts calculus kernel := by
  ext fact
  constructor
  · intro entailed
    exact entailed (fun _ accepted => accepted)
  · intro accepted _ model
    exact model accepted

/-- **The weakest kernel.**  A kernel's theory is the weakest admissible
theory exactly when the kernel is faithful. -/
theorem isWeakestAdmissible_iff_faithful (kernel : Kernel calculus) :
    IsWeakestAdmissible (Accepts calculus) (Admissible calculus)
        (acceptedFacts calculus kernel) ↔ Faithful calculus kernel := by
  constructor
  · rintro ⟨admissible, weakest⟩ fact
    constructor
    · intro accepted
      have entailed := weakest (T' := Derivable calculus)
        (fun _ model => model) accepted
      have replayModel : replayKernel calculus ∈ models (Accepts calculus) (Derivable calculus) :=
        fun _ derivable => (replayKernel_faithful calculus _).mpr derivable
      exact (replayKernel_faithful calculus fact).mp (entailed replayModel)
    · intro derivable
      exact admissible (fun _ accepted => accepted) derivable
  · intro faithful
    refine ⟨fun model modelAccepts fact derivable =>
        modelAccepts ((faithful fact).mpr derivable), ?_⟩
    intro T' admissible fact accepted model modelOfT'
    exact admissible modelOfT' ((faithful fact).mp accepted)

/-- The replay kernel's theory is the weakest admissible theory. -/
theorem replayKernel_isWeakestAdmissible :
    IsWeakestAdmissible (Accepts calculus) (Admissible calculus)
      (acceptedFacts calculus (replayKernel calculus)) :=
  (isWeakestAdmissible_iff_faithful _).mpr (replayKernel_faithful calculus)

/-- Its model class, the class of complete kernels, is the largest
admissible elementary class. -/
theorem replayKernel_models_largest :
    IsLargestAdmissible (Accepts calculus) (Admissible calculus)
      (models (Accepts calculus) (acceptedFacts calculus (replayKernel calculus))) :=
  isWeakestAdmissible_iff.mp replayKernel_isWeakestAdmissible

/-- Every admissible theory entails every fact the replay kernel accepts. -/
theorem admissible_entails_replay {T : Set (CheckingFact calculus)}
    (admissible : models (Accepts calculus) T ∈ Admissible calculus)
    {fact : CheckingFact calculus} (accepted : Accepts calculus (replayKernel calculus) fact) :
    Entails (Accepts calculus) T fact :=
  replayKernel_isWeakestAdmissible.2 admissible accepted

/-! ## The generic inference checker -/

/-- The family of all validated calculi, with the generic checker. -/
abbrev calculusReplayFamily : ValidatedCalculusLanguageDef → ReplaySignature.{0} := calculusReplaySignature

/-- The generic inference checker as a kernel for every validated calculus. -/
def checkRawKernel : Kernel calculusReplayFamily := fun definition => checkRaw definition

theorem checkRawKernel_eq_replayKernel : checkRawKernel = replayKernel calculusReplayFamily := by
  funext definition goal certificate
  exact checkRaw_eq_replay definition goal certificate

/-- **The generic checker is the weakest admissible kernel.** -/
theorem checkRawKernel_isWeakestAdmissible :
    IsWeakestAdmissible (Accepts calculusReplayFamily) (Admissible calculusReplayFamily)
      (acceptedFacts calculusReplayFamily checkRawKernel) := by
  rw [checkRawKernel_eq_replayKernel]
  exact replayKernel_isWeakestAdmissible



end Mettapedia.GSLT.LanguageDef.BootstrapCell.CheckingWeakness
