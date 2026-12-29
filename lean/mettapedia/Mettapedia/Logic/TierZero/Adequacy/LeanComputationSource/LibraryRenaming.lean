module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NameTransport

/-!
# Changing the external names of an article

Read each closed scheme by the same assignment of external names.
All binders and local hypotheses are carried by the substitution
action of the declared language. An item can be used in a larger
library as soon as the images of its dependencies have been issued.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open FamilyFormation
open Articles (Policy)
open Files (Names)
open NameTransport (move relocate)
open CodedDerivations
open DeclarationOrder (Library Allows)

namespace LibraryRenaming

noncomputable section

variable {N K : Type} {old : Library N} {now : Library K} {p : Policy} {a : Files.Says N}

def Includes (f : N → K) (old : Library N) (now : Library K) :=
  ∀ n S, (n,S) ∈ old → (f n,move f S) ∈ now

theorem Includes.subset {f : N → K} (keep : Includes f old now) : relocate f old ⊆ now := by
  intro item member
  obtain ⟨⟨n,S⟩,present,rfl⟩ := List.mem_map.mp member
  exact keep n S present

theorem transport {f : N → K} (keep : Includes f old now)
    (fromLib : GuardedPremises.Interpretation (Names N))
    (toLib : GuardedPremises.Interpretation (Names K))
    (use : Allows fromLib p old a) : Allows toLib p now (move f a) := by
  exact DeclarationOrder.reuse toLib (fun _ m => keep.subset m)
    (NameTransport.allowed f fromLib toLib use)

theorem standalone (f : N → K)
    (fromLib : GuardedPremises.Interpretation (Names N))
    (toLib : GuardedPremises.Interpretation (Names K))
    (use : Allows fromLib p [] a) : Allows toLib p now (move f a) :=
  transport (f := f) (old := []) (fun _ _ m => nomatch m) fromLib toLib use

theorem selection {f : N → K} (keep : Includes f old now) (ordered : (old.map Prod.fst).Nodup)
    (M : Places N) (L : Places K)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (G : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names K)))
    (use : Execution.Uses F p old a) : Execution.Uses G p now (move f a) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨D⟩ := exists_interpretation (Names K)
  exact ProgramSelection.uses L D G (transport keep C D
    ((ProgramSelection.admission_iff M C F ordered).mp use))

end
end LibraryRenaming
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
