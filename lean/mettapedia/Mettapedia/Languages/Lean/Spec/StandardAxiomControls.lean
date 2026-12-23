module

public import Mettapedia.Languages.Lean.Spec.StandardAxioms

/-!
# Constructor identity and the standard axiom policy

These lookup controls change just one constructor name, in both the family
and the constructor. An equality family may still support the quotient.
`Nonempty` and `Iff` need their canonical records to support standard axioms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.StandardAxiomControls

open _root_.Lean (Name)

def equality (ctor : Name) : List ConstInfo :=
  [.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [ctor] false false false,
   .ctorInfo ctor 1 canonicalEqReflType eqName 0 2 0 false]

def nonempty (ctor : Name) :=
  Check.envOf [.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
      [nonemptyName] [ctor] false false false,
    .ctorInfo ctor 1 canonicalNonemptyIntroType nonemptyName 0 1 1 false] false

def biconditional (ctor : Name) :=
  Check.envOf (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [ctor] false false false ::
    .ctorInfo ctor 0 canonicalIffIntroType iffName 0 2 2 false :: equality eqReflName) false

theorem ordinary_choice :
    StdAxiomCanonical (nonempty nonemptyIntroName) choiceName 1 canonicalChoiceType :=
  Check.stdCanonicalB_iff.mp (by decide +kernel)

theorem ordinary_propext :
    StdAxiomCanonical (biconditional iffIntroName) propextName 0 canonicalPropextType :=
  Check.stdCanonicalB_iff.mp (by decide +kernel)

theorem renamed_nonempty :
    ¬ StdAxiomCanonical (nonempty `Nonempty.intro2) choiceName 1 canonicalChoiceType :=
  fun h => absurd (Check.stdCanonicalB_iff.mpr h) (by decide +kernel)

theorem renamed_iff :
    ¬ StdAxiomCanonical (biconditional `Iff.intro2) propextName 0 canonicalPropextType :=
  fun h => absurd (Check.stdCanonicalB_iff.mpr h) (by decide +kernel)

theorem renamed_equality :
    EqInstalled (Check.envOf (equality `Eq.intro2) false) :=
  Check.eqInstalledB_iff.mp (by decide +kernel)

theorem no_equality_constructor :
    ¬ EqInstalled (Check.envOf [.inductInfo eqName 1 canonicalEqType
      2 1 0 [eqName] [] false false false] false) :=
  fun h => absurd (Check.eqInstalledB_iff.mpr h) (by decide +kernel)

theorem quot_sound_after_installation :
    StdAxiomCanonical (Check.envOf (quotInfos ++ equality `Eq.intro2) true)
      quotSoundName 1 canonicalQuotSoundType :=
  Check.stdCanonicalB_iff.mp (by decide +kernel)

theorem quotient_records_alone :
    ¬ StdAxiomCanonical (Check.envOf (quotInfos ++ equality `Eq.intro2) false)
      quotSoundName 1 canonicalQuotSoundType :=
  fun h => absurd (Check.stdCanonicalB_iff.mpr h) (by decide +kernel)

end Mettapedia.Languages.Lean.Spec.StandardAxiomControls
