module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Erasure
public import Mettapedia.GSLT.LanguageDef.BagNormalFormSection

/-!
# The canonical section of a calculus with restriction

On the closed terms of a presented calculus with restriction, the canonical form is a computable section of the static
equivalence (`blockCanonicalSection`): every term is equivalent to its canonical form inside the closed carrier, and
equivalent terms have one canonical form.

Every term on a sorted chain from a closed term has the sort and is an object; it is closed when it carries no binder
display name (`closed_of_sorted`). Typing and matching read no display name, so the chain itself may pass through terms
with one; between closed terms it is still a chain through closed terms once the names are erased
(`canonicalEquiv_of_sorted`). So the canonical form's chain lies in the carrier's own equivalence
(`presented_of_sorted`), and the canonical form of a closed term, which introduces no display name, is closed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.ConstructorCategory (LangSort)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm (closed_of_admissible)

variable {language : LanguageDef.Source} {block : Block}

/-- The empty context is a context of base sorts. -/
theorem emptyContext_base : BaseContext FreeTypeContext.empty [] :=
  ⟨fun _ _ found => by simp [FreeTypeContext.empty] at found, fun _ member => by simp at member⟩

variable [laws : BlockLanguage language block]

include laws in
/-- **A sorted chain from a closed term ends at a closed term**, when its end carries no binder display name. -/
theorem closed_of_sorted {sort : LangSort language} {first second : Pattern}
    (firstClosed : ClosedTermWellSorted language sort first)
    (chain : SortedEquiv language FreeTypeContext.empty [] (.base sort.1) first second)
    (secondCanonical : second.hasCanonicalBinderMetadata = true) :
    ClosedTermWellSorted language sort second := by
  have typed : HasType language FreeTypeContext.empty [] second (.base sort.1) := chain.typed_iff.mp firstClosed.1
  have object : isObjectPattern second = true := by
    rw [← equationEquiv_isObject (block := block) chain.toEquationEquiv]
    exact firstClosed.2.2.2.1
  exact closed_of_admissible ⟨typed, secondCanonical, object⟩

include laws in
/-- **A chain through terms without display names, from a closed term, stays among closed terms.** -/
theorem closed_of_canonicalEquiv {sort : LangSort language} {first second : Pattern}
    (firstClosed : ClosedTermWellSorted language sort first)
    (chain : CanonicalEquiv language FreeTypeContext.empty [] (.base sort.1) first second) :
    ClosedTermWellSorted language sort second :=
  closed_of_sorted (block := block) firstClosed chain.toSortedEquiv (chain.canonical_iff.mp firstClosed.2.2.1)

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks

namespace Mettapedia.GSLT.LanguageDef

open RestrictionBlocks
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted

/-- **A chain through terms without display names between closed terms is the carrier's own equivalence**: every term
on it is closed. -/
theorem presented_of_canonicalEquiv {presentation : InteractivePresentation} {block : Block}
    [laws : BlockLanguage presentation.presentation.language block] {first second : Pattern}
    (chain : CanonicalEquiv presentation.presentation.language FreeTypeContext.empty []
      (.base presentation.interactingLangSort.1) first second) :
    ∀ (firstClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort first)
      (secondClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort second),
      (presentedEquationSetoid defaultBasePremises presentation).r ⟨first, firstClosed⟩ ⟨second, secondClosed⟩ := by
  induction chain with
  | rel _ _ step => exact fun _ _ => .rel _ _ step.1.step
  | refl => exact fun _ _ => .refl _
  | symm _ _ _ recurse => exact fun firstClosed secondClosed => .symm _ _ (recurse secondClosed firstClosed)
  | trans _ _ _ left _ recurseLeft recurseRight =>
      intro firstClosed secondClosed
      have middleClosed := closed_of_canonicalEquiv (block := block) firstClosed left
      exact .trans _ _ _ (recurseLeft firstClosed middleClosed) (recurseRight middleClosed secondClosed)

/-- **A sorted chain between closed terms is the carrier's own equivalence**: with the display names erased it is a
chain through closed terms. -/
theorem presented_of_sorted {presentation : InteractivePresentation} {block : Block}
    [laws : BlockLanguage presentation.presentation.language block] {first second : Pattern}
    (chain : SortedEquiv presentation.presentation.language FreeTypeContext.empty []
      (.base presentation.interactingLangSort.1) first second)
    (firstClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort first)
    (secondClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort second) :
    (presentedEquationSetoid defaultBasePremises presentation).r ⟨first, firstClosed⟩ ⟨second, secondClosed⟩ :=
  presented_of_canonicalEquiv (block := block)
    (canonicalEquiv_of_sorted (block := block) emptyContext_base firstClosed.2.2.1 secondClosed.2.2.1 chain
      firstClosed.2.2.2.1) firstClosed secondClosed

/-- **The canonical section of a calculus with restriction.** On the closed interacting terms of an iGSLT whose
presentation is a calculus with restriction, the canonical form is a computable section of the static equivalence. -/
def blockCanonicalSection (theory : IGSLT) (block : Block)
    [laws : BlockLanguage theory.presentation.presentation.language block] : ComputableCanonicalSection theory where
  normalize term := ⟨canon block term.1, closed_of_sorted (block := block) term.2 (canon_sound emptyContext_base term.2.1).2
    (canon_canonical term.2.2.2.1)⟩
  equivalent term :=
    Relation.EqvGen.symm _ _ (presented_of_sorted (block := block) (canon_sound emptyContext_base term.2.1).2 term.2 _)
  complete := by
    intro left right equivalent
    apply Subtype.ext
    exact canon_complete (block := block) left.2.2.2.2.1 (equationEquiv_of_presentedEquationSetoid equivalent)

/-- The section computes the canonical form of the underlying pattern. -/
@[simp] theorem blockCanonicalSection_normalize_val (theory : IGSLT) (block : Block)
    [laws : BlockLanguage theory.presentation.presentation.language block] (term : theory.toGSLT.Term) :
    ((blockCanonicalSection theory block).normalize term).1 = canon block term.1 :=
  rfl

end Mettapedia.GSLT.LanguageDef
