module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Section
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationObjects
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationSimulation
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationErasure

/-!
# The canonical section of a calculus with replication

On the closed terms of a presented calculus with restriction and replication, the canonical form with replication is a
computable section of the static equivalence (`replicationCanonicalSection`): every term is equivalent to its canonical
form inside the closed carrier, and equivalent terms have one canonical form.

A closed term and its canonical form are related by a chain of laws through object terms (`objectChain_canonR`). Every
term on such a chain from a closed term has the sort and is an object; it is closed when it carries no binder display
name (`closed_of_objectChain`). Typing and matching read no display name, so the chain itself may pass through terms
with one; between closed terms it is still a chain through closed terms once the names are erased
(`canonicalObjectChain_of_objectChain`). So the chain lies in the carrier's own equivalence
(`presented_of_objectChain`), and the canonical form of a closed term, which introduces no display name
(`canonR_canonical`), is closed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.ConstructorCategory (LangSort)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm (closed_of_admissible)

/-- **The ends of a chain through object terms are both object terms or neither.** -/
theorem ObjectChain.isObject_eq {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {first second : Pattern} (chain : ObjectChain language free bound type first second) :
    isObjectPattern first = isObjectPattern second := by
  induction chain with
  | rel _ _ step => exact step.2.1.trans step.2.2.symm
  | refl => rfl
  | symm _ _ _ recurse => exact recurse.symm
  | trans _ _ _ _ _ first second => exact first.trans second

variable {language : LanguageDef.Source}

/-- **A chain through object terms from a closed term ends at a closed term**, when its end carries no binder display
name. -/
theorem closed_of_objectChain {sort : LangSort language} {first second : Pattern}
    (firstClosed : ClosedTermWellSorted language sort first)
    (chain : ObjectChain language FreeTypeContext.empty [] (.base sort.1) first second)
    (secondCanonical : second.hasCanonicalBinderMetadata = true) :
    ClosedTermWellSorted language sort second := by
  have typed : HasType language FreeTypeContext.empty [] second (.base sort.1) :=
    chain.toSortedEquiv.typed_iff.mp firstClosed.1
  have object : isObjectPattern second = true := by
    rw [← chain.isObject_eq]
    exact firstClosed.2.2.2.1
  exact closed_of_admissible ⟨typed, secondCanonical, object⟩

/-- **A chain through object terms without display names, from a closed term, stays among closed terms.** -/
theorem closed_of_canonicalObjectChain {sort : LangSort language} {first second : Pattern}
    (firstClosed : ClosedTermWellSorted language sort first)
    (chain : CanonicalObjectChain language FreeTypeContext.empty [] (.base sort.1) first second) :
    ClosedTermWellSorted language sort second :=
  closed_of_objectChain firstClosed chain.toObjectChain (chain.canonical_iff.mp firstClosed.2.2.1)

variable {block : ReplicationBlock} [laws : ReplicationLanguage language block]

include laws in
/-- **A closed term is related to its canonical form by a chain through object terms.** -/
theorem objectChain_canonR {sort : LangSort language} {process : Pattern}
    (closed : ClosedTermWellSorted language sort process) :
    ObjectChain language FreeTypeContext.empty [] (.base sort.1) process (canonR block process) := by
  have sound := canonR_sound (block := block) emptyContext_base closed.1
  exact objectChain_of_equationEquiv (block := block) emptyContext_base closed.1 sound.1 closed.2.2.2.1
    (isObject_canonR closed.2.2.2.1) sound.2.toEquationEquiv

include laws in
/-- **The canonical form of a closed term is a closed term**: it is reached through object terms and introduces no
display name. -/
theorem closed_canonR {sort : LangSort language} {process : Pattern}
    (closed : ClosedTermWellSorted language sort process) :
    ClosedTermWellSorted language sort (canonR block process) :=
  closed_of_objectChain closed (objectChain_canonR (block := block) closed) (canonR_canonical closed.2.2.1)

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks

namespace Mettapedia.GSLT.LanguageDef

open RestrictionBlocks
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted

/-- **A chain through object terms without display names between closed terms is the carrier's own equivalence**:
every term on it is closed. -/
theorem presented_of_canonicalObjectChain {presentation : InteractivePresentation} {first second : Pattern}
    (chain : CanonicalObjectChain presentation.presentation.language FreeTypeContext.empty []
      (.base presentation.interactingLangSort.1) first second) :
    ∀ (firstClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort first)
      (secondClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort second),
      (presentedEquationSetoid defaultBasePremises presentation).r ⟨first, firstClosed⟩ ⟨second, secondClosed⟩ := by
  induction chain with
  | rel _ _ step => exact fun _ _ => .rel _ _ step.1.1.step
  | refl => exact fun _ _ => .refl _
  | symm _ _ _ recurse => exact fun firstClosed secondClosed => .symm _ _ (recurse secondClosed firstClosed)
  | trans _ _ _ left _ recurseLeft recurseRight =>
      intro firstClosed secondClosed
      have middleClosed := closed_of_canonicalObjectChain firstClosed left
      exact .trans _ _ _ (recurseLeft firstClosed middleClosed) (recurseRight middleClosed secondClosed)

/-- **A chain through object terms between closed terms is the carrier's own equivalence**: with the display names
erased it is a chain through closed terms. -/
theorem presented_of_objectChain {presentation : InteractivePresentation} {block : ReplicationBlock}
    [laws : ReplicationLanguage presentation.presentation.language block] {first second : Pattern}
    (chain : ObjectChain presentation.presentation.language FreeTypeContext.empty []
      (.base presentation.interactingLangSort.1) first second)
    (firstClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort first)
    (secondClosed : ClosedTermWellSorted presentation.presentation.language presentation.interactingLangSort second) :
    (presentedEquationSetoid defaultBasePremises presentation).r ⟨first, firstClosed⟩ ⟨second, secondClosed⟩ :=
  presented_of_canonicalObjectChain
    (canonicalObjectChain_of_objectChain (block := block) emptyContext_base firstClosed.2.2.1 secondClosed.2.2.1
      chain) firstClosed secondClosed

/-- **The canonical section of a calculus with replication.** On the closed interacting terms of an iGSLT whose
presentation is a calculus with restriction and replication, the canonical form with replication is a computable
section of the static equivalence. -/
def replicationCanonicalSection (theory : IGSLT) (block : ReplicationBlock)
    [laws : ReplicationLanguage theory.presentation.presentation.language block] :
    ComputableCanonicalSection theory where
  normalize term := ⟨canonR block term.1, closed_canonR (block := block) term.2⟩
  equivalent term :=
    Relation.EqvGen.symm _ _ (presented_of_objectChain (block := block) (objectChain_canonR term.2) term.2 _)
  complete := by
    intro left right equivalent
    apply Subtype.ext
    exact canonR_complete (block := block) left.2.2.2.2.1 right.2.2.2.2.1
      (restrictionsBind_of_typed (block := block) _ left.2.1) (equationEquiv_of_presentedEquationSetoid equivalent)

/-- The section computes the canonical form with replication of the underlying pattern. -/
@[simp] theorem replicationCanonicalSection_normalize_val (theory : IGSLT) (block : ReplicationBlock)
    [laws : ReplicationLanguage theory.presentation.presentation.language block] (term : theory.toGSLT.Term) :
    ((replicationCanonicalSection theory block).normalize term).1 = canonR block term.1 :=
  rfl

end Mettapedia.GSLT.LanguageDef
