module

public import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration
public import Mettapedia.OSLF.MeTTaIL.CollectionLaws
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn

/-!
# At most one bare collection carrier per category and kind

A bare collection constructor contributes no label to the source: an authored collection of a kind at a category is
read through the declaration carrying that kind at that category without a label. Two such declarations make the
source ambiguous, and the scoped elaborator selects a vector carrier only when its category has exactly one
(`vectorConstructorCandidates`).

`bareCarriersUnique` is the whole-language check that no category and collection kind has two bare carriers. It
decides exactly that property, counted over declarations (`bareCarriersUnique_iff`), and it leaves the elaborator at
most one vector carrier at every category (`vectorConstructorCandidates_length_le_one`).

A labelled (wrapped) collection constructor is not a bare carrier, and carriers of different kinds or of different
categories do not conflict. `Controls` gives languages of each sort that pass the check, and two bare vector carriers
of one category, with distinct labels, that fail it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.BareCarrierUniqueness

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted (bareCollectionElementType? bareCollectionElementType?_eq_some_iff)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (vectorConstructorCandidates)

/-- The category and collection kind a declaration carries without a label, when it is a bare collection carrier. -/
def bareCarrierKey (rule : GrammarRule) : Option (String × CollType) :=
  (Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind rule).map (rule.category, ·)

/-- The keys of a language's bare collection carriers, in declaration order. -/
def bareCarrierKeys (language : LanguageDef.Source) : List (String × CollType) :=
  language.terms.filterMap bareCarrierKey

/-- **No category and collection kind has two bare carriers.** -/
def bareCarriersUnique (language : LanguageDef.Source) : Bool :=
  decide (bareCarrierKeys language).Nodup

/-- A declaration carries a kind at a category without a label exactly when its representation is one bare
collection of that kind and the category is its own. -/
theorem bareCarrierKey_eq_some_iff (rule : GrammarRule) (category : String) (kind : CollType) :
    bareCarrierKey rule = some (category, kind) ↔
      rule.category = category ∧
        ∃ parameterName elementType,
          rule.bareParams = [.simple parameterName (.collection kind elementType)] := by
  unfold bareCarrierKey Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind
  split
  · rename_i parameterName actual elementType shape
    simp [shape]
  · rename_i notCarrier
    constructor
    · intro found
      simp at found
    · rintro ⟨_, parameterName, elementType, shape⟩
      exact (notCarrier parameterName kind elementType shape).elim

/-- The elaborator's carrier test at a category and kind is the key test. -/
theorem isSome_bareCollectionElementType? (rule : GrammarRule) (category : String) (kind : CollType) :
    (bareCollectionElementType? rule kind (.base category)).isSome =
      decide (bareCarrierKey rule = some (category, kind)) := by
  rw [Bool.eq_iff_iff, Option.isSome_iff_exists, decide_eq_true_iff, bareCarrierKey_eq_some_iff]
  simp only [bareCollectionElementType?_eq_some_iff, TypeExpr.base.injEq]
  constructor
  · rintro ⟨elementType, categorized, parameterName, shape⟩
    exact ⟨categorized.symm, parameterName, elementType, shape⟩
  · rintro ⟨categorized, parameterName, elementType, shape⟩
    exact ⟨elementType, categorized.symm, parameterName, shape⟩

/-- A key occurs among the keys as often as declarations carry it. -/
theorem count_bareCarrierKeys (language : LanguageDef.Source) (key : String × CollType) :
    (bareCarrierKeys language).count key =
      language.terms.countP (fun rule => bareCarrierKey rule = some key) := by
  rw [bareCarrierKeys, List.count_filterMap]
  exact List.countP_congr fun rule _ => by simp

/-- **The check decides exactly that no category and collection kind has two bare carriers**, counting
declarations. -/
theorem bareCarriersUnique_iff (language : LanguageDef.Source) :
    bareCarriersUnique language = true ↔
      ∀ category kind,
        language.terms.countP (fun rule => bareCarrierKey rule = some (category, kind)) ≤ 1 := by
  rw [bareCarriersUnique, decide_eq_true_iff, List.nodup_iff_count, Prod.forall]
  simp only [count_bareCarrierKeys]

/-- The positions of a list whose entries pass a test are as many as the entries passing it. -/
theorem length_filter_finRange_get {α : Type _} (entries : List α) (test : α → Bool) :
    ((List.finRange entries.length).filter fun index => test (entries.get index)).length =
      entries.countP test := by
  have rebuilt : (List.finRange entries.length).map entries.get = entries := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  calc ((List.finRange entries.length).filter fun index => test (entries.get index)).length
      = (List.finRange entries.length).countP (test ∘ entries.get) :=
        List.countP_eq_length_filter.symm
    _ = ((List.finRange entries.length).map entries.get).countP test :=
        (List.countP_map (p := test) (f := entries.get) (l := List.finRange entries.length)).symm
    _ = entries.countP test := by rw [rebuilt]

/-- **The elaborator's vector carriers at a category are the bare vector carriers of that category.** -/
theorem vectorConstructorCandidates_length (language : LanguageDef.Source) (category : String) :
    (vectorConstructorCandidates language category).length =
      language.terms.countP (fun rule => bareCarrierKey rule = some (category, .vec)) := by
  unfold vectorConstructorCandidates
  simp only [isSome_bareCollectionElementType?]
  exact length_filter_finRange_get language.terms
    (fun rule => decide (bareCarrierKey rule = some (category, .vec)))

/-- **A language whose bare carriers are unique leaves the elaborator at most one vector carrier at every
category.** -/
theorem vectorConstructorCandidates_length_le_one {language : LanguageDef.Source}
    (unique : bareCarriersUnique language = true) (category : String) :
    (vectorConstructorCandidates language category).length ≤ 1 := by
  rw [vectorConstructorCandidates_length]
  exact (bareCarriersUnique_iff language).mp unique category .vec

namespace Controls

/-- A bare collection carrier of a kind at a category, whose elements are of that category. -/
def carrierRule (label category : String) (kind : CollType) : GrammarRule :=
  { label, category, params := [.simple "xs" (.collection kind (.base category))], syntaxPattern := [] }

/-- The same declaration applied by its label. -/
def labelledRule (label category : String) (kind : CollType) : GrammarRule :=
  { carrierRule label category kind with collectionRepresentation := .wrapped }

/-- Two kinds at one category, and one kind at two categories. -/
def separatedLanguage : LanguageDef.Source :=
  { name := "Separated", types := [{ name := "A" }, { name := "B" }],
    terms := [carrierRule "Seq" "A" .vec, carrierRule "Bag" "A" .hashBag, carrierRule "Row" "B" .vec],
    equations := [], rewrites := [] }

/-- Carriers of different kinds or categories pass, and each category keeps its vector carrier. -/
theorem separated_unique :
    bareCarriersUnique separatedLanguage = true ∧
      (vectorConstructorCandidates separatedLanguage "A").length = 1 ∧
      (vectorConstructorCandidates separatedLanguage "B").length = 1 :=
  ⟨by decide, by decide, by decide⟩

/-- A bare vector carrier and a labelled vector constructor at one category. -/
def labelledLanguage : LanguageDef.Source :=
  { name := "Labelled", types := [{ name := "A" }],
    terms := [carrierRule "Seq" "A" .vec, labelledRule "Tuple" "A" .vec], equations := [], rewrites := [] }

/-- A labelled constructor is not a bare carrier. -/
theorem labelled_unique :
    bareCarriersUnique labelledLanguage = true ∧
      (vectorConstructorCandidates labelledLanguage "A").length = 1 :=
  ⟨by decide, by decide⟩

/-- Two bare vector carriers at one category. -/
def ambiguousLanguage : LanguageDef.Source :=
  { name := "Ambiguous", types := [{ name := "A" }],
    terms := [carrierRule "Left" "A" .vec, carrierRule "Right" "A" .vec], equations := [], rewrites := [] }

/-- Distinct labels do not separate two bare carriers: the check fails, and the elaborator would face two vector
carriers at the category. -/
theorem ambiguous_rejected :
    (ambiguousLanguage.terms.map (·.label)).Nodup ∧
      bareCarriersUnique ambiguousLanguage = false ∧
      (vectorConstructorCandidates ambiguousLanguage "A").length = 2 :=
  ⟨by decide, by decide, by decide⟩

end Controls

#print axioms bareCarriersUnique_iff
#print axioms vectorConstructorCandidates_length
#print axioms vectorConstructorCandidates_length_le_one
#print axioms Controls.separated_unique
#print axioms Controls.labelled_unique
#print axioms Controls.ambiguous_rejected

end Mettapedia.GSLT.LanguageDef.BareCarrierUniqueness
