module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Typing

/-!
# Evidence for the collection laws, on codes

The collection laws of a language (`EquationSemantics.DerivedInstance`) permute bags and sets, drop a repeated set
member, and flatten, unwrap and unit-reduce declared collection algebras. Each law needs a declaration and typing
evidence, so a law instance gets positive evidence (`LawEvidence`): which law, which grammar rule, the parts of the
collection the law rewrites, and typing certificates (`Uniform.Typing`). Checking evidence (`derivedCheck`) reads a
language only through the signatures of its grammar rules and is computable on codes uniformly in signature lists
(`derivedCheck_computable`). Exactly the law instances have evidence (`derived_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule SortedAt collectionValue)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType CollectionTypeOccurs CollectionTypedAt)
open CodeComputable

variable {α : Type} [Coded α]

theorem option_any {β : Type} [Coded β] {option : α → Option β} {test : α → β → Bool}
    (hOption : CodeComputable option) (hTest : CodeComputable₂ test) :
    CodeComputable fun a => (option a).any (test a) :=
  (option_casesOn (onNone := fun _ => false) (onSome := test) hOption (const false) hTest).of_eq fun a => by
    cases option a <;> rfl

theorem patternListDecEq : CodeComputable₂ fun left right : List Pattern => decide (left = right) :=
  beq_of_injective (list_code_injective patternCode_injective')

/-! ## Signatures of authored rules -/

@[simp] theorem label_signature (rule : GrammarRule) : (signature rule).label = rule.label := rfl
@[simp] theorem category_signature (rule : GrammarRule) : (signature rule).category = rule.category := rfl
@[simp] theorem params_signature (rule : GrammarRule) : (signature rule).params = rule.params := rfl
@[simp] theorem algebra_signature (rule : GrammarRule) : (signature rule).algebra = rule.algebra? := rfl
@[simp] theorem representation_signature (rule : GrammarRule) :
    (signature rule).representation = rule.collectionRepresentation := rfl

theorem signature_at {language : LanguageDef.Source} {index : ℕ} {s : Signature}
    (found : (language.terms.map signature)[index]? = some s) :
    ∃ rule, language.terms[index]? = some rule ∧ s = signature rule := by
  rw [List.getElem?_map] at found
  cases rule? : language.terms[index]? with
  | none => simp [rule?] at found
  | some rule =>
      simp only [rule?, Option.map_some, Option.some.injEq] at found
      exact ⟨rule, rfl, found.symm⟩

theorem signature_index {language : LanguageDef.Source} {index : ℕ} {rule : GrammarRule}
    (found : language.terms[index]? = some rule) : (language.terms.map signature)[index]? = some (signature rule) := by
  simp [List.getElem?_map, found]

/-! ## Permutations, by counting -/

/-- How often a pattern occurs in a list. -/
def occurrences (members : List Pattern) (member : Pattern) : ℕ :=
  (members.filter fun candidate => decide (candidate = member)).length

/-- Whether two lists are permutations of each other: every member of either occurs equally often in both. -/
def permCheck (left right : List Pattern) : Bool :=
  (left ++ right).all fun member => decide (occurrences left member = occurrences right member)

theorem count_eq_occurrences (members : List Pattern) (member : Pattern) :
    @List.count Pattern instBEqOfDecidableEq member members = occurrences members member := by
  rw [List.count, List.countP_eq_length_filter]
  rfl

theorem perm_iff_occurrences (left right : List Pattern) :
    left.Perm right ↔ ∀ member, occurrences left member = occurrences right member := by
  rw [@List.perm_iff_count Pattern instBEqOfDecidableEq _ left right]
  simp only [count_eq_occurrences]

theorem occurrences_eq_zero {members : List Pattern} {member : Pattern} (absent : member ∉ members) :
    occurrences members member = 0 := by
  unfold occurrences
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  intro candidate inside same
  exact absent (same ▸ inside)

theorem permCheck_iff (left right : List Pattern) : permCheck left right = true ↔ left.Perm right := by
  rw [perm_iff_occurrences]
  unfold permCheck
  rw [List.all_eq_true]
  constructor
  · intro each member
    by_cases inside : member ∈ left ++ right
    · exact of_decide_eq_true (each member inside)
    · rw [List.mem_append, not_or] at inside
      rw [occurrences_eq_zero inside.1, occurrences_eq_zero inside.2]
  · intro each member _
    exact decide_eq_true (each member)

/-- A bag and its reordering are permutations; a bag and a bag with a member dropped are not. -/
theorem permCheck_examples :
    permCheck [.fvar "a", .fvar "b"] [.fvar "b", .fvar "a"] = true ∧
      permCheck [.fvar "a", .fvar "a"] [.fvar "a"] = false := by
  constructor
  · exact (permCheck_iff _ _).mpr (List.Perm.swap _ _ [])
  · rw [Bool.eq_false_iff]
    intro checked
    exact absurd ((permCheck_iff _ _).mp checked).length_eq (by simp)

theorem occurrences_computable : CodeComputable₂ occurrences :=
  list_length (list_filter (members := fun x : List Pattern × Pattern => x.1)
    (test := fun x candidate => decide (candidate = x.2)) fst (patternEq.comp (pair snd (snd.comp fst))))

theorem permCheck_computable : CodeComputable₂ permCheck :=
  list_all (members := fun x : List Pattern × List Pattern => x.1 ++ x.2)
    (test := fun x member => decide (occurrences x.1 member = occurrences x.2 member)) (list_append fst snd)
    (nat_eq (occurrences_computable.comp (pair (fst.comp fst) snd))
      (occurrences_computable.comp (pair (snd.comp fst) snd)))

/-! ## Collection values -/

theorem paramType_computable : CodeComputable TermParam.typeExpr :=
  (termParam_cases (parameter := fun parameter : TermParam => parameter) (onSimple := fun _ _ type => type)
    (onAbstraction := fun _ _ _ type => type) (onMulti := fun _ _ _ type => type) CodeComputable.id
    (snd.comp snd) (snd.comp (snd.comp snd)) (snd.comp (snd.comp snd))).of_eq fun parameter => by
    cases parameter <;> rfl

/-- The value a collection operation forms, read from its signature. -/
def Signature.value (s : Signature) (kind : CollType) (elements : List Pattern) : Pattern :=
  match s.representation with
  | .bare => .collection kind elements none
  | .wrapped => .apply s.label [.collection kind elements none]

theorem value_signature (rule : GrammarRule) (kind : CollType) (elements : List Pattern) :
    (signature rule).value kind elements = collectionValue rule kind elements := by
  cases h : rule.collectionRepresentation <;> simp [Signature.value, collectionValue, h]

theorem value_computable : CodeComputable fun x : Signature × CollType × List Pattern => x.1.value x.2.1 x.2.2 :=
  (CodeComputable.ite (nat_eq (code_computable.comp (signature_representation.comp fst)) (const 0))
    (CodeComputable'.collection (fst.comp snd) (snd.comp snd) (const none))
    (CodeComputable'.apply (signature_label.comp fst)
      (list_cons (CodeComputable'.collection (fst.comp snd) (snd.comp snd) (const none)) list_nil))).of_eq fun x => by
    rcases x with ⟨s, kind, elements⟩
    cases h : s.representation <;> simp [Signature.value, h, code_representation, representationCode]

/-- The kind and elements of a collection with no rest. -/
def closedCollection : Pattern → Option (CollType × List Pattern)
  | .collection kind elements none => some (kind, elements)
  | _ => none

theorem closedCollection_eq_some {pattern : Pattern} {kind : CollType} {elements : List Pattern} :
    closedCollection pattern = some (kind, elements) ↔ pattern = .collection kind elements none := by
  constructor
  · intro found
    cases pattern with
    | collection kind' elements' rest =>
        cases rest with
        | none =>
            simp only [closedCollection, Option.some.injEq, Prod.mk.injEq] at found
            obtain ⟨rfl, rfl⟩ := found
            rfl
        | some _ => simp [closedCollection] at found
    | _ => simp [closedCollection] at found
  · rintro rfl
    rfl

theorem closedCollection_computable : CodeComputable closedCollection :=
  (casesOn (pattern := fun pattern : Pattern => pattern) (onBVar := fun _ _ => none) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none) (onMultiLambda := fun _ _ _ _ => none)
    (onSubst := fun _ _ _ => none)
    (onCollection := fun _ kind elements rest => Option.casesOn (motive := fun _ => Option (CollType × List Pattern))
      rest (some (kind, elements)) fun _ => none)
    CodeComputable.id (const none) (const none) (const none) (const none) (const none) (const none)
    (EngineCoded.optionString_casesOn (snd.comp (snd.comp snd)) (option_some (pair (fst.comp snd) (fst.comp (snd.comp snd))))
      (const none))).of_eq fun pattern => by
    cases pattern with
    | collection kind elements rest => cases rest <;> rfl
    | _ => rfl

/-- The kinds and elements of two collections with no rest. -/
def closedPair (source target : Pattern) : Option ((CollType × List Pattern) × (CollType × List Pattern)) :=
  (closedCollection source).bind fun left => (closedCollection target).map fun right => (left, right)

theorem closedPair_eq_some {source target : Pattern} {kind kind' : CollType} {elements elements' : List Pattern} :
    closedPair source target = some ((kind, elements), (kind', elements')) ↔
      source = .collection kind elements none ∧ target = .collection kind' elements' none := by
  unfold closedPair
  constructor
  · intro found
    cases left : closedCollection source with
    | none => simp [left] at found
    | some leftPair =>
        cases right : closedCollection target with
        | none => simp [left, right] at found
        | some rightPair =>
            simp only [left, right, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
            obtain ⟨rfl, rfl⟩ := found
            exact ⟨closedCollection_eq_some.mp left, closedCollection_eq_some.mp right⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem closedPair_computable : CodeComputable₂ closedPair :=
  bindOf (fun (x : Pattern × Pattern) (left : CollType × List Pattern) =>
      (closedCollection x.2).map fun right => (left, right))
    (closedCollection_computable.comp fst)
    (mapOf (fun (y : (Pattern × Pattern) × (CollType × List Pattern)) (right : CollType × List Pattern) =>
        (y.2, right))
      (closedCollection_computable.comp (snd.comp fst)) (pair (snd.comp fst) snd))

/-! ## Declared collection algebras -/

/-- Whether a declared unit, if any, is an authored nullary constructor of a category. -/
def unitAuthored (terms : List Signature) (category : String) : Option String → Bool
  | none => true
  | some unit => terms.any fun u => decide (u.label = unit) && decide (u.category = category) && u.params.isEmpty

/-- Whether parameters are one simple parameter collecting a kind over a category. -/
def selfSorted (params : List TermParam) (kind : CollType) (category : String) : Bool :=
  (singleSimple params).any fun parameter => decide (parameter.2 = .collection kind (.base category))

/-- The algebra a signature declares for a collection kind, when it is a declared collection algebra of that kind. -/
def algebraOf (terms : List Signature) (s : Signature) (kind : CollType) : Option CollectionAlgebra :=
  s.algebra.bind fun algebra =>
    if selfSorted s.params kind s.category && unitAuthored terms s.category algebra.unit then some algebra else none

theorem selfSorted_iff (params : List TermParam) (kind : CollType) (category : String) :
    selfSorted params kind category = true ↔ ∃ name, params = [.simple name (.collection kind (.base category))] := by
  unfold selfSorted
  constructor
  · intro found
    cases single : singleSimple params with
    | none => simp [single] at found
    | some parameter =>
        obtain ⟨name, type⟩ := parameter
        simp only [single, Option.any_some, decide_eq_true_eq] at found
        subst found
        exact ⟨name, singleSimple_eq_some.mp single⟩
  · rintro ⟨name, same⟩
    simp [same, singleSimple, simpleParts]

theorem unitAuthored_iff (language : LanguageDef.Source) (category : String) (unit : Option String) :
    unitAuthored (language.terms.map signature) category unit = true ↔
      ∀ name, unit = some name → ∃ unitRule ∈ language.terms,
        unitRule.label = name ∧ unitRule.category = category ∧ unitRule.params = [] := by
  cases unit with
  | none => simp [unitAuthored]
  | some name =>
      simp only [unitAuthored, List.any_map, List.any_eq_true, Function.comp_apply, Bool.and_eq_true,
        List.isEmpty_iff, Option.some.injEq, forall_eq', label_signature, category_signature, params_signature,
        and_assoc]
      constructor
      · rintro ⟨unitRule, member, label, category', params⟩
        exact ⟨unitRule, member, of_decide_eq_true label, of_decide_eq_true category', params⟩
      · rintro ⟨unitRule, member, label, category', params⟩
        exact ⟨unitRule, member, decide_eq_true label, decide_eq_true category', params⟩

theorem algebraOf_iff (language : LanguageDef.Source) {rule : GrammarRule} (member : rule ∈ language.terms)
    (kind : CollType) (algebra : CollectionAlgebra) :
    algebraOf (language.terms.map signature) (signature rule) kind = some algebra ↔
      AlgebraRule language rule kind algebra := by
  constructor
  · intro found
    unfold algebraOf at found
    cases declared : rule.algebra? with
    | none => simp [declared] at found
    | some declaredAlgebra =>
        simp only [algebra_signature, declared, Option.bind_some, params_signature, category_signature] at found
        have both : (selfSorted rule.params kind rule.category = true ∧
            unitAuthored (language.terms.map signature) rule.category declaredAlgebra.unit = true) ∧
              declaredAlgebra = algebra := by
          simpa using found
        obtain ⟨⟨sorted, units⟩, rfl⟩ := both
        exact ⟨member, declared, (selfSorted_iff _ _ _).mp sorted,
          (unitAuthored_iff language rule.category declaredAlgebra.unit).mp units⟩
  · intro declared
    have sorted := (selfSorted_iff rule.params kind rule.category).mpr declared.selfSorted
    have units := (unitAuthored_iff language rule.category algebra.unit).mpr declared.unitAuthored
    simp [algebraOf, declared.declared, sorted, units]

theorem unitAuthored_computable :
    CodeComputable fun x : List Signature × String × Option String => unitAuthored x.1 x.2.1 x.2.2 :=
  (EngineCoded.optionString_casesOn (option := fun x : List Signature × String × Option String => x.2.2)
    (onNone := fun _ => true)
    (onSome := fun x unit => x.1.any fun u => decide (u.label = unit) && decide (u.category = x.2.1) &&
      u.params.isEmpty)
    (snd.comp snd) (const true)
    (list_any (members := fun y : (List Signature × String × Option String) × String => y.1.1)
      (test := fun y u => decide (u.label = y.2) && decide (u.category = y.1.2.1) && u.params.isEmpty)
      (fst.comp fst)
      (CodeComputable.and (CodeComputable.and (stringDecEq.comp (pair (signature_label.comp snd) (snd.comp fst)))
        (stringDecEq.comp (pair (signature_category.comp snd) (fst.comp (snd.comp (fst.comp fst))))))
        (isEmpty_computable'.comp (signature_params.comp snd))))).of_eq fun x => by
    rcases x with ⟨terms, category, unit⟩
    cases unit <;> rfl

theorem selfSorted_computable :
    CodeComputable fun x : List TermParam × CollType × String => selfSorted x.1 x.2.1 x.2.2 :=
  option_any (option := fun x : List TermParam × CollType × String => singleSimple x.1)
    (test := fun x parameter => decide (parameter.2 = .collection x.2.1 (.base x.2.2)))
    (singleSimple_computable.comp fst)
    (typeDecEq.comp (pair (snd.comp snd) (Decode.collectionType_computable.comp
      (pair (fst.comp (snd.comp fst)) (Decode.base_computable.comp (snd.comp (snd.comp fst)))))))

theorem algebraOf_computable :
    CodeComputable fun x : List Signature × Signature × CollType => algebraOf x.1 x.2.1 x.2.2 :=
  bindOf (fun (x : List Signature × Signature × CollType) (algebra : CollectionAlgebra) =>
      if selfSorted x.2.1.params x.2.2 x.2.1.category && unitAuthored x.1 x.2.1.category algebra.unit then
        some algebra else none)
    (signature_algebra.comp (fst.comp snd))
    (CodeComputable.ite (CodeComputable.and
        (selfSorted_computable.comp (pair (signature_params.comp (fst.comp (snd.comp fst)))
          (pair (snd.comp (snd.comp fst)) (signature_category.comp (fst.comp (snd.comp fst))))))
        (unitAuthored_computable.comp (pair (fst.comp fst)
          (pair (signature_category.comp (fst.comp (snd.comp fst))) (algebra_unit.comp snd)))))
      (option_some snd) (const none))

/-! ## Typing evidence for a law -/

theorem typingCertifies : CodeComputable fun x : List Signature × List (Typing × TypingLabel) × Typing =>
    certifies (typingRules x.1) x.2.1 x.2.2 :=
  certifies_computable Decode.typing.injective typingRules_computable

/-- Whether typing lines show a pattern sorted at a category, under finite typings of free and bound variables. -/
def sortedCheck (terms : List Signature) (free : List (String × TypeExpr)) (bound : List TypeExpr)
    (lines : List (Typing × TypingLabel)) (pattern : Pattern) (category : String) : Bool :=
  certifies (typingRules terms) lines (.term free bound pattern (.base category))

theorem sortedAt_iff (language : LanguageDef.Source) (pattern : Pattern) (category : String) :
    SortedAt language pattern category ↔
      ∃ free bound lines, sortedCheck (language.terms.map signature) free bound lines pattern category = true := by
  constructor
  · rintro ⟨free, bound, typed⟩
    obtain ⟨finite, derivable⟩ := (term_iff language bound pattern (.base category)).mp ⟨free, typed⟩
    obtain ⟨lines, certified⟩ := derivable_iff.mp derivable
    exact ⟨finite, bound, lines, certified⟩
  · rintro ⟨free, bound, lines, certified⟩
    obtain ⟨context, typed⟩ :=
      (term_iff language bound pattern (.base category)).mpr ⟨free, derivable_iff.mpr ⟨lines, certified⟩⟩
    exact ⟨context, bound, typed⟩

/-- Whether typing lines show a collection typed through a parameter of a rule: a collection type of the kind occurs in
the parameter's type, and the collection has that type. -/
def collectionTypedCheck (terms : List Signature) (s : Signature) (kind : CollType) (elements : List Pattern)
    (parameter : ℕ) (element : TypeExpr) (free : List (String × TypeExpr)) (bound : List TypeExpr)
    (lines : List (Typing × TypingLabel)) : Bool :=
  (s.params[parameter]?).any fun p =>
    certifies (typingRules terms) lines (.occurs kind element p.typeExpr) &&
      certifies (typingRules terms) lines (.term free bound (.collection kind elements none) (.collection kind element))

theorem collectionTyped_sound (language : LanguageDef.Source) {rule : GrammarRule} {kind : CollType}
    {elements : List Pattern} {parameter : ℕ} {element : TypeExpr} {free : List (String × TypeExpr)}
    {bound : List TypeExpr} {lines : List (Typing × TypingLabel)}
    (checked : collectionTypedCheck (language.terms.map signature) (signature rule) kind elements parameter element
      free bound lines = true) : CollectionTypedAt language rule kind elements := by
  unfold collectionTypedCheck at checked
  obtain ⟨p, found, both⟩ := (Option.any_eq_true _ _).mp checked
  rw [Bool.and_eq_true] at both
  have occurs : CollectionTypeOccurs kind element p.typeExpr :=
    typing_sound language (derivable_iff.mpr ⟨lines, both.1⟩)
  have typed : HasType language (freeTypes free) bound (.collection kind elements none) (.collection kind element) :=
    typing_sound language (derivable_iff.mpr ⟨lines, both.2⟩)
  exact ⟨p, List.mem_of_getElem? found, element, occurs, freeTypes free, bound, typed⟩

theorem collectionTyped_complete (language : LanguageDef.Source) {rule : GrammarRule} {kind : CollType}
    {elements : List Pattern} (typed : CollectionTypedAt language rule kind elements) :
    ∃ parameter element free bound lines, collectionTypedCheck (language.terms.map signature) (signature rule) kind
      elements parameter element free bound lines = true := by
  obtain ⟨p, member, element, occurs, context, bound, hasType⟩ := typed
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨free, derivable⟩ := (term_iff language bound (.collection kind elements none) (.collection kind element)).mp
    ⟨context, hasType⟩
  obtain ⟨lines, both⟩ := certified_together (rules := typingRules (language.terms.map signature))
    [.occurs kind element p.typeExpr, .term free bound (.collection kind elements none) (.collection kind element)]
    (by
      intro claim inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact established_complete (occurs_complete occurs)
      · exact established_complete derivable)
  refine ⟨index, element, free, bound, lines, ?_⟩
  simp only [collectionTypedCheck, params_signature, found, Option.any_some, Bool.and_eq_true, certifies,
    List.contains_iff_mem]
  exact ⟨both _ (by simp), both _ (by simp)⟩

/-! ## Evidence for a law -/

/-- **Evidence for a collection law**: which law (a permutation of a bag or of a set, dropping a repeated set member,
flattening, unwrapping a singleton, eliminating a unit, an empty collection as its unit), which grammar rule (by
index), the collection kind, the parts of the collection the law rewrites, a parameter (by index) and an element type
for the laws of a kind, finite typings of free names and of bound variables, and typing certificate lines. -/
structure LawEvidence where
  law : ℕ
  rule : ℕ
  kind : CollType
  pre : List Pattern
  inner : List Pattern
  post : List Pattern
  parameter : ℕ
  element : TypeExpr
  free : List (String × TypeExpr)
  bound : List TypeExpr
  lines : List (Typing × TypingLabel)

/-- The fields of law evidence, in order. -/
abbrev LawFields := ℕ × ℕ × CollType × List Pattern × List Pattern × List Pattern × ℕ × TypeExpr ×
  List (String × TypeExpr) × List TypeExpr × List (Typing × TypingLabel)

def LawEvidence.fields (e : LawEvidence) : LawFields :=
  (e.law, e.rule, e.kind, e.pre, e.inner, e.post, e.parameter, e.element, e.free, e.bound, e.lines)

def LawEvidence.ofFields (x : LawFields) : LawEvidence :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2⟩

instance : Coded LawEvidence := ⟨fun e => code e.fields⟩

theorem lawFields_computable : CodeComputable LawEvidence.fields := ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem law_computable : CodeComputable LawEvidence.law := fst.comp lawFields_computable
theorem lawRule_computable : CodeComputable LawEvidence.rule := (fst.comp snd).comp lawFields_computable
theorem lawKind_computable : CodeComputable LawEvidence.kind := (fst.comp (snd.comp snd)).comp lawFields_computable
theorem lawPre_computable : CodeComputable LawEvidence.pre :=
  (fst.comp (snd.comp (snd.comp snd))).comp lawFields_computable
theorem lawInner_computable : CodeComputable LawEvidence.inner :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp lawFields_computable
theorem lawPost_computable : CodeComputable LawEvidence.post :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))).comp lawFields_computable
theorem lawParameter_computable : CodeComputable LawEvidence.parameter :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))).comp lawFields_computable
theorem lawElement_computable : CodeComputable LawEvidence.element :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))).comp lawFields_computable
theorem lawFree_computable : CodeComputable LawEvidence.free :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))))).comp
    lawFields_computable
theorem lawBound_computable : CodeComputable LawEvidence.bound :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))).comp
    lawFields_computable
theorem lawLines_computable : CodeComputable LawEvidence.lines :=
  (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))).comp
    lawFields_computable

/-- Reading the fields of law evidence. -/
def Decode.lawFields : Decoder LawFields :=
  Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair collType (Decoder.pair patterns
    (Decoder.pair patterns (Decoder.pair patterns (Decoder.pair Decoder.nat (Decoder.pair Decode.typeExpr
      (Decoder.pair Decode.free (Decoder.pair Decode.types
        (Decoder.list (Decoder.pair Decode.typing Decode.typingLabel)))))))))))

/-- Reading law evidence. -/
def Decode.lawEvidence : Decoder LawEvidence :=
  Decoder.via Decode.lawFields LawEvidence.ofFields LawEvidence.fields (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The collection typing a law of a kind needs. -/
def typedBy (terms : List Signature) (e : LawEvidence) (kind : CollType) (elements : List Pattern) : Bool :=
  (terms[e.rule]?).any fun s => collectionTypedCheck terms s kind elements e.parameter e.element e.free e.bound e.lines

/-- A permutation law of a kind. -/
def permLaw (terms : List Signature) (kind : CollType) (source target : Pattern) (e : LawEvidence) : Bool :=
  (closedPair source target).any fun pair =>
    decide (pair.1.1 = kind) && decide (pair.2.1 = kind) && typedBy terms e kind pair.1.2 && permCheck pair.1.2 pair.2.2

/-- Dropping a repeated set member. -/
def dedupLaw (terms : List Signature) (source target : Pattern) (e : LawEvidence) : Bool :=
  (closedPair source target).any fun pair =>
    decide (pair.1.1 = .hashSet) && decide (pair.2.1 = .hashSet) && !pair.2.2.isEmpty &&
      decide (pair.1.2 = pair.2.2.headD (.bvar 0) :: pair.2.2) && typedBy terms e .hashSet pair.1.2

/-- Eliminating a unit. -/
def unitElimShape (s : Signature) (source target : Pattern) (e : LawEvidence) : Option String → Bool
  | none => false
  | some unit => decide (source = s.value e.kind (e.pre ++ .apply unit [] :: e.post)) &&
      decide (target = s.value e.kind (e.pre ++ e.post))

/-- An empty collection as its unit. -/
def emptyUnitShape (s : Signature) (source target : Pattern) (e : LawEvidence) : Option String → Bool
  | none => false
  | some unit => decide (source = s.value e.kind []) && decide (target = .apply unit [])

/-- The source and target an algebra law relates. -/
def algebraShape (s : Signature) (algebra : CollectionAlgebra) (source target : Pattern) (e : LawEvidence) : Bool :=
  if e.law = 3 then
    algebra.flatten && decide (source = s.value e.kind (e.pre ++ s.value e.kind e.inner :: e.post)) &&
      decide (target = s.value e.kind (e.pre ++ e.inner ++ e.post))
  else if e.law = 4 then algebra.flatten && decide (source = s.value e.kind [target])
  else if e.law = 5 then unitElimShape s source target e algebra.unit
  else if e.law = 6 then emptyUnitShape s source target e algebra.unit
  else false

/-- An algebra law: the rule declares an algebra of the kind, the source is sorted at its category, and the law
relates the source and the target. -/
def algebraLaw (terms : List Signature) (source target : Pattern) (e : LawEvidence) : Bool :=
  (terms[e.rule]?).any fun s => (algebraOf terms s e.kind).any fun algebra =>
    sortedCheck terms e.free e.bound e.lines source s.category && algebraShape s algebra source target e

/-- **Checking evidence for a collection law.** -/
def derivedCheck (terms : List Signature) (source target : Pattern) (e : LawEvidence) : Bool :=
  if e.law = 0 then permLaw terms .hashBag source target e
  else if e.law = 1 then permLaw terms .hashSet source target e
  else if e.law = 2 then dedupLaw terms source target e
  else algebraLaw terms source target e

/-! ## Exactly the law instances have evidence -/

section Laws

variable (language : LanguageDef.Source)

theorem typedBy_sound {e : LawEvidence} {kind : CollType} {elements : List Pattern}
    (checked : typedBy (language.terms.map signature) e kind elements = true) :
    ∃ rule ∈ language.terms, CollectionTypedAt language rule kind elements := by
  obtain ⟨s, found, typed⟩ := (Option.any_eq_true _ _).mp checked
  obtain ⟨rule, inside, rfl⟩ := signature_at found
  exact ⟨rule, List.mem_of_getElem? inside, collectionTyped_sound language typed⟩

theorem permLaw_sound {kind : CollType} {source target : Pattern} {e : LawEvidence}
    (checked : permLaw (language.terms.map signature) kind source target e = true) :
    ∃ rule ∈ language.terms, ∃ elements elements', CollectionTypedAt language rule kind elements ∧
      elements.Perm elements' ∧ source = .collection kind elements none ∧ target = .collection kind elements' none := by
  obtain ⟨⟨⟨kind₁, elements⟩, ⟨kind₂, elements'⟩⟩, found, holds⟩ := (Option.any_eq_true _ _).mp checked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
  obtain ⟨⟨⟨rfl, rfl⟩, typed⟩, perm⟩ := holds
  obtain ⟨rule, member, typedAt⟩ := typedBy_sound language typed
  obtain ⟨same, same'⟩ := closedPair_eq_some.mp found
  exact ⟨rule, member, elements, elements', typedAt, (permCheck_iff _ _).mp perm, same, same'⟩

theorem dedupLaw_sound {source target : Pattern} {e : LawEvidence}
    (checked : dedupLaw (language.terms.map signature) source target e = true) :
    ∃ rule ∈ language.terms, ∃ element elements,
      CollectionTypedAt language rule .hashSet (element :: element :: elements) ∧
        source = .collection .hashSet (element :: element :: elements) none ∧
        target = .collection .hashSet (element :: elements) none := by
  obtain ⟨⟨⟨kind₁, members⟩, ⟨kind₂, members'⟩⟩, found, holds⟩ := (Option.any_eq_true _ _).mp checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at holds
  obtain ⟨⟨⟨⟨rfl, rfl⟩, nonempty⟩, shape⟩, typed⟩ := holds
  obtain ⟨same, same'⟩ := closedPair_eq_some.mp found
  obtain ⟨rule, member, typedAt⟩ := typedBy_sound language typed
  cases members' with
  | nil => exact absurd rfl nonempty
  | cons element elements =>
      simp only [List.headD_cons] at shape
      subst shape
      exact ⟨rule, member, element, elements, typedAt, same, same'⟩

theorem algebraLaw_sound {source target : Pattern} {e : LawEvidence}
    (checked : algebraLaw (language.terms.map signature) source target e = true) :
    DerivedInstance language source target := by
  obtain ⟨s, found, rest⟩ := (Option.any_eq_true _ _).mp checked
  obtain ⟨rule, inside, rfl⟩ := signature_at found
  have member := List.mem_of_getElem? inside
  obtain ⟨algebra, declaredAt, holds⟩ := (Option.any_eq_true _ _).mp rest
  have declared := (algebraOf_iff language member e.kind algebra).mp declaredAt
  rw [Bool.and_eq_true] at holds
  obtain ⟨sortedChecked, shape⟩ := holds
  have sorted : SortedAt language source rule.category :=
    (sortedAt_iff language source rule.category).mpr ⟨e.free, e.bound, e.lines, sortedChecked⟩
  unfold algebraShape at shape
  split_ifs at shape with law3 law4 law5 law6
  · simp only [Bool.and_eq_true, decide_eq_true_eq, value_signature] at shape
    obtain ⟨⟨enabled, rfl⟩, rfl⟩ := shape
    exact .flatten declared enabled sorted
  · simp only [Bool.and_eq_true, decide_eq_true_eq, value_signature] at shape
    obtain ⟨enabled, rfl⟩ := shape
    exact .singleton declared enabled sorted
  · cases unit : algebra.unit with
    | none => simp [unit, unitElimShape] at shape
    | some name =>
        simp only [unit, unitElimShape, Bool.and_eq_true, decide_eq_true_eq, value_signature] at shape
        obtain ⟨rfl, rfl⟩ := shape
        exact .unitElim declared unit sorted
  · cases unit : algebra.unit with
    | none => simp [unit, emptyUnitShape] at shape
    | some name =>
        simp only [unit, emptyUnitShape, Bool.and_eq_true, decide_eq_true_eq, value_signature] at shape
        obtain ⟨rfl, rfl⟩ := shape
        exact .emptyUnit declared unit sorted

/-- **Checked evidence is a law instance.** -/
theorem derived_sound {source target : Pattern} {e : LawEvidence}
    (checked : derivedCheck (language.terms.map signature) source target e = true) :
    DerivedInstance language source target := by
  unfold derivedCheck at checked
  split_ifs at checked with law0 law1 law2
  · obtain ⟨rule, member, elements, elements', typed, perm, rfl, rfl⟩ := permLaw_sound language checked
    exact .bagPerm member typed perm
  · obtain ⟨rule, member, elements, elements', typed, perm, rfl, rfl⟩ := permLaw_sound language checked
    exact .setPerm member typed perm
  · obtain ⟨rule, member, element, elements, typed, rfl, rfl⟩ := dedupLaw_sound language checked
    exact .setDedup member typed
  · exact algebraLaw_sound language checked

theorem algebra_evidence {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra} {source : Pattern}
    (declared : AlgebraRule language rule kind algebra) (sorted : SortedAt language source rule.category) :
    ∃ (index : ℕ) (free : List (String × TypeExpr)) (bound : List TypeExpr) (lines : List (Typing × TypingLabel)),
      (language.terms.map signature)[index]? = some (signature rule) ∧
      algebraOf (language.terms.map signature) (signature rule) kind = some algebra ∧
      sortedCheck (language.terms.map signature) free bound lines source rule.category = true := by
  obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp declared.authored
  obtain ⟨free, bound, lines, checked⟩ := (sortedAt_iff language source rule.category).mp sorted
  exact ⟨index, free, bound, lines, signature_index found,
    (algebraOf_iff language declared.authored kind algebra).mpr declared, checked⟩

/-- **Every law instance has evidence.** -/
theorem derived_complete {source target : Pattern} (derived : DerivedInstance language source target) :
    ∃ e, derivedCheck (language.terms.map signature) source target e = true := by
  cases derived with
  | @bagPerm rule elements elements' member typed perm =>
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨parameter, element, free, bound, lines, checked⟩ := collectionTyped_complete language typed
      refine ⟨⟨0, index, .hashBag, [], [], [], parameter, element, free, bound, lines⟩, ?_⟩
      simp [derivedCheck, permLaw, closedPair, closedCollection, typedBy, signature_index found, checked,
        (permCheck_iff _ _).mpr perm]
  | @setPerm rule elements elements' member typed perm =>
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨parameter, element, free, bound, lines, checked⟩ := collectionTyped_complete language typed
      refine ⟨⟨1, index, .hashSet, [], [], [], parameter, element, free, bound, lines⟩, ?_⟩
      simp [derivedCheck, permLaw, closedPair, closedCollection, typedBy, signature_index found, checked,
        (permCheck_iff _ _).mpr perm]
  | @setDedup rule element elements member typed =>
      obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨parameter, elementType, free, bound, lines, checked⟩ := collectionTyped_complete language typed
      refine ⟨⟨2, index, .hashSet, [], [], [], parameter, elementType, free, bound, lines⟩, ?_⟩
      simp [derivedCheck, dedupLaw, closedPair, closedCollection, typedBy, signature_index found, checked]
  | @flatten rule kind algebra pre inner post declared enabled sorted =>
      obtain ⟨index, free, bound, lines, found, algebraFound, checked⟩ := algebra_evidence language declared sorted
      refine ⟨⟨3, index, kind, pre, inner, post, 0, .base "", free, bound, lines⟩, ?_⟩
      simp [derivedCheck, algebraLaw, found, algebraFound, checked, algebraShape, enabled, value_signature]
  | @singleton rule kind algebra element declared enabled sorted =>
      obtain ⟨index, free, bound, lines, found, algebraFound, checked⟩ := algebra_evidence language declared sorted
      refine ⟨⟨4, index, kind, [], [], [], 0, .base "", free, bound, lines⟩, ?_⟩
      simp [derivedCheck, algebraLaw, found, algebraFound, checked, algebraShape, enabled, value_signature]
  | @unitElim rule kind algebra unit pre post declared named sorted =>
      obtain ⟨index, free, bound, lines, found, algebraFound, checked⟩ := algebra_evidence language declared sorted
      refine ⟨⟨5, index, kind, pre, [], post, 0, .base "", free, bound, lines⟩, ?_⟩
      simp [derivedCheck, algebraLaw, found, algebraFound, checked, algebraShape, named, unitElimShape,
        value_signature]
  | @emptyUnit rule kind algebra unit declared named sorted =>
      obtain ⟨index, free, bound, lines, found, algebraFound, checked⟩ := algebra_evidence language declared sorted
      refine ⟨⟨6, index, kind, [], [], [], 0, .base "", free, bound, lines⟩, ?_⟩
      simp [derivedCheck, algebraLaw, found, algebraFound, checked, algebraShape, named, emptyUnitShape,
        value_signature]

/-- **Exactly the law instances have evidence.** -/
theorem derived_iff (source target : Pattern) :
    DerivedInstance language source target ↔ ∃ e, derivedCheck (language.terms.map signature) source target e = true :=
  ⟨derived_complete language, fun ⟨_, checked⟩ => derived_sound language checked⟩

end Laws

/-- A language without grammar rules has no collection laws: no evidence names a rule. -/
theorem derived_examples (source target : Pattern) (e : LawEvidence) :
    derivedCheck [] source target e = false := by
  unfold derivedCheck permLaw dedupLaw algebraLaw typedBy
  rcases closedPair source target with _ | found <;> split_ifs <;> simp

/-! ## Checking is computable -/

theorem collectionTypedCheck_computable :
    CodeComputable fun x : (List Signature × Signature × CollType × List Pattern) × LawEvidence =>
      collectionTypedCheck x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.parameter x.2.element x.2.free x.2.bound
        x.2.lines := by
  let Input := (List Signature × Signature × CollType × List Pattern) × LawEvidence
  have terms : CodeComputable fun q : Input × TermParam => q.1.1.1 := fst.comp (fst.comp fst)
  have kind : CodeComputable fun q : Input × TermParam => q.1.1.2.2.1 := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have elements : CodeComputable fun q : Input × TermParam => q.1.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp (fst.comp fst)))
  have element : CodeComputable fun q : Input × TermParam => q.1.2.element := lawElement_computable.comp (snd.comp fst)
  have free : CodeComputable fun q : Input × TermParam => q.1.2.free := lawFree_computable.comp (snd.comp fst)
  have bound : CodeComputable fun q : Input × TermParam => q.1.2.bound := lawBound_computable.comp (snd.comp fst)
  have lines : CodeComputable fun q : Input × TermParam => q.1.2.lines := lawLines_computable.comp (snd.comp fst)
  exact option_any (option := fun x : Input => x.1.2.1.params[x.2.parameter]?)
    (test := fun x p => certifies (typingRules x.1.1) x.2.lines (.occurs x.1.2.2.1 x.2.element p.typeExpr) &&
      certifies (typingRules x.1.1) x.2.lines
        (.term x.2.free x.2.bound (.collection x.1.2.2.1 x.1.2.2.2 none) (.collection x.1.2.2.1 x.2.element)))
    (getElem?_computable (signature_params.comp (fst.comp (snd.comp fst))) (lawParameter_computable.comp snd))
    (CodeComputable.and
      (typingCertifies.comp (pair terms (pair lines
        (typingOccurs_computable.comp (pair kind (pair element (paramType_computable.comp snd)))))))
      (typingCertifies.comp (pair terms (pair lines (typingTerm_computable.comp (pair free (pair bound
        (pair (CodeComputable'.collection kind elements (const none))
          (Decode.collectionType_computable.comp (pair kind element))))))))))

theorem typedBy_computable :
    CodeComputable fun x : List Signature × LawEvidence × CollType × List Pattern => typedBy x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  option_any (option := fun x : List Signature × LawEvidence × CollType × List Pattern => x.1[x.2.1.rule]?)
    (test := fun x s => collectionTypedCheck x.1 s x.2.2.1 x.2.2.2 x.2.1.parameter x.2.1.element x.2.1.free
      x.2.1.bound x.2.1.lines)
    (getElem?_computable fst (lawRule_computable.comp (fst.comp snd)))
    (collectionTypedCheck_computable.comp (pair (pair (fst.comp fst) (pair snd (pair (fst.comp (snd.comp (snd.comp fst)))
      (snd.comp (snd.comp (snd.comp fst)))))) (fst.comp (snd.comp fst))))

/-- What a permutation law reads. -/
abbrev PermInput := (List Signature × CollType) × Pattern × Pattern × LawEvidence

theorem permLaw_computable : CodeComputable fun x : PermInput => permLaw x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := by
  let Pair := (CollType × List Pattern) × (CollType × List Pattern)
  have kind : CodeComputable fun q : PermInput × Pair => q.1.1.2 := snd.comp (fst.comp fst)
  exact option_any (option := fun x : PermInput => closedPair x.2.1 x.2.2.1)
    (test := fun x pair => decide (pair.1.1 = x.1.2) && decide (pair.2.1 = x.1.2) &&
      typedBy x.1.1 x.2.2.2 x.1.2 pair.1.2 && permCheck pair.1.2 pair.2.2)
    (closedPair_computable.comp (pair (fst.comp snd) (fst.comp (snd.comp snd))))
    (CodeComputable.and (CodeComputable.and (CodeComputable.and
      (collTypeDecEq.comp (pair (fst.comp (fst.comp snd)) kind))
      (collTypeDecEq.comp (pair (fst.comp (snd.comp snd)) kind)))
      (typedBy_computable.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp (snd.comp (snd.comp fst)))
        (pair kind (snd.comp (fst.comp snd)))))))
      (permCheck_computable.comp (pair (snd.comp (fst.comp snd)) (snd.comp (snd.comp snd)))))

/-- What the other laws read. -/
abbrev LawInput := List Signature × Pattern × Pattern × LawEvidence

theorem dedupLaw_computable : CodeComputable fun x : LawInput => dedupLaw x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  let Pair := (CollType × List Pattern) × (CollType × List Pattern)
  have members' : CodeComputable fun q : LawInput × Pair => q.2.2.2 := snd.comp (snd.comp snd)
  exact option_any (option := fun x : LawInput => closedPair x.2.1 x.2.2.1)
    (test := fun x pair => decide (pair.1.1 = .hashSet) && decide (pair.2.1 = .hashSet) && !pair.2.2.isEmpty &&
      decide (pair.1.2 = pair.2.2.headD (.bvar 0) :: pair.2.2) && typedBy x.1 x.2.2.2 .hashSet pair.1.2)
    (closedPair_computable.comp (pair (fst.comp snd) (fst.comp (snd.comp snd))))
    (CodeComputable.and (CodeComputable.and (CodeComputable.and (CodeComputable.and
      (collTypeDecEq.comp (pair (fst.comp (fst.comp snd)) (const .hashSet)))
      (collTypeDecEq.comp (pair (fst.comp (snd.comp snd)) (const .hashSet))))
      (CodeComputable.not (isEmpty_computable'.comp members')))
      (patternListDecEq.comp (pair (snd.comp (fst.comp snd))
        (list_cons ((list_getD (.bvar 0) members' (const 0)).of_eq fun q => by
          rcases q with ⟨_, _, _, members⟩
          cases members <;> rfl) members'))))
      (typedBy_computable.comp (pair (fst.comp fst) (pair (snd.comp (snd.comp (snd.comp fst)))
        (pair (const .hashSet) (snd.comp (fst.comp snd)))))))

theorem unitElimShape_computable : CodeComputable fun x : (Signature × Pattern × Pattern × LawEvidence) ×
    Option String => unitElimShape x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  let Input := Signature × Pattern × Pattern × LawEvidence
  have s : CodeComputable fun q : (Input × Option String) × String => q.1.1.1 := fst.comp (fst.comp fst)
  have e : CodeComputable fun q : (Input × Option String) × String => q.1.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp (fst.comp fst)))
  have kind := lawKind_computable.comp e
  exact (EngineCoded.optionString_casesOn (option := fun x : Input × Option String => x.2) (onNone := fun _ => false)
    (onSome := fun x unit => decide (x.1.2.1 = x.1.1.value x.1.2.2.2.kind
      (x.1.2.2.2.pre ++ .apply unit [] :: x.1.2.2.2.post)) &&
        decide (x.1.2.2.1 = x.1.1.value x.1.2.2.2.kind (x.1.2.2.2.pre ++ x.1.2.2.2.post)))
    snd (const false)
    (CodeComputable.and
      (patternEq.comp (pair (fst.comp (snd.comp (fst.comp fst))) (value_computable.comp (pair s (pair kind
        (list_append (lawPre_computable.comp e) (list_cons (CodeComputable'.apply snd list_nil)
          (lawPost_computable.comp e))))))))
      (patternEq.comp (pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) (value_computable.comp (pair s (pair kind
        (list_append (lawPre_computable.comp e) (lawPost_computable.comp e))))))))).of_eq fun x => by
    rcases x with ⟨input, unit⟩
    cases unit <;> rfl

theorem emptyUnitShape_computable : CodeComputable fun x : (Signature × Pattern × Pattern × LawEvidence) ×
    Option String => emptyUnitShape x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  let Input := Signature × Pattern × Pattern × LawEvidence
  have e : CodeComputable fun q : (Input × Option String) × String => q.1.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp (fst.comp fst)))
  exact (EngineCoded.optionString_casesOn (option := fun x : Input × Option String => x.2) (onNone := fun _ => false)
    (onSome := fun x unit => decide (x.1.2.1 = x.1.1.value x.1.2.2.2.kind []) &&
      decide (x.1.2.2.1 = .apply unit []))
    snd (const false)
    (CodeComputable.and
      (patternEq.comp (pair (fst.comp (snd.comp (fst.comp fst)))
        (value_computable.comp (pair (fst.comp (fst.comp fst)) (pair (lawKind_computable.comp e) list_nil)))))
      (patternEq.comp (pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) (CodeComputable'.apply snd list_nil))))).of_eq
    fun x => by
    rcases x with ⟨input, unit⟩
    cases unit <;> rfl

theorem algebraShape_computable : CodeComputable fun x : (Signature × CollectionAlgebra) × Pattern × Pattern ×
    LawEvidence => algebraShape x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := by
  let Input := (Signature × CollectionAlgebra) × Pattern × Pattern × LawEvidence
  have s : CodeComputable fun x : Input => x.1.1 := fst.comp fst
  have algebra : CodeComputable fun x : Input => x.1.2 := snd.comp fst
  have source : CodeComputable fun x : Input => x.2.1 := fst.comp snd
  have target : CodeComputable fun x : Input => x.2.2.1 := fst.comp (snd.comp snd)
  have e : CodeComputable fun x : Input => x.2.2.2 := snd.comp (snd.comp snd)
  have kind := lawKind_computable.comp e
  have pre := lawPre_computable.comp e
  have inner := lawInner_computable.comp e
  have post := lawPost_computable.comp e
  have law := law_computable.comp e
  have shapeInput : CodeComputable fun x : Input => (x.1.1, x.2.1, x.2.2.1, x.2.2.2) :=
    pair s (pair source (pair target e))
  exact (CodeComputable.ite (nat_eq law (const 3))
    (CodeComputable.and (CodeComputable.and (algebra_flatten.comp algebra)
      (patternEq.comp (pair source (value_computable.comp (pair s (pair kind (list_append pre
        (list_cons (value_computable.comp (pair s (pair kind inner))) post))))))))
      (patternEq.comp (pair target (value_computable.comp (pair s (pair kind (list_append (list_append pre inner)
        post)))))))
    (CodeComputable.ite (nat_eq law (const 4))
      (CodeComputable.and (algebra_flatten.comp algebra)
        (patternEq.comp (pair source (value_computable.comp (pair s (pair kind (list_cons target list_nil)))))))
      (CodeComputable.ite (nat_eq law (const 5))
        (unitElimShape_computable.comp (pair shapeInput (algebra_unit.comp algebra)))
        (CodeComputable.ite (nat_eq law (const 6))
          (emptyUnitShape_computable.comp (pair shapeInput (algebra_unit.comp algebra)))
          (const false))))).of_eq fun x => by
    simp only [algebraShape, decide_eq_true_eq]

theorem algebraLaw_computable : CodeComputable fun x : LawInput => algebraLaw x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have e : CodeComputable fun x : LawInput => x.2.2.2 := snd.comp (snd.comp snd)
  exact option_any (option := fun x : LawInput => x.1[x.2.2.2.rule]?)
    (test := fun x s => (algebraOf x.1 s x.2.2.2.kind).any fun algebra =>
      sortedCheck x.1 x.2.2.2.free x.2.2.2.bound x.2.2.2.lines x.2.1 s.category &&
        algebraShape s algebra x.2.1 x.2.2.1 x.2.2.2)
    (getElem?_computable fst (lawRule_computable.comp e))
    (option_any (option := fun y : LawInput × Signature => algebraOf y.1.1 y.2 y.1.2.2.2.kind)
      (test := fun y algebra => sortedCheck y.1.1 y.1.2.2.2.free y.1.2.2.2.bound y.1.2.2.2.lines y.1.2.1 y.2.category &&
        algebraShape y.2 algebra y.1.2.1 y.1.2.2.1 y.1.2.2.2)
      (algebraOf_computable.comp (pair (fst.comp fst) (pair snd (lawKind_computable.comp (e.comp fst)))))
      (CodeComputable.and
        (typingCertifies.comp (pair (fst.comp (fst.comp fst)) (pair (lawLines_computable.comp (e.comp (fst.comp fst)))
          (typingTerm_computable.comp (pair (lawFree_computable.comp (e.comp (fst.comp fst)))
            (pair (lawBound_computable.comp (e.comp (fst.comp fst)))
              (pair (fst.comp (snd.comp (fst.comp fst)))
                (Decode.base_computable.comp (signature_category.comp (snd.comp fst))))))))))
        (algebraShape_computable.comp (pair (pair (snd.comp fst) snd) (pair (fst.comp (snd.comp (fst.comp fst)))
          (pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) (e.comp (fst.comp fst))))))))

/-- **Checking collection-law evidence is computable on codes**, uniformly in signature lists. -/
theorem derivedCheck_computable : CodeComputable fun x : LawInput => derivedCheck x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have law := law_computable.comp (snd.comp (snd.comp (snd : CodeComputable fun x : LawInput => x.2)))
  exact (CodeComputable.ite (nat_eq law (const 0))
    (permLaw_computable.comp (pair (pair fst (const .hashBag)) snd))
    (CodeComputable.ite (nat_eq law (const 1))
      (permLaw_computable.comp (pair (pair fst (const .hashSet)) snd))
      (CodeComputable.ite (nat_eq law (const 2)) dedupLaw_computable algebraLaw_computable))).of_eq fun x => by
    simp only [derivedCheck, decide_eq_true_eq]

#print axioms derived_iff
#print axioms derivedCheck_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
