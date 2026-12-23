module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Collections

/-!
# Captured assignments with alignment evidence, on codes

A declared equation reads its source by simultaneous matching at contextual occurrences
(`ContextualMatching.solutions`): a structural alignment of the left side with the source lists one observation per
occurrence, and the observations are solved together (`ContextualMatching.solve`). An alignment branches only where
an unordered collection selects which of its elements is aligned next. So an alignment has positive evidence: a
derivation in a rule system whose labels say where a list of observations splits and which element is selected
(`alignRules`). Exactly the alignments have such evidence (`aligned_iff`), and checking it is computable on codes
uniformly in the rule and its binding declaration (`alignRules_computable`). Solving observations is computable on
codes (`solve_computable`), so a captured assignment has evidence that is checked computably (`captured_iff`,
`capturedCheck_computable`). The data a declared equation passes to its conditions are computable on codes as well
(`bodies_computable`, `extendBodies_computable`, `guardFrame_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments? instantiateValue? recoverValue? variableSpine?
  ContextualValue)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment lookup assign assignWith bodies assignBody?
  extendBodies?)
open Mettapedia.OSLF.MeTTaIL.ContextualMatching (Site here Test both align ordered unordered invertible check
  solve solutions)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Frame Address)
open CodeComputable

private theorem tagOf {track : ℕ → ℕ} (computable : Computable track) :
    Computable fun n => (track n).unpair.1 :=
  Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp computable)

private theorem fieldsOf {track : ℕ → ℕ} (computable : Computable track) :
    Computable fun n => Nat.pair n (track n).unpair.2 :=
  Primrec₂.natPair.to_comp.comp Computable.id (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp computable))

/-! ## Observations -/

instance : Coded Site := ⟨fun site => code (site.name, site.depth, site.domains, site.args)⟩

theorem site_fields : CodeComputable fun site : Site => (site.name, site.depth, site.domains, site.args) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem site_mk : CodeComputable fun x : String × ℕ × Option (List TypeExpr) × Option (List Pattern) =>
    (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Site) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem site_name : CodeComputable Site.name := fst.comp site_fields
theorem site_depth : CodeComputable Site.depth := (fst.comp snd).comp site_fields
theorem site_domains : CodeComputable Site.domains := (fst.comp (snd.comp snd)).comp site_fields
theorem site_args : CodeComputable Site.args := (snd.comp (snd.comp snd)).comp site_fields

/-- Reading the sites of occurrences. -/
def Decode.contextualSite : Decoder Site :=
  Decoder.via (Decoder.pair string (Decoder.pair Decoder.nat (Decoder.pair (Decoder.option Decode.types)
      (Decoder.option patterns))))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun site => (site.name, site.depth, site.domains, site.args))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

instance : DecidableEq Site := fun left right =>
  decidable_of_iff (code left = code right)
    ⟨fun same => Decode.contextualSite.injective same, fun same => same ▸ rfl⟩

/-- Reading lists of observations. -/
def Decode.tests : Decoder (List Test) := Decoder.list (Decoder.pair Decode.contextualSite pattern)

theorem testsDecEq : CodeComputable₂ fun left right : List Test => decide (left = right) :=
  beq_of_injective Decode.tests.injective

theorem contextual_dependencies : CodeComputable ContextualValue.dependencies := fst.comp contextual_fields
theorem contextual_ambient : CodeComputable ContextualValue.ambient := (fst.comp snd).comp contextual_fields
theorem contextual_body : CodeComputable ContextualValue.body := (snd.comp snd).comp contextual_fields

/-- Reading contextual values. -/
def Decode.contextualValue : Decoder ContextualValue :=
  Decoder.via (Decoder.pair Decode.types (Decoder.pair Decoder.nat pattern)) (fun x => ⟨x.1, x.2.1, x.2.2⟩)
    (fun value => (value.dependencies, value.ambient, value.body)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Reading assignments. -/
def Decode.assignment : Decoder Assignment := Decoder.list (Decoder.pair string Decode.contextualValue)

/-- What the reader at the left side of a rule reads: the rule, its binding declaration, the name, the child address
and the depth. -/
abbrev HereInput := RewriteRule × RuleBindingSpec × String × List ℕ × ℕ

theorem here_computable :
    CodeComputable fun x : HereInput => here x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (site_mk.comp (pair (fst.comp (snd.comp snd)) (pair (snd.comp (snd.comp (snd.comp snd)))
    (pair (dependencies_computable.comp (pair (fst.comp snd) (fst.comp (snd.comp snd))))
      (arguments_computable.comp (pair fst (pair (fst.comp snd) (pair (fst.comp (snd.comp snd))
        (pair (const RulePatternSite.left) (fst.comp (snd.comp (snd.comp snd)))))))))))).of_eq fun _ => rfl

/-! ## Alignments -/

section Membership

variable (read : String → List ℕ → ℕ → Site) (path : List ℕ) (depth : ℕ) (tests : List Test)

theorem mem_both {left right : List (List Test)} :
    tests ∈ both left right ↔ ∃ first ∈ left, ∃ second ∈ right, tests = first ++ second := by
  simp only [both, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨first, inFirst, second, inSecond, rfl⟩
    exact ⟨first, inFirst, second, inSecond, rfl⟩
  · rintro ⟨first, inFirst, second, inSecond, rfl⟩
    exact ⟨first, inFirst, second, inSecond, rfl⟩

theorem mem_align_fvar (name : String) (subject : Pattern) :
    tests ∈ align read path depth (.fvar name) subject ↔ tests = [(read name path depth, subject)] := by
  simp [align]

theorem mem_align_bvar (index : ℕ) (subject : Pattern) :
    tests ∈ align read path depth (.bvar index) subject ↔ subject = .bvar index ∧ tests = [] := by
  cases subject with
  | bvar other =>
    by_cases same : index = other
    · subst other
      simp [align]
    · have differ : other ≠ index := fun h => same h.symm
      simp [align, same, differ]
  | _ => simp [align]

theorem mem_align_apply (label : String) (patterns : List Pattern) (subject : Pattern) :
    tests ∈ align read path depth (.apply label patterns) subject ↔
      ∃ subjects, subject = .apply label subjects ∧ tests ∈ ordered read path depth 0 patterns subjects := by
  cases subject with
  | apply other subjects =>
    by_cases same : label = other
    · subst other
      simp [align]
    · have differ : other ≠ label := fun h => same h.symm
      simp [align, same, differ]
  | _ => simp [align]

theorem mem_align_lambda (binder : Option String) (body subject : Pattern) :
    tests ∈ align read path depth (.lambda binder body) subject ↔
      ∃ other inner, subject = .lambda other inner ∧ tests ∈ align read (path ++ [0]) (depth + 1) body inner := by
  cases subject with
  | lambda other inner =>
    simp only [align]
    constructor
    · intro member
      exact ⟨other, inner, rfl, member⟩
    · rintro ⟨_, _, same, member⟩
      cases same
      exact member
  | _ => simp [align]

theorem mem_align_multiLambda (arity : ℕ) (binders : List String) (body subject : Pattern) :
    tests ∈ align read path depth (.multiLambda arity binders body) subject ↔
      ∃ others inner, subject = .multiLambda arity others inner ∧
        tests ∈ align read (path ++ [0]) (depth + arity) body inner := by
  cases subject with
  | multiLambda other others inner =>
    by_cases same : arity = other
    · subst other
      simp only [align, beq_self_eq_true, ↓reduceIte]
      constructor
      · intro member
        exact ⟨others, inner, rfl, member⟩
      · rintro ⟨_, _, same, member⟩
        cases same
        exact member
    · have differ : other ≠ arity := fun h => same h.symm
      simp [align, same, differ]
  | _ => simp [align]

theorem mem_align_subst (body replacement subject : Pattern) :
    tests ∈ align read path depth (.subst body replacement) subject ↔
      ∃ inner other, subject = .subst inner other ∧
        ∃ first ∈ align read (path ++ [0]) (depth + 1) body inner,
          ∃ second ∈ align read (path ++ [1]) depth replacement other, tests = first ++ second := by
  cases subject with
  | subst inner other =>
    simp only [align, mem_both]
    constructor
    · intro member
      exact ⟨inner, other, rfl, member⟩
    · rintro ⟨_, _, same, member⟩
      cases same
      exact member
  | _ => simp [align]

/-- How an alignment of a collection pattern continues, once the subject is a closed collection of the same kind. -/
def CollectionAligned (kind : CollType) (patterns : List Pattern) (rest : Option String) (subjects : List Pattern) :
    Prop :=
  if kind = .vec then
    match rest with
    | none => tests ∈ ordered read path depth 0 patterns subjects
    | some name => ∃ first ∈ ordered read path depth 0 patterns (subjects.take patterns.length),
        tests = first ++ [(read name (path ++ [patterns.length]) depth,
          .collection kind (subjects.drop patterns.length) none)]
  else tests ∈ unordered read path depth 0 patterns rest kind subjects

theorem mem_align_collection (kind : CollType) (patterns : List Pattern) (rest : Option String) (subject : Pattern) :
    tests ∈ align read path depth (.collection kind patterns rest) subject ↔
      ∃ subjects, subject = .collection kind subjects none ∧
        CollectionAligned read path depth tests kind patterns rest subjects := by
  cases subject with
  | collection other subjects tail =>
    simp only [align]
    by_cases fits : kind = other ∧ tail = none
    · obtain ⟨same, rfl⟩ := fits
      subst other
      rw [ite_eq_left (show (kind == kind && (none : Option String).isNone) = true by simp)]
      constructor
      · intro member
        refine ⟨subjects, rfl, ?_⟩
        unfold CollectionAligned
        by_cases vector : kind = .vec
        · subst vector
          rw [ite_eq_left (show (CollType.vec == CollType.vec) = true from rfl)] at member
          rw [ite_eq_left rfl]
          cases rest with
          | none => exact member
          | some name =>
            obtain ⟨first, inFirst, second, inSecond, rfl⟩ := (mem_both _).mp member
            dsimp only
            exact ⟨first, inFirst, by rw [List.mem_singleton.mp inSecond]⟩
        · rw [ite_eq_right (show ¬ (kind == CollType.vec) = true by simpa using vector)] at member
          rw [ite_eq_right vector]
          exact member
      · rintro ⟨_, same, aligned⟩
        cases same
        unfold CollectionAligned at aligned
        by_cases vector : kind = .vec
        · subst vector
          rw [ite_eq_left rfl] at aligned
          rw [ite_eq_left (show (CollType.vec == CollType.vec) = true from rfl)]
          cases rest with
          | none => exact aligned
          | some name =>
            obtain ⟨first, inFirst, rfl⟩ := aligned
            exact (mem_both _).mpr ⟨first, inFirst, _, List.mem_singleton_self _, rfl⟩
        · rw [ite_eq_right vector] at aligned
          rw [ite_eq_right (show ¬ (kind == CollType.vec) = true by simpa using vector)]
          exact aligned
    · rw [ite_eq_right (show ¬ (kind == other && tail.isNone) = true by simpa using fits)]
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro _ same
      cases same
      exact absurd ⟨rfl, rfl⟩ fits
  | _ => simp [align]

theorem mem_ordered_nil (index : ℕ) (subjects : List Pattern) :
    tests ∈ ordered read path depth index [] subjects ↔ subjects = [] ∧ tests = [] := by
  cases subjects <;> simp [ordered]

theorem mem_ordered_cons (index : ℕ) (pattern : Pattern) (patterns subjects : List Pattern) :
    tests ∈ ordered read path depth index (pattern :: patterns) subjects ↔
      ∃ subject others, subjects = subject :: others ∧
        ∃ first ∈ align read (path ++ [index]) depth pattern subject,
          ∃ second ∈ ordered read path depth (index + 1) patterns others, tests = first ++ second := by
  cases subjects with
  | nil => simp [ordered]
  | cons subject others =>
    simp only [ordered, mem_both]
    constructor
    · intro member
      exact ⟨subject, others, rfl, member⟩
    · rintro ⟨_, _, same, member⟩
      cases same
      exact member

theorem mem_unordered_none (index : ℕ) (kind : CollType) (subjects : List Pattern) :
    tests ∈ unordered read path depth index [] none kind subjects ↔ subjects = [] ∧ tests = [] := by
  cases subjects <;> simp [unordered]

theorem mem_unordered_some (index : ℕ) (name : String) (kind : CollType) (subjects : List Pattern) :
    tests ∈ unordered read path depth index [] (some name) kind subjects ↔
      tests = [(read name (path ++ [index]) depth, .collection kind subjects none)] := by
  simp [unordered]

theorem mem_unordered_cons (index : ℕ) (pattern : Pattern) (patterns : List Pattern) (rest : Option String)
    (kind : CollType) (subjects : List Pattern) :
    tests ∈ unordered read path depth index (pattern :: patterns) rest kind subjects ↔
      ∃ choice < subjects.length,
        ∃ first ∈ align read (path ++ [index]) depth pattern (subjects.getD choice (.bvar 0)),
          ∃ second ∈ unordered read path depth (index + 1) patterns rest kind (subjects.eraseIdx choice),
            tests = first ++ second := by
  rw [unordered, List.mem_flatMap]
  constructor
  · rintro ⟨⟨subject, choice⟩, member, inside⟩
    have found : subjects[choice]? = some subject := List.mem_zipIdx_iff_getElem?.mp member
    obtain ⟨below, _⟩ := List.getElem?_eq_some_iff.mp found
    have same : subjects.getD choice (.bvar 0) = subject := by
      rw [List.getD_eq_getElem?_getD, found]
      rfl
    obtain ⟨first, inFirst, second, inSecond, rfl⟩ := (mem_both _).mp inside
    exact ⟨choice, below, first, by rw [same]; exact inFirst, second, inSecond, rfl⟩
  · rintro ⟨choice, below, first, inFirst, second, inSecond, rfl⟩
    refine ⟨(subjects.getD choice (.bvar 0), choice), List.mem_zipIdx_iff_getElem?.mpr ?_,
      (mem_both _).mpr ⟨first, inFirst, second, inSecond, rfl⟩⟩
    show subjects[choice]? = some (subjects.getD choice (.bvar 0))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below]
    rfl

end Membership

/-! ## Views of a subject -/

def bvarView : Pattern → Option ℕ
  | .bvar index => some index
  | _ => none

def applyView : Pattern → Option (String × List Pattern)
  | .apply label arguments => some (label, arguments)
  | _ => none

def lambdaView : Pattern → Option Pattern
  | .lambda _ body => some body
  | _ => none

def multiView : Pattern → Option (ℕ × Pattern)
  | .multiLambda arity _ body => some (arity, body)
  | _ => none

def substView : Pattern → Option (Pattern × Pattern)
  | .subst body replacement => some (body, replacement)
  | _ => none

def collectionView : Pattern → Option (CollType × List Pattern × Option String)
  | .collection kind elements rest => some (kind, elements, rest)
  | _ => none

theorem bvarView_computable : CodeComputable bvarView :=
  (casesOn (pattern := fun p : Pattern => p) (onBVar := fun _ index => some index) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none) (onMultiLambda := fun _ _ _ _ => none)
    (onSubst := fun _ _ _ => none) (onCollection := fun _ _ _ _ => none)
    CodeComputable.id (option_some snd) (const none) (const none) (const none) (const none) (const none)
    (const none)).of_eq fun p => by cases p <;> rfl

theorem applyView_computable : CodeComputable applyView :=
  (casesOn (pattern := fun p : Pattern => p) (onBVar := fun _ _ => none) (onFVar := fun _ _ => none)
    (onApply := fun _ label arguments => some (label, arguments)) (onLambda := fun _ _ _ => none)
    (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none) (onCollection := fun _ _ _ _ => none)
    CodeComputable.id (const none) (const none) (option_some (pair (fst.comp snd) (snd.comp snd))) (const none)
    (const none) (const none) (const none)).of_eq fun p => by cases p <;> rfl

theorem lambdaView_computable : CodeComputable lambdaView :=
  (casesOn (pattern := fun p : Pattern => p) (onBVar := fun _ _ => none) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none) (onLambda := fun _ _ body => some body)
    (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none) (onCollection := fun _ _ _ _ => none)
    CodeComputable.id (const none) (const none) (const none) (option_some (snd.comp snd))
    (const none) (const none) (const none)).of_eq fun p => by cases p <;> rfl

theorem multiView_computable : CodeComputable multiView :=
  (casesOn (pattern := fun p : Pattern => p) (onBVar := fun _ _ => none) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none)
    (onMultiLambda := fun _ arity _ body => some (arity, body)) (onSubst := fun _ _ _ => none)
    (onCollection := fun _ _ _ _ => none)
    CodeComputable.id (const none) (const none) (const none) (const none)
    (option_some (pair (fst.comp snd) (snd.comp (snd.comp snd)))) (const none) (const none)).of_eq
    fun p => by cases p <;> rfl

theorem substView_computable : CodeComputable substView :=
  (casesOn (pattern := fun p : Pattern => p) (onBVar := fun _ _ => none) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none)
    (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ body replacement => some (body, replacement))
    (onCollection := fun _ _ _ _ => none)
    CodeComputable.id (const none) (const none) (const none) (const none) (const none)
    (option_some (pair (fst.comp snd) (snd.comp snd))) (const none)).of_eq fun p => by cases p <;> rfl

theorem collectionView_computable : CodeComputable collectionView :=
  (casesOn (pattern := fun p : Pattern => p) (onBVar := fun _ _ => none) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none)
    (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none)
    (onCollection := fun _ kind elements rest => some (kind, elements, rest))
    CodeComputable.id (const none) (const none) (const none) (const none) (const none) (const none)
    (option_some (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))))).of_eq
    fun p => by cases p <;> rfl

/-! ## Alignment evidence -/

/-- **Claims about alignments** at the reader of the left side of a rule with a binding declaration: a list of
observations aligns a pattern with a subject, two lists of patterns position by position from an index, or a list of
patterns with a rest against the elements of an unordered collection. -/
inductive Aligned where
  | term (path : List ℕ) (depth : ℕ) (pattern subject : Pattern) (tests : List Test)
  | ordered (path : List ℕ) (depth index : ℕ) (patterns subjects : List Pattern) (tests : List Test)
  | unordered (path : List ℕ) (depth index : ℕ) (patterns : List Pattern) (rest : Option String) (kind : CollType)
      (subjects : List Pattern) (tests : List Test)

/-- What an alignment claim states. -/
def Aligned.Holds (rule : RewriteRule) (spec : RuleBindingSpec) : Aligned → Prop
  | .term path depth pattern subject tests => tests ∈ align (here rule spec) path depth pattern subject
  | .ordered path depth index patterns subjects tests =>
      tests ∈ ContextualMatching.ordered (here rule spec) path depth index patterns subjects
  | .unordered path depth index patterns rest kind subjects tests =>
      tests ∈ ContextualMatching.unordered (here rule spec) path depth index patterns rest kind subjects

/-- The code of an alignment claim: a tag and the code of its fields. -/
def alignedCode : Aligned → ℕ
  | .term path depth pattern subject tests => Nat.pair 0 (code (path, depth, pattern, subject, tests))
  | .ordered path depth index patterns subjects tests =>
      Nat.pair 1 (code (path, depth, index, patterns, subjects, tests))
  | .unordered path depth index patterns rest kind subjects tests =>
      Nat.pair 2 (code (path, depth, index, patterns, rest, kind, subjects, tests))

instance : Coded Aligned := ⟨alignedCode⟩

theorem code_aligned (claim : Aligned) : code claim = alignedCode claim := rfl

abbrev TermFields := List ℕ × ℕ × Pattern × Pattern × List Test
abbrev OrderedFields := List ℕ × ℕ × ℕ × List Pattern × List Pattern × List Test
abbrev UnorderedFields := List ℕ × ℕ × ℕ × List Pattern × Option String × CollType × List Pattern × List Test

def Decode.alignedTermFields : Decoder TermFields :=
  Decoder.pair (Decoder.list Decoder.nat) (Decoder.pair Decoder.nat (Decoder.pair pattern (Decoder.pair pattern
    Decode.tests)))
def Decode.alignedOrderedFields : Decoder OrderedFields :=
  Decoder.pair (Decoder.list Decoder.nat) (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair patterns
    (Decoder.pair patterns Decode.tests))))
def Decode.alignedUnorderedFields : Decoder UnorderedFields :=
  Decoder.pair (Decoder.list Decoder.nat) (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair patterns
    (Decoder.pair optionString (Decoder.pair collType (Decoder.pair patterns Decode.tests))))))

theorem alignedTerm_computable : CodeComputable fun x : TermFields =>
    Aligned.term x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := Decode.tagged 0 fun _ => rfl
theorem alignedOrdered_computable : CodeComputable fun x : OrderedFields =>
    Aligned.ordered x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := Decode.tagged 1 fun _ => rfl
theorem alignedUnordered_computable : CodeComputable fun x : UnorderedFields =>
    Aligned.unordered x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 :=
  Decode.tagged 2 fun x => by simp only [code_aligned, alignedCode, Prod.mk.eta]

/-- The alignment claim a number codes. -/
def alignedOf (n : ℕ) : Aligned :=
  if n.unpair.1 = 0 then
    (fun x : TermFields => Aligned.term x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (Decode.alignedTermFields.read n.unpair.2)
  else if n.unpair.1 = 1 then
    (fun x : OrderedFields => Aligned.ordered x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (Decode.alignedOrderedFields.read n.unpair.2)
  else
    (fun x : UnorderedFields =>
      Aligned.unordered x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
      (Decode.alignedUnorderedFields.read n.unpair.2)

theorem alignedOf_code (claim : Aligned) : alignedOf (code claim) = claim := by
  cases claim <;> simp [alignedOf, code_aligned, alignedCode, Decoder.read_code]

theorem alignedOf_computable : CodeComputable alignedOf :=
  (CodeComputable.ite (Decode.tagIs 0)
    (alignedTerm_computable.comp (Decode.alignedTermFields.computable.comp Decode.second))
    (CodeComputable.ite (Decode.tagIs 1)
      (alignedOrdered_computable.comp (Decode.alignedOrderedFields.computable.comp Decode.second))
      (alignedUnordered_computable.comp (Decode.alignedUnorderedFields.computable.comp Decode.second)))).of_eq
    fun n => by simp only [decide_eq_true_eq, alignedOf]

/-- Reading alignment claims. -/
def Decode.aligned : Decoder Aligned := ⟨alignedOf, alignedOf_code, alignedOf_computable⟩

instance : DecidableEq Aligned := fun left right =>
  decidable_of_iff (code left = code right) ⟨fun same => Decode.aligned.injective same, fun same => same ▸ rfl⟩

/-- Cases on an alignment claim are computable on codes. -/
theorem aligned_cases {α γ : Type} [Coded α] [Coded γ] {claim : α → Aligned}
    {onTerm : α → List ℕ → ℕ → Pattern → Pattern → List Test → γ}
    {onOrdered : α → List ℕ → ℕ → ℕ → List Pattern → List Pattern → List Test → γ}
    {onUnordered : α → List ℕ → ℕ → ℕ → List Pattern → Option String → CollType → List Pattern → List Test → γ}
    (hClaim : CodeComputable claim)
    (hTerm : CodeComputable fun x : α × TermFields => onTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (hOrdered : CodeComputable fun x : α × OrderedFields =>
      onOrdered x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (hUnordered : CodeComputable fun x : α × UnorderedFields =>
      onUnordered x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2) :
    CodeComputable fun a => @Aligned.casesOn (fun _ => γ) (claim a) (onTerm a) (onOrdered a) (onUnordered a) := by
  obtain ⟨trackClaim, computableClaim, tracksClaim⟩ := hClaim
  obtain ⟨t0, c0, h0⟩ := hTerm
  obtain ⟨t1, c1, h1⟩ := hOrdered
  obtain ⟨t2, c2, h2⟩ := hUnordered
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackClaim n).unpair.2
  have isTag : ∀ value : ℕ, Computable fun n => (trackClaim n).unpair.1 == value :=
    fun value => (Primrec.beq.to_comp).comp (tagOf computableClaim) (Computable.const value)
  refine ⟨fun n => _root_.cond ((trackClaim n).unpair.1 == 0) (t0 (fields n))
      (_root_.cond ((trackClaim n).unpair.1 == 1) (t1 (fields n)) (t2 (fields n))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) (c0.comp (fieldsOf computableClaim))
      (Computable.cond (isTag 1) (c1.comp (fieldsOf computableClaim)) (c2.comp (fieldsOf computableClaim)))
  · intro a
    beta_reduce
    simp only [fields]
    rw [tracksClaim]
    cases claim a with
    | term path depth pattern subject tests =>
        simpa [code_aligned, alignedCode, code_pair] using h0 (a, path, depth, pattern, subject, tests)
    | ordered path depth index patterns subjects tests =>
        simpa [code_aligned, alignedCode, code_pair] using h1 (a, path, depth, index, patterns, subjects, tests)
    | unordered path depth index patterns rest kind subjects tests =>
        simpa [code_aligned, alignedCode, code_pair] using
          h2 (a, path, depth, index, patterns, rest, kind, subjects, tests)

/-- How the rule of an alignment claim about a collection pattern continues against the elements of a closed
collection of the same kind. -/
def alignCollection (rule : RewriteRule) (spec : RuleBindingSpec) (path : List ℕ) (depth : ℕ) (tests : List Test)
    (split : ℕ) (kind : CollType) (patterns : List Pattern) (rest : Option String) (subjects : List Pattern) :
    Option (List Aligned) :=
  if kind = .vec then
    match rest with
    | none => some [.ordered path depth 0 patterns subjects tests]
    | some name =>
        if tests.drop split = [(here rule spec name (path ++ [patterns.length]) depth,
            .collection kind (subjects.drop patterns.length) none)] then
          some [.ordered path depth 0 patterns (subjects.take patterns.length) (tests.take split)]
        else none
  else some [.unordered path depth 0 patterns rest kind subjects tests]

/-- The rule of an alignment claim about a pattern, with where its observations split. The constructor of the
pattern selects the rule; the subject must have the matching shape. -/
def alignTerm (rule : RewriteRule) (spec : RuleBindingSpec) (path : List ℕ) (depth : ℕ) (subject : Pattern)
    (tests : List Test) (split : ℕ) : Pattern → Option (List Aligned)
  | .fvar name => if tests = [(here rule spec name path depth, subject)] then some [] else none
  | .bvar index => if bvarView subject = some index ∧ tests = [] then some [] else none
  | .apply label patterns => (applyView subject).bind fun found =>
      if found.1 = label then some [.ordered path depth 0 patterns found.2 tests] else none
  | .lambda _ body => (lambdaView subject).map fun inner => [.term (path ++ [0]) (depth + 1) body inner tests]
  | .multiLambda arity _ body => (multiView subject).bind fun found =>
      if found.1 = arity then some [.term (path ++ [0]) (depth + arity) body found.2 tests] else none
  | .subst body replacement => (substView subject).map fun found =>
      [.term (path ++ [0]) (depth + 1) body found.1 (tests.take split),
        .term (path ++ [1]) depth replacement found.2 (tests.drop split)]
  | .collection kind patterns rest => (collectionView subject).bind fun found =>
      if found.1 = kind ∧ found.2.2 = none then
        alignCollection rule spec path depth tests split kind patterns rest found.2.1
      else none

/-- The rule of an alignment claim about two lists position by position. -/
def alignOrdered (path : List ℕ) (depth index : ℕ) (tests : List Test) (split : ℕ) :
    List Pattern → List Pattern → Option (List Aligned)
  | [], [] => if tests = [] then some [] else none
  | pattern :: patterns, subject :: subjects =>
      some [.term (path ++ [index]) depth pattern subject (tests.take split),
        .ordered path depth (index + 1) patterns subjects (tests.drop split)]
  | _, _ => none

/-- The rule of an alignment claim against an unordered collection, with the element aligned next. -/
def alignUnordered (rule : RewriteRule) (spec : RuleBindingSpec) (path : List ℕ) (depth index : ℕ) (kind : CollType)
    (subjects : List Pattern) (tests : List Test) (split choice : ℕ) :
    List Pattern → Option String → Option (List Aligned)
  | [], none => if subjects = [] ∧ tests = [] then some [] else none
  | [], some name =>
      if tests = [(here rule spec name (path ++ [index]) depth, .collection kind subjects none)] then some []
      else none
  | pattern :: patterns, rest =>
      if choice < subjects.length then
        some [.term (path ++ [index]) depth pattern (subjects.getD choice (.bvar 0)) (tests.take split),
          .unordered path depth (index + 1) patterns rest kind (subjects.eraseIdx choice) (tests.drop split)]
      else none

/-- **The alignment rules** of a rule with a binding declaration. A label says where the observations of a claim
split and which element of an unordered collection is aligned next. -/
def alignRules (rule : RewriteRule) (spec : RuleBindingSpec) : Rules Aligned (ℕ × ℕ)
  | .term path depth pattern subject tests, label => alignTerm rule spec path depth subject tests label.1 pattern
  | .ordered path depth index patterns subjects tests, label =>
      alignOrdered path depth index tests label.1 patterns subjects
  | .unordered path depth index patterns rest kind subjects tests, label =>
      alignUnordered rule spec path depth index kind subjects tests label.1 label.2 patterns rest

section Evidence

variable {rule : RewriteRule} {spec : RuleBindingSpec}

theorem alignTerm_sound {path : List ℕ} {depth : ℕ} {subject : Pattern} {tests : List Test} {split : ℕ}
    {premises : List Aligned} (pattern : Pattern)
    (found : alignTerm rule spec path depth subject tests split pattern = some premises)
    (holds : ∀ premise ∈ premises, premise.Holds rule spec) :
    tests ∈ align (here rule spec) path depth pattern subject := by
  cases pattern with
  | fvar name =>
    by_cases same : tests = [(here rule spec name path depth, subject)]
    · exact (mem_align_fvar _ _ _ _ _ _).mpr same
    · simp only [alignTerm] at found
      rw [ite_eq_right same] at found
      cases found
  | bvar index =>
    by_cases same : bvarView subject = some index ∧ tests = []
    · obtain ⟨view, rfl⟩ := same
      refine (mem_align_bvar _ _ _ _ _ _).mpr ⟨?_, rfl⟩
      cases subject <;> simp_all [bvarView]
    · simp only [alignTerm] at found
      rw [ite_eq_right same] at found
      cases found
  | apply label patterns =>
    cases subject with
    | apply other subjects =>
      by_cases same : other = label
      · subst other
        simp [alignTerm, applyView] at found
        subst found
        exact (mem_align_apply _ _ _ _ _ _ _).mpr ⟨subjects, rfl,
          holds (.ordered path depth 0 patterns subjects tests) (List.mem_singleton_self _)⟩
      · simp [alignTerm, applyView, same] at found
    | _ => simp [alignTerm, applyView] at found
  | lambda binder body =>
    cases subject with
    | lambda other inner =>
      simp [alignTerm, lambdaView] at found
      subst found
      exact (mem_align_lambda _ _ _ _ _ _ _).mpr ⟨other, inner, rfl,
        holds (.term (path ++ [0]) (depth + 1) body inner tests) (List.mem_singleton_self _)⟩
    | _ => simp [alignTerm, lambdaView] at found
  | multiLambda arity binders body =>
    cases subject with
    | multiLambda other others inner =>
      by_cases same : other = arity
      · subst other
        simp [alignTerm, multiView] at found
        subst found
        exact (mem_align_multiLambda _ _ _ _ _ _ _ _).mpr ⟨others, inner, rfl,
          holds (.term (path ++ [0]) (depth + arity) body inner tests) (List.mem_singleton_self _)⟩
      · simp [alignTerm, multiView, same] at found
    | _ => simp [alignTerm, multiView] at found
  | subst body replacement =>
    cases subject with
    | subst inner other =>
      simp [alignTerm, substView] at found
      subst found
      exact (mem_align_subst _ _ _ _ _ _ _).mpr ⟨inner, other, rfl, _,
        holds (.term (path ++ [0]) (depth + 1) body inner (tests.take split)) (by simp), _,
        holds (.term (path ++ [1]) depth replacement other (tests.drop split)) (by simp),
        (List.take_append_drop split tests).symm⟩
    | _ => simp [alignTerm, substView] at found
  | collection kind patterns rest =>
    cases subject with
    | collection other subjects tail =>
      simp only [alignTerm, collectionView, Option.bind_some] at found
      by_cases fits : other = kind ∧ tail = none
      · rw [ite_eq_left fits] at found
        obtain ⟨same, rfl⟩ := fits
        subst other
        refine (mem_align_collection _ _ _ _ _ _ _ _).mpr ⟨subjects, rfl, ?_⟩
        unfold CollectionAligned
        unfold alignCollection at found
        by_cases vector : kind = .vec
        · rw [ite_eq_left vector] at found
          rw [ite_eq_left vector]
          cases rest with
          | none =>
            simp only [Option.some.injEq] at found
            subst found
            exact holds (.ordered path depth 0 patterns subjects tests) (List.mem_singleton_self _)
          | some name =>
            dsimp only at found ⊢
            by_cases tailOk : tests.drop split = [(here rule spec name (path ++ [patterns.length]) depth,
                .collection kind (subjects.drop patterns.length) none)]
            · rw [ite_eq_left tailOk] at found
              simp only [Option.some.injEq] at found
              subst found
              refine ⟨_, holds (.ordered path depth 0 patterns (subjects.take patterns.length) (tests.take split))
                (List.mem_singleton_self _), ?_⟩
              rw [← tailOk]
              exact (List.take_append_drop split tests).symm
            · rw [ite_eq_right tailOk] at found
              cases found
        · rw [ite_eq_right vector] at found
          rw [ite_eq_right vector]
          simp only [Option.some.injEq] at found
          subst found
          exact holds (.unordered path depth 0 patterns rest kind subjects tests) (List.mem_singleton_self _)
      · rw [ite_eq_right fits] at found
        cases found
    | _ => simp [alignTerm, collectionView] at found

theorem alignRules_sound {claim : Aligned} {label : ℕ × ℕ} {premises : List Aligned}
    (found : alignRules rule spec claim label = some premises)
    (holds : ∀ premise ∈ premises, premise.Holds rule spec) : claim.Holds rule spec := by
  cases claim with
  | term path depth pattern subject tests => exact alignTerm_sound pattern found holds
  | ordered path depth index patterns subjects tests =>
    simp only [Aligned.Holds]
    simp only [alignRules] at found
    cases patterns with
    | nil =>
      cases subjects with
      | nil =>
        simp only [alignOrdered] at found
        by_cases empty : tests = []
        · exact (mem_ordered_nil _ _ _ _ _ _).mpr ⟨rfl, empty⟩
        · rw [ite_eq_right empty] at found
          cases found
      | cons _ _ => simp [alignOrdered] at found
    | cons pattern patterns =>
      cases subjects with
      | nil => simp [alignOrdered] at found
      | cons subject subjects =>
        simp only [alignOrdered, Option.some.injEq] at found
        subst found
        exact (mem_ordered_cons _ _ _ _ _ _ _ _).mpr ⟨subject, subjects, rfl, _,
          holds (.term (path ++ [index]) depth pattern subject (tests.take label.1)) (by simp), _,
          holds (.ordered path depth (index + 1) patterns subjects (tests.drop label.1)) (by simp),
          (List.take_append_drop label.1 tests).symm⟩
  | unordered path depth index patterns rest kind subjects tests =>
    simp only [Aligned.Holds]
    simp only [alignRules] at found
    cases patterns with
    | nil =>
      cases rest with
      | none =>
        simp only [alignUnordered] at found
        by_cases empty : subjects = [] ∧ tests = []
        · exact (mem_unordered_none _ _ _ _ _ _ _).mpr empty
        · rw [ite_eq_right empty] at found
          cases found
      | some name =>
        simp only [alignUnordered] at found
        by_cases same : tests = [(here rule spec name (path ++ [index]) depth, .collection kind subjects none)]
        · exact (mem_unordered_some _ _ _ _ _ _ _ _).mpr same
        · rw [ite_eq_right same] at found
          cases found
    | cons pattern patterns =>
      simp only [alignUnordered] at found
      by_cases below : label.2 < subjects.length
      · rw [ite_eq_left below] at found
        simp only [Option.some.injEq] at found
        subst found
        exact (mem_unordered_cons _ _ _ _ _ _ _ _ _ _).mpr ⟨label.2, below, _,
          holds (.term (path ++ [index]) depth pattern (subjects.getD label.2 (.bvar 0)) (tests.take label.1))
            (by simp), _,
          holds (.unordered path depth (index + 1) patterns rest kind (subjects.eraseIdx label.2)
            (tests.drop label.1)) (by simp),
          (List.take_append_drop label.1 tests).symm⟩
      · rw [ite_eq_right below] at found
        cases found

theorem alignRules_derivable_sound {claim : Aligned} (derivable : Derivable (alignRules rule spec) claim) :
    claim.Holds rule spec := by
  induction derivable with
  | @rule claim label premises found _ each => exact alignRules_sound found each

private theorem none_premises : ∀ premise ∈ ([] : List Aligned), Derivable (alignRules rule spec) premise :=
  fun _ impossible => absurd impossible List.not_mem_nil

mutual
theorem alignTerm_complete (path : List ℕ) (depth : ℕ) : ∀ (pattern subject : Pattern) (tests : List Test),
    tests ∈ align (here rule spec) path depth pattern subject →
      Derivable (alignRules rule spec) (.term path depth pattern subject tests)
  | .fvar name, subject, tests, member => by
    have same := (mem_align_fvar _ _ _ _ _ _).mp member
    exact .rule (label := (0, 0)) (premises := []) (by simp [alignRules, alignTerm, same]) none_premises
  | .bvar index, subject, tests, member => by
    obtain ⟨rfl, rfl⟩ := (mem_align_bvar _ _ _ _ _ _).mp member
    exact .rule (label := (0, 0)) (premises := []) (by simp [alignRules, alignTerm, bvarView]) none_premises
  | .apply label patterns, subject, tests, member => by
    obtain ⟨subjects, rfl, inside⟩ := (mem_align_apply _ _ _ _ _ _ _).mp member
    refine .rule (label := (0, 0)) (premises := [.ordered path depth 0 patterns subjects tests])
      (by simp [alignRules, alignTerm, applyView]) ?_
    intro premise listed
    rw [List.mem_singleton.mp listed]
    exact alignOrdered_complete path depth 0 patterns subjects tests inside
  | .lambda binder body, subject, tests, member => by
    obtain ⟨other, inner, rfl, inside⟩ := (mem_align_lambda _ _ _ _ _ _ _).mp member
    refine .rule (label := (0, 0)) (premises := [.term (path ++ [0]) (depth + 1) body inner tests])
      (by simp [alignRules, alignTerm, lambdaView]) ?_
    intro premise listed
    rw [List.mem_singleton.mp listed]
    exact alignTerm_complete (path ++ [0]) (depth + 1) body inner tests inside
  | .multiLambda arity binders body, subject, tests, member => by
    obtain ⟨others, inner, rfl, inside⟩ := (mem_align_multiLambda _ _ _ _ _ _ _ _).mp member
    refine .rule (label := (0, 0)) (premises := [.term (path ++ [0]) (depth + arity) body inner tests])
      (by simp [alignRules, alignTerm, multiView]) ?_
    intro premise listed
    rw [List.mem_singleton.mp listed]
    exact alignTerm_complete (path ++ [0]) (depth + arity) body inner tests inside
  | .subst body replacement, subject, tests, member => by
    obtain ⟨inner, other, rfl, first, inFirst, second, inSecond, rfl⟩ :=
      (mem_align_subst _ _ _ _ _ _ _).mp member
    refine .rule (label := (first.length, 0))
      (premises := [.term (path ++ [0]) (depth + 1) body inner first,
        .term (path ++ [1]) depth replacement other second])
      (by simp [alignRules, alignTerm, substView]) ?_
    intro premise listed
    rcases List.mem_cons.mp listed with same | listed
    · rw [same]
      exact alignTerm_complete (path ++ [0]) (depth + 1) body inner first inFirst
    · rw [List.mem_singleton.mp listed]
      exact alignTerm_complete (path ++ [1]) depth replacement other second inSecond
  | .collection kind patterns rest, subject, tests, member => by
    obtain ⟨subjects, rfl, inside⟩ := (mem_align_collection _ _ _ _ _ _ _ _).mp member
    unfold CollectionAligned at inside
    by_cases vector : kind = .vec
    · subst vector
      rw [ite_eq_left rfl] at inside
      cases rest with
      | none =>
        refine .rule (label := (0, 0)) (premises := [.ordered path depth 0 patterns subjects tests])
          (by simp [alignRules, alignTerm, collectionView, alignCollection]) ?_
        intro premise listed
        rw [List.mem_singleton.mp listed]
        exact alignOrdered_complete path depth 0 patterns subjects tests inside
      | some name =>
        obtain ⟨first, inFirst, rfl⟩ := inside
        refine .rule (label := (first.length, 0))
          (premises := [.ordered path depth 0 patterns (subjects.take patterns.length) first])
          (by simp [alignRules, alignTerm, collectionView, alignCollection]) ?_
        intro premise listed
        rw [List.mem_singleton.mp listed]
        exact alignOrdered_complete path depth 0 patterns (subjects.take patterns.length) first inFirst
    · rw [ite_eq_right vector] at inside
      refine .rule (label := (0, 0)) (premises := [.unordered path depth 0 patterns rest kind subjects tests])
        (by simp [alignRules, alignTerm, collectionView, alignCollection, vector]) ?_
      intro premise listed
      rw [List.mem_singleton.mp listed]
      exact alignUnordered_complete path depth 0 patterns rest kind subjects tests inside
termination_by structural pattern _ _ _ => pattern

theorem alignOrdered_complete (path : List ℕ) (depth : ℕ) : ∀ (index : ℕ) (patterns subjects : List Pattern)
    (tests : List Test), tests ∈ ordered (here rule spec) path depth index patterns subjects →
      Derivable (alignRules rule spec) (.ordered path depth index patterns subjects tests)
  | index, [], subjects, tests, member => by
    obtain ⟨rfl, rfl⟩ := (mem_ordered_nil _ _ _ _ _ _).mp member
    exact .rule (label := (0, 0)) (premises := []) (by simp [alignRules, alignOrdered]) none_premises
  | index, pattern :: patterns, subjects, tests, member => by
    obtain ⟨subject, others, rfl, first, inFirst, second, inSecond, rfl⟩ :=
      (mem_ordered_cons _ _ _ _ _ _ _ _).mp member
    refine .rule (label := (first.length, 0))
      (premises := [.term (path ++ [index]) depth pattern subject first,
        .ordered path depth (index + 1) patterns others second])
      (by simp [alignRules, alignOrdered]) ?_
    intro premise listed
    rcases List.mem_cons.mp listed with same | listed
    · rw [same]
      exact alignTerm_complete (path ++ [index]) depth pattern subject first inFirst
    · rw [List.mem_singleton.mp listed]
      exact alignOrdered_complete path depth (index + 1) patterns others second inSecond
termination_by structural _ patterns _ _ _ => patterns

theorem alignUnordered_complete (path : List ℕ) (depth : ℕ) : ∀ (index : ℕ) (patterns : List Pattern)
    (rest : Option String) (kind : CollType) (subjects : List Pattern) (tests : List Test),
    tests ∈ unordered (here rule spec) path depth index patterns rest kind subjects →
      Derivable (alignRules rule spec) (.unordered path depth index patterns rest kind subjects tests)
  | index, [], none, kind, subjects, tests, member => by
    obtain ⟨rfl, rfl⟩ := (mem_unordered_none _ _ _ _ _ _ _).mp member
    exact .rule (label := (0, 0)) (premises := []) (by simp [alignRules, alignUnordered]) none_premises
  | index, [], some name, kind, subjects, tests, member => by
    have same := (mem_unordered_some _ _ _ _ _ _ _ _).mp member
    exact .rule (label := (0, 0)) (premises := []) (by simp [alignRules, alignUnordered, same]) none_premises
  | index, pattern :: patterns, rest, kind, subjects, tests, member => by
    obtain ⟨choice, below, first, inFirst, second, inSecond, rfl⟩ :=
      (mem_unordered_cons _ _ _ _ _ _ _ _ _ _).mp member
    refine .rule (label := (first.length, choice))
      (premises := [.term (path ++ [index]) depth pattern (subjects.getD choice (.bvar 0)) first,
        .unordered path depth (index + 1) patterns rest kind (subjects.eraseIdx choice) second])
      (by simp [alignRules, alignUnordered, below]) ?_
    intro premise listed
    rcases List.mem_cons.mp listed with same | listed
    · rw [same]
      exact alignTerm_complete (path ++ [index]) depth pattern _ first inFirst
    · rw [List.mem_singleton.mp listed]
      exact alignUnordered_complete path depth (index + 1) patterns rest kind _ second inSecond
termination_by structural _ patterns _ _ _ _ _ => patterns
end

/-- **Exactly the alignments have evidence.** -/
theorem aligned_iff (claim : Aligned) : Derivable (alignRules rule spec) claim ↔ claim.Holds rule spec := by
  refine ⟨alignRules_derivable_sound, fun holds => ?_⟩
  cases claim with
  | term path depth pattern subject tests => exact alignTerm_complete path depth pattern subject tests holds
  | ordered path depth index patterns subjects tests =>
    exact alignOrdered_complete path depth index patterns subjects tests holds
  | unordered path depth index patterns rest kind subjects tests =>
    exact alignUnordered_complete path depth index patterns rest kind subjects tests holds

end Evidence

/-- A variable aligns with any subject in one observation, and distinct bound variables do not align. -/
theorem aligned_examples (rule : RewriteRule) (spec : RuleBindingSpec) (subject : Pattern) :
    Derivable (alignRules rule spec) (.term [] 0 (.fvar "x") subject [(here rule spec "x" [] 0, subject)]) ∧
      ¬ Derivable (alignRules rule spec) (.term [] 0 (.bvar 0) (.bvar 1) []) := by
  refine ⟨(aligned_iff _).mpr ((mem_align_fvar _ _ _ _ _ _).mpr rfl), fun derivable => ?_⟩
  have holds := (aligned_iff _).mp derivable
  simp [Aligned.Holds, align] at holds

/-! ## Checking alignment evidence on codes -/

abbrev AlignIndex := RewriteRule × RuleBindingSpec
/-- What the rule of an alignment claim about a pattern reads besides the pattern: the rule and its binding
declaration, the path, the depth, the subject, the observations and the split. -/
abbrev TermContext := AlignIndex × List ℕ × ℕ × Pattern × List Test × ℕ
/-- What the continuation of an alignment against a collection reads. -/
abbrev AlignCollectionInput := TermContext × CollType × List Pattern × Option String × List Pattern

private theorem single_computable {α : Type} [Coded α] {claim : α → Aligned} (hClaim : CodeComputable claim) :
    CodeComputable fun a => (some [claim a] : Option (List Aligned)) :=
  option_some (list_cons hClaim list_nil)

theorem alignCollection_computable : CodeComputable fun x : AlignCollectionInput =>
    alignCollection x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2 := by
  have rule : CodeComputable fun x : AlignCollectionInput => x.1.1.1 := fst.comp (fst.comp fst)
  have spec : CodeComputable fun x : AlignCollectionInput => x.1.1.2 := snd.comp (fst.comp fst)
  have path : CodeComputable fun x : AlignCollectionInput => x.1.2.1 := fst.comp (snd.comp fst)
  have depth : CodeComputable fun x : AlignCollectionInput => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have tests : CodeComputable fun x : AlignCollectionInput => x.1.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have split : CodeComputable fun x : AlignCollectionInput => x.1.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have kind : CodeComputable fun x : AlignCollectionInput => x.2.1 := fst.comp snd
  have patterns : CodeComputable fun x : AlignCollectionInput => x.2.2.1 := fst.comp (snd.comp snd)
  have rest : CodeComputable fun x : AlignCollectionInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have subjects : CodeComputable fun x : AlignCollectionInput => x.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have vector := EngineCoded.optionString_casesOn (option := fun x : AlignCollectionInput => x.2.2.2.1)
    (onNone := fun x => some [Aligned.ordered x.1.2.1 x.1.2.2.1 0 x.2.2.1 x.2.2.2.2 x.1.2.2.2.2.1])
    (onSome := fun x name =>
      if decide (x.1.2.2.2.2.1.drop x.1.2.2.2.2.2 = [(here x.1.1.1 x.1.1.2 name (x.1.2.1 ++ [x.2.2.1.length])
          x.1.2.2.1, .collection x.2.1 (x.2.2.2.2.drop x.2.2.1.length) none)]) = true then
        some [Aligned.ordered x.1.2.1 x.1.2.2.1 0 x.2.2.1 (x.2.2.2.2.take x.2.2.1.length)
          (x.1.2.2.2.2.1.take x.1.2.2.2.2.2)]
      else none) rest
    (single_computable (alignedOrdered_computable.comp (pair path (pair depth (pair (const 0)
      (pair patterns (pair subjects tests)))))))
    (CodeComputable.ite (testsDecEq.comp (pair (list_drop (split.comp fst) (tests.comp fst))
        (list_cons (pair (here_computable.comp (pair (rule.comp fst) (pair (spec.comp fst) (pair snd
            (pair (list_append (path.comp fst) (list_cons (list_length (patterns.comp fst)) list_nil))
              (depth.comp fst))))))
          (collection (kind.comp fst) (list_drop (list_length (patterns.comp fst)) (subjects.comp fst))
            (const none))) list_nil)))
      (single_computable (alignedOrdered_computable.comp (pair (path.comp fst) (pair (depth.comp fst)
        (pair (const 0) (pair (patterns.comp fst) (pair (list_take (list_length (patterns.comp fst))
          (subjects.comp fst)) (list_take (split.comp fst) (tests.comp fst)))))))))
      (const none))
  refine (CodeComputable.ite ((beq_of_injective collType.injective).comp (pair kind (const CollType.vec)))
    vector (single_computable (alignedUnordered_computable.comp (pair path (pair depth (pair (const 0)
      (pair patterns (pair rest (pair kind (pair subjects tests))))))))) ).of_eq fun x => ?_
  rcases x with ⟨⟨⟨rule, spec⟩, path, depth, subject, tests, split⟩, kind, patterns, rest, subjects⟩
  cases kind <;> cases rest <;> simp [alignCollection]

/-- **Checking the rule of an alignment claim about a pattern is computable on codes.** -/
theorem alignTerm_computable : CodeComputable fun x : TermContext × Pattern =>
    alignTerm x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2 := by
  -- the context of a branch, read from the input of the branch
  have rule {β : Type} [Coded β] : CodeComputable fun y : (TermContext × Pattern) × β => y.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have spec {β : Type} [Coded β] : CodeComputable fun y : (TermContext × Pattern) × β => y.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have path {β : Type} [Coded β] : CodeComputable fun y : (TermContext × Pattern) × β => y.1.1.2.1 :=
    fst.comp (snd.comp (fst.comp fst))
  have depth {β : Type} [Coded β] : CodeComputable fun y : (TermContext × Pattern) × β => y.1.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have subject {β : Type} [Coded β] : CodeComputable fun y : (TermContext × Pattern) × β => y.1.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have tests {β : Type} [Coded β] : CodeComputable fun y : (TermContext × Pattern) × β => y.1.1.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
  have split {β : Type} [Coded β] : CodeComputable fun y : (TermContext × Pattern) × β => y.1.1.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
  have hFVar : CodeComputable fun y : (TermContext × Pattern) × String =>
      if y.1.1.2.2.2.2.1 = [(here y.1.1.1.1 y.1.1.1.2 y.2 y.1.1.2.1 y.1.1.2.2.1, y.1.1.2.2.2.1)] then
        (some [] : Option (List Aligned)) else none :=
    (CodeComputable.ite (testsDecEq.comp (pair tests (list_cons (pair (here_computable.comp
        (pair rule (pair spec (pair snd (pair path depth))))) subject) list_nil)))
      (const (some [])) (const none)).of_eq fun _ => by simp only [decide_eq_true_eq]
  have hBVar : CodeComputable fun y : (TermContext × Pattern) × ℕ =>
      if bvarView y.1.1.2.2.2.1 = some y.2 ∧ y.1.1.2.2.2.2.1 = [] then (some [] : Option (List Aligned))
      else none :=
    (CodeComputable.ite (CodeComputable.and
        ((beq_of_injective (Decoder.option Decoder.nat).injective).comp
          (pair (bvarView_computable.comp subject) (option_some snd)))
        (testsDecEq.comp (pair tests list_nil)))
      (const (some [])) (const none)).of_eq fun _ => by simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hApply : CodeComputable fun y : (TermContext × Pattern) × String × List Pattern =>
      (applyView y.1.1.2.2.2.1).bind fun found =>
        if found.1 = y.2.1 then some [Aligned.ordered y.1.1.2.1 y.1.1.2.2.1 0 y.2.2 found.2 y.1.1.2.2.2.2.1]
        else none :=
    bindOf (fun (y : (TermContext × Pattern) × String × List Pattern) (found : String × List Pattern) =>
        if found.1 = y.2.1 then some [Aligned.ordered y.1.1.2.1 y.1.1.2.2.1 0 y.2.2 found.2 y.1.1.2.2.2.2.1]
        else none)
      (applyView_computable.comp subject)
      ((CodeComputable.ite (stringEq.comp (pair (fst.comp snd) (fst.comp (snd.comp fst))))
        (single_computable (alignedOrdered_computable.comp (pair (path.comp fst) (pair (depth.comp fst)
          (pair (const 0) (pair (snd.comp (snd.comp fst)) (pair (snd.comp snd) (tests.comp fst))))))))
        (const none)).of_eq fun _ => by simp only [decide_eq_true_eq])
  have hLambda : CodeComputable fun y : (TermContext × Pattern) × Option String × Pattern =>
      (lambdaView y.1.1.2.2.2.1).map fun inner =>
        [Aligned.term (y.1.1.2.1 ++ [0]) (y.1.1.2.2.1 + 1) y.2.2 inner y.1.1.2.2.2.2.1] :=
    option_map (lambdaView_computable.comp subject)
      (list_cons (alignedTerm_computable.comp (pair (list_append (path.comp fst) (const [0]))
        (pair (nat_add (depth.comp fst) (const 1)) (pair (snd.comp (snd.comp fst)) (pair snd (tests.comp fst))))))
        list_nil)
  have hMulti : CodeComputable fun y : (TermContext × Pattern) × ℕ × List String × Pattern =>
      (multiView y.1.1.2.2.2.1).bind fun found =>
        if found.1 = y.2.1 then
          some [Aligned.term (y.1.1.2.1 ++ [0]) (y.1.1.2.2.1 + y.2.1) y.2.2.2 found.2 y.1.1.2.2.2.2.1]
        else none :=
    bindOf (fun (y : (TermContext × Pattern) × ℕ × List String × Pattern) (found : ℕ × Pattern) =>
        if found.1 = y.2.1 then
          some [Aligned.term (y.1.1.2.1 ++ [0]) (y.1.1.2.2.1 + y.2.1) y.2.2.2 found.2 y.1.1.2.2.2.2.1]
        else none)
      (multiView_computable.comp subject)
      ((CodeComputable.ite (nat_eq (fst.comp snd) (fst.comp (snd.comp fst)))
        (single_computable (alignedTerm_computable.comp (pair (list_append (path.comp fst) (const [0]))
          (pair (nat_add (depth.comp fst) (fst.comp (snd.comp fst))) (pair (snd.comp (snd.comp (snd.comp fst)))
            (pair (snd.comp snd) (tests.comp fst)))))))
        (const none)).of_eq fun _ => by simp only [decide_eq_true_eq])
  have hSubst : CodeComputable fun y : (TermContext × Pattern) × Pattern × Pattern =>
      (substView y.1.1.2.2.2.1).map fun found =>
        [Aligned.term (y.1.1.2.1 ++ [0]) (y.1.1.2.2.1 + 1) y.2.1 found.1 (y.1.1.2.2.2.2.1.take y.1.1.2.2.2.2.2),
          Aligned.term (y.1.1.2.1 ++ [1]) y.1.1.2.2.1 y.2.2 found.2 (y.1.1.2.2.2.2.1.drop y.1.1.2.2.2.2.2)] :=
    option_map (substView_computable.comp subject)
      (list_cons (alignedTerm_computable.comp (pair (list_append (path.comp fst) (const [0]))
          (pair (nat_add (depth.comp fst) (const 1)) (pair (fst.comp (snd.comp fst)) (pair (fst.comp snd)
            (list_take (split.comp fst) (tests.comp fst)))))))
        (list_cons (alignedTerm_computable.comp (pair (list_append (path.comp fst) (const [1]))
          (pair (depth.comp fst) (pair (snd.comp (snd.comp fst)) (pair (snd.comp snd)
            (list_drop (split.comp fst) (tests.comp fst)))))))
          list_nil))
  have hCollection : CodeComputable fun y : (TermContext × Pattern) × CollType × List Pattern × Option String =>
      (collectionView y.1.1.2.2.2.1).bind fun found =>
        if found.1 = y.2.1 ∧ found.2.2 = none then
          alignCollection y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.2.1 y.1.1.2.2.2.2.2 y.2.1 y.2.2.1
            y.2.2.2 found.2.1
        else none :=
    bindOf (fun (y : (TermContext × Pattern) × CollType × List Pattern × Option String)
        (found : CollType × List Pattern × Option String) =>
        if found.1 = y.2.1 ∧ found.2.2 = none then
          alignCollection y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.2.1 y.1.1.2.2.2.2.2 y.2.1 y.2.2.1
            y.2.2.2 found.2.1
        else none)
      (collectionView_computable.comp subject)
      ((CodeComputable.ite (CodeComputable.and
          ((beq_of_injective collType.injective).comp (pair (fst.comp snd) (fst.comp (snd.comp fst))))
          ((beq_of_injective optionString.injective).comp (pair (snd.comp (snd.comp snd)) (const none))))
        (alignCollection_computable.comp (pair (fst.comp (fst.comp fst)) (pair (fst.comp (snd.comp fst))
          (pair (fst.comp (snd.comp (snd.comp fst))) (pair (snd.comp (snd.comp (snd.comp fst)))
            (fst.comp (snd.comp snd)))))))
        (const none)).of_eq fun _ => by simp only [Bool.and_eq_true, decide_eq_true_eq])
  refine (casesOn (pattern := fun x : TermContext × Pattern => x.2)
    (onBVar := fun x index => if bvarView x.1.2.2.2.1 = some index ∧ x.1.2.2.2.2.1 = [] then
      (some [] : Option (List Aligned)) else none)
    (onFVar := fun x name => if x.1.2.2.2.2.1 = [(here x.1.1.1 x.1.1.2 name x.1.2.1 x.1.2.2.1, x.1.2.2.2.1)] then
      some [] else none)
    (onApply := fun x label patterns => (applyView x.1.2.2.2.1).bind fun found =>
      if found.1 = label then some [Aligned.ordered x.1.2.1 x.1.2.2.1 0 patterns found.2 x.1.2.2.2.2.1] else none)
    (onLambda := fun x _ body => (lambdaView x.1.2.2.2.1).map fun inner =>
      [Aligned.term (x.1.2.1 ++ [0]) (x.1.2.2.1 + 1) body inner x.1.2.2.2.2.1])
    (onMultiLambda := fun x arity _ body => (multiView x.1.2.2.2.1).bind fun found =>
      if found.1 = arity then some [Aligned.term (x.1.2.1 ++ [0]) (x.1.2.2.1 + arity) body found.2 x.1.2.2.2.2.1]
      else none)
    (onSubst := fun x body replacement => (substView x.1.2.2.2.1).map fun found =>
      [Aligned.term (x.1.2.1 ++ [0]) (x.1.2.2.1 + 1) body found.1 (x.1.2.2.2.2.1.take x.1.2.2.2.2.2),
        Aligned.term (x.1.2.1 ++ [1]) x.1.2.2.1 replacement found.2 (x.1.2.2.2.2.1.drop x.1.2.2.2.2.2)])
    (onCollection := fun x kind patterns rest => (collectionView x.1.2.2.2.1).bind fun found =>
      if found.1 = kind ∧ found.2.2 = none then
        alignCollection x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 kind patterns rest found.2.1
      else none)
    snd hBVar hFVar hApply hLambda hMulti hSubst hCollection).of_eq fun x => ?_
  rcases x with ⟨context, pattern⟩
  cases pattern <;> rfl

/-- What the rule of an alignment claim about two lists reads. -/
abbrev OrderedInput := List ℕ × ℕ × ℕ × List Test × ℕ × List Pattern × List Pattern

theorem alignOrdered_computable : CodeComputable fun x : OrderedInput =>
    alignOrdered x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
  have path : CodeComputable fun x : OrderedInput => x.1 := fst
  have depth : CodeComputable fun x : OrderedInput => x.2.1 := fst.comp snd
  have index : CodeComputable fun x : OrderedInput => x.2.2.1 := fst.comp (snd.comp snd)
  have tests : CodeComputable fun x : OrderedInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have split : CodeComputable fun x : OrderedInput => x.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have patterns : CodeComputable fun x : OrderedInput => x.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have subjects : CodeComputable fun x : OrderedInput => x.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have head {members : OrderedInput → List Pattern} (hMembers : CodeComputable members) :
      CodeComputable fun x => (members x).headD (.bvar 0) :=
    (list_getD (.bvar 0) hMembers (const 0)).of_eq fun x => by cases members x <;> rfl
  have empty {members : OrderedInput → List Pattern} (hMembers : CodeComputable members) :
      CodeComputable fun x => (members x).isEmpty :=
    (nat_eq (list_length hMembers) (const 0)).of_eq fun x => by cases members x <;> rfl
  refine (CodeComputable.ite (CodeComputable.and (empty patterns) (empty subjects))
    (CodeComputable.ite (testsDecEq.comp (pair tests list_nil)) (const (some ([] : List Aligned)))
      (const (none : Option (List Aligned))))
    (CodeComputable.ite (CodeComputable.and (CodeComputable.not (empty patterns))
        (CodeComputable.not (empty subjects)))
      (option_some (list_cons (alignedTerm_computable.comp (pair (list_append path (list_cons index list_nil))
          (pair depth (pair (head patterns) (pair (head subjects) (list_take split tests))))))
        (list_cons (alignedOrdered_computable.comp (pair path (pair depth (pair (nat_add index (const 1))
          (pair (list_tail patterns) (pair (list_tail subjects) (list_drop split tests)))))))
          list_nil)))
      (const (none : Option (List Aligned))))).of_eq fun x => ?_
  rcases x with ⟨path, depth, index, tests, split, patterns, subjects⟩
  cases patterns <;> cases subjects <;> simp [alignOrdered]

/-- What the rule of an alignment claim against an unordered collection reads. -/
abbrev UnorderedInput :=
  AlignIndex × List ℕ × ℕ × ℕ × CollType × List Pattern × List Test × ℕ × ℕ × List Pattern × Option String

theorem alignUnordered_computable : CodeComputable fun x : UnorderedInput =>
    alignUnordered x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2 := by
  have rule : CodeComputable fun x : UnorderedInput => x.1.1 := fst.comp fst
  have spec : CodeComputable fun x : UnorderedInput => x.1.2 := snd.comp fst
  have path : CodeComputable fun x : UnorderedInput => x.2.1 := fst.comp snd
  have depth : CodeComputable fun x : UnorderedInput => x.2.2.1 := fst.comp (snd.comp snd)
  have index : CodeComputable fun x : UnorderedInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have kind : CodeComputable fun x : UnorderedInput => x.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have subjects : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have tests : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have split : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
  have choice : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))))
  have patterns : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))
  have rest : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))
  have ending := EngineCoded.optionString_casesOn (option := fun x : UnorderedInput => x.2.2.2.2.2.2.2.2.2.2)
    (onNone := fun x => if (decide (x.2.2.2.2.2.1 = []) && decide (x.2.2.2.2.2.2.1 = [])) = true then
      (some [] : Option (List Aligned)) else none)
    (onSome := fun x name =>
      if decide (x.2.2.2.2.2.2.1 = [(here x.1.1 x.1.2 name (x.2.1 ++ [x.2.2.2.1]) x.2.2.1,
          .collection x.2.2.2.2.1 x.2.2.2.2.2.1 none)]) = true then (some [] : Option (List Aligned))
      else none) rest
    (CodeComputable.ite (CodeComputable.and (patternListDecEq.comp (pair subjects list_nil))
        (testsDecEq.comp (pair tests list_nil))) (const (some [])) (const none))
    (CodeComputable.ite (testsDecEq.comp (pair (tests.comp fst) (list_cons (pair (here_computable.comp
        (pair (rule.comp fst) (pair (spec.comp fst) (pair snd (pair (list_append (path.comp fst)
          (list_cons (index.comp fst) list_nil)) (depth.comp fst))))))
        (collection (kind.comp fst) (subjects.comp fst) (const none))) list_nil)))
      (const (some [])) (const none))
  have empty : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.2.2.2.2.1.isEmpty :=
    (nat_eq (list_length patterns) (const 0)).of_eq fun x => by cases x.2.2.2.2.2.2.2.2.2.1 <;> rfl
  have head : CodeComputable fun x : UnorderedInput => x.2.2.2.2.2.2.2.2.2.1.headD (.bvar 0) :=
    (list_getD (.bvar 0) patterns (const 0)).of_eq fun x => by cases x.2.2.2.2.2.2.2.2.2.1 <;> rfl
  refine (CodeComputable.ite empty ending
    (CodeComputable.ite (nat_lt choice (list_length subjects))
      (option_some (list_cons (alignedTerm_computable.comp (pair (list_append path (list_cons index list_nil))
          (pair depth (pair head (pair (list_getD (.bvar 0) subjects choice) (list_take split tests))))))
        (list_cons (alignedUnordered_computable.comp (pair path (pair depth (pair (nat_add index (const 1))
          (pair (list_tail patterns) (pair rest (pair kind (pair (list_append (list_take choice subjects)
            (list_drop (nat_add choice (const 1)) subjects)) (list_drop split tests)))))))))
          list_nil)))
      (const (none : Option (List Aligned))))).of_eq fun x => ?_
  rcases x with ⟨⟨rule, spec⟩, path, depth, index, kind, subjects, tests, split, choice, patterns, rest⟩
  cases patterns with
  | nil => cases rest <;> simp [alignUnordered]
  | cons pattern patterns => simp [alignUnordered, List.eraseIdx_eq_take_drop_succ]

/-- **Checking alignment evidence is computable on codes**, uniformly in the rule and its binding declaration. -/
theorem alignRules_computable : CodeComputable fun x : AlignIndex × Aligned × (ℕ × ℕ) =>
    alignRules x.1.1 x.1.2 x.2.1 x.2.2 := by
  have index : CodeComputable fun x : AlignIndex × Aligned × (ℕ × ℕ) => x.1 := fst
  have label : CodeComputable fun x : AlignIndex × Aligned × (ℕ × ℕ) => x.2.2 := snd.comp snd
  refine (aligned_cases (claim := fun x : AlignIndex × Aligned × (ℕ × ℕ) => x.2.1)
    (onTerm := fun x path depth pattern subject tests =>
      alignTerm x.1.1 x.1.2 path depth subject tests x.2.2.1 pattern)
    (onOrdered := fun x path depth index' patterns subjects tests =>
      alignOrdered path depth index' tests x.2.2.1 patterns subjects)
    (onUnordered := fun x path depth index' patterns rest kind subjects tests =>
      alignUnordered x.1.1 x.1.2 path depth index' kind subjects tests x.2.2.1 x.2.2.2 patterns rest)
    (fst.comp snd)
    (alignTerm_computable.comp (pair (pair (index.comp fst) (pair (fst.comp snd) (pair (fst.comp (snd.comp snd))
      (pair (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (pair (snd.comp (snd.comp (snd.comp (snd.comp snd))))
        (fst.comp (label.comp fst)))))))
      (fst.comp (snd.comp (snd.comp snd)))))
    (alignOrdered_computable.comp (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (pair
      (fst.comp (snd.comp (snd.comp snd))) (pair (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
        (pair (fst.comp (label.comp fst)) (pair (fst.comp (snd.comp (snd.comp (snd.comp snd))))
          (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))))))
    (alignUnordered_computable.comp (pair (index.comp fst) (pair (fst.comp snd) (pair (fst.comp (snd.comp snd))
      (pair (fst.comp (snd.comp (snd.comp snd))) (pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp
        (snd.comp snd))))))
        (pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))))
          (pair (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))))
            (pair (fst.comp (label.comp fst)) (pair (snd.comp (label.comp fst))
              (pair (fst.comp (snd.comp (snd.comp (snd.comp snd))))
                (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))))))))))).of_eq fun x => ?_
  rcases x with ⟨⟨rule, spec⟩, claim, label⟩
  cases claim <;> rfl

/-! ## Solving observations on codes -/

theorem typeListBEq : CodeComputable₂ fun left right : List TypeExpr => left == right :=
  (beq_of_injective Decode.types.injective).of_eq fun _ => (Bool.beq_eq_decide_eq _ _).symm

theorem contextualDecEq : CodeComputable₂ fun left right : ContextualValue => decide (left = right) :=
  beq_of_injective Decode.contextualValue.injective

/-- The comparison of repeated bodies in the public reading. -/
abbrev agreeing : String → Pattern → Pattern → Bool := fun _ => Frame.agrees

theorem assignWith_computable : CodeComputable fun x : Assignment × String × ContextualValue =>
    assignWith agreeing x.1 x.2.1 x.2.2 :=
  (option_casesOn (option := fun x : Assignment × String × ContextualValue => lookup x.1 x.2.1)
    (onNone := fun x => some ((x.2.1, x.2.2) :: x.1))
    (onSome := fun x prior => if (prior.dependencies == x.2.2.dependencies && prior.ambient == x.2.2.ambient &&
      Frame.agrees prior.body x.2.2.body) = true then some x.1 else none)
    (assignmentLookup_computable.comp (pair fst (fst.comp snd)))
    (option_some (list_cons (pair (fst.comp snd) (snd.comp snd)) fst))
    (CodeComputable.ite (CodeComputable.and (CodeComputable.and
        (typeListBEq.comp (pair (contextual_dependencies.comp snd)
          (contextual_dependencies.comp (snd.comp (snd.comp fst)))))
        (EngineCoded.natBEq.comp (pair (contextual_ambient.comp snd)
          (contextual_ambient.comp (snd.comp (snd.comp fst))))))
        (agrees_computable.comp (pair (contextual_body.comp snd) (contextual_body.comp (snd.comp (snd.comp fst))))))
      (option_some (fst.comp fst)) (const none))).of_eq fun x => by
    unfold assignWith
    cases lookup x.1 x.2.1 <;> rfl

theorem assign_computable : CodeComputable fun x : Assignment × String × ContextualValue =>
    assign x.1 x.2.1 x.2.2 :=
  (option_casesOn (option := fun x : Assignment × String × ContextualValue => lookup x.1 x.2.1)
    (onNone := fun x => some ((x.2.1, x.2.2) :: x.1))
    (onSome := fun x prior => if decide (prior = x.2.2) = true then some x.1 else none)
    (assignmentLookup_computable.comp (pair fst (fst.comp snd)))
    (option_some (list_cons (pair (fst.comp snd) (snd.comp snd)) fst))
    (CodeComputable.ite (contextualDecEq.comp (pair snd (snd.comp (snd.comp fst))))
      (option_some (fst.comp fst)) (const none))).of_eq fun x => by
    unfold assign
    cases lookup x.1 x.2.1 <;> rfl

theorem action_eq (ambient : ℕ) (known : Assignment) (q : Test) :
    ContextualMatching.Test.action agreeing ambient known q =
      q.1.domains.bind fun domains => q.1.args.bind fun args =>
        (recoveredBody domains q.1.depth args ambient q.2).bind fun body =>
          assignWith agreeing known q.1.name ⟨domains, ambient, body⟩ := by
  rcases q with ⟨⟨name, depth, domains, args⟩, target⟩
  cases domains with
  | none => rfl
  | some domains =>
    cases args with
    | none => rfl
    | some args =>
      simp only [Option.bind_some]
      change (recoverValue? domains ambient depth args target).bind (assignWith agreeing known name) = _
      rw [recoverValue?_eq]
      cases recoveredBody domains depth args ambient target <;> rfl

theorem action_computable : CodeComputable fun x : ℕ × Assignment × Test =>
    ContextualMatching.Test.action agreeing x.1 x.2.1 x.2.2 := by
  have site : CodeComputable fun x : ℕ × Assignment × Test => x.2.2.1 := fst.comp (snd.comp snd)
  refine (bindOf (fun (x : ℕ × Assignment × Test) (domains : List TypeExpr) => x.2.2.1.args.bind fun args =>
      (recoveredBody domains x.2.2.1.depth args x.1 x.2.2.2).bind fun body =>
        assignWith agreeing x.2.1 x.2.2.1.name ⟨domains, x.1, body⟩) (site_domains.comp site)
    (bindOf (fun (y : (ℕ × Assignment × Test) × List TypeExpr) (args : List Pattern) =>
        (recoveredBody y.2 y.1.2.2.1.depth args y.1.1 y.1.2.2.2).bind fun body =>
          assignWith agreeing y.1.2.1 y.1.2.2.1.name ⟨y.2, y.1.1, body⟩) (site_args.comp (site.comp fst))
      (bindOf (fun (z : ((ℕ × Assignment × Test) × List TypeExpr) × List Pattern) (body : Pattern) =>
          assignWith agreeing z.1.1.2.1 z.1.1.2.2.1.name ⟨z.1.2, z.1.1.1, body⟩)
        (recoveredBody_computable'.comp (pair (pair (snd.comp fst) (pair (site_depth.comp (site.comp (fst.comp fst)))
          snd)) (pair (fst.comp (fst.comp fst)) (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))
        (assignWith_computable.comp (pair (fst.comp (snd.comp (fst.comp (fst.comp fst))))
          (pair (site_name.comp (site.comp (fst.comp (fst.comp fst))))
            (contextual_mk.comp (pair (snd.comp (fst.comp fst)) (pair (fst.comp (fst.comp (fst.comp fst)))
              snd))))))))).of_eq fun x => (action_eq x.1 x.2.1 x.2.2).symm

theorem invertible_computable : CodeComputable invertible :=
  (option_any (test := fun (q : Test) (args : List Pattern) => (variableSpine? q.1.depth args).isSome)
    (site_args.comp fst)
    (option_isSome (variableSpine_computable.comp (pair (site_depth.comp (fst.comp fst)) snd)))).of_eq fun _ => rfl

theorem check_eq (d : ℕ) (known : Assignment) (q : Test) :
    check agreeing d known q =
      ((lookup known q.1.name).bind fun value => q.1.domains.bind fun ds => q.1.args.map fun args =>
        value.dependencies == ds &&
          (instantiateValue? value d q.1.depth args).any fun actual => Frame.agrees actual q.2).getD false := by
  rcases q with ⟨⟨name, depth, domains, args⟩, target⟩
  simp only [check]
  cases lookup known name <;> cases domains <;> cases args <;> rfl

theorem check_computable : CodeComputable fun x : ℕ × Assignment × Test => check agreeing x.1 x.2.1 x.2.2 := by
  have site : CodeComputable fun x : ℕ × Assignment × Test => x.2.2.1 := fst.comp (snd.comp snd)
  refine (option_getD (bindOf (fun (x : ℕ × Assignment × Test) (value : ContextualValue) =>
      x.2.2.1.domains.bind fun ds => x.2.2.1.args.map fun args => value.dependencies == ds &&
        (instantiateValue? value x.1 x.2.2.1.depth args).any fun actual => Frame.agrees actual x.2.2.2)
    (assignmentLookup_computable.comp (pair (fst.comp snd) (site_name.comp site)))
    (bindOf (fun (y : (ℕ × Assignment × Test) × ContextualValue) (ds : List TypeExpr) =>
        y.1.2.2.1.args.map fun args => y.2.dependencies == ds &&
          (instantiateValue? y.2 y.1.1 y.1.2.2.1.depth args).any fun actual => Frame.agrees actual y.1.2.2.2)
      (site_domains.comp (site.comp fst))
      (option_map (site_args.comp (site.comp (fst.comp fst)))
        (CodeComputable.and (typeListBEq.comp (pair (contextual_dependencies.comp (snd.comp (fst.comp fst)))
            (snd.comp fst)))
          (option_any ((instantiateValue_computable.comp (pair (contextual_fields.comp (snd.comp (fst.comp fst)))
              (pair (fst.comp (fst.comp (fst.comp fst))) (pair (site_depth.comp (site.comp (fst.comp (fst.comp fst))))
                snd)))).of_eq fun _ => rfl)
            (agrees_computable.comp (pair snd (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))))))))))
    (const false)).of_eq fun x => (check_eq x.1 x.2.1 x.2.2).symm

theorem solve_eq (d : ℕ) (known : Assignment) (tests : List Test) :
    solve agreeing d known tests =
      ((tests.filter invertible).foldl (fun state q => state.bind fun current =>
          ContextualMatching.Test.action agreeing d current q) (some known)).bind fun values =>
        if (tests.all fun q => invertible q || check agreeing d values q) = true then some values else none := by
  rw [← foldlM_option (ContextualMatching.Test.action agreeing d)]
  unfold solve
  cases (tests.filter invertible).foldlM (ContextualMatching.Test.action agreeing d) known with
  | none => rfl
  | some values =>
    simp only [Option.bind_some]
    change (guard ((tests.all fun q => invertible q || check agreeing d values q) = true) >>= fun _ =>
      pure values : Option Assignment) = _
    cases (tests.all fun q => invertible q || check agreeing d values q) <;> rfl

/-- **Solving observations is computable on codes.** -/
theorem solve_computable : CodeComputable fun x : ℕ × Assignment × List Test => solve agreeing x.1 x.2.1 x.2.2 :=
  (bindOf (fun (x : ℕ × Assignment × List Test) values =>
      if (x.2.2.all fun q => invertible q || check agreeing x.1 values q) = true then some values else none)
    (list_foldl (step := fun (x : ℕ × Assignment × List Test) (state : Option Assignment) (q : Test) =>
        state.bind fun current => ContextualMatching.Test.action agreeing x.1 current q)
      (list_filter (snd.comp snd) (invertible_computable.comp snd)) (option_some (fst.comp snd))
      (bindOf (fun (y : (ℕ × Assignment × List Test) × Option Assignment × Test) (current : Assignment) =>
          ContextualMatching.Test.action agreeing y.1.1 current y.2.2) (fst.comp snd)
        (action_computable.comp (pair (fst.comp (fst.comp fst)) (pair snd (snd.comp (snd.comp fst)))))))
    (CodeComputable.ite (list_all (snd.comp (snd.comp fst))
        (CodeComputable.or (invertible_computable.comp snd)
          (check_computable.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp fst) snd)))))
      (option_some snd) (const none))).of_eq fun x => (solve_eq x.1 x.2.1 x.2.2).symm

/-! ## Captured assignments -/

/-- The check of the evidence that an assignment is captured from a source: an alignment certificate for the listed
observations, which then solve to the assignment. -/
def capturedCheck (rule : RewriteRule) (spec : RuleBindingSpec) (depth : ℕ) (source : Pattern)
    (captured : Assignment) (evidence : List Test × List (Aligned × (ℕ × ℕ))) : Bool :=
  certifies (alignRules rule spec) evidence.2 (.term [] 0 rule.left source evidence.1) &&
    decide (solve agreeing depth [] evidence.1 = some captured)

/-- **Exactly the captured assignments have evidence.** -/
theorem captured_iff (rule : RewriteRule) (spec : RuleBindingSpec) (depth : ℕ) (source : Pattern)
    (captured : Assignment) :
    captured ∈ ReferenceStep.EquationClosure.captures .schematic rule spec depth source ↔
      ∃ evidence, capturedCheck rule spec depth source captured evidence = true := by
  change captured ∈ solutions agreeing rule spec depth source ↔ _
  simp only [solutions, List.mem_filterMap, capturedCheck, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨tests, aligned, solved⟩
    obtain ⟨lines, certified⟩ :=
      derivable_iff.mp ((aligned_iff (rule := rule) (spec := spec) (.term [] 0 rule.left source tests)).mpr aligned)
    exact ⟨(tests, lines), certified, solved⟩
  · rintro ⟨⟨tests, lines⟩, certified, solved⟩
    exact ⟨tests, (aligned_iff (rule := rule) (spec := spec) (.term [] 0 rule.left source tests)).mp
      (derivable_iff.mpr ⟨lines, certified⟩), solved⟩

abbrev CapturedInput := RewriteRule × RuleBindingSpec × ℕ × Pattern × Assignment ×
  (List Test × List (Aligned × (ℕ × ℕ)))

/-- **Checking capture evidence is computable on codes**, uniformly in the rule and its binding declaration. -/
theorem capturedCheck_computable : CodeComputable fun x : CapturedInput =>
    capturedCheck x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have certified := certifies_computable (rules := fun index : AlignIndex => alignRules index.1 index.2)
    Decode.aligned.injective alignRules_computable
  have evidence : CodeComputable fun x : CapturedInput => x.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  refine (CodeComputable.and (certified.comp (pair (pair fst (fst.comp snd)) (pair (snd.comp evidence)
      (alignedTerm_computable.comp (pair (const []) (pair (const 0) (pair (rule_left.comp fst)
        (pair (fst.comp (snd.comp (snd.comp snd))) (fst.comp evidence)))))))))
    ((beq_of_injective (Decoder.option Decode.assignment).injective).comp
      (pair (solve_computable.comp (pair (fst.comp (snd.comp snd)) (pair (const []) (fst.comp evidence))))
        (option_some (fst.comp (snd.comp (snd.comp (snd.comp snd)))))))).of_eq fun _ => rfl

/-! ## What a declared equation passes to its conditions -/

theorem bodies_computable : CodeComputable bodies :=
  (list_map (image := fun (_ : Assignment) (entry : String × ContextualValue) => (entry.1, entry.2.body))
    CodeComputable.id (pair (fst.comp snd) (contextual_body.comp (snd.comp snd)))).of_eq fun _ => rfl

theorem assignBody_eq (spec : RuleBindingSpec) (d : ℕ) (asgn : Assignment) (entry : String × Pattern) :
    assignBody? spec d asgn entry = (dependencies? spec entry.1).bind fun ds =>
      if entry.2.isWellScopedAt (ds.length + d) = true then assign asgn entry.1 ⟨ds, d, entry.2⟩ else none := by
  unfold assignBody?
  cases dependencies? spec entry.1 with
  | none => rfl
  | some ds =>
    simp only [Option.bind_some]
    change (guard (entry.2.isWellScopedAt (ds.length + d) = true) >>= fun _ =>
      assign asgn entry.1 ⟨ds, d, entry.2⟩ : Option Assignment) = _
    cases entry.2.isWellScopedAt (ds.length + d) <;> rfl

theorem assignBody_computable : CodeComputable fun x : RuleBindingSpec × ℕ × Assignment × (String × Pattern) =>
    assignBody? x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (bindOf (fun (x : RuleBindingSpec × ℕ × Assignment × (String × Pattern)) (ds : List TypeExpr) =>
      if x.2.2.2.2.isWellScopedAt (ds.length + x.2.1) = true then assign x.2.2.1 x.2.2.2.1 ⟨ds, x.2.1, x.2.2.2.2⟩
      else none)
    (dependencies_computable.comp (pair fst (fst.comp (snd.comp (snd.comp snd)))))
    (CodeComputable.ite (EngineCoded.isWellScopedAt_computable.comp (pair (nat_add (list_length snd)
        (fst.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
      (assign_computable.comp (pair (fst.comp (snd.comp (snd.comp fst))) (pair
        (fst.comp (snd.comp (snd.comp (snd.comp fst))))
        (contextual_mk.comp (pair snd (pair (fst.comp (snd.comp fst))
          (snd.comp (snd.comp (snd.comp (snd.comp fst))))))))))
      (const none))).of_eq fun x => (assignBody_eq x.1 x.2.1 x.2.2.1 x.2.2.2).symm

/-- **Extending captured values by the bodies a condition returns is computable on codes.** -/
theorem extendBodies_computable : CodeComputable fun x : RuleBindingSpec × ℕ × Assignment × Bindings =>
    extendBodies? x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (list_foldl (step := fun (x : RuleBindingSpec × ℕ × Assignment × Bindings) (state : Option Assignment)
      (entry : String × Pattern) => state.bind fun current => assignBody? x.1 x.2.1 current entry)
    (snd.comp (snd.comp snd)) (option_some (fst.comp (snd.comp snd)))
    (bindOf (fun (y : (RuleBindingSpec × ℕ × Assignment × Bindings) × Option Assignment × (String × Pattern))
        (current : Assignment) => assignBody? y.1.1 y.1.2.1 current y.2.2) (fst.comp snd)
      (assignBody_computable.comp (pair (fst.comp (fst.comp fst)) (pair (fst.comp (snd.comp (fst.comp fst)))
        (pair snd (snd.comp (snd.comp fst)))))))).of_eq fun x => by
    unfold extendBodies?
    rw [foldlM_option]

/-- **The frame of the conditions of a declared equation is computable on codes.** -/
theorem guardFrame_computable : CodeComputable₂ (ReferenceStep.EquationClosure.guardFrame .schematic) :=
  (frame_mk.comp (pair (sitesOf_computable.comp (pair (apply (const "")
      (list_map (image := fun (_ : RewriteRule × RuleBindingSpec) (entry : String × List TypeExpr) =>
          Pattern.multiLambda entry.2.length [] (.fvar entry.1)) (spec_dependencies.comp snd)
        (multiLambda (list_length (snd.comp snd)) (const []) (EngineCoded.fvar_computable.comp (fst.comp snd)))))
      (rule_premises.comp fst)))
    (pair (option_some (address_mk.comp (pair fst (pair snd (pair (const 0) (pair (const 0) (pair (const [])
      (const ReferenceStep.BindingPlace.parameters))))))))
      (const 0)))).of_eq fun _ => rfl

#print axioms aligned_iff
#print axioms alignRules_computable
#print axioms solve_computable
#print axioms captured_iff
#print axioms capturedCheck_computable
#print axioms extendBodies_computable
#print axioms guardFrame_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
