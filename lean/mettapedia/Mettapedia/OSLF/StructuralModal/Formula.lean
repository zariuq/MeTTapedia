module

public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# Structural and modal formulas derived from a language

OSLF derives a language's behavioural modalities from its own reduction
relation — `langDiamond` and `langBox` in `TypeSynthesis`, with their Galois
connection falling out automatically.  What that leaves unsaid is the
*spatial* half: the types that come from the term grammar rather than from
reduction, and how the two combine.

This module takes the first step of OSLF → structural-modal formula theory by naming that
combined type language and giving it a semantics, and then answering the
question the language-purity work needs:

> Which typing judgments are *derived* from a `LanguageDef.Source`, and which are
> genuinely authored information?

The answer is a construction rather than a judgement call.

* **Structural-modal formulas are derived.**  `satisfies_congr` shows the whole semantics
  depends on the language **only through its step relation** — spatial
  formers from the constructors, modal formers from reduction, nothing else.
  So a structural-modal formula is a *view* of the core fields, never extension data.

* **Authored typing is not.**  `authored_typing_not_determined_by_language`
  exhibits two different typing relations over one and the same language.
  Typing therefore does not factor through the `LanguageDef.Source`, which is
  exactly what makes an authored type system genuine new information rather
  than a redundant restatement.

Those two together are the derivable/residual boundary the extension
architecture needs, and they are the reason a proof calculus belongs in a
fibre over the core rather than inside it: the part that *is* determined is
already available without being stored, and the part that is stored is
provably not determined.
-/


@[expose] public section

namespace Mettapedia.OSLF.StructuralModal

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.DerivedModalities
open Mettapedia.GSLT.Core.NonFactorization

/-! ## The structural-modal formula language

Spatial formers name a constructor and constrain its arguments; modal formers
reuse the operators OSLF already derives; the rest is ordinary propositional
structure. -/

/-- A type of the structural-modal layer of some language. -/
inductive Formula where
  /-- Every term. -/
  | top
  /-- No term. -/
  | bot
  /-- Both. -/
  | and (left right : Formula)
  /-- Either. -/
  | or (left right : Formula)
  /-- **Spatial**: headed by a named constructor, with typed arguments. -/
  | headed (constructor : String) (arguments : List Formula)
  /-- **Behavioural**: some successor satisfies the inner type. -/
  | diamond (inner : Formula)
  /-- **Behavioural**: every predecessor satisfies the inner type. -/
  | box (inner : Formula)
  /-- **Spatial**: the empty collection of the given kind.  Without it no
  formula is satisfied by a terminated process, so a generated scope has no
  base case. -/
  | emptyColl (kind : CollType)
  /-- **Spatial**: a collection of the given kind that splits into two parts
  satisfying the two sub-formulas — the cut.  Neither this nor `emptyColl` is
  derivable from the rest: `collections_indistinguishable` proves that with
  nothing reducing, every other former either ignores the term or matches an
  application node, so no formula of the remaining language separates any two
  collections at all.

  Read here on the term as written, which is what the span-only interface can
  say; read modulo the equations of a presentation it is the separating
  conjunction, which is where the tag's permutation law enters. -/
  | cut (kind : CollType) (left right : Formula)
deriving Repr

mutual

/-- Structural-modal satisfaction over an explicit reduction span.  This is the
interpretation-independent core: syntactic, reflective, logic-backed, and
other lawful rule interpretations can all supply their own span without
changing the structural-modal formula language. -/
def satisfiesOver (span : ReductionSpan Pattern) : Formula → Pattern → Prop
  | .top, _ => True
  | .bot, _ => False
  | .and left right, pattern =>
      satisfiesOver span left pattern ∧ satisfiesOver span right pattern
  | .or left right, pattern =>
      satisfiesOver span left pattern ∨ satisfiesOver span right pattern
  | .headed constructor arguments, pattern =>
      ∃ children : List Pattern,
        pattern = .apply constructor children ∧
          satisfiesAllOver span arguments children
  | .diamond inner, pattern =>
      derivedDiamond span (satisfiesOver span inner) pattern
  | .box inner, pattern =>
      derivedBox span (satisfiesOver span inner) pattern
  | .emptyColl kind, pattern => pattern = .collection kind [] none
  | .cut kind left right, pattern =>
      ∃ leftElements rightElements : List Pattern,
        pattern = .collection kind (leftElements ++ rightElements) none ∧
          satisfiesOver span left (.collection kind leftElements none) ∧
          satisfiesOver span right (.collection kind rightElements none)

/-- Pointwise inhabitation of an argument vector. -/
def satisfiesAllOver (span : ReductionSpan Pattern) :
    List Formula → List Pattern → Prop
  | [], [] => True
  | argument :: arguments, child :: children =>
      satisfiesOver span argument child ∧
        satisfiesAllOver span arguments children
  | _, _ => False

end

/-- Structural-modal satisfaction for a language under an explicit relation
environment.  The environment is part of the interpreted reduction span; it
is not stored as a second native-type authority. -/
def satisfiesUsing (relEnv : MeTTaIL.Engine.RelationEnv)
    (lang : LanguageDef.Source) : Formula → Pattern → Prop :=
  satisfiesOver (langSpanUsing relEnv lang)

/-- Pointwise structural-modal satisfaction under an explicit relation environment. -/
def satisfiesAllUsing (relEnv : MeTTaIL.Engine.RelationEnv)
    (lang : LanguageDef.Source) : List Formula → List Pattern → Prop :=
  satisfiesAllOver (langSpanUsing relEnv lang)

/-- What it means for a pattern to inhabit a structural-modal formula under the default
empty relation environment. -/
def satisfies (lang : LanguageDef.Source) : Formula → Pattern → Prop :=
  satisfiesUsing MeTTaIL.Engine.RelationEnv.empty lang

/-- Pointwise default inhabitation of an argument vector. -/
def satisfiesAll (lang : LanguageDef.Source) : List Formula → List Pattern → Prop :=
  satisfiesAllUsing MeTTaIL.Engine.RelationEnv.empty lang

/-! ## Proof-relevant certificates for the finitary native fragment

`top`, conjunction, disjunction, spatial heads, and `diamond` have finite
positive witnesses.  A diamond certificate retains the exact reduction edge
and the certificate for its target.  There is deliberately no constructor for
`bot` or `box`: arbitrary predecessor-universality requires a separate finite
enumeration, invariant, or coinductive certificate rather than an unchecked
claim. -/

mutual

/-- A finite positive certificate for structural-modal satisfaction. -/
inductive Certificate (span : ReductionSpan Pattern) :
    Formula → Pattern → Type where
  | top (pattern : Pattern) : Certificate span .top pattern
  | and {left right pattern}
      (leftEvidence : Certificate span left pattern)
      (rightEvidence : Certificate span right pattern) :
      Certificate span (.and left right) pattern
  | orLeft {left right pattern}
      (evidence : Certificate span left pattern) :
      Certificate span (.or left right) pattern
  | orRight {left right pattern}
      (evidence : Certificate span right pattern) :
      Certificate span (.or left right) pattern
  | headed (constructor : String) (arguments : List Formula)
      (pattern : Pattern) (children : List Pattern)
      (shape : pattern = .apply constructor children)
      (childrenEvidence : CertificateAll span arguments children) :
      Certificate span (.headed constructor arguments) pattern
  | diamond {inner source}
      (edge : span.Edge)
      (sourceEq : span.source edge = source)
      (targetEvidence : Certificate span inner (span.target edge)) :
      Certificate span (.diamond inner) source
  | emptyColl (kind : CollType) (pattern : Pattern)
      (shape : pattern = .collection kind [] none) :
      Certificate span (.emptyColl kind) pattern
  | cut {left right} (kind : CollType) (pattern : Pattern)
      (leftElements rightElements : List Pattern)
      (shape : pattern = .collection kind (leftElements ++ rightElements) none)
      (leftEvidence : Certificate span left (.collection kind leftElements none))
      (rightEvidence : Certificate span right (.collection kind rightElements none)) :
      Certificate span (.cut kind left right) pattern

/-- Pointwise finite certificates for a spatial argument vector. -/
inductive CertificateAll (span : ReductionSpan Pattern) :
    List Formula → List Pattern → Type where
  | nil : CertificateAll span [] []
  | cons {argument arguments child children}
      (head : Certificate span argument child)
      (tail : CertificateAll span arguments children) :
      CertificateAll span (argument :: arguments) (child :: children)

end

mutual

/-- Every finite structural-modal certificate denotes true structural-modal satisfaction. -/
theorem Certificate.sound {span : ReductionSpan Pattern} :
    ∀ {formula pattern}, Certificate span formula pattern →
      satisfiesOver span formula pattern
  | _, _, .top _ => trivial
  | _, _, .and leftEvidence rightEvidence =>
      ⟨leftEvidence.sound, rightEvidence.sound⟩
  | _, _, .orLeft evidence => Or.inl evidence.sound
  | _, _, .orRight evidence => Or.inr evidence.sound
  | _, _, .headed _ _ _ children shape childrenEvidence =>
      ⟨children, shape, childrenEvidence.sound⟩
  | _, _, .diamond edge sourceEq targetEvidence => by
      exact ⟨edge, sourceEq, targetEvidence.sound⟩
  | _, _, .emptyColl _ _ shape => shape
  | _, _, .cut _ _ leftElements rightElements shape leftEvidence rightEvidence =>
      ⟨leftElements, rightElements, shape, leftEvidence.sound, rightEvidence.sound⟩

/-- Pointwise certificate soundness. -/
theorem CertificateAll.sound {span : ReductionSpan Pattern} :
    ∀ {arguments children}, CertificateAll span arguments children →
      satisfiesAllOver span arguments children
  | _, _, .nil => trivial
  | _, _, .cons head tail => ⟨head.sound, tail.sound⟩

end

/-- `bot` has no positive structural-modal certificate. -/
theorem bot_not_certifiable (span : ReductionSpan Pattern) (pattern : Pattern) :
    IsEmpty (Certificate span .bot pattern) :=
  ⟨fun evidence => nomatch evidence⟩

/-- `box` is intentionally outside the finite positive certificate fragment.
Its admission requires a separately checked completeness witness. -/
theorem box_not_certifiable (span : ReductionSpan Pattern)
    (inner : Formula) (pattern : Pattern) :
    IsEmpty (Certificate span (.box inner) pattern) :=
  ⟨fun evidence => nomatch evidence⟩

mutual

/-- Executable membership in the finite positive-certificate fragment.  `bot`
is part of the syntax (and has no inhabitants); `box` is rejected because its
universal predecessor obligation needs additional completeness evidence. -/
def Formula.finitelyCertifiable : Formula → Bool
  | .top | .bot => true
  | .and left right | .or left right =>
      left.finitelyCertifiable && right.finitelyCertifiable
  | .headed _ arguments => formulasFinitelyCertifiable arguments
  | .diamond inner => inner.finitelyCertifiable
  | .box _ => false
  | .emptyColl _ => true
  | .cut _ left right =>
      left.finitelyCertifiable && right.finitelyCertifiable

def formulasFinitelyCertifiable : List Formula → Bool
  | [] => true
  | formula :: formulas =>
      formula.finitelyCertifiable &&
        formulasFinitelyCertifiable formulas

end

mutual

/-- Completeness of finite positive certificates on their admitted fragment. -/
theorem Certificate.complete {span : ReductionSpan Pattern} :
    ∀ (formula : Formula) (pattern : Pattern),
      formula.finitelyCertifiable = true →
      satisfiesOver span formula pattern →
      Nonempty (Certificate span formula pattern)
  | .top, pattern, _, _ => ⟨.top pattern⟩
  | .bot, _, _, inhabited => False.elim inhabited
  | .and left right, pattern, supported, inhabited => by
      simp only [Formula.finitelyCertifiable, Bool.and_eq_true] at supported
      obtain ⟨leftEvidence⟩ :=
        Certificate.complete left pattern supported.1 inhabited.1
      obtain ⟨rightEvidence⟩ :=
        Certificate.complete right pattern supported.2 inhabited.2
      exact ⟨.and leftEvidence rightEvidence⟩
  | .or left right, pattern, supported, inhabited => by
      simp only [Formula.finitelyCertifiable, Bool.and_eq_true] at supported
      rcases inhabited with leftInhabited | rightInhabited
      · obtain ⟨evidence⟩ :=
          Certificate.complete left pattern supported.1 leftInhabited
        exact ⟨.orLeft evidence⟩
      · obtain ⟨evidence⟩ :=
          Certificate.complete right pattern supported.2 rightInhabited
        exact ⟨.orRight evidence⟩
  | .headed constructor arguments, pattern, supported, inhabited => by
      obtain ⟨children, shape, childrenInhabited⟩ := inhabited
      obtain ⟨childrenEvidence⟩ :=
        CertificateAll.complete arguments children supported childrenInhabited
      exact ⟨.headed constructor arguments pattern children shape
        childrenEvidence⟩
  | .diamond inner, source, supported, inhabited => by
      obtain ⟨edge, sourceEq, targetInhabited⟩ := inhabited
      obtain ⟨targetEvidence⟩ :=
        Certificate.complete inner (span.target edge) supported targetInhabited
      exact ⟨.diamond edge sourceEq targetEvidence⟩
  | .box _, _, supported, _ => by
      simp [Formula.finitelyCertifiable] at supported
  | .emptyColl kind, pattern, _, inhabited => ⟨.emptyColl kind pattern inhabited⟩
  | .cut kind left right, pattern, supported, inhabited => by
      simp only [Formula.finitelyCertifiable, Bool.and_eq_true] at supported
      obtain ⟨leftElements, rightElements, shape, leftInhabited, rightInhabited⟩ :=
        inhabited
      obtain ⟨leftEvidence⟩ :=
        Certificate.complete left (.collection kind leftElements none)
          supported.1 leftInhabited
      obtain ⟨rightEvidence⟩ :=
        Certificate.complete right (.collection kind rightElements none)
          supported.2 rightInhabited
      exact ⟨.cut kind pattern leftElements rightElements shape leftEvidence
        rightEvidence⟩

/-- Pointwise completeness for finite spatial argument vectors. -/
theorem CertificateAll.complete {span : ReductionSpan Pattern} :
    ∀ (arguments : List Formula) (children : List Pattern),
      formulasFinitelyCertifiable arguments = true →
      satisfiesAllOver span arguments children →
      Nonempty (CertificateAll span arguments children)
  | [], [], _, _ => ⟨.nil⟩
  | [], _ :: _, _, inhabited => False.elim inhabited
  | _ :: _, [], _, inhabited => False.elim inhabited
  | argument :: arguments, child :: children, supported, inhabited => by
      simp only [formulasFinitelyCertifiable, Bool.and_eq_true] at supported
      obtain ⟨headEvidence⟩ :=
        Certificate.complete argument child supported.1 inhabited.1
      obtain ⟨tailEvidence⟩ :=
        CertificateAll.complete arguments children supported.2 inhabited.2
      exact ⟨.cons headEvidence tailEvidence⟩

end


/-! ### Multiplicity boundary of propositional native modalities -/

def oneEdgeSpan (source target : Pattern) : ReductionSpan Pattern where
  Edge := Unit
  source := fun _ => source
  target := fun _ => target

def twoEdgeSpan (source target : Pattern) : ReductionSpan Pattern where
  Edge := Bool
  source := fun _ => source
  target := fun _ => target

/-- Native diamond sees existence, not how many occurrence edges witness it.
An exact-bag executor must therefore retain multiplicity separately rather
than treating native satisfaction as its result carrier. -/
theorem diamond_forgets_edge_multiplicity (source target : Pattern) :
    satisfiesOver (oneEdgeSpan source target) (.diamond .top) source ↔
      satisfiesOver (twoEdgeSpan source target) (.diamond .top) source := by
  simp [satisfiesOver, derivedDiamond, di, pb, oneEdgeSpan, twoEdgeSpan]

/-- The two spans identified by the diamond observation genuinely contain
different numbers of occurrence edges. -/
theorem diamond_equal_but_edge_counts_differ (source target : Pattern) :
    (satisfiesOver (oneEdgeSpan source target) (.diamond .top) source ↔
      satisfiesOver (twoEdgeSpan source target) (.diamond .top) source) ∧
      Fintype.card Unit ≠ Fintype.card Bool := by
  exact ⟨diamond_forgets_edge_multiplicity source target, by decide⟩

/-! ## Spatial keys usable by compilers -/

/-- The constructor and arity visible in a spatial structural-modal formula. -/
structure HeadSignature where
  constructor : String
  arity : Nat
deriving Repr, DecidableEq

/-- Extract a dispatch key from the outermost spatial type.  Compound and
behavioural types are not guessed through: an optimizer may fall back when no
exact outer head is available. -/
def Formula.headSignature? : Formula → Option HeadSignature
  | .headed constructor arguments => some ⟨constructor, arguments.length⟩
  | _ => none

/-- Extract the same key directly from an application pattern. -/
def patternHeadSignature? : Pattern → Option HeadSignature
  | .apply constructor arguments => some ⟨constructor, arguments.length⟩
  | _ => none

/-- Satisfaction of a spatial type supplies an exact constructor/arity key.
This is the no-false-negative fact needed by a head-indexed compiler. -/
theorem patternHeadSignature_of_satisfiesOver_headed
    (span : ReductionSpan Pattern) (constructor : String)
    (arguments : List Formula) (pattern : Pattern)
    (inhabited : satisfiesOver span (.headed constructor arguments) pattern) :
    patternHeadSignature? pattern =
      some ⟨constructor, arguments.length⟩ := by
  rcases inhabited with ⟨children, rfl, childrenInhabited⟩
  have sameLength : children.length = arguments.length := by
    induction arguments generalizing children with
    | nil =>
        cases children <;> simp_all [satisfiesAllOver]
    | cons argument arguments inductionHypothesis =>
        cases children with
        | nil => simp [satisfiesAllOver] at childrenInhabited
        | cons child children =>
            simp only [satisfiesAllOver] at childrenInhabited
            simp [inductionHypothesis children childrenInhabited.2]
  simp [patternHeadSignature?, sameLength]

/-! ## The spatial fragment is generated by the term grammar -/

/-- Every declared constructor yields a structural-modal formula: the terms headed by it,
with unconstrained arguments.  This is the sense in which the spatial half of
the theory is *read off* the language rather than written. -/
def constructorFormulas (lang : LanguageDef.Source) : List Formula :=
  lang.terms.map fun rule =>
    Formula.headed rule.label (rule.params.map fun _ => Formula.top)

/-- **The spatial fragment factors through `terms`.**  Two languages with the
same constructors generate the same spatial types, so nothing else about a
language contributes to them. -/
theorem constructorFormulas_factors_through_terms {first second : LanguageDef.Source}
    (sameTerms : first.terms = second.terms) :
    constructorFormulas first = constructorFormulas second := by
  simp [constructorFormulas, sameTerms]

/-- Stated as a factorization in the criterion's own vocabulary. -/
theorem constructorFormulas_factors : Factors LanguageDef.Source.terms constructorFormulas :=
  ⟨fun terms => terms.map fun rule =>
      Formula.headed rule.label (rule.params.map fun _ => Formula.top),
    fun _ => rfl⟩

/-! ## The whole theory depends only on the step relation

The modal half is delegated to `langDiamond`/`langBox`, which are derived
from reduction.  So the entire semantics is a function of the reduction
relation together with the constructors — and of nothing else a language
carries. -/

/-- **Structural-modal satisfaction is determined by the step relation.**  Two languages
whose derived reductions agree assign every structural-modal formula the same meaning.
Since `langDiamond` and `langBox` are themselves derived, this says the native
theory adds no information to the language: it is a view. -/
theorem satisfies_congr {first second : LanguageDef.Source}
    (sameStep : langSpan first = langSpan second) :
    ∀ (formula : Formula) (pattern : Pattern),
      satisfies first formula pattern ↔ satisfies second formula pattern := by
  intro formula pattern
  change satisfiesOver (langSpan first) formula pattern ↔
    satisfiesOver (langSpan second) formula pattern
  rw [sameStep]

theorem satisfiesAll_congr {first second : LanguageDef.Source}
    (sameStep : langSpan first = langSpan second) :
    ∀ (arguments : List Formula) (children : List Pattern),
      satisfiesAll first arguments children ↔ satisfiesAll second arguments children := by
  intro arguments children
  change satisfiesAllOver (langSpan first) arguments children ↔
    satisfiesAllOver (langSpan second) arguments children
  rw [sameStep]

/-! ## Authored typing is not determined by the language

The complementary half, and the reason a proof calculus is genuine extension
data rather than a redundant restatement. -/

/-- A typing relation over a fixed language: which terms have which types. -/
abbrev AuthoredTyping := Pattern → Pattern → Prop

/-- Two authored typings over one language. -/
def permissiveTyping : AuthoredTyping := fun _ _ => True

def restrictiveTyping : AuthoredTyping := fun _ _ => False

theorem authored_typings_differ : permissiveTyping ≠ restrictiveTyping := by
  intro equal
  have applied : permissiveTyping (.apply "x" []) (.apply "T" []) =
      restrictiveTyping (.apply "x" []) (.apply "T" []) := by rw [equal]
  simp [permissiveTyping, restrictiveTyping] at applied

/-- Pairing a typing with the language it is authored over. -/
abbrev TypedLanguage := LanguageDef.Source × AuthoredTyping

/-- Two typed languages sharing one language and differing in their typing. -/
def authoredFiber (lang : LanguageDef.Source) :
    NonTrivialFiber (fun typed : TypedLanguage => typed.1) (fun typed => typed.2) where
  left := (lang, permissiveTyping)
  right := (lang, restrictiveTyping)
  sameShadow := rfl
  differentValue := authored_typings_differ

/-- **Authored typing does not factor through the language.**  So a type
system written by a user is genuine new information: no function of the
`LanguageDef.Source` recovers it, and it therefore belongs in a fibre over the core
rather than inside it. -/
theorem authored_typing_not_determined_by_language (lang : LanguageDef.Source) :
    ¬ Factors (fun typed : TypedLanguage => typed.1) (fun typed => typed.2) :=
  (authoredFiber lang).not_factors

/-- **The boundary, stated once.**  What the structural-modal layer says is derived —
determined by the constructors and the step relation.  What a user authors is
not.  The first needs no storage; the second is exactly what an extension
must carry. -/
theorem derived_and_authored_boundary (lang : LanguageDef.Source) :
    Factors LanguageDef.Source.terms constructorFormulas ∧
      ¬ Factors (fun typed : TypedLanguage => typed.1) (fun typed => typed.2) :=
  ⟨constructorFormulas_factors, authored_typing_not_determined_by_language lang⟩

end Mettapedia.OSLF.StructuralModal
