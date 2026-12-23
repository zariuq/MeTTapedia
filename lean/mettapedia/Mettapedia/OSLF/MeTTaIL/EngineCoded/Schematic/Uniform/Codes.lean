module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Providers

/-!
# Codes for rules, premises, binding declarations, frames and passages

The public checker reads a language through its rules: their left and right sides, premises and binding
declarations, and the frames and passages it computes from them. Each of these is coded by the codes of its fields,
a constructor by a tag paired with its fields. Reading a field (`rule_fields`, `frame_fields`, …), building a value
from its fields, and a definition by cases (`premise_cases`, `passage_cases`, `site_cases`) are computable on codes.
Numbers are read back as these values, computably on codes, in `Uniform.Decoding`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Frame Address BindingPlace Passage)
open CodeComputable

instance : Coded TypeExpr := ⟨typeExprCode⟩

/-- The code of a site of a rule. -/
def siteCode : RulePatternSite → ℕ
  | .left => Nat.pair 0 0
  | .right => Nat.pair 1 0
  | .premise index quantifiers argument => Nat.pair 2 (Nat.pair index (Nat.pair quantifiers argument))

instance : Coded RulePatternSite := ⟨siteCode⟩

instance : Coded MetavariableOccurrence := ⟨fun o => code (o.name, o.site, o.path, o.arguments)⟩

instance : Coded RuleBindingSpec := ⟨fun s => code (s.dependencies, s.occurrences)⟩

instance : Coded FreshnessCondition := ⟨fun c => code (c.varName, c.term)⟩

instance : Coded ScopedStepPremise := ⟨fun p => code (p.binders, p.resultType, p.source, p.target)⟩

/-- The code of a premise. -/
def premiseCode : Premise → ℕ
  | .freshness condition => Nat.pair 0 (code condition)
  | .congruence source target => Nat.pair 1 (code (source, target))
  | .scopedStep step => Nat.pair 2 (code step)
  | .relationQuery name arguments => Nat.pair 3 (code (name, arguments))
  | .forAll collection parameter body => Nat.pair 4 (Nat.pair (code collection) (Nat.pair (code parameter)
      (premiseCode body)))

instance : Coded Premise := ⟨premiseCode⟩

instance : Coded RewriteRule :=
  ⟨fun r => code (r.name, r.typeContext, r.premises, r.left, r.right, r.bindings)⟩

/-- The code of a binding place. -/
def placeCode : BindingPlace → ℕ
  | .occurrence => 0
  | .parameters => 1

instance : Coded BindingPlace := ⟨placeCode⟩

instance : Coded Address := ⟨fun a => code (a.rule, a.spec, a.index, a.nested, a.locals, a.place)⟩

instance : Coded Frame := ⟨fun f => code (f.sites, f.address, f.depth)⟩

/-- The code of a passage. -/
def passageCode : Passage → ℕ
  | .keep => Nat.pair 0 0
  | .move capture use => Nat.pair 1 (Nat.pair capture use)
  | .apply dependencies depth arguments target parameters outer =>
      Nat.pair 2 (code (dependencies, depth, arguments, target, parameters, outer))
  | .blocked => Nat.pair 3 0

instance : Coded Passage := ⟨passageCode⟩

/-! ## Injective codes -/

theorem code_site (site : RulePatternSite) : code site = siteCode site := rfl
theorem code_place (place : BindingPlace) : code place = placeCode place := rfl
theorem code_passage (passage : Passage) : code passage = passageCode passage := rfl

theorem site_injective : Function.Injective (code : RulePatternSite → ℕ) := by
  intro a b same
  rw [code_site, code_site] at same
  cases a <;> cases b <;> simp_all [siteCode, Nat.pair_eq_pair]

theorem place_injective : Function.Injective (code : BindingPlace → ℕ) := by
  intro a b same
  rw [code_place, code_place] at same
  cases a <;> cases b <;> simp_all [placeCode]

theorem siteBEq : CodeComputable₂ fun a b : RulePatternSite => a == b :=
  (beq_of_injective site_injective).of_eq fun _ => Bool.eq_iff_iff.mpr (by simp)

theorem natListBEq : CodeComputable₂ fun left right : List ℕ => left == right :=
  (beq_of_injective (list_code_injective (fun _ _ same => same))).of_eq fun _ => Bool.eq_iff_iff.mpr (by simp)

/-! ## Fields -/

variable {α β : Type} [Coded α] [Coded β]

theorem rule_fields : CodeComputable fun r : RewriteRule => (r.name, r.typeContext, r.premises, r.left, r.right,
    r.bindings) := ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem rule_name : CodeComputable fun r : RewriteRule => r.name := fst.comp rule_fields
theorem rule_premises : CodeComputable fun r : RewriteRule => r.premises := (fst.comp (snd.comp snd)).comp rule_fields
theorem rule_left : CodeComputable fun r : RewriteRule => r.left :=
  (fst.comp (snd.comp (snd.comp snd))).comp rule_fields
theorem rule_right : CodeComputable fun r : RewriteRule => r.right :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp rule_fields
theorem rule_bindings : CodeComputable fun r : RewriteRule => r.bindings :=
  (snd.comp (snd.comp (snd.comp (snd.comp snd)))).comp rule_fields

theorem spec_dependencies : CodeComputable fun s : RuleBindingSpec => s.dependencies :=
  fst.comp (⟨fun n => n, Computable.id, fun _ => rfl⟩ : CodeComputable fun s : RuleBindingSpec =>
    (s.dependencies, s.occurrences))
theorem spec_occurrences : CodeComputable fun s : RuleBindingSpec => s.occurrences :=
  snd.comp (⟨fun n => n, Computable.id, fun _ => rfl⟩ : CodeComputable fun s : RuleBindingSpec =>
    (s.dependencies, s.occurrences))
theorem spec_mk : CodeComputable fun x : List (String × List TypeExpr) × List MetavariableOccurrence =>
    ({ dependencies := x.1, occurrences := x.2 } : RuleBindingSpec) := ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem occurrence_fields : CodeComputable fun o : MetavariableOccurrence => (o.name, o.site, o.path, o.arguments) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem occurrence_name : CodeComputable fun o : MetavariableOccurrence => o.name := fst.comp occurrence_fields
theorem occurrence_site : CodeComputable fun o : MetavariableOccurrence => o.site :=
  (fst.comp snd).comp occurrence_fields
theorem occurrence_path : CodeComputable fun o : MetavariableOccurrence => o.path :=
  (fst.comp (snd.comp snd)).comp occurrence_fields
theorem occurrence_arguments : CodeComputable fun o : MetavariableOccurrence => o.arguments :=
  (snd.comp (snd.comp snd)).comp occurrence_fields
theorem occurrence_mk : CodeComputable fun x : String × RulePatternSite × List ℕ × List Pattern =>
    ({ name := x.1, site := x.2.1, path := x.2.2.1, arguments := x.2.2.2 } : MetavariableOccurrence) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem fresh_fields : CodeComputable fun c : FreshnessCondition => (c.varName, c.term) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem scoped_fields : CodeComputable fun p : ScopedStepPremise => (p.binders, p.resultType, p.source, p.target) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem address_fields : CodeComputable fun a : Address => (a.rule, a.spec, a.index, a.nested, a.locals, a.place) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem address_mk : CodeComputable fun x : RewriteRule × RuleBindingSpec × ℕ × ℕ × List String × BindingPlace =>
    ({ rule := x.1, spec := x.2.1, index := x.2.2.1, nested := x.2.2.2.1, locals := x.2.2.2.2.1,
       place := x.2.2.2.2.2 } : Address) := ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem address_rule : CodeComputable fun a : Address => a.rule := fst.comp address_fields
theorem address_spec : CodeComputable fun a : Address => a.spec := (fst.comp snd).comp address_fields
theorem address_index : CodeComputable fun a : Address => a.index := (fst.comp (snd.comp snd)).comp address_fields
theorem address_nested : CodeComputable fun a : Address => a.nested :=
  (fst.comp (snd.comp (snd.comp snd))).comp address_fields
theorem address_locals : CodeComputable fun a : Address => a.locals :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp address_fields
theorem address_place : CodeComputable fun a : Address => a.place :=
  (snd.comp (snd.comp (snd.comp (snd.comp snd)))).comp address_fields

theorem frame_fields : CodeComputable fun f : Frame => (f.sites, f.address, f.depth) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem frame_mk : CodeComputable fun x : Pattern × Option Address × ℕ =>
    ({ sites := x.1, address := x.2.1, depth := x.2.2 } : Frame) := ⟨fun n => n, Computable.id, fun _ => rfl⟩
theorem frame_sites : CodeComputable fun f : Frame => f.sites := fst.comp frame_fields
theorem frame_address : CodeComputable fun f : Frame => f.address := (fst.comp snd).comp frame_fields
theorem frame_depth : CodeComputable fun f : Frame => f.depth := (snd.comp snd).comp frame_fields

/-! ## Cases -/

private theorem tagOf {track : ℕ → ℕ} (computable : Computable track) :
    Computable fun n => (track n).unpair.1 :=
  Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp computable)

private theorem fieldsOf {track : ℕ → ℕ} (computable : Computable track) :
    Computable fun n => Nat.pair n (track n).unpair.2 :=
  Primrec₂.natPair.to_comp.comp Computable.id (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp computable))

/-- Cases on a site. -/
def caseSite {γ : Type} (onLeft onRight : γ) (onPremise : ℕ → ℕ → ℕ → γ) : RulePatternSite → γ
  | .left => onLeft
  | .right => onRight
  | .premise index quantifiers argument => onPremise index quantifiers argument

theorem site_cases {γ : Type} [Coded γ] {site : α → RulePatternSite} {onLeft onRight : α → γ}
    {onPremise : α → ℕ → ℕ → ℕ → γ} (hSite : CodeComputable site) (hLeft : CodeComputable onLeft)
    (hRight : CodeComputable onRight)
    (hPremise : CodeComputable fun x : α × ℕ × ℕ × ℕ => onPremise x.1 x.2.1 x.2.2.1 x.2.2.2) :
    CodeComputable fun a => caseSite (onLeft a) (onRight a) (onPremise a) (site a) := by
  obtain ⟨trackSite, computableSite, tracksSite⟩ := hSite
  obtain ⟨t0, c0, h0⟩ := hLeft
  obtain ⟨t1, c1, h1⟩ := hRight
  obtain ⟨t2, c2, h2⟩ := hPremise
  refine ⟨fun n => _root_.cond ((trackSite n).unpair.1 == 0) (t0 n)
      (_root_.cond ((trackSite n).unpair.1 == 1) (t1 n) (t2 (Nat.pair n (trackSite n).unpair.2))), ?_, ?_⟩
  · exact Computable.cond ((Primrec.beq.to_comp).comp (tagOf computableSite) (Computable.const 0)) c0
      (Computable.cond ((Primrec.beq.to_comp).comp (tagOf computableSite) (Computable.const 1)) c1
        (c2.comp (fieldsOf computableSite)))
  · intro a
    beta_reduce
    rw [tracksSite]
    cases site a with
    | left => simpa [code_site, siteCode, caseSite] using h0 a
    | right => simpa [code_site, siteCode, caseSite] using h1 a
    | premise index quantifiers argument =>
        simpa [code_site, siteCode, caseSite, code_pair] using h2 (a, index, quantifiers, argument)

/-- Cases on a premise. -/
def casePremise {γ : Type} (onFresh : FreshnessCondition → γ) (onCongruence : Pattern → Pattern → γ)
    (onScoped : ScopedStepPremise → γ) (onQuery : String → List Pattern → γ)
    (onForAll : String → String → Premise → γ) : Premise → γ
  | .freshness condition => onFresh condition
  | .congruence source target => onCongruence source target
  | .scopedStep step => onScoped step
  | .relationQuery name arguments => onQuery name arguments
  | .forAll collection parameter body => onForAll collection parameter body

theorem code_premise (premise : Premise) : code premise = premiseCode premise := rfl

theorem premise_cases {γ : Type} [Coded γ] {premise : α → Premise} {onFresh : α → FreshnessCondition → γ}
    {onCongruence : α → Pattern → Pattern → γ} {onScoped : α → ScopedStepPremise → γ}
    {onQuery : α → String → List Pattern → γ} {onForAll : α → String → String → Premise → γ}
    (hPremise : CodeComputable premise) (hFresh : CodeComputable₂ onFresh)
    (hCongruence : CodeComputable fun x : α × Pattern × Pattern => onCongruence x.1 x.2.1 x.2.2)
    (hScoped : CodeComputable₂ onScoped)
    (hQuery : CodeComputable fun x : α × String × List Pattern => onQuery x.1 x.2.1 x.2.2)
    (hForAll : CodeComputable fun x : α × String × String × Premise => onForAll x.1 x.2.1 x.2.2.1 x.2.2.2) :
    CodeComputable fun a => casePremise (onFresh a) (onCongruence a) (onScoped a) (onQuery a) (onForAll a)
      (premise a) := by
  obtain ⟨trackPremise, computablePremise, tracksPremise⟩ := hPremise
  obtain ⟨t0, c0, h0⟩ := hFresh
  obtain ⟨t1, c1, h1⟩ := hCongruence
  obtain ⟨t2, c2, h2⟩ := hScoped
  obtain ⟨t3, c3, h3⟩ := hQuery
  obtain ⟨t4, c4, h4⟩ := hForAll
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackPremise n).unpair.2
  have isTag : ∀ value : ℕ, Computable fun n => (trackPremise n).unpair.1 == value :=
    fun value => (Primrec.beq.to_comp).comp (tagOf computablePremise) (Computable.const value)
  refine ⟨fun n => _root_.cond ((trackPremise n).unpair.1 == 0) (t0 (fields n))
      (_root_.cond ((trackPremise n).unpair.1 == 1) (t1 (fields n))
      (_root_.cond ((trackPremise n).unpair.1 == 2) (t2 (fields n))
      (_root_.cond ((trackPremise n).unpair.1 == 3) (t3 (fields n)) (t4 (fields n))))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) (c0.comp (fieldsOf computablePremise))
      (Computable.cond (isTag 1) (c1.comp (fieldsOf computablePremise))
      (Computable.cond (isTag 2) (c2.comp (fieldsOf computablePremise))
      (Computable.cond (isTag 3) (c3.comp (fieldsOf computablePremise)) (c4.comp (fieldsOf computablePremise)))))
  · intro a
    beta_reduce
    simp only [fields]
    rw [tracksPremise]
    cases premise a with
    | freshness condition => simpa [code_premise, premiseCode, casePremise, code_pair] using h0 (a, condition)
    | congruence source target =>
        simpa [code_premise, premiseCode, casePremise, code_pair] using h1 (a, source, target)
    | scopedStep step => simpa [code_premise, premiseCode, casePremise, code_pair] using h2 (a, step)
    | relationQuery name arguments =>
        simpa [code_premise, premiseCode, casePremise, code_pair] using h3 (a, name, arguments)
    | forAll collection parameter body =>
        simpa [code_premise, premiseCode, casePremise, code_pair] using h4 (a, collection, parameter, body)

/-- Cases on a passage. -/
def casePassage {γ : Type} (onKeep : γ) (onMove : ℕ → ℕ → γ)
    (onApply : List TypeExpr → ℕ → List Pattern → ℕ → List Pattern → ℕ → γ) (onBlocked : γ) : Passage → γ
  | .keep => onKeep
  | .move capture use => onMove capture use
  | .apply dependencies depth arguments target parameters outer =>
      onApply dependencies depth arguments target parameters outer
  | .blocked => onBlocked

theorem passage_cases {γ : Type} [Coded γ] {passage : α → Passage} {onKeep : α → γ} {onMove : α → ℕ → ℕ → γ}
    {onApply : α → List TypeExpr → ℕ → List Pattern → ℕ → List Pattern → ℕ → γ} {onBlocked : α → γ}
    (hPassage : CodeComputable passage) (hKeep : CodeComputable onKeep)
    (hMove : CodeComputable fun x : α × ℕ × ℕ => onMove x.1 x.2.1 x.2.2)
    (hApply : CodeComputable fun x : α × List TypeExpr × ℕ × List Pattern × ℕ × List Pattern × ℕ =>
      onApply x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (hBlocked : CodeComputable onBlocked) :
    CodeComputable fun a => casePassage (onKeep a) (onMove a) (onApply a) (onBlocked a) (passage a) := by
  obtain ⟨trackPassage, computablePassage, tracksPassage⟩ := hPassage
  obtain ⟨t0, c0, h0⟩ := hKeep
  obtain ⟨t1, c1, h1⟩ := hMove
  obtain ⟨t2, c2, h2⟩ := hApply
  obtain ⟨t3, c3, h3⟩ := hBlocked
  let fields : ℕ → ℕ := fun n => Nat.pair n (trackPassage n).unpair.2
  have isTag : ∀ value : ℕ, Computable fun n => (trackPassage n).unpair.1 == value :=
    fun value => (Primrec.beq.to_comp).comp (tagOf computablePassage) (Computable.const value)
  refine ⟨fun n => _root_.cond ((trackPassage n).unpair.1 == 0) (t0 n)
      (_root_.cond ((trackPassage n).unpair.1 == 1) (t1 (fields n))
      (_root_.cond ((trackPassage n).unpair.1 == 2) (t2 (fields n)) (t3 n))), ?_, ?_⟩
  · exact Computable.cond (isTag 0) c0 (Computable.cond (isTag 1) (c1.comp (fieldsOf computablePassage))
      (Computable.cond (isTag 2) (c2.comp (fieldsOf computablePassage)) c3))
  · intro a
    beta_reduce
    simp only [fields]
    rw [tracksPassage]
    cases passage a with
    | keep => simpa [code_passage, passageCode, casePassage] using h0 a
    | move capture use => simpa [code_passage, passageCode, casePassage, code_pair] using h1 (a, capture, use)
    | apply dependencies depth arguments target parameters outer =>
        simpa [code_passage, passageCode, casePassage, code_pair] using
          h2 (a, dependencies, depth, arguments, target, parameters, outer)
    | blocked => simpa [code_passage, passageCode, casePassage] using h3 a

theorem passage_keep : CodeComputable fun _ : α => Passage.keep :=
  ⟨fun _ => Nat.pair 0 0, Computable.const _, fun _ => rfl⟩

theorem passage_blocked : CodeComputable fun _ : α => Passage.blocked :=
  ⟨fun _ => Nat.pair 3 0, Computable.const _, fun _ => rfl⟩

theorem passage_move : CodeComputable fun x : ℕ × ℕ => Passage.move x.1 x.2 :=
  ⟨fun n => Nat.pair 1 n, Primrec₂.natPair.to_comp.comp (Computable.const 1) Computable.id, fun _ => rfl⟩

theorem passage_apply : CodeComputable fun x : List TypeExpr × ℕ × List Pattern × ℕ × List Pattern × ℕ =>
    Passage.apply x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  ⟨fun n => Nat.pair 2 n, Primrec₂.natPair.to_comp.comp (Computable.const 2) Computable.id, fun _ => rfl⟩

/-- Cases on a binding place. -/
def casePlace {γ : Type} (onOccurrence onParameters : γ) : BindingPlace → γ
  | .occurrence => onOccurrence
  | .parameters => onParameters

theorem place_cases {γ : Type} [Coded γ] {place : α → BindingPlace} {onOccurrence onParameters : α → γ}
    (hPlace : CodeComputable place) (hOccurrence : CodeComputable onOccurrence)
    (hParameters : CodeComputable onParameters) :
    CodeComputable fun a => casePlace (onOccurrence a) (onParameters a) (place a) :=
  (CodeComputable.ite (nat_eq (code'.comp hPlace) (const 0)) hOccurrence hParameters).of_eq fun a => by
    cases place a <;> rfl

#print axioms premise_cases
#print axioms passage_cases
#print axioms site_cases

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

/-! ## Codes for equations and for signatures of grammar rules

An equation is coded by its fields, as a rule is. A grammar rule takes part in typing and in the collection laws
through its signature: its label, category, parameters, collection algebra and representation. -/

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax

instance : Coded Equation := ⟨fun e => code (e.name, e.typeContext, e.premises, e.left, e.right, e.bindings)⟩

/-- The code of a constructor parameter: a tag and the code of its fields. -/
def termParamCode : TermParam → ℕ
  | .simple name type => Nat.pair 0 (code (name, type))
  | .abstractionNamed binder name type => Nat.pair 1 (code (binder, name, type))
  | .multiAbstractionNamed binders name type => Nat.pair 2 (code (binders, name, type))

instance : Coded TermParam := ⟨termParamCode⟩

theorem code_termParam (parameter : TermParam) : code parameter = termParamCode parameter := rfl

/-- What a grammar rule contributes to typing and to the collection laws. Its concrete syntax and its evaluation
policy take part in neither. -/
structure Signature where
  label : String
  category : String
  params : List TermParam
  algebra : Option CollectionAlgebra
  representation : CollectionRepresentation

/-- The signature of a grammar rule. -/
def signature (rule : GrammarRule) : Signature :=
  ⟨rule.label, rule.category, rule.params, rule.algebra?, rule.collectionRepresentation⟩

instance : Coded CollectionAlgebra := ⟨fun algebra => code (algebra.flatten, algebra.unit)⟩

/-- The code of a collection representation. -/
def representationCode : CollectionRepresentation → ℕ
  | .bare => 0
  | .wrapped => 1

instance : Coded CollectionRepresentation := ⟨representationCode⟩

theorem code_representation (representation : CollectionRepresentation) :
    code representation = representationCode representation := rfl

instance : Coded Signature := ⟨fun s => code (s.label, s.category, s.params, s.algebra, s.representation)⟩

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
