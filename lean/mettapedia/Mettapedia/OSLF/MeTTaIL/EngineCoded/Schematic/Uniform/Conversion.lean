module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Captures
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Positions
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# Conversion with positive evidence

The equivalence a language generates from its equations (`ReferenceStep.Equivalent`) is the least fixed point of
one generation step (`EquationClosure.fixed`, `EquationClosure.least`): an edge applies a derived collection law
or an instance of an authored equation in a one-hole context, and the conditions of an equation, like the premises
of a rule, may ask for conversion again. So conversion, and steps whose internal conversions are conversion
(`declaredBoundaryPolicy`), have positive evidence: derivations in one rule system (`rules`) over claims about
conversion, steps, premises, lists of premises, the members of a quantified premise, and steps modulo the equations
(`Claim`).

* The same rules also apply at finite approximations to conversion. `rules_at` opens the next generation only
  for an edge. `generator_within` constructs each generator's obligations using just the current generation.
* A label says which rule applies: reflexivity, symmetry, transitivity through a middle term, an edge at a position
  with its generator (a derived law with its evidence, or an authored equation read as `EquationClosure.Instance`
  reads it, with a captured assignment and its alignment evidence where the equation declares binders), a rule step
  with its final bindings, or the data a premise needs (`Label`, `Generator`).
* Exactly the true claims are derivable (`derivable_iff`): soundness reads each rule through
  `EquationClosure.fixed`; completeness shows the derivable conversions are closed under generation and applies
  `EquationClosure.least`. In particular a step modulo the equations is exactly a certified one (`stepModulo_iff`).
* The rules read a language only through its rewrite rules, its equations and the signatures of its constructors
  (`dataOf`), so one rule system serves every language with the same data.
* In an equation-free language, conversion evidence exists exactly between equal terms
  (`conv_iff_eq_of_isEquationFree`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings mergeBindings)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness Frame Inputs stepEndpoints bindParameter ruleReduct? StepValid
  PremiseValid PremisesValid ForAllValid equivalentSetoid Equivalent declaredBoundaryPolicy StepModulo StepWith)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.EquationClosure (Instance Edge ordinary instantiate needsAssignment
  guardFrame)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment reduct? bodies extendBodies?)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (admittedFor)
open Mettapedia.OSLF.MeTTaIL.ContextualMatching (Test)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance readsRaw)

/-! ## Claims and labels -/

/-- **Claims about conversion** modulo the equations of a language: two terms are convertible; a witness of a
step, of a premise, of a list of premises or of the members of a quantified premise is valid when every internal
conversion it uses is conversion; or one term steps to another modulo the equations. -/
inductive Claim where
  | conv (left right : Pattern)
  | step (source : Pattern) (witness : Witness) (target : Pattern)
  | premise (sites : Frame) (bindings : Bindings) (condition : Premise) (witness : Witness) (result : Bindings)
  | premises (sites : Frame) (bindings : Bindings) (conditions : List Premise) (witnesses : List Witness)
      (result : Bindings)
  | members (sites : Frame) (bindings : Bindings) (parameter : String) (body : Premise) (elements : List Pattern)
      (witnesses : List Witness)
  | modulo (source target : Pattern)

/-- **What generates an edge**: a derived collection law with its evidence (`derivedCheck`), or an authored equation
at a position in the language, in an orientation, read as `EquationClosure.Instance` reads it: by the ordinary
matcher (`raw`), through a local assignment (`assigned`), or by a declared binding with a captured assignment and
its alignment evidence (`declared`). -/
inductive Generator where
  | law (evidence : LawEvidence)
  | raw (index : ℕ) (orientation : Orientation) (initial : Bindings) (witnesses : List Witness) (final : Bindings)
  | assigned (index : ℕ) (orientation : Orientation) (depth : ℕ) (initial : Bindings) (witnesses : List Witness)
      (final : Bindings)
  | declared (index : ℕ) (orientation : Orientation) (depth : ℕ) (evidence : List Test × List (Aligned × (ℕ × ℕ)))
      (captured actual : Assignment) (witnesses : List Witness) (final : Bindings)

/-- **Which rule a claim is read by**, with the data the rule needs beyond the claim. -/
inductive Label where
  /-- Conversion is reflexive. -/
  | refl
  /-- Conversion is symmetric. -/
  | symm
  /-- Conversion is transitive, through a middle term. -/
  | trans (middle : Pattern)
  /-- One edge: the generator relates the redex at the position to the contractum put there. -/
  | edge (path : List ℕ) (redex contractum : Pattern) (generator : Generator)
  /-- A rule step, with the final bindings of its premises. -/
  | rule (final : Bindings)
  /-- A freshness premise. -/
  | fresh
  /-- A relation query: the tuple offered, the presentation it is read at, and what reading it binds. -/
  | query (tuple presented : List Pattern) (extension : Bindings)
  /-- A step premise: the step runs from a conversion of the request to the redex, and its result is shown at a
  conversion of the candidate. -/
  | premiseStep (redex contractum shown : Pattern)
  /-- A quantified premise. -/
  | forAll
  /-- No premise, or no member, is left. -/
  | nil
  /-- The first premise, with the bindings after it; or the first member, with the bindings its body produces. -/
  | cons (bindings : Bindings)
  /-- A step modulo the equations: the source converts to the redex, the redex steps by the witness to the
  contractum, and the contractum converts to the target. -/
  | modulo (redex : Pattern) (witness : Witness) (contractum : Pattern)

/-- **What the rules read of a language**: its rewrite rules, its equations and the signatures of its
constructors. -/
abbrev LanguageData := List RewriteRule × List Equation × List Signature

/-- The data of a language. -/
def dataOf (L : LanguageDef.Source) : LanguageData := (L.rewrites, L.equations, L.terms.map signature)

/-! ## The rules -/

/-- Membership in a list, by decided equality. -/
def listed {β : Type} [DecidableEq β] (member : β) (members : List β) : Bool :=
  members.any fun candidate => decide (candidate = member)

theorem listed_iff {β : Type} [DecidableEq β] {member : β} {members : List β} :
    listed member members = true ↔ member ∈ members := by
  simp [listed]

/-- The fields of a witness of a base premise. -/
def witnessBase : Witness → Option Bindings
  | .base result => some result
  | _ => none

/-- The fields of a witness of a step premise. -/
def witnessStep : Witness → Option (Witness × Pattern × Bindings × Bindings)
  | .premiseStep step candidate matched result => some (step, candidate, matched, result)
  | _ => none

/-- The fields of a witness of a rule step. -/
def witnessRule : Witness → Option (ℕ × Bindings × List Witness)
  | .rule index initial witnesses => some (index, initial, witnesses)
  | _ => none

/-- The fields of a witness of a quantified premise. -/
def witnessForAll : Witness → Option (List Witness)
  | .forAll bodies => some bodies
  | _ => none

/-- The condition of a freshness premise. -/
def premiseFresh : Premise → Option FreshnessCondition
  | .freshness condition => some condition
  | _ => none

/-- The relation and arguments of a relation query. -/
def premiseQuery : Premise → Option (String × List Pattern)
  | .relationQuery relation arguments => some (relation, arguments)
  | _ => none

/-- The collection, parameter and body of a quantified premise. -/
def premiseForAll : Premise → Option (String × String × Premise)
  | .forAll collection parameter body => some (collection, parameter, body)
  | _ => none

/-- **The tuples offered to a relation query** at a frame. They read nothing of the language beyond the
environment (`offered_eq`), so the rules read them at the empty language. -/
def offered (env : RelationEnv) (sites : Frame) (bindings : Bindings) (relation : String)
    (arguments : List Pattern) : List (List Pattern) :=
  ReferenceStep.Guard.provided (some sites) env (LanguageDef.Source.empty "") bindings relation arguments

theorem offered_eq (env : RelationEnv) (L : LanguageDef.Source) (sites : Frame) (bindings : Bindings) (relation : String)
    (arguments : List Pattern) :
    offered env sites bindings relation arguments =
      ReferenceStep.Guard.provided (some sites) env L bindings relation arguments := rfl

/-- **The rule of a generator** at a redex and a contractum. An authored equation is read as
`EquationClosure.Instance` reads it; its conditions become one claim about a list of premises. -/
def generatorRule (data : LanguageData) (redex contractum : Pattern) : Generator → Option (List Claim)
  | .law evidence => if derivedCheck data.2.2 redex contractum evidence then some [] else none
  | .raw index orientation initial witnesses final =>
      match data.2.1[index]? with
      | none => none
      | some equation =>
          let r := orientedRule equation orientation
          if readsRaw equation && listed initial (ordinary .schematic r.left redex) &&
              decide (instantiate .schematic (Inputs.schematic.sitesOf r.left r.premises) final r.right =
                some contractum) then
            some [.premises (Inputs.schematic.start r) initial r.premises witnesses final]
          else none
  | .assigned index orientation depth initial witnesses final =>
      match data.2.1[index]? with
      | none => none
      | some equation =>
          let r := orientedRule equation orientation
          if !readsRaw equation && needsAssignment .schematic r && redex.isWellScopedAt depth &&
              contractum.isWellScopedAt depth && listed initial (Inputs.schematic.matchLeft r redex) &&
              decide (ruleReduct? r final .schematic = some contractum) then
            some [.premises (Inputs.schematic.start r) initial r.premises witnesses final]
          else none
  | .declared index orientation depth evidence captured actual witnesses final =>
      match data.2.1[index]? with
      | none => none
      | some equation =>
          let r := orientedRule equation orientation
          match r.bindings with
          | none => none
          | some spec =>
              if !readsRaw equation && !needsAssignment .schematic r && admittedFor r spec &&
                  redex.isWellScopedAt depth && contractum.isWellScopedAt depth &&
                  capturedCheck r spec depth redex captured evidence &&
                  decide (reduct? r spec depth actual = some contractum) then
                if r.premises.isEmpty then
                  if decide (actual = captured) then some [] else none
                else if decide (extendBodies? spec depth captured final = some actual) then
                  some [.premises (guardFrame .schematic r spec) (bodies captured) r.premises witnesses final]
                else none
              else none

/-- **The rule of an edge**: the redex sits at the position, and plugging the contractum there gives the other
side. -/
def edgeRule (data : LanguageData) (left right : Pattern) (path : List ℕ) (redex contractum : Pattern)
    (generator : Generator) : Option (List Claim) :=
  if decide (subtermAt left path = some redex) && decide (plug left path contractum = some right) then
    generatorRule data redex contractum generator
  else none

/-- **The rule of a step**: the rule at the position matches the source, and its reduct at the final bindings of its
premises is the target. -/
def stepRule (data : LanguageData) (source : Pattern) (witness : Witness) (target : Pattern) (final : Bindings) :
    Option (List Claim) :=
  match witnessRule witness with
  | none => none
  | some (index, initial, witnesses) =>
      match data.1[index]? with
      | none => none
      | some rule =>
          if listed initial (Inputs.schematic.matchLeft rule source) &&
              decide (ruleReduct? rule final .schematic = some target) then
            some [.premises (Inputs.schematic.start rule) initial rule.premises witnesses final]
          else none

/-- The rule of a freshness premise. -/
def freshRule (sites : Frame) (bindings : Bindings) (condition : Premise) (witness : Witness) (result : Bindings) :
    Option (List Claim) :=
  match premiseFresh condition, witnessBase witness with
  | some freshness, some produced =>
      if decide (produced = result) && listed result (ReferenceStep.Guard.fresh (some sites) bindings freshness) then
        some []
      else none
  | _, _ => none

/-- **The rule of a relation query**: an offered tuple is read at a presentation, position by position convertible
to it. -/
def queryRule (env : RelationEnv) (sites : Frame) (bindings : Bindings) (condition : Premise) (witness : Witness)
    (result : Bindings) (tuple presented : List Pattern) (extension : Bindings) : Option (List Claim) :=
  match premiseQuery condition, witnessBase witness with
  | some (relation, arguments), some produced =>
      if decide (produced = result) && listed tuple (offered env sites bindings relation arguments) &&
          decide (tuple.length = presented.length) &&
          listed extension (ReferenceStep.Guard.accept (some sites) bindings arguments presented) &&
          decide (mergeBindings bindings extension = some result) then
        some ((tuple.zip presented).map fun pair => .conv pair.1 pair.2)
      else none
  | _, _ => none

/-- **The rule of a step premise**: the request converts to a redex, the redex steps to a contractum, the contractum
converts to the candidate, and the candidate converts to the term the target is matched at. -/
def premiseStepRule (sites : Frame) (bindings : Bindings) (condition : Premise) (witness : Witness)
    (result : Bindings) (redex contractum shown : Pattern) : Option (List Claim) :=
  match witnessStep witness, stepEndpoints condition with
  | some (step, candidate, matched, produced), some (source, target) =>
      match Inputs.schematic.request? sites bindings (Inputs.schematic.level sites condition) source result with
      | none => none
      | some instantiated =>
          if decide (produced = result) &&
              listed matched (Inputs.schematic.outputs sites (Inputs.schematic.level sites condition) target shown
                (Inputs.schematic.enter? bindings source result)) &&
              decide (Inputs.schematic.resolve? bindings source matched result = some result) then
            some [.conv instantiated redex, .step redex step contractum, .conv contractum candidate,
              .conv candidate shown]
          else none
  | _, _ => none

/-- **The rule of a quantified premise**: the collection is bound to a closed collection, and the body holds at each
of its elements. -/
def forAllRule (sites : Frame) (bindings : Bindings) (condition : Premise) (witness : Witness) (result : Bindings) :
    Option (List Claim) :=
  match premiseForAll condition, witnessForAll witness with
  | some (collection, parameter, body), some bodies =>
      match (bindings.lookup collection).bind collectionView with
      | some (_, elements, none) =>
          if decide (result = bindings) then
            some [.members (Inputs.schematic.localSites sites collection parameter body) bindings parameter body
              elements bodies]
          else none
      | _ => none
  | _, _ => none

/-- The rule of an empty list of premises. -/
def premisesNil (bindings : Bindings) (conditions : List Premise) (witnesses : List Witness) (result : Bindings) :
    Option (List Claim) :=
  if conditions.isEmpty && witnesses.isEmpty && decide (result = bindings) then some [] else none

/-- The rule of a nonempty list of premises: the first holds up to the bindings given, the rest from them on. -/
def premisesCons (sites : Frame) (bindings : Bindings) (conditions : List Premise) (witnesses : List Witness)
    (result middle : Bindings) : Option (List Claim) :=
  match conditions, witnesses with
  | condition :: conditions, witness :: witnesses =>
      some [.premise sites bindings condition witness middle,
        .premises (Inputs.schematic.next sites) middle conditions witnesses result]
  | _, _ => none

/-- The rule of no members. -/
def membersNil (elements : List Pattern) (witnesses : List Witness) : Option (List Claim) :=
  if elements.isEmpty && witnesses.isEmpty then some [] else none

/-- The rule of members: the body holds at the first element, producing the bindings given, and at the rest. -/
def membersCons (sites : Frame) (bindings : Bindings) (parameter : String) (body : Premise) (elements : List Pattern)
    (witnesses : List Witness) (result : Bindings) : Option (List Claim) :=
  match elements, witnesses with
  | element :: elements, witness :: witnesses =>
      some [.premise sites (bindParameter bindings parameter element) body witness result,
        .members sites bindings parameter body elements witnesses]
  | _, _ => none

/-- **The rules of conversion**, for a relation environment and the data of a language. -/
def rules (env : RelationEnv) (data : LanguageData) : Claim → Label → Option (List Claim)
  | .conv left right, .refl => if decide (left = right) then some [] else none
  | .conv left right, .symm => some [.conv right left]
  | .conv left right, .trans middle => some [.conv left middle, .conv middle right]
  | .conv left right, .edge path redex contractum generator =>
      edgeRule data left right path redex contractum generator
  | .step source witness target, .rule final => stepRule data source witness target final
  | .premise sites bindings condition witness result, .fresh => freshRule sites bindings condition witness result
  | .premise sites bindings condition witness result, .query tuple presented extension =>
      queryRule env sites bindings condition witness result tuple presented extension
  | .premise sites bindings condition witness result, .premiseStep redex contractum shown =>
      premiseStepRule sites bindings condition witness result redex contractum shown
  | .premise sites bindings condition witness result, .forAll => forAllRule sites bindings condition witness result
  | .premises _ bindings conditions witnesses result, .nil => premisesNil bindings conditions witnesses result
  | .premises sites bindings conditions witnesses result, .cons middle =>
      premisesCons sites bindings conditions witnesses result middle
  | .members _ _ _ _ elements witnesses, .nil => membersNil elements witnesses
  | .members sites bindings parameter body elements witnesses, .cons result =>
      membersCons sites bindings parameter body elements witnesses result
  | .modulo source target, .modulo redex witness contractum =>
      some [.conv source redex, .step redex witness contractum, .conv contractum target]
  | _, _ => none

/-! ## What claims state -/

/-- **What a claim states** in a language with a relation environment: conversion is `Equivalent`, and every
internal conversion of a witness is conversion as well (`declaredBoundaryPolicy`). -/
def Claim.Holds (env : RelationEnv) (L : LanguageDef.Source) : Claim → Prop
  | .conv left right => Equivalent env L left right
  | .step source witness target => StepValid env L source witness target (declaredBoundaryPolicy env L)
  | .premise sites bindings condition witness result =>
      PremiseValid env L sites bindings condition witness result (declaredBoundaryPolicy env L)
  | .premises sites bindings conditions witnesses result =>
      PremisesValid env L sites bindings conditions witnesses result (declaredBoundaryPolicy env L)
  | .members sites bindings parameter body elements witnesses =>
      ForAllValid env L sites bindings parameter body elements witnesses (declaredBoundaryPolicy env L)
  | .modulo source target => StepModulo env L source target

/-- Read the same operational claims at an arbitrary approximation to
conversion. All comparisons within a claim use the supplied theory. -/
def Claim.HoldsAt (env : RelationEnv) (L : LanguageDef.Source) (T : Setoid Pattern) : Claim → Prop
  | .conv left right => T.r left right
  | .step source witness target => StepValid env L source witness target (.equational T)
  | .premise sites bindings condition witness result =>
      PremiseValid env L sites bindings condition witness result (.equational T)
  | .premises sites bindings conditions witnesses result =>
      PremisesValid env L sites bindings conditions witnesses result (.equational T)
  | .members sites bindings parameter body elements witnesses =>
      ForAllValid env L sites bindings parameter body elements witnesses (.equational T)
  | .modulo source target =>
      ∃ x y, T.r source x ∧ StepWith (.equational T) env L x y ∧ T.r y target

theorem Claim.at_generated (env : RelationEnv) (L : LanguageDef.Source) (q : Claim) :
    q.HoldsAt env L (equivalentSetoid env L) ↔ q.Holds env L := by
  cases q <;> rfl

/-- Only use of a generator moves from one equation stratum to the next.
Transitivity and the structural rules reuse the current stratum. -/
def Label.advance (env : RelationEnv) (L : LanguageDef.Source) (T : Setoid Pattern) : Label → Setoid Pattern
  | .edge .. => ReferenceStep.EquationClosure.generate .schematic env L T
  | _ => T

def Label.cost : Label → ℕ
  | .edge .. => 1
  | _ => 0

theorem Label.advance_level (env : RelationEnv) (L : LanguageDef.Source) (l : Label) (n : ℕ) :
    l.advance env L (ReferenceStep.EquationClosure.level .schematic env L n) =
      ReferenceStep.EquationClosure.level .schematic env L (n + l.cost) := by
  cases l <;> rfl

/-! ## Soundness -/

section Sound

variable (env : RelationEnv) (L : LanguageDef.Source)

theorem generatorRule_at {T : Setoid Pattern} {redex contractum : Pattern} {generator : Generator} {claims : List Claim}
    (ruled : generatorRule (dataOf L) redex contractum generator = some claims)
    (holding : ∀ claim ∈ claims, claim.HoldsAt env L T) :
    DerivedInstance L redex contractum ∨ ∃ e ∈ L.equations, ∃ dir d,
      Instance .schematic env L T e dir d redex contractum := by
  cases generator with
  | law evidence =>
      simp only [generatorRule, dataOf] at ruled
      cases checked : derivedCheck (L.terms.map signature) redex contractum evidence
      · simp [checked] at ruled
      · exact .inl ((derived_iff L redex contractum).mpr ⟨evidence, checked⟩)
  | raw index orientation initial witnesses final =>
      simp only [generatorRule, dataOf] at ruled
      split at ruled
      next => cases ruled
      next equation found =>
        split at ruled
        next checked =>
          simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq] at checked
          obtain ⟨⟨raw, matched⟩, out⟩ := checked
          cases ruled
          refine .inr ⟨equation, List.mem_of_getElem? found, orientation, 0, ?_⟩
          unfold Instance
          dsimp only
          rw [ite_eq_left raw]
          exact ⟨rfl, initial, matched, witnesses, final, holding _ List.mem_cons_self, out⟩
        next => cases ruled
  | assigned index orientation depth initial witnesses final =>
      simp only [generatorRule, dataOf] at ruled
      split at ruled
      next => cases ruled
      next equation found =>
        split at ruled
        next checked =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', listed_iff, decide_eq_true_eq] at checked
          obtain ⟨⟨⟨⟨⟨notRaw, needed⟩, sourceScoped⟩, targetScoped⟩, matched⟩, out⟩ := checked
          cases ruled
          refine .inr ⟨equation, List.mem_of_getElem? found, orientation, depth, ?_⟩
          unfold Instance
          dsimp only
          rw [ite_eq_right (by simp [notRaw]), ite_eq_left needed]
          exact ⟨sourceScoped, targetScoped, initial, matched, witnesses, final, holding _ List.mem_cons_self, out⟩
        next => cases ruled
  | declared index orientation depth evidence captured actual witnesses final =>
      simp only [generatorRule, dataOf] at ruled
      split at ruled
      next => cases ruled
      next equation found =>
        split at ruled
        next => cases ruled
        next spec declared =>
          split at ruled
          next checked =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
            obtain ⟨⟨⟨⟨⟨⟨notRaw, notNeeded⟩, admitted⟩, sourceScoped⟩, targetScoped⟩, capturedOk⟩, out⟩ := checked
            have hit := (captured_iff _ spec depth redex captured).mpr ⟨evidence, capturedOk⟩
            refine .inr ⟨equation, List.mem_of_getElem? found, orientation, depth, ?_⟩
            unfold Instance
            dsimp only
            rw [ite_eq_right (by simp [notRaw]), ite_eq_right (by simp [notNeeded])]
            refine ⟨spec, declared, admitted, sourceScoped, targetScoped, captured, hit, actual, ?_, out⟩
            split at ruled
            next empty =>
              rw [ite_eq_left empty]
              split at ruled
              next same => simpa using same
              next => cases ruled
            next nonempty =>
              rw [ite_eq_right nonempty]
              split at ruled
              next written =>
                cases ruled
                exact ⟨witnesses, final, holding _ List.mem_cons_self, of_decide_eq_true written⟩
              next => cases ruled
          next => cases ruled

theorem generatorRule_sound {redex contractum : Pattern} {generator : Generator} {claims : List Claim}
    (ruled : generatorRule (dataOf L) redex contractum generator = some claims)
    (holding : ∀ claim ∈ claims, claim.Holds env L) :
    DerivedInstance L redex contractum ∨ ∃ e ∈ L.equations, ∃ dir d,
      Instance .schematic env L (equivalentSetoid env L) e dir d redex contractum := by
  exact generatorRule_at env L ruled fun q h => (q.at_generated env L).mpr (holding q h)

theorem rules_at {T : Setoid Pattern} {claim : Claim} {label : Label} {claims : List Claim}
    (ruled : rules env (dataOf L) claim label = some claims) (holding : ∀ claim ∈ claims, claim.HoldsAt env L T) :
    claim.HoldsAt env L (label.advance env L T) := by
  cases claim with
  | conv left right =>
      cases label with
      | refl =>
          simp only [rules] at ruled
          split at ruled
          next same =>
            cases of_decide_eq_true same
            exact T.iseqv.refl _
          next => cases ruled
      | symm =>
          cases ruled
          exact T.iseqv.symm (holding _ List.mem_cons_self)
      | trans middle =>
          cases ruled
          exact T.iseqv.trans (holding _ List.mem_cons_self)
            (holding _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | edge path redex contractum generator =>
          simp only [rules, edgeRule] at ruled
          split at ruled
          next placed =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at placed
            obtain ⟨context, filled, replaced⟩ :=
              (fill_iff_position redex contractum left right).mpr ⟨path, placed.1, placed.2⟩
            have edge : Edge .schematic env L T left right := by
              rw [← filled, ← replaced]
              exact .apply context (generatorRule_at env L ruled holding)
            exact Relation.EqvGen.rel _ _ edge
          next => cases ruled
      | _ => cases ruled
  | step source witness target =>
      cases label with
      | rule final =>
          simp only [rules, stepRule] at ruled
          cases witness with
          | rule index initial witnesses =>
              simp only [witnessRule, dataOf] at ruled
              split at ruled
              next => cases ruled
              next rule found =>
                split at ruled
                next checked =>
                  simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq] at checked
                  cases ruled
                  exact Inputs.StepValid.equationalRule found checked.1 (holding _ List.mem_cons_self) checked.2
                next => cases ruled
          | _ => cases ruled
      | _ => cases ruled
  | premise sites bindings condition witness result =>
      cases label with
      | fresh =>
          simp only [rules, freshRule] at ruled
          cases condition <;> cases witness <;> simp only [premiseFresh, witnessBase] at ruled <;>
            try cases ruled
          next freshness produced =>
            split at ruled
            next checked =>
              simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq] at checked
              obtain ⟨rfl, fresh⟩ := checked
              exact Inputs.PremiseValid.equationalFreshness fresh
            next => cases ruled
      | query tuple presented extension =>
          simp only [rules, queryRule] at ruled
          cases condition <;> cases witness <;> simp only [premiseQuery, witnessBase] at ruled <;>
            try cases ruled
          next relation arguments produced =>
            split at ruled
            next checked =>
              simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq] at checked
              obtain ⟨⟨⟨⟨rfl, offeredTuple⟩, lengths⟩, accepted⟩, merged⟩ := checked
              cases ruled
              refine Inputs.PremiseValid.equationalQuery ⟨tuple, offeredTuple, presented, ?_, extension, accepted,
                merged⟩
              exact List.forall₂_iff_zip.mpr ⟨lengths, fun {a b} inZip =>
                holding (.conv a b) (List.mem_map.mpr ⟨(a, b), inZip, rfl⟩)⟩
            next => cases ruled
      | premiseStep redex contractum shown =>
          simp only [rules, premiseStepRule] at ruled
          split at ruled
          next step candidate matched produced source target viewed ends =>
            cases witness with
            | premiseStep step' candidate' matched' produced' =>
                simp only [witnessStep, Option.some.injEq, Prod.mk.injEq] at viewed
                obtain ⟨rfl, rfl, rfl, rfl⟩ := viewed
                split at ruled
                next => cases ruled
                next instantiated requested =>
                  split at ruled
                  next checked =>
                    simp only [Bool.and_eq_true, listed_iff, decide_eq_true_eq] at checked
                    obtain ⟨⟨rfl, found⟩, resolved⟩ := checked
                    cases ruled
                    exact Inputs.PremiseValid.equationalStep ends requested (holding _ List.mem_cons_self)
                      (holding _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      (holding _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                      ⟨shown, holding _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self))), found⟩ resolved
                  next => cases ruled
            | _ => simp [witnessStep] at viewed
          next => cases ruled
      | forAll =>
          simp only [rules, forAllRule] at ruled
          cases condition <;> cases witness <;> simp only [premiseForAll, witnessForAll] at ruled <;>
            try cases ruled
          next collection parameter body bodies =>
            split at ruled
            next kind elements found =>
              split at ruled
              next same =>
                cases of_decide_eq_true same
                cases ruled
                have bound : bindings.lookup collection = some (.collection kind elements none) := by
                  cases looked : bindings.lookup collection with
                  | none => simp [looked] at found
                  | some value =>
                      cases value <;> simp [looked, collectionView] at found
                      obtain ⟨rfl, rfl, rfl⟩ := found
                      rfl
                exact Inputs.PremiseValid.equationalForAll bound (holding _ List.mem_cons_self)
              next => cases ruled
            next => cases ruled
      | _ => cases ruled
  | premises sites bindings conditions witnesses result =>
      cases label with
      | nil =>
          simp only [rules, premisesNil] at ruled
          split at ruled
          next checked =>
            simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at checked
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := checked
            exact Inputs.PremisesValid.equationalNil _
          next => cases ruled
      | cons middle =>
          simp only [rules, premisesCons] at ruled
          cases conditions <;> cases witnesses <;> simp only at ruled <;> cases ruled
          exact Inputs.PremisesValid.equationalCons (holding _ List.mem_cons_self)
            (holding _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | _ => cases ruled
  | members sites bindings parameter body elements witnesses =>
      cases label with
      | nil =>
          simp only [rules, membersNil] at ruled
          split at ruled
          next checked =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at checked
            obtain ⟨rfl, rfl⟩ := checked
            exact Inputs.ForAllValid.equationalNil
          next => cases ruled
      | cons result =>
          simp only [rules, membersCons] at ruled
          cases elements <;> cases witnesses <;> simp only at ruled <;> cases ruled
          exact Inputs.ForAllValid.equationalCons (holding _ List.mem_cons_self)
            (holding _ (List.mem_cons_of_mem _ List.mem_cons_self))
      | _ => cases ruled
  | modulo source target =>
      cases label with
      | modulo redex witness contractum =>
          cases ruled
          exact ⟨redex, contractum, holding _ List.mem_cons_self,
            ⟨witness, holding _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
            holding _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | _ => cases ruled

/-- **Each rule is sound**: when a label applies to a claim and the claims it rests on hold, the claim holds. -/
theorem rules_sound {claim : Claim} {label : Label} {claims : List Claim}
    (ruled : rules env (dataOf L) claim label = some claims) (holding : ∀ claim ∈ claims, claim.Holds env L) :
    claim.Holds env L := by
  have valid := rules_at (T := equivalentSetoid env L) env L ruled
    (fun q h => (q.at_generated env L).mpr (holding q h))
  have same : label.advance env L (equivalentSetoid env L) = equivalentSetoid env L := by
    cases label <;> try rfl
    exact ReferenceStep.equivalent_fixed env L
  rw [same] at valid
  exact (claim.at_generated env L).mp valid

/-- **Soundness**: every derivable claim holds. -/
theorem derivable_sound {claim : Claim} (derivable : Derivable (rules env (dataOf L)) claim) : claim.Holds env L := by
  induction derivable with
  | rule found _ each => exact rules_sound env L found each

end Sound

/-! ## Completeness -/

section Complete

variable {env : RelationEnv} {L : LanguageDef.Source}

/-- Closure under the rules which add no generation of equations.
This includes the rules checking every occurrence of a quantified
premise. The generator itself is handled at the following level. -/
abbrev Internal (env : RelationEnv) (L : LanguageDef.Source) (P : Claim → Prop) : Prop :=
  ∀ {label : Label}, label.cost = 0 → ∀ {claim premises},
    rules env (dataOf L) claim label = some premises →
    (∀ q ∈ premises, P q) → P claim

theorem internal_derivable : Internal env L (Derivable (rules env (dataOf L))) :=
  fun {_} _ {_ _} rule premises => .rule rule premises

mutual
/-- Steps whose internal conversions are derivable conversions are derivable. -/
theorem step_within {P : Claim → Prop} (build : Internal env L P) {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → P (.conv a b))
    {source target : Pattern} (w : Witness) (valid : StepValid env L source w target (.equational T)) :
    P (.step source w target) := by
  cases valid with
  | @equationalRule _ _ _ index rule initial final witnesses present seen check written =>
      refine build (label := .rule final) rfl
        (premises := [.premises (Inputs.schematic.start rule) initial rule.premises witnesses final]) ?_ ?_
      · simp [rules, stepRule, witnessRule, dataOf, present, listed_iff, seen, written]
      · intro claim member
        rw [List.mem_singleton] at member
        subst member
        exact premises_within build convertible witnesses check
termination_by sizeOf w

/-- Premises whose internal conversions are derivable conversions are derivable. -/
theorem premise_within {P : Claim → Prop} (build : Internal env L P) {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → P (.conv a b))
    {sites : Frame} {bindings result : Bindings} {condition : Premise} (w : Witness)
    (valid : PremiseValid env L sites bindings condition w result (.equational T)) :
    P (.premise sites bindings condition w result) := by
  cases valid with
  | @equationalFreshness _ _ _ _ freshness fresh =>
      refine build (label := .fresh) rfl (premises := []) ?_ (fun _ none => absurd none List.not_mem_nil)
      have listedFresh : listed result (ReferenceStep.Guard.fresh (some sites) bindings freshness) = true :=
        listed_iff.mpr fresh
      simp [rules, freshRule, premiseFresh, witnessBase, listedFresh]
  | @equationalQuery _ _ _ _ relation arguments query =>
      obtain ⟨tuple, offeredTuple, presented, related, extension, accepted, merged⟩ := query
      refine build (label := .query tuple presented extension) rfl
        (premises := (tuple.zip presented).map fun pair => .conv pair.1 pair.2) ?_ ?_
      · have listedTuple : listed tuple (offered env sites bindings relation arguments) = true :=
          listed_iff.mpr offeredTuple
        have listedExtension :
            listed extension (ReferenceStep.Guard.accept (some sites) bindings arguments presented) = true :=
          listed_iff.mpr accepted
        simp [rules, queryRule, premiseQuery, witnessBase, listedTuple, listedExtension, related.length_eq, merged]
      · intro claim member
        obtain ⟨pair, inZip, rfl⟩ := List.mem_map.mp member
        exact convertible _ _ ((List.forall₂_iff_zip.mp related).2 inZip)
  | @equationalStep _ _ _ matched _ _ source target instantiated redex contractum candidate step ends requested
      before stepped after shownAt resolved =>
      obtain ⟨shown, toShown, found⟩ := shownAt
      refine build (label := .premiseStep redex contractum shown) rfl
        (premises := [.conv instantiated redex, .step redex step contractum, .conv contractum candidate,
          .conv candidate shown]) ?_ ?_
      · have listedMatched : listed matched (Inputs.schematic.outputs sites (Inputs.schematic.level sites condition)
            target shown (Inputs.schematic.enter? bindings source result)) = true := listed_iff.mpr found
        simp [rules, premiseStepRule, witnessStep, ends, requested, listedMatched, resolved]
      · intro claim member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact convertible _ _ before
        · exact step_within build convertible step stepped
        · exact convertible _ _ after
        · exact convertible _ _ toShown
  | @equationalForAll _ _ _ collection parameter body kind elements bodies found members =>
      refine build (label := .forAll) rfl
        (premises := [.members (Inputs.schematic.localSites sites collection parameter body) bindings parameter body
          elements bodies]) ?_ ?_
      · simp [rules, forAllRule, premiseForAll, witnessForAll, found, collectionView]
      · intro claim member
        rw [List.mem_singleton] at member
        subst member
        exact members_within build convertible bodies members
termination_by sizeOf w

/-- Lists of premises whose internal conversions are derivable conversions are derivable. -/
theorem premises_within {P : Claim → Prop} (build : Internal env L P) {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → P (.conv a b))
    {sites : Frame} {bindings result : Bindings} {conditions : List Premise} (ws : List Witness)
    (valid : PremisesValid env L sites bindings conditions ws result (.equational T)) :
    P (.premises sites bindings conditions ws result) := by
  cases valid with
  | equationalNil =>
      exact build (label := .nil) rfl (premises := []) (by simp [rules, premisesNil])
        (fun _ none => absurd none List.not_mem_nil)
  | @equationalCons _ _ _ middle _ condition conditions witness witnesses head tail =>
      refine build (label := .cons middle) rfl
        (premises := [.premise sites bindings condition witness middle,
          .premises (Inputs.schematic.next sites) middle conditions witnesses result]) (by simp [rules, premisesCons])
        ?_
      intro claim member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact premise_within build convertible witness head
      · exact premises_within build convertible witnesses tail
termination_by sizeOf ws

/-- The members of quantified premises whose internal conversions are derivable conversions are derivable. -/
theorem members_within {P : Claim → Prop} (build : Internal env L P) {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → P (.conv a b))
    {sites : Frame} {bindings : Bindings} {parameter : String} {body : Premise} {elements : List Pattern}
    (ws : List Witness) (valid : ForAllValid env L sites bindings parameter body elements ws (.equational T)) :
    P (.members sites bindings parameter body elements ws) := by
  cases valid with
  | equationalNil =>
      exact build (label := .nil) rfl (premises := []) (by simp [rules, membersNil])
        (fun _ none => absurd none List.not_mem_nil)
  | @equationalCons _ _ _ result _ _ element elements witness witnesses head tail =>
      refine build (label := .cons result) rfl
        (premises := [.premise sites (bindParameter bindings parameter element) body witness result,
          .members sites bindings parameter body elements witnesses]) (by simp [rules, membersCons]) ?_
      intro claim member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact premise_within build convertible witness head
      · exact members_within build convertible witnesses tail
termination_by sizeOf ws
end

/-- Generators whose conditions use derivable conversions have derivable evidence. -/
theorem generator_within {P : Claim → Prop} (build : Internal env L P) {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → P (.conv a b)) {redex contractum : Pattern}
    (generated : DerivedInstance L redex contractum ∨
      ∃ e ∈ L.equations, ∃ dir d, Instance .schematic env L T e dir d redex contractum) :
    ∃ generator claims, generatorRule (dataOf L) redex contractum generator = some claims ∧
      ∀ claim ∈ claims, P claim := by
  rcases generated with derived | ⟨equation, member, orientation, depth, instanceOf⟩
  · obtain ⟨evidence, checked⟩ := (derived_iff L redex contractum).mp derived
    exact ⟨.law evidence, [], by simp [generatorRule, dataOf, checked], fun _ none => absurd none List.not_mem_nil⟩
  · obtain ⟨index, found⟩ := List.getElem?_of_mem member
    unfold Instance at instanceOf
    dsimp only at instanceOf
    by_cases raw : readsRaw equation = true
    · rw [ite_eq_left raw] at instanceOf
      obtain ⟨-, initial, matched, witnesses, final, valid, out⟩ := instanceOf
      have listedInitial : listed initial (ordinary .schematic (orientedRule equation orientation).left redex) = true :=
        listed_iff.mpr matched
      simp only [ScopedEquationExecution.orientedRule_premises] at out
      refine ⟨.raw index orientation initial witnesses final,
        [.premises (Inputs.schematic.start (orientedRule equation orientation)) initial
          (orientedRule equation orientation).premises witnesses final], ?_, ?_⟩
      · simp [generatorRule, dataOf, found, raw, listedInitial, out]
      · intro claim inside
        rw [List.mem_singleton] at inside
        subst inside
        exact premises_within build convertible witnesses valid
    · rw [ite_eq_right raw] at instanceOf
      have notRaw : readsRaw equation = false := by simpa using raw
      by_cases needed : needsAssignment .schematic (orientedRule equation orientation) = true
      · rw [ite_eq_left needed] at instanceOf
        obtain ⟨sourceScoped, targetScoped, initial, matched, witnesses, final, valid, out⟩ := instanceOf
        have listedInitial : listed initial
            (Inputs.schematic.matchLeft (orientedRule equation orientation) redex) = true := listed_iff.mpr matched
        refine ⟨.assigned index orientation depth initial witnesses final,
          [.premises (Inputs.schematic.start (orientedRule equation orientation)) initial
            (orientedRule equation orientation).premises witnesses final], ?_, ?_⟩
        · simp [generatorRule, dataOf, found, notRaw, needed, sourceScoped, targetScoped, listedInitial, out]
        · intro claim inside
          rw [List.mem_singleton] at inside
          subst inside
          exact premises_within build convertible witnesses valid
      · rw [ite_eq_right needed] at instanceOf
        have notNeeded : needsAssignment .schematic (orientedRule equation orientation) = false := by simpa using needed
        obtain ⟨spec, declared, admitted, sourceScoped, targetScoped, captured, hit, actual, conditionsHold, out⟩ :=
          instanceOf
        obtain ⟨evidence, capturedOk⟩ := (captured_iff _ spec depth redex captured).mp hit
        by_cases empty : (orientedRule equation orientation).premises.isEmpty = true
        · rw [ite_eq_left empty] at conditionsHold
          subst conditionsHold
          have noPremises : equation.premises = [] := by simpa using empty
          refine ⟨.declared index orientation depth evidence actual actual [] [], [], ?_,
            fun _ none => absurd none List.not_mem_nil⟩
          simp [generatorRule, dataOf, found, declared, notRaw, notNeeded, admitted, sourceScoped, targetScoped,
            capturedOk, out, noPremises]
        · rw [ite_eq_right empty] at conditionsHold
          obtain ⟨witnesses, final, valid, written⟩ := conditionsHold
          have somePremises : ¬ equation.premises = [] := by simpa using empty
          refine ⟨.declared index orientation depth evidence captured actual witnesses final,
            [.premises (guardFrame .schematic (orientedRule equation orientation) spec) (bodies captured)
              (orientedRule equation orientation).premises witnesses final], ?_, ?_⟩
          · have reconciled : extendBodies? spec depth captured final = some actual := written
            simp [generatorRule, dataOf, found, declared, notRaw, notNeeded, admitted, sourceScoped, targetScoped,
              capturedOk, out, somePremises, reconciled]
          · intro claim inside
            rw [List.mem_singleton] at inside
            subst inside
            exact premises_within build convertible witnesses valid

theorem step_complete {T : Setoid Pattern} (convertible : ∀ a b, T.r a b → Derivable (rules env (dataOf L)) (.conv a b))
    {source target : Pattern} (w : Witness) (valid : StepValid env L source w target (.equational T)) :
    Derivable (rules env (dataOf L)) (.step source w target) :=
  step_within internal_derivable convertible w valid

theorem premise_complete {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → Derivable (rules env (dataOf L)) (.conv a b))
    {sites : Frame} {bindings result : Bindings} {condition : Premise} (w : Witness)
    (valid : PremiseValid env L sites bindings condition w result (.equational T)) :
    Derivable (rules env (dataOf L)) (.premise sites bindings condition w result) :=
  premise_within internal_derivable convertible w valid

theorem premises_complete {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → Derivable (rules env (dataOf L)) (.conv a b))
    {sites : Frame} {bindings result : Bindings} {conditions : List Premise} (ws : List Witness)
    (valid : PremisesValid env L sites bindings conditions ws result (.equational T)) :
    Derivable (rules env (dataOf L)) (.premises sites bindings conditions ws result) :=
  premises_within internal_derivable convertible ws valid

theorem members_complete {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → Derivable (rules env (dataOf L)) (.conv a b))
    {sites : Frame} {bindings : Bindings} {parameter : String} {body : Premise} {elements : List Pattern}
    (ws : List Witness) (valid : ForAllValid env L sites bindings parameter body elements ws (.equational T)) :
    Derivable (rules env (dataOf L)) (.members sites bindings parameter body elements ws) :=
  members_within internal_derivable convertible ws valid

theorem generator_complete {T : Setoid Pattern}
    (convertible : ∀ a b, T.r a b → Derivable (rules env (dataOf L)) (.conv a b)) {redex contractum : Pattern}
    (generated : DerivedInstance L redex contractum ∨
      ∃ e ∈ L.equations, ∃ dir d, Instance .schematic env L T e dir d redex contractum) :
    ∃ generator claims, generatorRule (dataOf L) redex contractum generator = some claims ∧
      ∀ claim ∈ claims, Derivable (rules env (dataOf L)) claim :=
  generator_within internal_derivable convertible generated

end Complete

/-! ## Derivable conversion is conversion -/

section Closure

variable (env : RelationEnv) (L : LanguageDef.Source)

theorem conv_refl (a : Pattern) : Derivable (rules env (dataOf L)) (.conv a a) :=
  Derivable.rule (label := .refl) (premises := []) (by simp [rules]) (fun _ none => absurd none List.not_mem_nil)

theorem conv_symm {a b : Pattern} (related : Derivable (rules env (dataOf L)) (.conv a b)) :
    Derivable (rules env (dataOf L)) (.conv b a) :=
  Derivable.rule (label := .symm) (premises := [.conv a b]) rfl fun claim member => by
    rw [List.mem_singleton] at member
    subst member
    exact related

theorem conv_trans {a b c : Pattern} (first : Derivable (rules env (dataOf L)) (.conv a b))
    (second : Derivable (rules env (dataOf L)) (.conv b c)) : Derivable (rules env (dataOf L)) (.conv a c) :=
  Derivable.rule (label := .trans b) (premises := [.conv a b, .conv b c]) rfl fun claim member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact first
    · exact second

/-- **The derivable conversions**, as an equivalence. -/
def derivableSetoid : Setoid Pattern where
  r a b := Derivable (rules env (dataOf L)) (.conv a b)
  iseqv := ⟨conv_refl env L, conv_symm env L, conv_trans env L⟩

/-- An edge whose conditions use derivable conversions is a derivable conversion. -/
theorem edge_complete {x y : Pattern} (edge : Edge .schematic env L (derivableSetoid env L) x y) :
    Derivable (rules env (dataOf L)) (.conv x y) := by
  cases edge with
  | @apply context redex contractum generated =>
      obtain ⟨path, sub, replaced⟩ := (fill_iff_position redex contractum _ _).mp ⟨context, rfl, rfl⟩
      obtain ⟨generator, claims, ruled, derivable⟩ :=
        generator_complete (T := derivableSetoid env L) (fun _ _ related => related) generated
      refine Derivable.rule (label := .edge path redex contractum generator) (premises := claims) ?_ derivable
      simp [rules, edgeRule, sub, replaced, ruled]

/-- **The derivable conversions are closed under generation.** -/
theorem generate_below :
    ReferenceStep.EquationClosure.Below
      (ReferenceStep.EquationClosure.generate .schematic env L (derivableSetoid env L)) (derivableSetoid env L) := by
  intro a b related
  change Relation.EqvGen (Edge .schematic env L (derivableSetoid env L)) a b at related
  induction related with
  | rel x y edge => exact edge_complete env L edge
  | refl x => exact conv_refl env L x
  | symm x y _ swapped => exact conv_symm env L swapped
  | trans x y z _ _ first second => exact conv_trans env L first second

/-- **Every conversion has evidence.** -/
theorem conv_complete {a b : Pattern} (related : Equivalent env L a b) :
    Derivable (rules env (dataOf L)) (.conv a b) :=
  ReferenceStep.EquationClosure.least .schematic env L (generate_below env L) a b related

/-- **Exactly the true claims are derivable**: conversion, and the validity of witnesses whose internal conversions
are conversion. -/
theorem derivable_iff (claim : Claim) : Derivable (rules env (dataOf L)) claim ↔ claim.Holds env L := by
  constructor
  · exact derivable_sound env L
  · intro holding
    have convertible : ∀ a b, (equivalentSetoid env L).r a b → Derivable (rules env (dataOf L)) (.conv a b) :=
      fun _ _ related => conv_complete env L related
    cases claim with
    | conv left right => exact conv_complete env L holding
    | step source witness target => exact step_complete convertible witness holding
    | premise sites bindings condition witness result => exact premise_complete convertible witness holding
    | premises sites bindings conditions witnesses result => exact premises_complete convertible witnesses holding
    | members sites bindings parameter body elements witnesses => exact members_complete convertible witnesses holding
    | modulo source target =>
        obtain ⟨redex, contractum, before, ⟨witness, stepped⟩, after⟩ := holding
        refine Derivable.rule (label := .modulo redex witness contractum)
          (premises := [.conv source redex, .step redex witness contractum, .conv contractum target]) rfl ?_
        intro claim member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact conv_complete env L before
        · exact step_complete convertible witness stepped
        · exact conv_complete env L after

/-- **A step modulo the equations is certified** by conversion evidence on both sides of a step whose own internal
conversions are certified. -/
theorem stepModulo_iff (source target : Pattern) :
    StepModulo env L source target ↔ Derivable (rules env (dataOf L)) (.modulo source target) :=
  (derivable_iff env L (.modulo source target)).symm

/-- **Without equations or collection laws, conversion evidence exists exactly between equal terms.** -/
theorem conv_iff_eq_of_isEquationFree (free : L.isEquationFree = true) {a b : Pattern} :
    Derivable (rules env (dataOf L)) (.conv a b) ↔ a = b := by
  rw [derivable_iff env L]
  change (equivalentSetoid env L).r a b ↔ a = b
  have none : L.equations = [] := by
    simp only [LanguageDef.Source.isEquationFree, Bool.and_eq_true, List.isEmpty_iff] at free
    exact free.1.1.1
  rw [ReferenceStep.equivalentSetoid_structural env L none]
  exact ReferenceStep.equivalent_iff_eq_of_isEquationFree free

end Closure

#print axioms derivable_iff
#print axioms stepModulo_iff
#print axioms conv_iff_eq_of_isEquationFree

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion
