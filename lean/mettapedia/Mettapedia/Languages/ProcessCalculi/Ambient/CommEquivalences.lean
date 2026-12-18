module

public import Mettapedia.Languages.ProcessCalculi.Ambient.CommPaths
public import Mettapedia.Languages.ProcessCalculi.Ambient.FullEquivalences

/-!
# Equivalences of ambients with paths and communication

- **Typing**: the pure calculus's processes are processes here (`pure_typed`); the capabilities, the capability prefix
  and the inputs and outputs are typed by their declarations.
- **The laws of paths**: each shape of one (`PathShape`: the empty path, a path, a capability prefix) is an instance
  of it (`PathShape.instance`), so equivalent (`eps_equivalent`, `dot_equivalent`, `capPrefix_equivalent`), following
  the capability-path monoid laws `ε.P ≡ P` and `(M.M').P ≡ M.(M'.P)` of Mobile Ambients
  (Cardelli & Gordon 2000, *Mobile Ambients*, Theoretical Computer Science 240(1):177–213, §2.1 & §5).
- **Path normal form**: `cap_hasType_cases` provides a single canonical inversion of capability-sort typing,
  simultaneously driving `pathNF_capability`, `prefixes_equivalent`, and `pathNF_equivalent`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Comm

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (ProcEquiv SortedEquiv recoverValue?_zero)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw_of_none)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.RuleBinding (arguments? dependencies? occurrenceDeclared sitePattern? occurrenceAt?)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule applyEquationAt mem_applyEquationAt_iff)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientNuCalc ambientBlock terms prefixRule)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)

variable {free : FreeTypeContext} {bound : List TypeExpr}

/-! ## Typing -/

/-- **A process of the pure calculus is a process here.** -/
theorem pure_typed {pattern : Pattern} {type : TypeExpr} (typed : HasType ambientNuCalc free bound pattern type) :
    HasType ambientCommCalc free bound pattern type :=
  HasType.of_terms_subset (List.subset_append_left terms commTerms) typed

private theorem nonBare_of_not_coll {rule : GrammarRule}
    (h : (match rule.bareParams with | [.simple _ (.collection _ _)] => false | _ => true) = true) :
    ¬ UsesBareCollection rule := by
  rintro ⟨_, _, _, hb⟩; rw [hb] at h; cases h

/-- A capability over a name. -/
theorem capability_typed {label : String} (listed : label ∈ ["CapIn", "CapOut", "CapOpen"]) {name : Pattern}
    (nameTyped : HasType ambientCommCalc free bound name nameType) :
    HasType ambientCommCalc free bound (.apply label [name]) capType := by
  have arguments : ArgumentsHaveTypes ambientCommCalc free bound [name] [.simple "n" (.base "Name")] :=
    .cons trivial rfl nameTyped .nil
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact .constructor (rule := ambientCommCalc.terms[8]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide)) arguments
  · exact .constructor (rule := ambientCommCalc.terms[9]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide)) arguments
  · exact .constructor (rule := ambientCommCalc.terms[10]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide)) arguments

/-- The empty path. -/
theorem eps_typed : HasType ambientCommCalc free bound (.apply "CapEps" []) capType :=
  .constructor (rule := ambientCommCalc.terms[11]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide)) .nil

/-- A path. -/
theorem path_typed {first rest : Pattern} (firstTyped : HasType ambientCommCalc free bound first capType)
    (restTyped : HasType ambientCommCalc free bound rest capType) :
    HasType ambientCommCalc free bound (.apply "CapPath" [first, rest]) capType :=
  .constructor (rule := ambientCommCalc.terms[12]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide))
    (.cons trivial rfl firstTyped (.cons trivial rfl restTyped .nil))

/-- A process prefixed by a capability. -/
theorem acap_typed {capability process : Pattern} (capabilityTyped : HasType ambientCommCalc free bound capability capType)
    (processTyped : HasType ambientCommCalc free bound process procType) :
    HasType ambientCommCalc free bound (.apply "ACap" [capability, process]) procType :=
  .constructor (rule := ambientCommCalc.terms[13]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide))
    (.cons trivial rfl capabilityTyped (.cons trivial rfl processTyped .nil))

/-- A capability of the pure calculus before a process. -/
theorem prefix_typed {label : String} (listed : label ∈ ["AIn", "AOut", "AOpen"]) {name process : Pattern}
    (nameTyped : HasType ambientCommCalc free bound name nameType)
    (processTyped : HasType ambientCommCalc free bound process procType) :
    HasType ambientCommCalc free bound (.apply label [name, process]) procType := by
  have arguments : ArgumentsHaveTypes ambientCommCalc free bound [name, process]
      [.simple "n" (.base "Name"), .simple "p" (.base "Proc")] :=
    .cons trivial rfl nameTyped (.cons trivial rfl processTyped .nil)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact .constructor (rule := ambientCommCalc.terms[5]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide)) arguments
  · exact .constructor (rule := ambientCommCalc.terms[6]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide)) arguments
  · exact .constructor (rule := ambientCommCalc.terms[7]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide)) arguments

/-- An ambient of a name around a process. -/
theorem amb_typed {name process : Pattern} (nameTyped : HasType ambientCommCalc free bound name nameType)
    (processTyped : HasType ambientCommCalc free bound process procType) :
    HasType ambientCommCalc free bound (.apply "AAmb" [name, process]) procType :=
  .constructor (rule := ambientCommCalc.terms[4]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide))
    (.cons trivial rfl nameTyped (.cons trivial rfl processTyped .nil))

/-- The input of a name, whatever the display name of its bound variable. -/
theorem inName_typed {binder : Option String} {body : Pattern}
    (typed : HasType ambientCommCalc free (nameType :: bound) body procType) :
    HasType ambientCommCalc free bound (.apply "AInName" [.lambda binder body]) procType :=
  .constructor (rule := ambientCommCalc.terms[14]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide))
    (.cons trivial rfl (.lambda typed) .nil)

/-- The output of a name. -/
theorem outName_typed {name : Pattern} (nameTyped : HasType ambientCommCalc free bound name nameType) :
    HasType ambientCommCalc free bound (.apply "AOutName" [name]) procType :=
  .constructor (rule := ambientCommCalc.terms[15]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide))
    (.cons trivial rfl nameTyped .nil)

/-- The input of a capability, whatever the display name of its bound variable. -/
theorem inCap_typed {binder : Option String} {body : Pattern}
    (typed : HasType ambientCommCalc free (capType :: bound) body procType) :
    HasType ambientCommCalc free bound (.apply "AInCap" [.lambda binder body]) procType :=
  .constructor (rule := ambientCommCalc.terms[16]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide))
    (.cons trivial rfl (.lambda typed) .nil)

/-- The output of a capability. -/
theorem outCap_typed {capability : Pattern} (capabilityTyped : HasType ambientCommCalc free bound capability capType) :
    HasType ambientCommCalc free bound (.apply "AOutCap" [capability]) procType :=
  .constructor (rule := ambientCommCalc.terms[17]) (List.getElem_mem (by decide)) (nonBare_of_not_coll (by decide))
    (.cons trivial rfl capabilityTyped .nil)

/-- **A name is a variable**: no constructor makes a name. -/
theorem name_cases {pattern : Pattern} {type : TypeExpr} (typed : HasType ambientCommCalc free bound pattern type)
    (isName : type = nameType) (object : isObjectPattern pattern = true) :
    (∃ index, pattern = .bvar index ∧ bound[index]? = some nameType) ∨
      (∃ name, pattern = .fvar name ∧ free name = some nameType) := by
  have noNameRule : ∀ rule ∈ ambientCommCalc.terms, rule.category ≠ "Name" := by decide
  cases typed with
  | bvar found => exact .inl ⟨_, rfl, isName ▸ found⟩
  | fvar found => exact .inr ⟨_, rfl, isName ▸ found⟩
  | constructor member _ _ =>
      exact absurd (TypeExpr.base.inj isName) (noNameRule _ member)
  | collectionConstructor member _ _ =>
      exact absurd (TypeExpr.base.inj isName) (noNameRule _ member)
  | lambda => cases isName
  | multiLambda => cases isName
  | subst => simp [isObjectPattern] at object
  | collection => cases isName

/-! ## The signature -/

open Mettapedia.GSLT.LanguageDef.BagNormalForm (BagPresentation)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (BlockSignature ReplicationSignature ParallelBag)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientRepBlock)

/-- The parallel constructor declares the bag monoid with inaction as its unit. -/
theorem commBagPresentation : BagPresentation ambientCommCalc ambientCommCalc.terms[1] (some "AZero") where
  bagAuthored := List.getElem_mem (by decide)
  bagShape := ⟨"ps", rfl⟩
  bagAlgebra := rfl
  otherParameters := by
    intro rule member different parameter present
    have labelNe : rule.label ≠ "APar" := by
      intro hl
      have uniq : ∀ r ∈ ambientCommCalc.terms, r.label = "APar" → r = ambientCommCalc.terms[1] := by
        intro r hr hrl
        simp only [ambientCommCalc, terms, commTerms, prefixRule, capRule, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> first | rfl | simp at hrl
      exact different (uniq rule member hl)
    have allGood : ∀ r ∈ ambientCommCalc.terms, r.label ≠ "APar" →
        ∀ p ∈ r.params, Mettapedia.GSLT.LanguageDef.BagNormalForm.collectionFree p.typeExpr = true := by decide
    exact allGood rule member labelNe parameter present
  unitAuthored := by
    intro unit same
    cases Option.some.inj same
    exact ⟨ambientCommCalc.terms[0], List.getElem_mem (by decide), rfl, rfl, rfl⟩

/-- **The calculus has the signature of the restriction-block theory**: a bare parallel bag with inaction as unit,
restriction binding a name over a process, and the laws of restriction declared. -/
instance commSignature : BlockSignature ambientCommCalc ambientBlock where
  bag := ⟨ambientCommCalc.terms[1], ParallelBag.ofBare (commBagPresentation.asBare rfl), rfl⟩
  lawsDeclared := fun _ member => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
  restrictAuthored := ⟨ambientCommCalc.terms[2], List.getElem_mem (by decide), rfl⟩
  restrictShape := by
    intro rule member labelIs
    have h : ∀ r ∈ ambientCommCalc.terms, r.label = "ANu" →
        r.category = "Proc" ∧ r.params = [.abstraction "body" (.arrow (.base "Name") (.base "Proc"))] := by decide
    obtain ⟨hc, hp⟩ := h rule member labelIs
    exact ⟨hc, "body", hp⟩
  unitShape := by
    intro rule member labelIs
    have h : ∀ r ∈ ambientCommCalc.terms, r.label = "AZero" → r.category = "Proc" := by decide
    exact h rule member labelIs
  multisetShape := by intro _ _ listed; simp at listed
  emptyUnitShape := by intro _ listed; simp at listed
  emptyUnitAuthored := by intro _ listed; simp at listed
  labelsUnique := by decide
  params := by
    intro rule member notBare _ parameter present
    simp only [ambientCommCalc, terms, commTerms, prefixRule, capRule, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · simp at present
    · exact absurd ⟨"ps", .hashBag, .base "Proc", rfl⟩ notBare
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    all_goals rcases present with rfl | rfl <;> simp [parameterType?]
  arrowsAbstract := by
    intro rule member notBare _ parameter present domain sort found
    simp only [ambientCommCalc, terms, commTerms, prefixRule, capRule, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · simp at present
    · exact absurd ⟨"ps", .hashBag, .base "Proc", rfl⟩ notBare
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    all_goals rcases present with rfl | rfl <;> simp_all [parameterType?]

/-- **The calculus has the signature of replication.** -/
instance commReplicationSignature : ReplicationSignature ambientCommCalc ambientRepBlock where
  toBlockSignature := commSignature
  replicationDeclared := fun _ member =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))
  replicateAuthored := ⟨ambientCommCalc.terms[3], List.getElem_mem (by decide), rfl⟩
  replicateShape := by
    intro rule member labelIs
    have h : ∀ r ∈ ambientCommCalc.terms, r.label = "ARep" →
        r.category = "Proc" ∧ r.params = [.simple "p" (.base "Proc")] := by decide
    obtain ⟨hc, hp⟩ := h rule member (by simpa [ambientRepBlock] using labelIs)
    exact ⟨hc, "p", hp⟩
  replicateFresh := by decide

/-! ## The laws of paths -/

theorem pathLaw_mem {equation : Equation} (listed : equation ∈ pathLaws) :
    List.Mem equation ambientCommCalc.equations :=
  List.mem_append_right _ listed

/-- **The shapes of the laws of paths**, one orientation each: the empty path, a path, and a capability prefix. -/
inductive PathShape : Pattern → Pattern → Prop where
  | eps (process : Pattern) : PathShape (.apply "ACap" [.apply "CapEps" [], process]) process
  | dot (first rest process : Pattern) :
      PathShape (.apply "ACap" [.apply "CapPath" [first, rest], process])
        (.apply "ACap" [first, .apply "ACap" [rest, process]])
  | capPrefix {cap fused : String}
      (listed : (cap, fused) ∈ [("CapIn", "AIn"), ("CapOut", "AOut"), ("CapOpen", "AOpen")]) (name process : Pattern) :
      PathShape (.apply "ACap" [.apply cap [name], process]) (.apply fused [name, process])

/-- **Each shape of a law of paths is an instance of the law.** -/
theorem PathShape.instance {base : Mettapedia.OSLF.MeTTaIL.ContextualStep.BasePremiseEvaluator}
    {source target : Pattern} (shape : PathShape source target) :
    Mettapedia.GSLT.LanguageDef.EquationSemantics.EquationInstance base ambientCommCalc source target :=
  match shape with
  | .eps process =>
      ⟨0, .forward (initialBindings := [("P", process)]) (finalBindings := [("P", process)])
        (pathLaw_mem (equation := pathEps) (by simp [pathLaws])) (readsRaw_of_none rfl)
        (by simp [pathEps, Mettapedia.OSLF.MeTTaIL.Match.matchPattern, Mettapedia.OSLF.MeTTaIL.Match.matchArgs,
          Mettapedia.OSLF.MeTTaIL.Match.mergeBindings]) (.nil _)
        (by simp [pathEps, Mettapedia.OSLF.MeTTaIL.Match.applyBindings])⟩
  | .dot first rest process =>
      ⟨0, .forward (initialBindings := [("P", process), ("K", rest), ("M", first)])
        (finalBindings := [("P", process), ("K", rest), ("M", first)])
        (pathLaw_mem (equation := pathDot) (by simp [pathLaws])) (readsRaw_of_none rfl)
        (by simp [pathDot, Mettapedia.OSLF.MeTTaIL.Match.matchPattern, Mettapedia.OSLF.MeTTaIL.Match.matchArgs,
          Mettapedia.OSLF.MeTTaIL.Match.mergeBindings]) (.nil _)
        (by simp [pathDot, Mettapedia.OSLF.MeTTaIL.Match.applyBindings])⟩
  | @PathShape.capPrefix cap fused listed name process => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
      have member : Mettapedia.Languages.ProcessCalculi.Ambient.Comm.capPrefix cap fused ∈ pathLaws := by
        rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathLaws]
      exact ⟨0, .forward (initialBindings := [("P", process), ("n", name)])
        (finalBindings := [("P", process), ("n", name)])
        (pathLaw_mem member) (readsRaw_of_none rfl)
        (by simp [Mettapedia.Languages.ProcessCalculi.Ambient.Comm.capPrefix,
          Mettapedia.OSLF.MeTTaIL.Match.matchPattern, Mettapedia.OSLF.MeTTaIL.Match.matchArgs,
          Mettapedia.OSLF.MeTTaIL.Match.mergeBindings]) (.nil _)
        (by simp [Mettapedia.Languages.ProcessCalculi.Ambient.Comm.capPrefix,
          Mettapedia.OSLF.MeTTaIL.Match.applyBindings])
        (Mettapedia.GSLT.LanguageDef.EquationSemantics.keepsPlace_of_binderFree
          (by simp [Mettapedia.Languages.ProcessCalculi.Ambient.Comm.capPrefix, Mettapedia.OSLF.MeTTaIL.Match.binderFree,
            Mettapedia.OSLF.MeTTaIL.Match.binderFreeList])
          (by simp [Mettapedia.Languages.ProcessCalculi.Ambient.Comm.capPrefix, Mettapedia.OSLF.MeTTaIL.Match.binderFree,
            Mettapedia.OSLF.MeTTaIL.Match.binderFreeList]) rfl)⟩

/-- **`ε.P ≡ P`.** -/
theorem eps_equivalent {process : Pattern} (typed : HasType ambientCommCalc free bound process procType) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "ACap" [.apply "CapEps" [], process]) process :=
  SortedEquiv.ofInstance (PathShape.eps process).instance (acap_typed eps_typed typed) typed

/-- **`(M.M').P ≡ M.(M'.P)`.** -/
theorem dot_equivalent {first rest process : Pattern}
    (firstTyped : HasType ambientCommCalc free bound first capType)
    (restTyped : HasType ambientCommCalc free bound rest capType)
    (typed : HasType ambientCommCalc free bound process procType) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "ACap" [.apply "CapPath" [first, rest], process])
      (.apply "ACap" [first, .apply "ACap" [rest, process]]) :=
  SortedEquiv.ofInstance (PathShape.dot first rest process).instance
    (acap_typed (path_typed firstTyped restTyped) typed) (acap_typed firstTyped (acap_typed restTyped typed))

/-- **A capability prefix is the pure calculus's prefix**: `(in n).P ≡ in n.P`, and so for `out` and `open`. -/
theorem capPrefix_equivalent {cap fused : String}
    (listed : (cap, fused) ∈ [("CapIn", "AIn"), ("CapOut", "AOut"), ("CapOpen", "AOpen")]) {name process : Pattern}
    (nameTyped : HasType ambientCommCalc free bound name nameType)
    (typed : HasType ambientCommCalc free bound process procType) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "ACap" [.apply cap [name], process])
      (.apply fused [name, process]) := by
  have labels := listed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at labels
  have capTyped : HasType ambientCommCalc free bound (.apply cap [name]) capType :=
    capability_typed (by rcases labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) nameTyped
  have fusedTyped : HasType ambientCommCalc free bound (.apply fused [name, process]) procType :=
    prefix_typed (by rcases labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) nameTyped typed
  exact SortedEquiv.ofInstance (PathShape.capPrefix listed name process).instance (acap_typed capTyped typed)
    fusedTyped

/-! ## Contexts -/

theorem amb_fill {name first second : Pattern} (nameTyped : HasType ambientCommCalc free bound name nameType)
    (equivalent : ProcEquiv ambientCommCalc ambientBlock free bound first second) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "AAmb" [name, first]) (.apply "AAmb" [name, second]) :=
  SortedEquiv.fill (.apply "AAmb" [name] .hole []) (fun _ typed => amb_typed nameTyped typed) equivalent

theorem prefix_fill {label : String} (listed : label ∈ ["AIn", "AOut", "AOpen"]) {name first second : Pattern}
    (nameTyped : HasType ambientCommCalc free bound name nameType)
    (equivalent : ProcEquiv ambientCommCalc ambientBlock free bound first second) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply label [name, first]) (.apply label [name, second]) :=
  SortedEquiv.fill (.apply label [name] .hole []) (fun _ typed => prefix_typed listed nameTyped typed) equivalent

theorem acap_fill {capability first second : Pattern}
    (capabilityTyped : HasType ambientCommCalc free bound capability capType)
    (equivalent : ProcEquiv ambientCommCalc ambientBlock free bound first second) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "ACap" [capability, first])
      (.apply "ACap" [capability, second]) :=
  SortedEquiv.fill (.apply "ACap" [capability] .hole []) (fun _ typed => acap_typed capabilityTyped typed) equivalent

theorem inName_fill {first second : Pattern}
    (equivalent : ProcEquiv ambientCommCalc ambientBlock free (nameType :: bound) first second)
    (binder : Option String := none) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "AInName" [.lambda binder first])
      (.apply "AInName" [.lambda binder second]) :=
  SortedEquiv.fill (.apply "AInName" [] (.lambda binder .hole) []) (fun _ typed => inName_typed typed) equivalent

theorem inCap_fill {first second : Pattern}
    (equivalent : ProcEquiv ambientCommCalc ambientBlock free (capType :: bound) first second)
    (binder : Option String := none) :
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "AInCap" [.lambda binder first])
      (.apply "AInCap" [.lambda binder second]) :=
  SortedEquiv.fill (.apply "AInCap" [] (.lambda binder .hole) []) (fun _ typed => inCap_typed typed) equivalent

/-! ## The path normal form is equivalent -/

open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff isObjectPatternList_iff)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (size Members restrict_fill collection_congr)

private theorem pathNF_name_eq {name : Pattern}
    (typed : HasType ambientCommCalc free bound name nameType) (object : isObjectPattern name = true) :
    pathNF name = name := by
  rcases name_cases typed rfl object with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl

/-- Canonical typing inversion for capability-sort object terms in `ambientCommCalc`. -/
theorem cap_hasType_cases {capability : Pattern}
    (typed : HasType ambientCommCalc free bound capability capType) (object : isObjectPattern capability = true) :
    (∃ index, capability = .bvar index) ∨
    (∃ name, capability = .fvar name) ∨
    (∃ cap fused name, (cap, fused) ∈ [("CapIn", "AIn"), ("CapOut", "AOut"), ("CapOpen", "AOpen")] ∧
      capability = .apply cap [name] ∧
      HasType ambientCommCalc free bound name nameType ∧ isObjectPattern name = true) ∨
    (capability = .apply "CapEps" []) ∨
    (∃ first second, capability = .apply "CapPath" [first, second] ∧
      HasType ambientCommCalc free bound first capType ∧ isObjectPattern first = true ∧
      HasType ambientCommCalc free bound second capType ∧ isObjectPattern second = true) := by
  cases capability with
  | bvar index => exact .inl ⟨index, rfl⟩
  | fvar name => exact .inr (.inl ⟨name, rfl⟩)
  | lambda => cases typed
  | multiLambda => cases typed
  | subst => simp [isObjectPattern] at object
  | collection =>
      rcases hasType_collection_inversion typed with ⟨_, typeIs, _⟩ | ⟨rule, _, _, member, shape, typeIs, -⟩
      · cases typeIs
      · have noBareCap : ∀ r ∈ ambientCommCalc.terms, r.category = "Cap" →
            (match r.bareParams with | [.simple _ (.collection _ _)] => false | _ => true) = true := by decide
        have h := noBareCap rule member (TypeExpr.base.inj typeIs).symm
        rw [shape] at h; cases h
  | apply label arguments =>
      obtain ⟨rule, member, rfl, -, typeIs, argumentsTyped⟩ := hasType_apply_inversion typed
      have objects : ∀ argument ∈ arguments, isObjectPattern argument = true := by
        simpa [isObjectPattern, isObjectPatternList_iff] using object
      simp only [ambientCommCalc, terms, commTerms, prefixRule, capRule, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> simp only [capType, TypeExpr.base.injEq] at typeIs <;>
        try (exact absurd typeIs (by decide))
      · cases argumentsTyped with
        | cons _ p h rest =>
            cases rest; simp only [parameterType?, Option.some.injEq] at p; subst p
            exact .inr (.inr (.inl ⟨"CapIn", "AIn", _, by simp, rfl, h, objects _ List.mem_cons_self⟩))
      · cases argumentsTyped with
        | cons _ p h rest =>
            cases rest; simp only [parameterType?, Option.some.injEq] at p; subst p
            exact .inr (.inr (.inl ⟨"CapOut", "AOut", _, by simp, rfl, h, objects _ List.mem_cons_self⟩))
      · cases argumentsTyped with
        | cons _ p h rest =>
            cases rest; simp only [parameterType?, Option.some.injEq] at p; subst p
            exact .inr (.inr (.inl ⟨"CapOpen", "AOpen", _, by simp, rfl, h, objects _ List.mem_cons_self⟩))
      · cases argumentsTyped; exact .inr (.inr (.inr (.inl rfl)))
      · cases argumentsTyped with
        | cons _ p1 h1 rest =>
            cases rest with
            | cons _ p2 h2 last =>
                cases last
                simp only [parameterType?, Option.some.injEq] at p1 p2
                subst p1 p2
                exact .inr (.inr (.inr (.inr ⟨_, _, rfl, h1, objects _ List.mem_cons_self,
                  h2, objects _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)))

/-- **A capability is its own path normal form**: it holds no capability prefix. -/
theorem pathNF_capability : ∀ (fuel : Nat) {capability : Pattern}, size capability < fuel →
    HasType ambientCommCalc free bound capability capType → isObjectPattern capability = true →
    pathNF capability = capability
  | 0, _, small, _, _ => absurd small (Nat.not_lt_zero _)
  | fuel + 1, capability, small, typed, object => by
      rcases cap_hasType_cases typed object with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨cap, _, name, _, rfl, nameTyped, nameObj⟩ | rfl |
        ⟨first, second, rfl, h1, o1, h2, o2⟩
      · rfl
      · rfl
      · rcases name_cases nameTyped rfl nameObj with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp [pathNF, pathNFList]
      · simp [pathNF, pathNFList]
      · have s1 : size first < fuel := by
          have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem (by simp : first ∈ [first, second])
          simp only [size] at small; omega
        have s2 : size second < fuel := by
          have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem (by simp : second ∈ [first, second])
          simp only [size] at small; omega
        simp [pathNF, pathNFList, pathNF_capability fuel s1 h1 o1, pathNF_capability fuel s2 h2 o2]

/-- **A prefix by a capability is the prefixes it makes.** -/
theorem prefixes_equivalent : ∀ (fuel : Nat) {capability process : Pattern}, size capability < fuel →
    HasType ambientCommCalc free bound capability capType → isObjectPattern capability = true →
    HasType ambientCommCalc free bound process procType →
    ProcEquiv ambientCommCalc ambientBlock free bound (.apply "ACap" [capability, process])
      (prefixes capability process)
  | 0, _, _, small, _, _, _ => absurd small (Nat.not_lt_zero _)
  | fuel + 1, capability, process, small, typed, object, processTyped => by
      rcases cap_hasType_cases typed object with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨cap, fused, name, listed, rfl, nameTyped, _⟩ | rfl |
        ⟨first, second, rfl, h1, o1, h2, o2⟩
      · exact .refl _
      · exact .refl _
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
        rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact capPrefix_equivalent (by simp) nameTyped processTyped
      · exact eps_equivalent processTyped
      · have s1 : size first < fuel := by
          have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem (by simp : first ∈ [first, second])
          simp only [size] at small; omega
        have s2 : size second < fuel := by
          have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem (by simp : second ∈ [first, second])
          simp only [size] at small; omega
        have secondEquivalent := prefixes_equivalent fuel s2 h2 o2 processTyped
        have secondPrefixed := (SortedEquiv.typed_iff secondEquivalent).mp (acap_typed h2 processTyped)
        have firstEquivalent := prefixes_equivalent fuel s1 h1 o1 secondPrefixed
        exact .trans _ _ _ (dot_equivalent h1 h2 processTyped)
          (.trans _ _ _ (acap_fill h1 secondEquivalent) firstEquivalent)

/-- **A process is equivalent to its path normal form.** -/
theorem pathNF_equivalent : ∀ (fuel : Nat) {bound : List TypeExpr} {process : Pattern}, size process < fuel →
    HasType ambientCommCalc free bound process procType → isObjectPattern process = true →
    ProcEquiv ambientCommCalc ambientBlock free bound process (pathNF process)
  | 0, _, _, small, _, _ => absurd small (Nat.not_lt_zero _)
  | fuel + 1, bound, process, small, typed, object => by
      cases process with
      | bvar _ => exact .refl _
      | fvar _ => exact .refl _
      | lambda => cases typed
      | multiLambda => cases typed
      | subst => simp [isObjectPattern] at object
      | collection kind elements rest =>
          rcases hasType_collection_inversion typed with ⟨_, typeIs, _⟩ |
            ⟨rule, parameterName, elementType, member, shape, typeIs, elementsTyped⟩
          · cases typeIs
          · simp only [ambientCommCalc, terms, commTerms, prefixRule, capRule, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl <;> simp [GrammarRule.bareParams] at shape
            obtain ⟨rfl, rfl, rfl⟩ := shape
            have tailNone : rest = none := by simpa [isObjectPattern] using (Bool.and_eq_true _ _).mp object |>.1
            subst tailNone
            have objects : ∀ element ∈ elements, isObjectPattern element = true := by
              simpa [isObjectPattern, isObjectPatternList_iff] using object
            have members : Members ambientCommCalc ambientBlock free bound elements :=
              fun element member => elementsHaveType_iff.mp elementsTyped element member
            have related : List.Forall₂ (ProcEquiv ambientCommCalc ambientBlock free bound) elements
                (elements.map pathNF) := by
              rw [List.forall₂_map_right_iff]
              refine List.forall₂_same.mpr fun element member => ?_
              have elementSmall : size element < fuel := by
                have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem member
                simp only [size] at small; omega
              exact pathNF_equivalent fuel elementSmall (members element member) (objects element member)
            simp only [pathNF, pathNFList_eq_map]
            exact collection_congr (language := ambientCommCalc) (block := ambientBlock) none members related []
              Members.nil
      | apply label arguments =>
          obtain ⟨rule, member, rfl, notBare, typeIs, argumentsTyped⟩ := hasType_apply_inversion typed
          have objects : ∀ argument ∈ arguments, isObjectPattern argument = true := by
            simpa [isObjectPattern, isObjectPatternList_iff] using object
          have argumentSmall : ∀ argument ∈ arguments, size argument < fuel := fun argument inArguments => by
            have := Mettapedia.GSLT.LanguageDef.RestrictionBlocks.size_lt_of_mem inArguments
            simp only [size] at small; omega
          simp only [ambientCommCalc, terms, commTerms, prefixRule, capRule, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> simp only [procType, TypeExpr.base.injEq] at typeIs <;>
            try (exact absurd typeIs (by decide))
          · cases argumentsTyped; exact .refl _
          · exact absurd ⟨"ps", .hashBag, .base "Proc", rfl⟩ notBare
          · cases argumentsTyped with
            | cons representation parameterType argumentTyped rest =>
                cases rest
                obtain ⟨label, body, rfl⟩ :=
                  (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
                simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                cases argumentTyped with
                | lambda bodyTyped =>
                    have bodySmall : size body < fuel := by
                      have := argumentSmall _ List.mem_cons_self; simp only [size] at this; omega
                    exact restrict_fill (language := ambientCommCalc) (block := ambientBlock)
                      (pathNF_equivalent fuel bodySmall bodyTyped (by simpa [isObjectPattern] using objects _ List.mem_cons_self))
                      label
          · cases argumentsTyped with
            | cons _ parameterType argumentTyped rest =>
                cases rest; simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                exact Mettapedia.GSLT.LanguageDef.RestrictionBlocks.replicate_fill (language := ambientCommCalc)
                  (block := ambientRepBlock)
                  (pathNF_equivalent fuel (argumentSmall _ List.mem_cons_self) argumentTyped (objects _ List.mem_cons_self))
          · cases argumentsTyped with
            | cons _ nameParameter nameTyped rest =>
                cases rest with
                | cons _ contentParameter contentTyped last =>
                    cases last; simp only [parameterType?, Option.some.injEq] at nameParameter contentParameter
                    subst nameParameter contentParameter
                    rw [pathNF_apply_of_ne (by decide), List.map_cons, List.map_cons, List.map_nil,
                      pathNF_name_eq nameTyped (objects _ List.mem_cons_self)]
                    exact amb_fill nameTyped (pathNF_equivalent fuel
                      (argumentSmall _ (List.mem_cons_of_mem _ List.mem_cons_self)) contentTyped
                      (objects _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          all_goals try (
            cases argumentsTyped with
            | cons _ nameParameter nameTyped rest =>
                cases rest with
                | cons _ contentParameter contentTyped last =>
                    cases last; simp only [parameterType?, Option.some.injEq] at nameParameter contentParameter
                    subst nameParameter contentParameter
                    rw [pathNF_apply_of_ne (by decide), List.map_cons, List.map_cons, List.map_nil,
                      pathNF_name_eq nameTyped (objects _ List.mem_cons_self)]
                    exact prefix_fill (by simp) nameTyped (pathNF_equivalent fuel
                      (argumentSmall _ (List.mem_cons_of_mem _ List.mem_cons_self)) contentTyped
                      (objects _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          · cases argumentsTyped with
            | cons _ capabilityParameter capabilityTyped rest =>
                cases rest with
                | cons _ contentParameter contentTyped last =>
                    cases last; simp only [parameterType?, Option.some.injEq] at capabilityParameter contentParameter
                    subst capabilityParameter contentParameter
                    have contentEquivalent := pathNF_equivalent fuel
                      (argumentSmall _ (List.mem_cons_of_mem _ List.mem_cons_self)) contentTyped
                      (objects _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    have normalTyped := (SortedEquiv.typed_iff contentEquivalent).mp contentTyped
                    exact .trans _ _ _ (acap_fill capabilityTyped contentEquivalent)
                      (prefixes_equivalent (size _ + 1) (Nat.lt_succ_self _) capabilityTyped
                        (objects _ List.mem_cons_self) normalTyped)
          · cases argumentsTyped with
            | cons representation parameterType argumentTyped rest =>
                cases rest
                obtain ⟨label, body, rfl⟩ :=
                  (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
                simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                cases argumentTyped with
                | lambda bodyTyped =>
                    have bodySmall : size body < fuel := by
                      have := argumentSmall _ List.mem_cons_self; simp only [size] at this; omega
                    rw [pathNF_apply_of_ne (by decide), List.map_cons, List.map_nil]
                    exact inName_fill (pathNF_equivalent fuel bodySmall bodyTyped
                      (by simpa [isObjectPattern] using objects _ List.mem_cons_self)) label
          · cases argumentsTyped with
            | cons _ parameter nameTyped rest =>
                cases rest; simp only [parameterType?, Option.some.injEq] at parameter; subst parameter
                rw [pathNF_apply_of_ne (by decide), List.map_cons, List.map_nil,
                  pathNF_name_eq nameTyped (objects _ List.mem_cons_self)]
                exact .refl _
          · cases argumentsTyped with
            | cons representation parameterType argumentTyped rest =>
                cases rest
                obtain ⟨label, body, rfl⟩ :=
                  (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
                simp only [parameterType?, Option.some.injEq] at parameterType; subst parameterType
                cases argumentTyped with
                | lambda bodyTyped =>
                    have bodySmall : size body < fuel := by
                      have := argumentSmall _ List.mem_cons_self; simp only [size] at this; omega
                    rw [pathNF_apply_of_ne (by decide), List.map_cons, List.map_nil]
                    exact inCap_fill (pathNF_equivalent fuel bodySmall bodyTyped
                      (by simpa [isObjectPattern] using objects _ List.mem_cons_self)) label
          · cases argumentsTyped with
            | cons _ parameter capabilityTyped rest =>
                cases rest; simp only [parameterType?, Option.some.injEq] at parameter; subst parameter
                rw [pathNF_apply_of_ne (by decide), List.map_cons, List.map_nil,
                  pathNF_capability (size _ + 1) (Nat.lt_succ_self _) capabilityTyped (objects _ List.mem_cons_self)]
                exact .refl _

end Mettapedia.Languages.ProcessCalculi.Ambient.Comm
