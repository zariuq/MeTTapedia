module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SortedFramedAt
public import Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSemantics
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement

/-!
# Rule instances at a sort

The executable conclusion uses all capture sites of the rule. The contextual
instance records rule and match positions and characterizes the corresponding
sorted root reduction. On aligned rules, the two conclusions agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.RuleInstances

open Mettapedia.GSLT.Control (FrameSet FramedAt SortedFramed binderOf withBody)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings)
open Mettapedia.GSLT.LanguageDef.FormationFibred.Signature (mem_of_mem_partOf)
open Mettapedia.GSLT.LanguageDef.FormationFibred.Authored (Index Formed BaseSort declaredSortedCheck
  signatureChecked sortedRoot sortedFramed_of_framed_checked argument_content_checked element_content_checked
  port_content_checked cut_content_checked typeAtVia declaresAt argumentTypeAt portTypesAt binderFrame
  binderSorts arrowParts multiArrowParts SortedFramedAt ApplicationVia CollectionVia
  argumentSortVia argument_formed_via member_formed_via canonicalList_iff objectList_iff scopedList_iff
  formed_apply_iff formed_collection_iff sortedFramedAt_formed typeAtVia_of_sortedFramedAt)
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence (Licensed)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions (Address)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.GeneralPremise (Environment Event MatchingInterpretation)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReduct? ruleReduct?_of_readsByCapture
  ruleAligned ruleAligned_parts instantiate_right)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment)
open Mettapedia.OSLF.MeTTaIL.Syntax

def checkedBindings (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr)
    (scope : BinderScope) (rule : RewriteRule) (bindings : Bindings) : Bool :=
  checkSortedBindings language free bound scope (instanceContext rule) bindings &&
    checkRestsSpliced rule.right bindings

/-- Instantiate the conclusion at all capture sites, including premise outputs. -/
def checkedReduct? (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr)
    (scope : BinderScope) (rule : RewriteRule) (bindings : Bindings) : Option Pattern :=
  if checkedBindings language free bound scope rule bindings then
    ruleReduct? rule bindings
  else none

theorem checkedReduct?_eq_some_iff {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {scope : BinderScope} {rule : RewriteRule} {bindings : Bindings}
    {target : Pattern} :
    checkedReduct? language free bound scope rule bindings = some target ↔
      SortedBindings language free bound scope (instanceContext rule) bindings ∧
        RestsSpliced rule.right bindings ∧ ruleReduct? rule bindings = some target := by
  rw [checkedReduct?, checkedBindings, ← checkSortedBindings_eq_true_iff, ← checkRestsSpliced_eq_true_iff, ← and_assoc,
    ← Bool.and_eq_true]
  split <;> simp_all

theorem checkedReduct?_iff_contextual_of_aligned {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {scope : BinderScope} {rule : RewriteRule} {bindings : Bindings}
    {target : Pattern} (aligned : ruleAligned rule = true) :
    checkedReduct? language free bound scope rule bindings = some target ↔
      SortedBindings language free bound scope (instanceContext rule) bindings ∧
        RestsSpliced rule.right bindings ∧ applyBindingsForRule language rule bindings = target := by
  rw [checkedReduct?_eq_some_iff, ruleReduct?_of_readsByCapture (ruleAligned_parts aligned).1,
    instantiate_right language bindings aligned, Option.some.injEq]

/-- Read a checked conclusion back as a sorted step of the selected rule
and match occurrence, with the supplied scoped premise derivation. -/
theorem sortedStepAt_of_checkedReduct {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {scope : BinderScope} {type : TypeExpr} {rule : RewriteRule} {source target : Pattern}
    {ruleIndex matchIndex fuel : Nat} {initial final : Bindings}
    (declared : language.rewrites[ruleIndex]? = some rule)
    (matched : (matchPattern rule.left source)[matchIndex]? = some initial)
    (premises : SortedPremisesAt base language free fuel initial rule.premises final)
    (typed : RuleTyping language rule scope type)
    (aligned : ruleAligned rule = true)
    (result : checkedReduct? language free bound scope rule final = some target) :
    SortedStepAt base language free (fuel + 1) bound type source target := by
  obtain ⟨sorted, spliced, instantiated⟩ := (checkedReduct?_iff_contextual_of_aligned aligned).mp result
  refine .rule (List.mem_of_getElem? declared) ?_ premises typed sorted spliced instantiated
  rw [matchPatternForRule_eq_syntactic]
  exact List.mem_of_getElem? matched

/-- Evidence for the contextual judgment at an indexed declaration and
match. Its raw conclusion agrees with the scoped computation on aligned rules. -/
structure CheckedInstance (base : BasePremiseEvaluator) (language : LanguageDef.Source) (free : FreeTypeContext)
    (fuel : Nat) (bound : List TypeExpr) (type : TypeExpr) (source target : Pattern) where
  ruleIndex : Nat
  matchIndex : Nat
  rule : RewriteRule
  scope : BinderScope
  initial : Bindings
  final : Bindings
  declared : language.rewrites[ruleIndex]? = some rule
  matched : (matchPattern rule.left source)[matchIndex]? = some initial
  premises : SortedPremisesAt base language free fuel initial rule.premises final
  typed : RuleTyping language rule scope type
  sorted : SortedBindings language free bound scope (instanceContext rule) final
  spliced : RestsSpliced rule.right final
  contextual : applyBindingsForRule language rule final = target

theorem CheckedInstance.reduct {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (firing : CheckedInstance base language free fuel bound type source target)
    (aligned : ruleAligned firing.rule = true) :
    checkedReduct? language free bound firing.scope firing.rule firing.final = some target :=
  (checkedReduct?_iff_contextual_of_aligned aligned).mpr ⟨firing.sorted,firing.spliced,firing.contextual⟩

theorem sortedStepAt_iff_nonempty_checkedInstance {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {free : FreeTypeContext} {fuel : Nat}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern} :
    SortedStepAt base language free (fuel + 1) bound type source target ↔
      Nonempty (CheckedInstance base language free fuel bound type source target) := by
  constructor
  · intro step
    cases step with
    | rule declared matched premises typed sorted spliced instantiated =>
        obtain ⟨ruleIndex, ruleAt⟩ := List.getElem?_of_mem declared
        rw [matchPatternForRule_eq_syntactic] at matched
        obtain ⟨matchIndex, matchAt⟩ := List.getElem?_of_mem matched
        exact ⟨⟨ruleIndex, matchIndex, _, _, _, _, ruleAt, matchAt, premises, typed,
          sorted, spliced, instantiated⟩⟩
  · rintro ⟨firing⟩
    refine .rule (List.mem_of_getElem? firing.declared) ?_ firing.premises firing.typed firing.sorted
      firing.spliced firing.contextual
    rw [matchPatternForRule_eq_syntactic]
    exact List.mem_of_getElem? firing.matched

/-- The root relation on the checked signature's fibres uses rule instances
in the free context at the selected sort. A port supplies the extended free
context by opening the binder at fresh names. -/
def Root (base : BasePremiseEvaluator) (language : LanguageDef.Source) (s : Index)
    (source target : Pattern) : Prop :=
  ∃ fuel, Nonempty (CheckedInstance base language s.1 fuel [] s.2 source target)

/-- Root firings of the authored premise judgment in the context and at the
sort of the addressed hole. Opened ports supply the extended free context. -/
def InterpretedRoot {Choice : Index → Type} (environment : Environment)
    (meaning : (site : Index) → MatchingInterpretation (Choice site))
    (site : Index) (source target : Pattern) : Prop :=
  ∃ (index : Nat) (trace : List (Choice site)) (captured completed : Assignment)
    (history : List (Event (Choice site))),
    Mettapedia.OSLF.MeTTaIL.GeneralPremise.Interpreted.RootFiring (meaning site)
      { environment with free := site.1 } [] site.2 source index trace captured completed history target

/-- Transport matcher evidence at the sort and in the free context of each
root firing. Its rule, assignments and ordered premise history are retained. -/
theorem InterpretedRoot.transport {Left Right : Index → Type} {environment : Environment}
    {left : (site : Index) → MatchingInterpretation (Left site)}
    {right : (site : Index) → MatchingInterpretation (Right site)}
    (hom : ∀ site, (left site).Hom (right site)) :
    InterpretedRoot environment left ≤ InterpretedRoot environment right := by
  rintro site source target ⟨index, trace, captured, completed, history, firing⟩
  exact ⟨index, (hom site).trace trace, captured, completed, Event.mapHistory (hom site).trace history,
    firing.transport (hom site)⟩

/-- A change of interpretation maps the root evidence at every witnessed
occurrence, including each fresh opening at a binder port. -/
theorem InterpretedRoot.framedAt_transport {Left Right : Index → Type} {environment : Environment}
    {left : (site : Index) → MatchingInterpretation (Left site)}
    {right : (site : Index) → MatchingInterpretation (Right site)}
    (hom : ∀ site, (left site).Hom (right site)) {site : Index} {source target : Pattern}
    {address : Address} {via : List TypingFrame}
    (step : SortedFramedAt environment.language (InterpretedRoot environment left) site source address via target) :
    SortedFramedAt environment.language (InterpretedRoot environment right) site source address via target :=
  step.mono (InterpretedRoot.transport hom)

/-- The authored root judgment forms both endpoints at the hole's sort. -/
theorem InterpretedRoot.formed {Choice : Index → Type} {environment : Environment}
    {meaning : (site : Index) → MatchingInterpretation (Choice site)} {site : Index} {source target : Pattern}
    (step : InterpretedRoot environment meaning site source target) :
    Formed environment.language site source ∧ Formed environment.language site target := by
  obtain ⟨_, _, _, _, _, firing⟩ := step
  cases firing with
  | fire _ _ _ before _ _ _ _ after => exact ⟨before, after⟩

/-- An addressed authored firing forms both endpoints at the enclosing sort.
Its declarations form the contexts and the root judgment forms the redex. -/
theorem InterpretedRoot.framedAt_formed {Choice : Index → Type} {environment : Environment}
    {meaning : (site : Index) → MatchingInterpretation (Choice site)} {site : Index} {source target : Pattern}
    {address : Address} {via : List TypingFrame}
    (step : SortedFramedAt environment.language (InterpretedRoot environment meaning) site source address via target) :
    Formed environment.language site source ∧ Formed environment.language site target := by
  have sourceFormed : Formed environment.language site source := by
    cases step with
    | root firing => exact (InterpretedRoot.formed firing).1
    | argument app _ _ _ _ | port _ app _ _ _ _ _ _ _ => exact formed_apply_iff.mpr ⟨_, _, app⟩
    | consume carrier _ _ _ | keep carrier _ _ _ | group carrier _ _ _ _ | segment carrier _ _ _ =>
        exact formed_collection_iff.mpr ⟨_, _, carrier⟩
  exact ⟨sourceFormed, sortedFramedAt_formed (fun firing _ => (InterpretedRoot.formed firing).2) step sourceFormed⟩

theorem root_iff_sortedStep {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {s : Index} {source target : Pattern} :
    Root base language s source target ↔ SortedStep base language s.1 [] s.2 source target := by
  constructor
  · rintro ⟨fuel, firing⟩
    exact ⟨fuel + 1, sortedStepAt_iff_nonempty_checkedInstance.mpr firing⟩
  · rintro ⟨fuel, step⟩
    cases fuel with
    | zero => cases step
    | succ fuel => exact ⟨fuel, sortedStepAt_iff_nonempty_checkedInstance.mp step⟩

theorem root_eq_sortedStep (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
    Root base language = fun s => SortedStep base language s.1 [] s.2 :=
  funext fun _ => funext fun _ => funext fun _ => propext root_iff_sortedStep

/-- The checked frames lift the same root reductions in both directions.
Opening a port and selecting an element or cut are governed by the authored
signature in both relations. -/
theorem framed_iff {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {s : Index} {source target : Pattern} :
    SortedFramed (signatureChecked language).frames (Root base language) s source target ↔
      SortedFramed (signatureChecked language).frames
        (fun i => SortedStep base language i.1 [] i.2) s source target := by
  rw [root_eq_sortedStep]

/-- Root checking and sorted reduction give the same addressed step for
each declaration witness and selection. -/
theorem framedAt_iff {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {s : Index} {source target : Pattern} {address : Address} {via : List TypingFrame} :
    SortedFramedAt language (Root base language) s source address via target ↔
      SortedFramedAt language (fun i => SortedStep base language i.1 [] i.2)
        s source address via target := by
  rw [root_eq_sortedStep]

private theorem framed_checkedInstances {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {s : Index} {source target : Pattern}
    (step : SortedFramed (signatureChecked language).frames (fun _ => sortedRoot base language) s source target)
    (formed : Formed language s source) :
    SortedFramed (signatureChecked language).frames (Root base language) s source target := by
  induction step with
  | root contracts => exact .root (root_iff_sortedStep.mpr (contracts _ formed))
  | argument guard selected _ ih =>
      exact .argument guard selected (ih (argument_content_checked formed guard selected))
  | port avoid guard selected binder _ ih =>
      obtain ⟨avoid', bodies⟩ := port_content_checked formed guard selected binder
      refine .port (avoid ++ avoid') guard selected binder fun names length distinct fresh => ?_
      exact ih names length distinct
        (fun name member inside => fresh name member (List.mem_append_left _ inside))
        (bodies names length distinct
          (fun name member inside => fresh name member (List.mem_append_right _ inside)))
  | element guard selected _ ih =>
      exact .element guard selected (ih (element_content_checked formed guard selected))
  | keep guard selected _ ih =>
      exact .keep guard selected (ih (element_content_checked formed guard selected))
  | group guard unordered cut contracts =>
      exact .group guard unordered cut (root_iff_sortedStep.mpr
        (contracts _ (cut_content_checked formed guard fun _ member => mem_of_mem_partOf member)))
  | segment guard segment contracts =>
      exact .segment guard segment (root_iff_sortedStep.mpr
        (contracts _ (cut_content_checked formed guard fun _ member =>
          List.mem_of_mem_drop (List.mem_of_mem_take member))))

/-- A declared addressed firing of the sorted root judgments admits checked
rule instances at the hole sorts selected by the checked signature. The
formation of each hole follows its guard, including the opened port contexts. -/
theorem framed_of_framedAt {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (check : declaredSortedCheck language = true) {s : Index} {source target : Pattern} {address : Address}
    (step : FramedAt (FrameSet.declared language) (sortedRoot base language) source address target)
    (baseSort : BaseSort s) (formed : Formed language s source) :
    SortedFramed (signatureChecked language).frames (Root base language) s source target :=
  framed_checkedInstances (sortedFramed_of_framed_checked check
    (Mettapedia.GSLT.Control.framed_of_framedAt step) baseSort formed) formed

/-! ## Addresses at a formed occurrence -/

/-- Read the focus's binder context in outer-to-inner order. Entering a
binder puts its variable types before those already in scope. -/
def boundContext (ambient : List TypeExpr) (frames : List TypingFrame) : List TypeExpr :=
  frames.foldl (fun bound frame =>
    match frame with
    | .lambda domain => domain :: bound
    | .multiLambda arity domain => List.replicate arity domain ++ bound
    | _ => bound) ambient

theorem boundContext_eq_focusBound {language : LanguageDef.Source} {free : FreeTypeContext}
    {permissions : OperationalPermissions} {bound : List TypeExpr} {type : TypeExpr}
    {source : Pattern} {site : SiteData}
    (licensed : Licensed language free permissions bound type source site) :
    boundContext bound site.typingFrames = site.focusBound := by
  induction licensed <;> first | rfl | assumption

/-- The child address represented by an ordinary replacement. A port enters
the constructor's selected child and then its binder body. Keeping an
element and contracting a cut use their own replacement operations. -/
def ordinaryAddress? : Address → Option (List Nat)
  | [] => some []
  | .argument i :: tail | .consume i :: tail => (ordinaryAddress? tail).map (i :: ·)
  | .port i :: tail => (ordinaryAddress? tail).map (i :: 0 :: ·)
  | _ => none

private theorem binderCodomain {parameter : TermParam} {domain codomain : TypeExpr}
    {sorts : TypeExpr × TypeExpr} (typed : parameterType? parameter = some (.arrow domain codomain))
    (found : binderSorts parameter = some sorts) : sorts.2 = codomain := by
  cases parameter with
  | simple => simp [binderSorts] at found
  | abstractionNamed =>
      simp only [binderSorts, typed, arrowParts, Option.some.injEq] at found
      rw [← found]
  | multiAbstractionNamed =>
      cases domain <;> simp [binderSorts, typed, multiArrowParts] at found
      exact (congrArg Prod.snd found).symm

/-- The selected declarations read the compiler's focus sort whenever the
declared frames admit its address. This uses the recorded declarations, even
when several declarations type the same source. -/
theorem typeAtVia_focusType {language : LanguageDef.Source} {free : FreeTypeContext}
    {permission : OperationalPermissions} {address : Address} {bound : List TypeExpr}
    {type readType : TypeExpr} {source : Pattern} {site : SiteData}
    (licensed : Licensed language free permission bound type source site)
    (erased : ordinaryAddress? address = some site.address)
    (read : typeAtVia language type source address site.typingFrames = some readType) :
    readType = site.focusType := by
  induction address generalizing bound type readType source site with
  | nil =>
      cases licensed <;> simp_all [ordinaryAddress?, SiteData.here, SiteData.wrapApplication,
        SiteData.wrapLambda, SiteData.wrapMultiLambda, SiteData.wrapCollection, typeAtVia]
  | cons selector address ih =>
      cases licensed with
      | here =>
          cases selector <;> simp [ordinaryAddress?, SiteData.here] at erased
      | lambda => cases selector <;> simp [typeAtVia] at read
      | multiLambda => cases selector <;> simp [typeAtVia] at read
      | @application bound rule d i args arg parameter paramType inner
          declared ordinary typed object atArg atParam paramSort permitted below =>
          have lookup := List.mk_mem_zipIdx_iff_getElem?.mp declared
          cases selector with
          | argument j =>
              simp only [ordinaryAddress?, SiteData.wrapApplication, Option.map_eq_some_iff, List.cons.injEq] at erased
              obtain ⟨_, erased, rfl, rfl⟩ := erased
              cases parameter with
              | simple name sort =>
                  obtain rfl : sort = paramType := Option.some.inj paramSort
                  simp [typeAtVia, SiteData.wrapApplication, declaresAt, lookup, argumentTypeAt, atParam, atArg] at read
                  obtain ⟨_, _, deeper⟩ := Option.bind_eq_some_iff.mp read
                  exact ih (site := inner) below erased deeper
              | abstractionNamed name body sort =>
                  simp [typeAtVia, SiteData.wrapApplication, declaresAt, lookup, argumentTypeAt, atParam] at read
              | multiAbstractionNamed names body sort =>
                  simp [typeAtVia, SiteData.wrapApplication, declaresAt, lookup, argumentTypeAt, atParam] at read
          | port j =>
              simp only [ordinaryAddress?, SiteData.wrapApplication, Option.map_eq_some_iff, List.cons.injEq] at erased
              obtain ⟨_, erased, rfl, innerAddress⟩ := erased
              cases below with
              | here => simp [SiteData.here] at innerAddress
              | @lambda bound' binder body domain codomain bodySite _ under
              | @multiLambda bound' arity names body domain codomain bodySite _ under =>
                  have tailAddress := List.cons.inj innerAddress |>.2
                  have tailErased := erased.trans (congrArg some tailAddress)
                  simp only [typeAtVia, SiteData.wrapApplication, SiteData.wrapLambda, SiteData.wrapMultiLambda,
                    declaresAt, lookup, Option.any_some, beq_self_eq_true, Bool.and_self, ite_true,
                    portTypesAt, atParam, atArg, Option.bind_some, binderOf] at read
                  obtain ⟨_, _, sortsRead⟩ := Option.bind_eq_some_iff.mp read
                  obtain ⟨sorts, sortsFound, next⟩ := Option.bind_eq_some_iff.mp sortsRead
                  have typeEq := binderCodomain paramSort sortsFound
                  split at next
                  · rw [typeEq] at next
                    exact ih (site := bodySite) under tailErased next
                  · cases next
              | application | directCollection | authoredCollection =>
                  simp [typeAtVia, SiteData.wrapApplication, SiteData.wrapCollection, atArg, binderOf] at read
          | consume => simp [typeAtVia] at read
          | keep | group | segment => simp [ordinaryAddress?] at erased
      | @directCollection bound kind elems i elem elemType inner permitted typed objects selected below =>
          cases selector with
          | consume j =>
              simp only [ordinaryAddress?, SiteData.wrapCollection, Option.map_eq_some_iff, List.cons.injEq] at erased
              obtain ⟨_, erased, rfl, rfl⟩ := erased
              simp [typeAtVia, SiteData.wrapCollection, CollectionCarrier.elementType?, selected] at read
              obtain ⟨_, _, deeper⟩ := Option.bind_eq_some_iff.mp read
              exact ih (site := inner) below erased deeper
          | argument | port => simp [typeAtVia] at read
          | keep | group | segment => simp [ordinaryAddress?] at erased
      | @authoredCollection bound rule d name kind elems i elem elemType inner
          declared shape permitted typed objects selected below =>
          cases selector with
          | consume j =>
              simp only [ordinaryAddress?, SiteData.wrapCollection, Option.map_eq_some_iff, List.cons.injEq] at erased
              obtain ⟨_, erased, rfl, rfl⟩ := erased
              have elementRead : CollectionCarrier.elementType? language.terms kind (.base rule.category)
                  (.authoredCollection d) = some elemType :=
                CollectionCarrier.elementType?_eq_some_iff.mpr
                  ⟨rule, name, List.mk_mem_zipIdx_iff_getElem?.mp declared, rfl, shape⟩
              simp [typeAtVia, SiteData.wrapCollection, elementRead, selected] at read
              obtain ⟨_, _, deeper⟩ := Option.bind_eq_some_iff.mp read
              exact ih (site := inner) below erased deeper
          | argument | port => simp [typeAtVia] at read
          | keep | group | segment => simp [ordinaryAddress?] at erased

private theorem collectionVia_of_elements {language : LanguageDef.Source} {free : FreeTypeContext}
    {kind : CollType} {type element : TypeExpr} {elems : List Pattern} {frame : TypingFrame}
    (carrier : CollectionCarrier.Declares language.terms kind type frame element)
    (typed : ElementsHaveType language free [] elems element)
    (formed : Formed language (free, type) (.collection kind elems none)) :
    CollectionVia language (free, type) kind elems none frame element := by
  refine ⟨carrier, fun a member => ?_, rfl⟩
  obtain ⟨_, atMember⟩ := List.getElem?_of_mem member
  exact ⟨typed.element_at atMember, canonicalList_iff.mp formed.2.1 a member,
    objectList_iff.mp ((Bool.and_eq_true _ _).mp formed.2.2.1).2 a member,
    scopedList_iff.mp formed.2.2.2 a member⟩

/-- Refill an addressed step through a licensed path of arguments and consumed
elements. The enclosing declarations precede the step's own witness. -/
theorem sortedFramedAt_append_of_licensed {language : LanguageDef.Source} {free : FreeTypeContext}
    {permission : OperationalPermissions} {root : Index → Pattern → Pattern → Prop}
    {type : TypeExpr} {source target : Pattern} {site : SiteData} {address suffix : Address}
    {suffixFrames : List TypingFrame}
    (licensed : Licensed language free permission [] type source site)
    (formed : Formed language (free, type) source)
    (erased : ordinaryAddress? address = some site.address)
    (read : typeAtVia language type source address site.typingFrames = some site.focusType)
    (noPorts : ∀ i, .port i ∉ address)
    (firing : SortedFramedAt language root (free, site.focusType) site.focus suffix suffixFrames target) :
    SortedFramedAt language root (free, type) source (address ++ suffix)
      (site.typingFrames ++ suffixFrames) (site.context.fill target) := by
  induction address generalizing type source site with
  | nil =>
      cases licensed with
      | here => exact firing
      | _ =>
          simp [ordinaryAddress?, SiteData.wrapApplication, SiteData.wrapLambda, SiteData.wrapMultiLambda,
            SiteData.wrapCollection] at erased
  | cons selector address ih =>
      have noPortsTail := fun i inside => noPorts i (List.mem_cons_of_mem _ inside)
      have collection {ty elementType : TypeExpr} {kind : CollType} {elems : List Pattern}
          {i : Nat} {item : Pattern} {inner : SiteData} {frame : TypingFrame}
          (carrier : CollectionCarrier.Declares language.terms kind ty frame elementType)
          (typed : ElementsHaveType language free [] elems elementType)
          (selected : elems[i]? = some item)
          (below : Licensed language free permission [] elementType item inner)
          (formed : Formed language (free, ty) (.collection kind elems none))
          (erased : ordinaryAddress? (selector :: address) =
            some (inner.wrapCollection frame kind elems i).address)
          (read : typeAtVia language ty (.collection kind elems none) (selector :: address)
            (inner.wrapCollection frame kind elems i).typingFrames = some inner.focusType)
          (firing : SortedFramedAt language root (free, inner.focusType)
            inner.focus suffix suffixFrames target) :
          SortedFramedAt language root (free, ty) (.collection kind elems none)
            ((selector :: address) ++ suffix) ((inner.wrapCollection frame kind elems i).typingFrames ++ suffixFrames)
            ((inner.wrapCollection frame kind elems i).context.fill target) := by
        cases selector with
        | consume j =>
            simp only [ordinaryAddress?, SiteData.wrapCollection, Option.map_eq_some_iff, List.cons.injEq] at erased
            obtain ⟨_, erased, rfl, rfl⟩ := erased
            simp [typeAtVia, SiteData.wrapCollection, CollectionCarrier.elementType?_eq_some_iff.mpr carrier, selected]
              at read
            obtain ⟨guardResult, guard, deeper⟩ := Option.bind_eq_some_iff.mp read
            cases guardResult
            have via := collectionVia_of_elements carrier typed formed
            have deeperStep := ih (site := inner) below (member_formed_via via (List.mem_of_getElem? selected))
              erased deeper noPortsTail firing
            simpa [SiteData.wrapCollection, OneHoleContext.fill,
              List.set_eq_take_append_cons_drop, (List.getElem?_eq_some_iff.mp selected).1] using
              SortedFramedAt.consume via guard selected deeperStep
        | argument | port => simp [typeAtVia] at read
        | keep | group | segment => simp [ordinaryAddress?] at erased
      cases licensed with
      | here => cases selector <;> simp [ordinaryAddress?, SiteData.here] at erased
      | lambda => cases selector <;> simp [typeAtVia] at read
      | multiLambda => cases selector <;> simp [typeAtVia] at read
      | @application bound rule d i args arg parameter paramType inner
          declared ordinary typed object atArg atParam paramSort permitted below =>
          cases selector with
          | argument j =>
              simp only [ordinaryAddress?, SiteData.wrapApplication, Option.map_eq_some_iff, List.cons.injEq] at erased
              obtain ⟨_, erased, rfl, rfl⟩ := erased
              have lookup := List.mk_mem_zipIdx_iff_getElem?.mp declared
              cases parameter with
              | simple name sort =>
                  obtain rfl : sort = paramType := Option.some.inj paramSort
                  simp [typeAtVia, SiteData.wrapApplication, declaresAt, lookup, argumentTypeAt, atParam, atArg] at read
                  obtain ⟨guardResult, guard, deeper⟩ := Option.bind_eq_some_iff.mp read
                  cases guardResult
                  have via : ApplicationVia language (free, .base rule.category) rule.label args d rule :=
                    ⟨lookup, rfl, rfl, ordinary, typed, formed.2.1, object, formed.2.2.2⟩
                  have innerFormed := argument_formed_via (s' := (free, sort)) via (by simp [argumentSortVia, lookup, atParam]) atArg
                  have deeperStep := ih (site := inner) below innerFormed erased deeper noPortsTail firing
                  simpa [SiteData.wrapApplication, OneHoleContext.fill,
                    List.set_eq_take_append_cons_drop, (List.getElem?_eq_some_iff.mp atArg).1] using
                    SortedFramedAt.argument via guard atParam atArg deeperStep
              | abstractionNamed name body sort =>
                  simp [typeAtVia, SiteData.wrapApplication, declaresAt, lookup, argumentTypeAt, atParam] at read
              | multiAbstractionNamed names body sort =>
                  simp [typeAtVia, SiteData.wrapApplication, declaresAt, lookup, argumentTypeAt, atParam] at read
          | port i => exact (noPorts i List.mem_cons_self).elim
          | consume => simp [typeAtVia] at read
          | keep | group | segment => simp [ordinaryAddress?] at erased
      | directCollection _ typed _ selected below =>
          exact collection ⟨rfl, rfl⟩ typed selected below formed erased read firing
      | authoredCollection declared shape _ typed _ selected below =>
          exact collection ⟨_, _, List.mk_mem_zipIdx_iff_getElem?.mp declared, rfl, shape⟩
            typed selected below formed erased read firing

/-- Restrict an addressed step to the suffix selected by a licensed path.
The contractum refills the same context at the same declarations. -/
theorem sortedFramedAt_suffix_of_licensed {language : LanguageDef.Source} {free : FreeTypeContext}
    {permission : OperationalPermissions} {root : Index → Pattern → Pattern → Prop}
    {type : TypeExpr} {source result : Pattern} {site : SiteData} {address suffix : Address}
    {suffixFrames : List TypingFrame}
    (licensed : Licensed language free permission [] type source site)
    (erased : ordinaryAddress? address = some site.address) (noPorts : ∀ i, .port i ∉ address)
    (step : SortedFramedAt language root (free, type) source (address ++ suffix)
      (site.typingFrames ++ suffixFrames) result) :
    ∃ target, site.context.fill target = result ∧
      SortedFramedAt language root (free, site.focusType) site.focus suffix suffixFrames target := by
  induction address generalizing type source site result with
  | nil =>
      cases licensed with
      | here => exact ⟨result, rfl, step⟩
      | _ =>
          simp [ordinaryAddress?, SiteData.wrapApplication, SiteData.wrapLambda, SiteData.wrapMultiLambda,
            SiteData.wrapCollection] at erased
  | cons selector address ih =>
      have noPortsTail := fun i inside => noPorts i (List.mem_cons_of_mem _ inside)
      have collection {ty elementType : TypeExpr} {kind : CollType} {elems : List Pattern}
          {i : Nat} {item : Pattern} {inner : SiteData} {frame : TypingFrame} {result : Pattern}
          (carrier : CollectionCarrier.Declares language.terms kind ty frame elementType)
          (selected : elems[i]? = some item)
          (below : Licensed language free permission [] elementType item inner)
          (erased : ordinaryAddress? (selector :: address) = some (inner.wrapCollection frame kind elems i).address)
          (step : SortedFramedAt language root (free, ty) (.collection kind elems none)
            ((selector :: address) ++ suffix) ((inner.wrapCollection frame kind elems i).typingFrames ++ suffixFrames)
            result) :
          ∃ target, (inner.wrapCollection frame kind elems i).context.fill target = result ∧
            SortedFramedAt language root (free, inner.focusType) inner.focus suffix suffixFrames target := by
        cases selector with
        | consume j =>
            simp only [ordinaryAddress?, SiteData.wrapCollection, Option.map_eq_some_iff, List.cons.injEq] at erased
            obtain ⟨_, erased, rfl, rfl⟩ := erased
            simp only [SiteData.wrapCollection, List.cons_append] at step
            cases step with
            | consume via _ selected' innerStep =>
                have reading := CollectionCarrier.elementType?_eq_some_iff.mpr via.1
                rw [CollectionCarrier.elementType?_eq_some_iff.mpr carrier] at reading
                obtain rfl := Option.some.inj reading
                obtain rfl := Option.some.inj (selected.symm.trans selected')
                obtain ⟨target, filled, step'⟩ := ih (site := inner) below erased noPortsTail innerStep
                refine ⟨target, ?_, step'⟩
                simp [SiteData.wrapCollection, OneHoleContext.fill, filled,
                  List.set_eq_take_append_cons_drop, (List.getElem?_eq_some_iff.mp selected).1]
        | argument | port => cases step
        | keep | group | segment => simp [ordinaryAddress?] at erased
      cases licensed with
      | here => cases selector <;> simp [ordinaryAddress?, SiteData.here] at erased
      | lambda | multiLambda => cases step
      | @application bound rule d i args arg parameter paramType inner
          declared ordinary typed object atArg atParam paramSort permitted below =>
          cases selector with
          | argument j =>
              simp only [ordinaryAddress?, SiteData.wrapApplication, Option.map_eq_some_iff, List.cons.injEq] at erased
              obtain ⟨_, erased, rfl, rfl⟩ := erased
              simp only [SiteData.wrapApplication, List.cons_append] at step
              cases step with
              | argument via _ picked chosen innerStep =>
                  have sameRule := Option.some.inj (via.1.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp declared))
                  rw [sameRule, atParam] at picked
                  obtain rfl := Option.some.inj picked
                  obtain rfl := Option.some.inj paramSort
                  obtain rfl := Option.some.inj (atArg.symm.trans chosen)
                  obtain ⟨target, filled, step'⟩ := ih (site := inner) below erased noPortsTail innerStep
                  refine ⟨target, ?_, step'⟩
                  simp [SiteData.wrapApplication, OneHoleContext.fill, filled,
                    List.set_eq_take_append_cons_drop, (List.getElem?_eq_some_iff.mp atArg).1]
          | port i => exact (noPorts i List.mem_cons_self).elim
          | consume => cases step
          | keep | group | segment => simp [ordinaryAddress?] at erased
      | directCollection _ _ _ selected below =>
          exact collection ⟨rfl, rfl⟩ selected below erased step
      | authoredCollection declared shape _ _ _ selected below =>
          exact collection ⟨_, _, List.mk_mem_zipIdx_iff_getElem?.mp declared, rfl, shape⟩
            selected below erased step

/-- A licensed path places a root firing at its recorded occurrence. -/
theorem sortedFramedAt_of_licensed {language : LanguageDef.Source} {free : FreeTypeContext}
    {permission : OperationalPermissions} {root : Index → Pattern → Pattern → Prop}
    {type : TypeExpr} {source target : Pattern} {site : SiteData} {address : Address}
    (licensed : Licensed language free permission [] type source site)
    (formed : Formed language (free, type) source)
    (erased : ordinaryAddress? address = some site.address)
    (read : typeAtVia language type source address site.typingFrames = some site.focusType)
    (noPorts : ∀ i, .port i ∉ address)
    (firing : root (free, site.focusType) site.focus target) :
    SortedFramedAt language root (free, type) source address site.typingFrames (site.context.fill target) := by
  simpa only [List.append_nil] using
    sortedFramedAt_append_of_licensed licensed formed erased read noPorts (.root firing)

/-- At a licensed constructor occurrence, a port firing is exactly a firing of
its body at every fresh opening, with the result put back under the binder. -/
theorem sortedFramedAt_port_iff_of_licensed {language : LanguageDef.Source} {free : FreeTypeContext}
    {permission : OperationalPermissions} {root : Index → Pattern → Pattern → Prop}
    {type domain codomain : TypeExpr} {constructor : String} {arguments : List Pattern}
    {declaration index arity : Nat} {b body result : Pattern} {site : SiteData}
    {binder : TypingFrame} {address : Address} {frames : List TypingFrame}
    (licensed : Licensed language free permission [] type (.apply constructor arguments) site)
    (formed : Formed language (free, type) (.apply constructor arguments))
    (head : site.typingFrames.head? = some (.application declaration index))
    (permitted : (FrameSet.declared language).port () constructor arguments index ≠ none)
    (sorts : portTypesAt language declaration index = some (domain, codomain))
    (selected : arguments[index]? = some b) (opened : binderOf b = some (arity, body))
    (frame : binderFrame domain b = some binder) :
    SortedFramedAt language root (free, type) (.apply constructor arguments) (.port index :: address)
      (.application declaration index :: binder :: frames) result ↔
    ∃ (body' : Pattern) (avoid : List String),
      result = .apply constructor (arguments.set index (withBody b body')) ∧
      ∀ names : List String, names.length = arity → names.Nodup →
        (∀ name ∈ names, name ∉ avoid) →
        SortedFramedAt language root (extend free (names.map fun name => (name, domain)), codomain)
          (openNames 0 names body) address frames (openNames 0 names body') := by
  constructor
  · intro step
    cases step with
    | port avoid via _ parameter types selected' opened' _ firing =>
        have sameTypes := sorts
        simp only [portTypesAt, via.1, Option.bind_some, parameter, types, Option.some.injEq,
          Prod.mk.injEq] at sameTypes
        obtain ⟨rfl, rfl⟩ := sameTypes
        obtain rfl := Option.some.inj (selected.symm.trans selected')
        rw [opened] at opened'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj opened')
        exact ⟨_, avoid, rfl, firing⟩
  · rintro ⟨body', avoid, rfl, firing⟩
    cases licensed with
    | here => simp [SiteData.here] at head
    | @application bound rule d i args arg parameter paramType inner
        declared ordinary typed object atArg atParam paramSort permittedArg below =>
        simp only [SiteData.wrapApplication, List.head?_cons, Option.some.injEq,
          TypingFrame.application.injEq] at head
        obtain ⟨rfl, rfl⟩ := head
        have lookup := List.mk_mem_zipIdx_iff_getElem?.mp declared
        have reads : binderSorts parameter = some (domain, codomain) := by
          simpa [portTypesAt, lookup, atParam] using sorts
        have via : ApplicationVia language (free, .base rule.category) rule.label arguments d rule :=
          ⟨lookup, rfl, rfl, ordinary, typed, formed.2.1, object, formed.2.2.2⟩
        exact .port avoid via permitted atParam reads selected opened frame firing

/-- A kept set member uses the element sort of the licensed carrier. Its result
includes the member's contractum alongside all the original elements. -/
theorem sortedFramedAt_keep_iff_of_licensed {language : LanguageDef.Source} {free : FreeTypeContext}
    {permission : OperationalPermissions} {root : Index → Pattern → Pattern → Prop}
    {type element : TypeExpr} {elems : List Pattern} {index : Nat} {item result : Pattern}
    {site : SiteData} {frame : TypingFrame} {address : Address} {frames : List TypingFrame}
    (licensed : Licensed language free permission [] type (.collection .hashSet elems none) site)
    (formed : Formed language (free, type) (.collection .hashSet elems none))
    (head : site.typingFrames.head? = some frame)
    (permitted : (FrameSet.declared language).element () .hashSet elems none index = some ())
    (read : CollectionCarrier.elementType? language.terms .hashSet type frame = some element)
    (selected : elems[index]? = some item) :
    SortedFramedAt language root (free, type) (.collection .hashSet elems none) (.keep index :: address)
      (frame :: frames) result ↔
    ∃ target, result = .collection .hashSet (target :: elems) none ∧
      SortedFramedAt language root (free, element) item address frames target := by
  constructor
  · intro step
    cases step with
    | keep via _ selected' inner =>
        obtain rfl := Option.some.inj ((CollectionCarrier.elementType?_eq_some_iff.mpr via.1).symm.trans read)
        obtain rfl := Option.some.inj (selected.symm.trans selected')
        exact ⟨_, rfl, inner⟩
  · rintro ⟨target, rfl, inner⟩
    obtain ⟨actual, via⟩ : ∃ actual, CollectionVia language (free, type) .hashSet elems none frame actual := by
      cases licensed with
      | here => simp [SiteData.here] at head
      | directCollection _ typed _ _ _ =>
          simp only [SiteData.wrapCollection, List.head?_cons, Option.some.injEq] at head
          subst frame
          exact ⟨_, collectionVia_of_elements ⟨rfl, rfl⟩ typed formed⟩
      | authoredCollection declared shape _ typed _ _ _ =>
          simp only [SiteData.wrapCollection, List.head?_cons, Option.some.injEq] at head
          subst frame
          exact ⟨_, collectionVia_of_elements ⟨_, _, List.mk_mem_zipIdx_iff_getElem?.mp declared, rfl, shape⟩
            typed formed⟩
    obtain rfl := Option.some.inj ((CollectionCarrier.elementType?_eq_some_iff.mpr via.1).symm.trans read)
    exact .keep via permitted selected inner

/-- Read the root firing at the licensed site's focus sort. At a port the
firing is in the free context extended by opening the binder. -/
theorem root_of_framedAt {language : LanguageDef.Source} {root : Index → Pattern → Pattern → Prop}
    {free : FreeTypeContext} {permissions : OperationalPermissions} {type : TypeExpr}
    {source target : Pattern} {site : SiteData} {address : Address}
    (licensed : Licensed language free permissions [] type source site)
    (erased : ordinaryAddress? address = some site.address)
    (step : SortedFramedAt language root (free, type) source address site.typingFrames target) :
    ∃ (context : FreeTypeContext) (before after : Pattern), root (context, site.focusType) before after := by
  obtain ⟨s, before, after, firing, read⟩ := typeAtVia_of_sortedFramedAt step
  rw [← typeAtVia_focusType licensed erased read]
  exact ⟨s.1, before, after, firing⟩

/-- Read a checked rule instance at the compiler's focus sort. -/
theorem checkedInstance_of_framedAt {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {permissions : OperationalPermissions} {type : TypeExpr}
    {source target : Pattern} {site : SiteData} {address : Address}
    (licensed : Licensed language free permissions [] type source site)
    (erased : ordinaryAddress? address = some site.address)
    (step : SortedFramedAt language (fun s => SortedStep base language s.1 [] s.2)
      (free, type) source address site.typingFrames target) :
    ∃ (context : FreeTypeContext) (before after : Pattern) (fuel : Nat),
      Nonempty (CheckedInstance base language context fuel [] site.focusType before after) := by
  obtain ⟨context, before, after, fuel, checked⟩ := root_of_framedAt licensed erased (framedAt_iff.mpr step)
  exact ⟨context, before, after, fuel, checked⟩

#print axioms sortedFramedAt_of_licensed
#print axioms sortedFramedAt_append_of_licensed
#print axioms sortedFramedAt_suffix_of_licensed
#print axioms sortedFramedAt_port_iff_of_licensed
#print axioms sortedFramedAt_keep_iff_of_licensed
#print axioms InterpretedRoot.framedAt_transport
#print axioms InterpretedRoot.framedAt_formed
#print axioms root_of_framedAt
#print axioms checkedInstance_of_framedAt
#print axioms typeAtVia_focusType
#print axioms boundContext_eq_focusBound
#print axioms sortedStepAt_iff_nonempty_checkedInstance
#print axioms framed_iff
#print axioms framedAt_iff
#print axioms framed_of_framedAt

end Mettapedia.GSLT.Compilation.Uniform.RuleInstances
