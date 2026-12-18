module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi

/-!
# Controls: names apart modulo the equations never communicate

A receive and a send of the ρ-calculus communicate when their channels are one name, and modulo `QuoteDrop` they may be
written apart (`TypedEquationsProcessCalculi.quoteDrop_communicates`). Names apart modulo the equations never
communicate. In `{@0?.0, @(@0?.0)!(0)}` the receive's channel `@0` holds no receive, and the send's channel `@(@0?.0)`
holds one. Every equation step keeps the number of receives of a term, and keeps that every receive's channel holds no
receive and every send's channel holds one (`equationStep_invariant`): `QuoteDrop` adds or removes a quote and a drop,
and the laws of parallel composition move, splice or drop parallel components. A process whose channels are apart so
takes no sorted step (`apart_no_sortedStepAt`): communication asks one channel of a receive and a send, and `ParCong`
asks a step of a component. So the sorted GSLT takes no rewrite from the process, and the compiled run from its row
reaches exactly the rows of the processes equal to it modulo the equations (`apartExchange_never_communicates`), never
the row of `{0}`, which has no receive.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel matchPattern_sound
  mergeBindings_subsumed_left mergeBindings_subsumed_right)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises PremisesAt)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRuleUsing_empty_eq_applyBindings)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationInstanceAt SortedEquationGenerator
  SortedEquationContextStep SortedDerivedInstance readsRaw collectionValue_bare algebra_bare_of_check)
open DemandTransformation (Moves)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations (ObjectMove)
open TypedCorrespondenceModules (procSort)
open Mettapedia.GSLT.Corpus (rho)
open TypedEquationsProcessCalculi (apartExchange communicated rho_compiledGSLT)

/-! ## Receives and apart channels -/

mutual
  /-- **The number of receives in a term.** -/
  def receives : Pattern → Nat
    | .bvar _ => 0
    | .fvar _ => 0
    | .apply label arguments => (if label = "PInput" then 1 else 0) + receivesList arguments
    | .lambda _ body => receives body
    | .multiLambda _ _ body => receives body
    | .subst body replacement => receives body + receives replacement
    | .collection _ elements _ => receivesList elements

  def receivesList : List Pattern → Nat
    | [] => 0
    | pattern :: patterns => receives pattern + receivesList patterns
end

/-- **A node's channel is apart**: a receive's channel holds no receive, and a send's channel holds one. -/
def channelApart (label : String) : List Pattern → Bool
  | channel :: _ =>
      if label = "PInput" then receives channel == 0 else if label = "POutput" then receives channel != 0 else true
  | [] => true

mutual
  /-- **Every channel of a term is apart.** -/
  def apart : Pattern → Bool
    | .bvar _ => true
    | .fvar _ => true
    | .apply label arguments => channelApart label arguments && apartList arguments
    | .lambda _ body => apart body
    | .multiLambda _ _ body => apart body
    | .subst body replacement => apart body && apart replacement
    | .collection _ elements _ => apartList elements

  def apartList : List Pattern → Bool
    | [] => true
    | pattern :: patterns => apart pattern && apartList patterns
end

theorem receivesList_append : ∀ first second : List Pattern,
    receivesList (first ++ second) = receivesList first + receivesList second
  | [], _ => by simp [receivesList]
  | _ :: first, second => by
      simp only [List.cons_append, receivesList, receivesList_append first second]
      omega

theorem apartList_append : ∀ first second : List Pattern,
    apartList (first ++ second) = (apartList first && apartList second)
  | [], _ => by simp [apartList]
  | _ :: first, second => by simp [apartList, apartList_append first second, Bool.and_assoc]

theorem receivesList_eq_sum : ∀ patterns : List Pattern, receivesList patterns = (patterns.map receives).sum
  | [] => rfl
  | _ :: patterns => by simp [receivesList, receivesList_eq_sum patterns]

theorem apartList_iff : ∀ patterns : List Pattern, apartList patterns = true ↔ ∀ p ∈ patterns, apart p = true
  | [] => by simp [apartList]
  | _ :: patterns => by simp [apartList, apartList_iff patterns]

theorem receivesList_perm {first second : List Pattern} (permutation : first.Perm second) :
    receivesList first = receivesList second := by
  rw [receivesList_eq_sum, receivesList_eq_sum]
  exact (permutation.map receives).sum_eq

theorem apartList_perm {first second : List Pattern} (permutation : first.Perm second) :
    apartList first = apartList second :=
  Bool.eq_iff_iff.mpr (by
    rw [apartList_iff, apartList_iff]
    exact ⟨fun all p inside => all p (permutation.mem_iff.mpr inside),
      fun all p inside => all p (permutation.mem_iff.mp inside)⟩)

/-- **A replacement that keeps a term's receives and apartness keeps those of every filling.** -/
theorem fill_invariant {first second : Pattern} (sameReceives : receives first = receives second)
    (sameApart : apart first = apart second) :
    ∀ context : OneHoleContext, receives (context.fill first) = receives (context.fill second) ∧
      apart (context.fill first) = apart (context.fill second)
  | .hole => ⟨sameReceives, sameApart⟩
  | .apply label before inner after => by
      obtain ⟨innerReceives, innerApart⟩ := fill_invariant sameReceives sameApart inner
      have channel : channelApart label (before ++ inner.fill first :: after) =
          channelApart label (before ++ inner.fill second :: after) := by
        cases before <;> simp [channelApart, innerReceives]
      simp [OneHoleContext.fill, receives, apart, receivesList_append, apartList_append, receivesList, apartList,
        innerReceives, innerApart, channel]
  | .lambda _ inner => by
      simpa [OneHoleContext.fill, receives, apart] using fill_invariant sameReceives sameApart inner
  | .multiLambda _ _ inner => by
      simpa [OneHoleContext.fill, receives, apart] using fill_invariant sameReceives sameApart inner
  | .substBody inner _ => by
      obtain ⟨innerReceives, innerApart⟩ := fill_invariant sameReceives sameApart inner
      simp [OneHoleContext.fill, receives, apart, innerReceives, innerApart]
  | .substReplacement _ inner => by
      obtain ⟨innerReceives, innerApart⟩ := fill_invariant sameReceives sameApart inner
      simp [OneHoleContext.fill, receives, apart, innerReceives, innerApart]
  | .collection _ before inner after _ => by
      obtain ⟨innerReceives, innerApart⟩ := fill_invariant sameReceives sameApart inner
      simp [OneHoleContext.fill, receives, apart, receivesList_append, apartList_append, receivesList, apartList,
        innerReceives, innerApart]

/-! ## The equation steps keep receives and apartness -/

/-- `QuoteDrop`, read on its sides, its premises and its applier. -/
theorem rho_quoteDrop : ∀ e ∈ rho.equations,
    e.left = .apply "NQuote" [.apply "PDrop" [.fvar "N"]] ∧ e.right = .fvar "N" ∧ e.premises = [] ∧
      ruleDepthAligned (orientedRule e .forward) = true ∧ ruleDepthAligned (orientedRule e .reverse) = true := by
  decide_cbv

/-- ρ's equation is read by the ordinary matcher. -/
theorem rho_raw : ∀ e ∈ rho.equations, readsRaw e = true := by
  decide_cbv

/-- The grammar of ρ has no set, and its constant constructors are neither receives nor sends. -/
theorem rho_grammar : (∀ rule ∈ rho.terms, ∀ parameter ∈ rule.params,
      parameter.typeExpr.mentionsCollection .hashSet = false) ∧
    ∀ rule ∈ rho.terms, rule.params = [] → rule.label ≠ "PInput" ∧ rule.label ≠ "POutput" := by
  decide +kernel

/-- **An instance of `QuoteDrop` keeps receives and apartness**: it adds or removes `@(*·)` around a name. -/
theorem instance_invariant {bound : List TypeExpr} {type : TypeExpr} :
    ∀ {fuel : Nat} {redex contractum : Pattern},
      SortedEquationInstanceAt (engineBasePremises RelationEnv.empty) rho bound type fuel redex contractum →
        receives redex = receives contractum ∧ apart redex = apart contractum := by
  intro fuel redex contractum instance'
  cases instance' with
  | oriented member _raw _object matched premises _typed _sortedBindings _spliced applied =>
      rename_i equation orientation _scope initial final
      obtain ⟨leftIs, rightIs, premiseFree, forwardAligned, reverseAligned⟩ := rho_quoteDrop equation member
      rw [premiseFree] at premises
      cases premises
      cases orientation with
      | forward =>
          have aligned := applyBindingsForRuleUsing_empty_eq_applyBindings (orientedRule equation .forward) initial
            forwardAligned
          have matchedRel := matchPattern_sound matched
          simp only [orientedRule, leftIs] at matchedRel
          subst applied
          cases matchedRel with
          | apply arguments _ =>
              cases arguments with
              | cons head tail merged =>
                  cases tail
                  cases head with
                  | apply innerArguments _ =>
                      cases innerArguments with
                      | cons innerHead innerTail innerMerged =>
                          cases innerTail
                          cases innerHead
                          have found : initial.find? (·.1 == "N") = some ("N", _) :=
                            mergeBindings_subsumed_left merged (mergeBindings_subsumed_left innerMerged rfl)
                          rw [show applyBindingsForRule rho (orientedRule equation .forward) initial =
                            applyBindings initial (orientedRule equation .forward).right from aligned]
                          simp only [orientedRule, rightIs, applyBindings, found]
                          simp [receives, receivesList, apart, apartList, channelApart]
      | reverse =>
          have aligned := applyBindingsForRuleUsing_empty_eq_applyBindings (orientedRule equation .reverse) initial
            reverseAligned
          have matchedRel := matchPattern_sound matched
          simp only [orientedRule, rightIs] at matchedRel
          cases matchedRel
          subst applied
          rw [show applyBindingsForRule rho (orientedRule equation .reverse) [("N", redex)] =
            applyBindings [("N", redex)] (orientedRule equation .reverse).right from aligned]
          simp only [orientedRule, leftIs]
          simp [applyBindings, receives, receivesList, apart, apartList, channelApart]
  | declared member notRaw => exact absurd (rho_raw _ member) (by simp [notRaw])

/-- **A generator of ρ's equational theory keeps receives and apartness**: `QuoteDrop`, and the laws of parallel
composition, which permute, splice, drop or add components, its unit `0` among them. -/
theorem generator_invariant {bound : List TypeExpr} {type : TypeExpr} {redex contractum : Pattern}
    (generator : SortedEquationGenerator (engineBasePremises RelationEnv.empty) rho bound type redex contractum) :
    receives redex = receives contractum ∧ apart redex = apart contractum := by
  obtain ⟨noSets, constants⟩ := rho_grammar
  rcases generator with ⟨_, instance'⟩ | derived
  · exact instance_invariant instance'
  · cases derived with
    | bagPerm _ _ permutation =>
        simp only [receives, apart]
        exact ⟨receivesList_perm permutation, apartList_perm permutation⟩
    | setPerm member collectionTyped _ =>
        obtain ⟨parameter, inside, mentions⟩ := collectionTyped.mentions
        rw [noSets _ member parameter inside] at mentions
        cases mentions
    | setDedup member collectionTyped =>
        obtain ⟨parameter, inside, mentions⟩ := collectionTyped.mentions
        rw [noSets _ member parameter inside] at mentions
        cases mentions
    | flatten algebraRule _ _ =>
        simp only [collectionValue_bare (algebra_bare_of_check (by decide +kernel) algebraRule)]
        refine ⟨?_, ?_⟩ <;> simp only [receives, apart, receivesList_append, apartList_append, receivesList,
          apartList, List.append_assoc]
    | singleton algebraRule _ _ =>
        simp only [collectionValue_bare (algebra_bare_of_check (by decide +kernel) algebraRule)]
        simp [receives, apart, receivesList, apartList]
    | unitElim algebraRule declared _ =>
        simp only [collectionValue_bare (algebra_bare_of_check (by decide +kernel) algebraRule)]
        obtain ⟨unitRule, unitMember, unitLabel, -, unitParams⟩ := algebraRule.unitAuthored _ declared
        have notReceive := (constants unitRule unitMember unitParams).1
        rw [unitLabel] at notReceive
        simp [receives, apart, receivesList_append, apartList_append, receivesList, apartList, channelApart,
          notReceive]
    | emptyUnit algebraRule declared =>
        simp only [collectionValue_bare (algebra_bare_of_check (by decide +kernel) algebraRule)]
        obtain ⟨unitRule, unitMember, unitLabel, -, unitParams⟩ := algebraRule.unitAuthored _ declared
        have notReceive := (constants unitRule unitMember unitParams).1
        rw [unitLabel] at notReceive
        simp [receives, apart, receivesList, apartList, channelApart, notReceive]

/-- **Every sorted equation step of ρ keeps receives and apartness.** -/
theorem equationStep_invariant {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedEquationContextStep (engineBasePremises RelationEnv.empty) rho bound type source target) :
    receives source = receives target ∧ apart source = apart target := by
  cases step with
  | inContext context _ _ generator =>
      obtain ⟨sameReceives, sameApart⟩ := generator_invariant generator
      exact fill_invariant sameReceives sameApart context

/-- **The equational theory of ρ keeps receives and apartness.** -/
theorem equivalent_invariant {bound : List TypeExpr} {type : TypeExpr} {first second : ObjectTerm rho bound type}
    (equivalent : (objectEquations (engineBasePremises RelationEnv.empty) rho bound type).r first second) :
    receives first.1 = receives second.1 ∧ apart first.1 = apart second.1 := by
  induction equivalent with
  | rel _ _ step => exact equationStep_invariant step
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ inductionHypothesis => exact ⟨inductionHypothesis.1.symm, inductionHypothesis.2.symm⟩
  | trans _ _ _ _ _ first second => exact ⟨first.1.trans second.1, first.2.trans second.2⟩

/-! ## Apart channels take no step -/

/-- Each element schema of a matched bag matches an element, with captures the bag's bindings keep. -/
theorem matchBag_element_within {kind : CollType} :
    ∀ {schemas : List Pattern} {rest : Option String} {targets : List Pattern} {bindings : Bindings},
      MatchBagRel schemas rest kind targets bindings → ∀ {schema : Pattern}, schema ∈ schemas →
        ∃ target ∈ targets, ∃ captures, MatchRel schema target captures ∧
          ∀ name value, captures.find? (·.1 == name) = some (name, value) →
            bindings.find? (·.1 == name) = some (name, value)
  | [], _, _, _, _, _, member => by cases member
  | _ :: _, _, _, _, matched, _, member => by
      cases matched with
      | cons index inBounds headMatched tailMatched merged =>
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨_, List.getElem_mem inBounds, _, headMatched,
              fun _ _ found => mergeBindings_subsumed_left merged found⟩
          · obtain ⟨target, inside, captures, found, kept⟩ := matchBag_element_within tailMatched later
            exact ⟨target, List.mem_of_mem_eraseIdx inside, captures, found,
              fun name value found => mergeBindings_subsumed_right merged (kept name value found)⟩

/-- A node whose first argument is a variable matches a node of the same label whose first argument the captures
bind to that variable. -/
theorem matchRel_channel {label channel : String} {arguments : List Pattern} {target : Pattern}
    {captures : Bindings} (matched : MatchRel (.apply label (.fvar channel :: arguments)) target captures) :
    ∃ value rest, target = .apply label (value :: rest) ∧
      captures.find? (·.1 == channel) = some (channel, value) := by
  cases matched with
  | apply argumentsMatched _ =>
      cases argumentsMatched with
      | cons headMatched _ merged =>
          cases headMatched
          exact ⟨_, _, rfl, mergeBindings_subsumed_left merged (by simp)⟩

/-- The rules of ρ: `Comm`, premise-free, and `ParCong`, stepping a component. -/
theorem rho_rules : ∀ rule ∈ rho.rewrites,
    rule.left = .collection .hashBag [.apply "PInput" [.fvar "n", .lambda none (.fvar "p")],
        .apply "POutput" [.fvar "n", .fvar "q"]] (some "rest") ∨
      (rule.left = .collection .hashBag [.fvar "S"] (some "rest") ∧
        rule.premises = [.congruence (.fvar "S") (.fvar "T")]) := by
  decide +kernel

/-- **A term whose channels are apart takes no sorted step**: `Comm` asks one channel of a receive and a send, which
apartness forbids, and `ParCong` asks a step of a component, whose channels are apart too. -/
theorem apart_no_sortedStepAt : ∀ (fuel : Nat) {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern},
    apart source = true →
      ¬ SortedStepAt (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty fuel bound type source target := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ step; cases step
  | succ fuel inductionHypothesis =>
      intro bound type source target sourceApart step
      cases step with
      | rule member matched premises _typed _sortedBindings _spliced _applied =>
          rename_i rule _scope initial _final
          rw [matchPatternForRule_eq_syntactic] at matched
          have matchedRel := matchPattern_sound matched
          rcases rho_rules rule member with communication | ⟨congruence, premisesIs⟩
          · rw [communication] at matchedRel
            cases matchedRel with
            | collection _ bag =>
                rename_i elements _
                obtain ⟨receive, receiveInside, receiveCaptures, receiveMatched, receiveKept⟩ :=
                  matchBag_element_within bag (List.mem_cons_self ..)
                obtain ⟨send, sendInside, sendCaptures, sendMatched, sendKept⟩ :=
                  matchBag_element_within bag (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                obtain ⟨receiveChannel, _, rfl, receiveFound⟩ := matchRel_channel receiveMatched
                obtain ⟨sendChannel, _, rfl, sendFound⟩ := matchRel_channel sendMatched
                have sameChannel : receiveChannel = sendChannel := by
                  have first := receiveKept _ _ receiveFound
                  rw [sendKept _ _ sendFound, Option.some.injEq, Prod.mk.injEq] at first
                  exact first.2.symm
                subst sameChannel
                simp only [apart] at sourceApart
                have receiveApart := (apartList_iff _).mp sourceApart _ receiveInside
                have sendApart := (apartList_iff _).mp sourceApart _ sendInside
                simp [apart, channelApart] at receiveApart sendApart
                exact sendApart.1 receiveApart.1
          · rw [congruence] at matchedRel
            rw [premisesIs] at premises
            cases matchedRel with
            | collection _ bag =>
                obtain ⟨component, inside, captures, componentMatched, kept⟩ :=
                  matchBag_element_within bag (List.mem_cons_self ..)
                cases componentMatched
                have found : initial.find? (·.1 == "S") = some ("S", component) := kept _ _ (by simp)
                cases premises with
                | cons first _ =>
                    cases first with
                    | congruence inner _ _ =>
                        rw [show applyBindings initial (.fvar "S") = component by simp [applyBindings, found]]
                          at inner
                        simp only [apart] at sourceApart
                        exact inductionHypothesis ((apartList_iff _).mp sourceApart _ inside) inner

/-! ## The control -/

theorem apartExchange_object : OpenPatternWellSorted rho FreeTypeContext.empty [] procSort apartExchange :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- `{@0?.0, @(@0?.0)!(0)}`, the process with channels apart, at the processes. -/
def apartObject : ObjectTerm rho [] procSort := ⟨apartExchange, apartExchange_object⟩

/-- **Negative: names apart modulo the equations never communicate.** The compiled run of ρ from the row of
`{@0?.0, @(@0?.0)!(0)}` reaches exactly the rows of the processes equal to it modulo the equations: no term equal to it
takes a sorted step, since all of them have their channels apart, so the sorted GSLT takes no rewrite from it. In
particular the run never reaches the row of `{0}`, which has no receive. -/
theorem apartExchange_never_communicates : ∃ program, clausesOf rho [] = .ok program ∧
    (∀ t : ObjectTerm rho [] procSort,
      Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty rho) program moves)
          (placeRow [] procSort apartExchange) (placeRow [] procSort t.1) ↔
        (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r apartObject t) ∧
    ¬ Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty rho) program moves)
      (placeRow [] procSort apartExchange) (placeRow [] procSort communicated) := by
  have apartHere : apart apartExchange = true := by decide +kernel
  have noRewrite : ∀ u, ¬ (objectGSLT (engineBasePremises RelationEnv.empty) rho [] procSort).Step apartObject u := by
    rintro u ⟨redex, _, equivalent, ⟨fuel, sorted⟩, _⟩
    have redexApart : apart redex.1 = true := by
      rw [← (equivalent_invariant equivalent).2]
      exact apartHere
    exact apart_no_sortedStepAt fuel redexApart sorted
  have stays : ∀ u, Relation.ReflTransGen (objectGSLT (engineBasePremises RelationEnv.empty) rho [] procSort).Step
      apartObject u → u = apartObject := by
    intro u path
    induction path with
    | refl => rfl
    | tail _ rewritten inductionHypothesis =>
        subst inductionHypothesis
        exact absurd rewritten (noRewrite _)
  obtain ⟨program, computed, -, compiled⟩ := rho_compiledGSLT
  have reach := (compiled nil_mem_collectionFreeContexts_empty).2.1 apartObject
  have reaches : ∀ t : ObjectTerm rho [] procSort,
      Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty rho) program moves)
          (placeRow [] procSort apartExchange) (placeRow [] procSort t.1) ↔
        (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r apartObject t := by
    intro t
    refine (reach t).trans ⟨fun ⟨u, path, equivalent⟩ => ?_, fun equivalent => ⟨apartObject, .refl, equivalent⟩⟩
    obtain rfl := stays u path
    exact equivalent
  refine ⟨program, computed, reaches, fun reached => ?_⟩
  have communicatedObject : OpenPatternWellSorted rho FreeTypeContext.empty [] procSort communicated :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have counted : receives apartExchange = receives communicated :=
    (equivalent_invariant ((reaches ⟨communicated, communicatedObject⟩).mp reached)).1
  revert counted
  decide +kernel

end Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls.fill_invariant
#print axioms Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls.generator_invariant
#print axioms Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls.equationStep_invariant
#print axioms Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls.apart_no_sortedStepAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls.apartExchange_never_communicates
