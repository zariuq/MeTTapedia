module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogKernel
public import Mettapedia.OSLF.MeTTaIL.MatchSpec
public import Mettapedia.OSLF.MeTTaIL.MatchProjection

/-! The authored set pattern repeats the selected variable. Thus raw
membership compares the underlying terms up to binder labels. On
canonical payloads this agrees exactly with literal list membership. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.Kernel

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec

def membershipRule : RewriteRule := language.rewrites[0]'(by decide +kernel)

theorem membership_rule_left : membershipRule.left =
    .apply "HasFact" [.apply "FactStore" [.collection .hashSet [.fvar "fact"] (some "rest")],
      .fvar "fact"] := by decide +kernel

theorem membership_rule_right : membershipRule.right = .apply "FactPresent" [] := by decide +kernel

theorem membership_rule_premises : membershipRule.premises = [] := by decide +kernel

def selectedBindings (selected : Pattern) (remaining : List Pattern) : Bindings :=
  [("rest", .collection .hashSet remaining none), ("fact", selected)]

private theorem merge_selected (selected : Pattern) (remaining : List Pattern) :
    mergeBindings (selectedBindings selected remaining) [("fact", selected)] =
      some (selectedBindings selected remaining) := by
  simp [mergeBindings, selectedBindings, BEq.beq]

theorem membership_match_at (facts : List Pattern) (index : Nat) (inside : index < facts.length) :
    selectedBindings facts[index] (facts.eraseIdx index) ∈
      matchPattern membershipRule.left (.apply "HasFact" [factStore facts, facts[index]]) := by
  rw [membership_rule_left]
  apply matchRel_complete
  have bag : MatchBagRel [.fvar "fact"] (some "rest") .hashSet facts
      (selectedBindings facts[index] (facts.eraseIdx index)) :=
    .cons index inside .fvar .nilRest rfl
  have store : MatchRel
      (.apply "FactStore" [.collection .hashSet [.fvar "fact"] (some "rest")])
      (factStore facts) (selectedBindings facts[index] (facts.eraseIdx index)) :=
    .apply (.cons (.collection (by decide) bag) .nil rfl) rfl
  exact .apply (.cons store (.cons .fvar .nil rfl) (merge_selected _ _)) rfl

theorem membership_match_of_mem {facts : List Pattern} {selected : Pattern} (member : selected ∈ facts) :
    ∃ bindings, bindings ∈ matchPattern membershipRule.left (.apply "HasFact" [factStore facts, selected]) := by
  obtain ⟨index, inside, same⟩ := List.mem_iff_getElem.mp member
  subst selected
  exact ⟨_, membership_match_at facts index inside⟩

private theorem store_match_selects {facts : List Pattern} {bindings : Bindings}
    (matched : MatchRel
      (.apply "FactStore" [.collection .hashSet [.fvar "fact"] (some "rest")])
      (factStore facts) bindings) :
    ∃ index, ∃ inside : index < facts.length,
      bindings.find? (·.1 == "fact") = some ("fact", facts[index]) := by
  cases matched with
  | apply arguments _ =>
    cases arguments with
    | cons collection tail storeMerge =>
      cases collection with
      | collection _ bag =>
        cases bag with
        | cons index inside selected rest bagMerge =>
          cases selected with
          | fvar =>
            exact ⟨index, inside, mergeBindings_subsumed_left storeMerge
              (mergeBindings_subsumed_left bagMerge (by rfl))⟩

theorem membership_match_only_mem {facts : List Pattern} {selected : Pattern} {bindings : Bindings}
    (member : bindings ∈
      matchPattern membershipRule.left (.apply "HasFact" [factStore facts, selected])) :
    selected ∈ facts := by
  rw [membership_rule_left] at member
  have matched := matchPattern_sound member
  cases matched with
  | apply arguments _ =>
    cases arguments with
    | cons store tail outerMerge =>
      obtain ⟨index, inside, found⟩ := store_match_selects store
      have first := mergeBindings_subsumed_left outerMerge found
      cases tail with
      | cons repeated rest tailMerge =>
        cases repeated with
        | fvar =>
          have other := mergeBindings_subsumed_left tailMerge (x := "fact") (v := selected) (by rfl)
          have second := mergeBindings_subsumed_right outerMerge other
          have same : facts[index] = selected := by
            have := Option.some.inj (first.symm.trans second)
            exact congrArg Prod.snd this
          exact same ▸ List.getElem_mem inside

theorem membership_match_iff (facts : List Pattern) (selected : Pattern) :
    (∃ bindings, bindings ∈
      matchPattern membershipRule.left (.apply "HasFact" [factStore facts, selected])) ↔
      selected ∈ facts :=
  ⟨fun ⟨_, member⟩ => membership_match_only_mem member, membership_match_of_mem⟩

theorem membership_rule_at : language.rewrites[0]? = some membershipRule := by
  simp [membershipRule]

/-- The kernel's rules read their left sides by capture. -/
theorem rules_leftByCapture : language.rewrites.all ReferenceStep.leftByCapture = true := by decide +kernel

open ReferenceStep

/-- The selected term can have a different spelling of bound names.
Its free names and occurrences must still agree. -/
def Member (selected : Pattern) (facts : List Pattern) : Prop :=
  ∃ x ∈ facts, x.AlphaEquiv selected

theorem Member.of_mem {selected : Pattern} {facts : List Pattern} (h : selected ∈ facts) :
    Member selected facts := ⟨selected,h,rfl⟩

theorem Member.canonical {selected : Pattern} {facts : List Pattern}
    (stored : ∀ x ∈ facts, x.hasCanonicalBinderMetadata) (clean : selected.hasCanonicalBinderMetadata) :
    Member selected facts ↔ selected ∈ facts := by
  refine ⟨fun h => ?_,Member.of_mem⟩
  obtain ⟨x,hit,eq⟩ := h
  rw [Pattern.AlphaEquiv,Pattern.eraseBinderMetadata_eq_self_of_canonical (stored x hit),
    Pattern.eraseBinderMetadata_eq_self_of_canonical clean] at eq
  exact eq ▸ hit

theorem matchAt {index : Nat} {rule : RewriteRule} (found : language.rewrites[index]? = some rule)
    (source : Pattern) :
    (∃ bs, bs ∈ Inputs.schematic.matchLeft rule source) ↔
      ∃ bs, bs ∈ matchPattern rule.left source.eraseBinderMetadata := by
  have capture := List.all_eq_true.mp rules_leftByCapture rule (List.mem_of_getElem? found)
  rw [Fixed.at_capture capture,← MatchProjection.term [] 0]
  simp only [Inputs.equality,List.mem_map]
  exact ⟨fun ⟨bs,m⟩ => ⟨_,bs,m,rfl⟩,fun ⟨_,bs,m,_⟩ => ⟨bs,m⟩⟩

theorem membership_input (facts : List Pattern) (selected : Pattern) :
    (∃ bs, bs ∈ Inputs.schematic.matchLeft membershipRule (.apply "HasFact" [factStore facts,selected])) ↔
      Member selected facts := by
  rw [matchAt membership_rule_at]
  have projected :
      (Pattern.apply "HasFact" [factStore facts,selected]).eraseBinderMetadata =
        .apply "HasFact" [factStore (facts.map Pattern.eraseBinderMetadata),selected.eraseBinderMetadata] := by
    simp [factStore,Pattern.eraseBinderMetadata]
  rw [projected,membership_match_iff]
  exact List.mem_map

theorem membership_result (bs : Bindings) :
    ruleReduct? membershipRule bs .schematic = some (.apply "FactPresent" []) := by
  rw [ruleReduct?,show membershipRule.bindings = none from by decide +kernel,membership_rule_right]
  simp [applyBindingsMoved?_apply,applyBindingsMovedList?_nil]

theorem membership_step_of_member (environment : Engine.RelationEnv)
    {facts : List Pattern} {selected : Pattern} (member : Member selected facts) :
    Step environment language (.apply "HasFact" [factStore facts, selected]) (.apply "FactPresent" []) := by
  obtain ⟨bs,matched⟩ := (membership_input facts selected).mpr member
  exact ⟨.rule 0 bs [],.rule membership_rule_at matched
    (by rw [membership_rule_premises];exact .nil _) (membership_result _)⟩

theorem membership_step_of_mem (environment : Engine.RelationEnv)
    {facts : List Pattern} {selected : Pattern} (member : selected ∈ facts) :
    Step environment language (.apply "HasFact" [factStore facts, selected]) (.apply "FactPresent" []) :=
  membership_step_of_member environment (Member.of_mem member)

private theorem other_rule_left : (language.rewrites[1]'(by decide +kernel)).left =
    .apply "ApplyGround"
      [.apply "GroundRule" [.fvar "identifier", .fvar "grounding", .fvar "conclusion",
        .apply "GroundBody" [.fvar "B"]], .apply "FactStore" [.fvar "known"]] := by
  decide +kernel

theorem membership_step_shape (environment : Engine.RelationEnv)
    {facts : List Pattern} {selected target : Pattern}
    (step : Step environment language (.apply "HasFact" [factStore facts, selected]) target) :
    Member selected facts ∧ target = .apply "FactPresent" [] := by
  obtain ⟨witness, valid⟩ := step
  cases valid with
  | @rule _ _ index rule initial final witnesses found matched premises reduced =>
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [authored_kernel_nonempty] at bound
    have choices : index = 0 ∨ index = 1 := by omega
    rcases choices with rfl | rfl
    · obtain rfl := Option.some.inj (found.symm.trans membership_rule_at)
      exact ⟨(membership_input ..).mp ⟨_,matched⟩, Option.some.inj (reduced.symm.trans (membership_result _))⟩
    · obtain ⟨_,bad⟩ := (matchAt found _).mp ⟨_,matched⟩
      obtain rfl := Option.some.inj (found.symm.trans
        (show language.rewrites[1]? = some (language.rewrites[1]'(by decide +kernel)) by simp))
      rw [other_rule_left,Pattern.eraseBinderMetadata,matchPattern] at bad
      contradiction

theorem membership_step_iff (environment : Engine.RelationEnv) (facts : List Pattern) (selected : Pattern) :
    Step environment language (.apply "HasFact" [factStore facts, selected])
      (.apply "FactPresent" []) ↔ Member selected facts :=
  ⟨fun step => (membership_step_shape environment step).1, membership_step_of_member environment⟩

theorem spelling (environment : Engine.RelationEnv) :
    let a := Pattern.lambda (some "u") (.bvar 0)
    let b := Pattern.lambda (some "v") (.bvar 0)
    Step environment language (.apply "HasFact" [factStore [a],b]) (.apply "FactPresent" []) ∧ b ∉ [a] :=
  ⟨membership_step_of_member environment ⟨_,List.mem_cons_self,rfl⟩,by decide +kernel⟩

#print axioms membership_match_at
#print axioms membership_match_of_mem
#print axioms membership_match_only_mem
#print axioms membership_match_iff
#print axioms membership_step_of_mem
#print axioms membership_step_shape
#print axioms spelling
#print axioms membership_step_iff

end Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.Kernel
