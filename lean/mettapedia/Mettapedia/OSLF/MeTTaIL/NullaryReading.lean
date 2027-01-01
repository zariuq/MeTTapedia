module

public import Mettapedia.OSLF.MeTTaIL.LinearReading
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepRuleViews
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseNullaryTransport

/-!
# Reading a rule guarded by propositions

A nullary relation contributes a proof and no binding. It tests the
presence of the empty tuple, even if the provider also supplies tuples
of other arities. Its presence does not move an occurrence of the rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.Nullary

open Syntax Match Engine
open GeneralPremise (NullaryGuards)

variable {r : RewriteRule} {ps : List Premise} {bs : Bindings} {s : Pattern}

/-- The scope may carry a declaration and any local depth. -/
theorem query (rel : RelationEnv) (lang : LanguageDef.Source) (scope : Option Frame)
    (bs final : Bindings) (name : String) :
    final ∈ Guard.observe scope rel lang bs (.relationQuery name []) ↔
      final = bs ∧ [] ∈ builtinRelationTuples lang name [] ++ rel.tuples name [] := by
  rw [Guard.read_query, Guard.query]
  have replies : Guard.provided scope rel lang bs name [] =
      builtinRelationTuples lang name [] ++ rel.tuples name [] := by
    cases scope <;> rfl
  rw [replies, List.mem_flatMap]
  constructor
  · rintro ⟨tuple, mem, held⟩
    cases scope <;> cases tuple <;>
      simp [Guard.accept, Frame.readFields, matchRelationArgs, mergeBindings] at held
    all_goals exact ⟨held, mem⟩
  · rintro ⟨rfl, mem⟩
    refine ⟨[], mem, ?_⟩
    cases scope <;> simp [Guard.accept, Frame.readFields, matchRelationArgs, mergeBindings]

theorem premises (rel : RelationEnv) (lang : LanguageDef.Source) (mode : Inputs) (sites : Frame)
    (bs final : Bindings) (guards : NullaryGuards ps) :
    (∃ ws, mode.PremisesValid rel lang sites bs ps ws final) ↔
      final ∈ applyPremisesWithEnv rel lang ps bs ∧ final = bs := by
  induction ps generalizing sites bs with
  | nil => simp [Inputs.premises_nil_iff, applyPremisesWithEnv, eq_comm]
  | cons p ps ih =>
    obtain ⟨name, rfl⟩ := guards p (by simp)
    have rest : NullaryGuards ps := fun p m => guards p (List.mem_cons_of_mem _ m)
    have split (initial : List Bindings) :
        ps.foldl (fun acc prem => acc.flatMap fun b => premiseStepWithEnv rel lang b prem) initial =
          initial.flatMap (applyPremisesWithEnv rel lang ps) := by
      clear ih guards rest
      induction ps generalizing initial with
      | nil =>
        change initial = initial.flatMap (fun x => [x])
        simp
      | cons a ps ih =>
        simp only [List.foldl_cons, ih, List.flatMap_assoc]
        apply List.flatMap_congr
        intro b _
        change _ = ps.foldl _ ([b].flatMap _)
        rw [ih]
        simp
    have read (middle : Bindings) :
        (∃ w, mode.PremiseValid rel lang sites bs (.relationQuery name []) w middle) ↔
          middle ∈ premiseStepWithEnv rel lang bs (.relationQuery name []) ∧ middle = bs := by
      change _ ↔ middle ∈ Guard.observe none rel lang bs (.relationQuery name []) ∧ _
      rw [query]
      constructor
      · rintro ⟨w, ok⟩
        cases ok with
        | base _ h => exact ⟨(query ..).mp h, ((query ..).mp h).1⟩
        | step impossible _ _ _ _ => cases impossible
      · rintro ⟨h, _⟩
        exact ⟨_, .base rfl ((query ..).mpr h)⟩
    have pass {middle} (h : middle ∈ premiseStepWithEnv rel lang bs (.relationQuery name [])) :
        middle = bs := ((query rel lang none bs middle name).mp h).1
    rw [Inputs.premises_cons_iff]
    conv_rhs =>
      lhs
      unfold applyPremisesWithEnv
      rw [List.foldl_cons, split]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap, read,
      ih _ _ rest]
    constructor
    · rintro ⟨_, ⟨ok, rfl⟩, h, rfl⟩
      exact ⟨⟨_, ok, h⟩, rfl⟩
    · rintro ⟨⟨mid, ok, h⟩, rfl⟩
      have := pass ok
      subst mid
      exact ⟨_, ⟨ok, rfl⟩, h, rfl⟩

private theorem sites (guards : NullaryGuards ps) (lhs : Pattern) :
    captureSitesOf lhs ps = .apply "" [lhs] ∧
    Inputs.schematic.sitesOf lhs ps = .apply "" [lhs] := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨name, rfl⟩ := guards p (by simp)
    exact ih fun p m => guards p (List.mem_cons_of_mem _ m)

/-- The only bindings available to the right side came from the
matched left side. Rest occurrences preserve their collection kind. -/
theorem reduct (guards : NullaryGuards r.premises) (roots : dependencySites r = [])
    (hit : bs ∈ matchPattern r.left s) (enough : MatchedOccurrences.supports r.left r.right = true)
    (reads : readsByCapture r = true) :
    ruleReduct? r bs .schematic = some (applyBindingsScoped (captureSites r) bs 0 r.right) := by
  obtain ⟨before, after⟩ := sites guards r.left
  have same : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r) := by
    intro x
    simp [captureSites, Inputs.sites, roots, before, after]
  have cover := MatchedOccurrences.match_covers_right (r := {r with premises := []}) rfl hit enough
  have full : CoverRight r bs := by
    have cap : captureOf r = captureOf {r with premises := []} := by
      funext name
      unfold captureOf captureSites
      rw [before]
      rfl
    unfold CoverRight
    rw [cap]
    exact cover
  rw [← Fixed.reduct same (fun _ _ => ⟨by simp [computedResult, reads], fun _ => full⟩)]
  exact ruleReduct?_of_readsByCapture reads bs


theorem stationary (rel : RelationEnv) (lang : LanguageDef.Source) (bs final : Bindings)
    (guards : NullaryGuards ps) (ok : final ∈ applyPremisesWithEnv rel lang ps bs) :
    final = bs := by
  induction ps using List.reverseRecOn generalizing final with
  | nil => exact List.mem_singleton.mp ok
  | append_singleton before p ih =>
    obtain ⟨name, rfl⟩ := guards p (by simp)
    simp only [applyPremisesWithEnv, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.mem_flatMap] at ok
    obtain ⟨mid, trail, read⟩ := ok
    exact ((query rel lang none mid final name).mp read).1.trans
      (ih mid (fun a h => guards a (List.mem_append_left _ h)) trail)

/-- Extra syntax at a site is irrelevant if it assigns each name the
same depth, including names used for collection remainders. -/
theorem _root_.Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.SameDepths.apply
    {a b : Pattern} (same : Fixed.SameDepths a b) (bs : Bindings) (d : Nat) (p : Pattern) :
    applyBindingsScoped a bs d p = applyBindingsScoped b bs d p := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar _ => rfl
  | hfvar x => simp only [applyBindingsScoped, same x]
  | happly c args ih =>
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
    exact congrArg (Pattern.apply c) (List.map_congr_left fun p h => ih p h d)
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [applyBindingsScoped, ih]
  | hsubst _ _ left right => simp only [applyBindingsScoped, left, right]
  | hcollection k elems rest ih =>
    have splice : restSplice a bs d k rest = restSplice b bs d k rest := by
      cases rest with
      | none => rfl
      | some x => simp only [restSplice, same x]
    have members : elems.map (applyBindingsScoped a bs d) = elems.map (applyBindingsScoped b bs d) :=
      List.map_congr_left fun p h => ih p h d
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, splice, members]

/-- A sufficient criterion on the declaration alone. The tests on
uses allow repetitions in the result and arbitrary binder labels. -/
structure Reads (r : RewriteRule) : Prop where
  guards : NullaryGuards r.premises
  closed : dependencySites r = []
  left : leftByCapture r = true
  right : readsByCapture r = true
  supplied : MatchedOccurrences.supports r.left r.right = true

theorem Reads.result (ok : Reads r) (l : LanguageDef.Source) (hit : bs ∈ matchPattern r.left s) :
    ruleReduct? r bs .schematic = some (ReflectiveSubstitution.applyBindingsForRule l r bs) := by
  have same : Fixed.SameDepths (captureSites r) r.left := by
    intro x
    rw [captureSites, (sites ok.guards r.left).1]
    simp only [captureDepth, captureDepthList]
    cases captureDepth x 0 r.left <;> rfl
  rw [reduct ok.guards ok.closed hit ok.supplied ok.right,
    ReflectiveSubstitution.applyBindingsForRule_eq_syntactic, applyRuleBindings, same.apply]

theorem step (rel : RelationEnv) (l : LanguageDef.Source) (s t : Pattern)
    (ok : ∀ r ∈ l.rewrites, Reads r) (cmp : MatchedOccurrences.Comparable l s) :
    Step rel l s t ↔ t ∈ rewriteStepWithPremisesUsing rel l s := by
  have left (r : RewriteRule) (m : r ∈ l.rewrites) :
      Inputs.schematic.matchLeft r s = matchPattern r.left s :=
    (MatchedOccurrences.identical (.inr (ok r m).left)
      (cmp.imp_right fun h => h r m) _).trans (matchRule_eq_matchPattern (ok r m).left s)
  rw [step_rule_iff]
  simp only [rewriteStepWithPremisesUsing, applyRuleWithPremisesUsing,
    ReflectiveCanonical.matchPatternForRule_eq_syntactic, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, r, found, initial, hit, final, valid, produced⟩
    have m := List.mem_of_getElem? found
    have rule := ok r m
    rw [left r m] at hit
    obtain ⟨held, same⟩ := (premises rel l _ _ _ _ rule.guards).mp valid
    subst final
    exact ⟨r, m, initial, hit, _, held, Option.some.inj ((rule.result l hit).symm.trans produced)⟩
  · rintro ⟨r, m, initial, hit, final, held, rfl⟩
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp m
    have rule := ok r m
    obtain rfl := stationary _ _ _ _ rule.guards held
    exact ⟨i, r, found, _, (left r m).symm ▸ hit, _, (premises _ _ _ _ _ _ rule.guards).mpr
      ⟨held, rfl⟩, rule.result l hit⟩

#print axioms step

#print axioms premises
#print axioms reduct

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.Nullary
