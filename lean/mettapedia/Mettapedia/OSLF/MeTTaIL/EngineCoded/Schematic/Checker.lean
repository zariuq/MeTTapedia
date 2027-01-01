module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Guards

/-!
# The public checker computed on codes

The public checker (`ReferenceStep.checkStep`) checks a witness for a step of a source. At each premise it does a
fixed, finite amount of work, except that a step premise asks the checker again about the request it sends, with
the evidence recorded for that step. Taking each such answer as recorded gives the local trace of a witness: what the
checker computes when every step it asks about is taken as claimed, with the list of those claims (`stepTrace`).
The checker succeeds exactly when the local trace does and every claim holds (`step_decomposition`), and each claim
is about a smaller witness (`claim_smaller`).

So the checker is a recursion within a fuel, bounded by the code of the witness, whose calls are the claims of the
local trace (`checkWithin_code`). That recursion is computed on codes, uniformly in the language, in
`Uniform.checkStep_uniform`; the codes of bindings, options and lists used there are injective here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness Frame Inputs isBase stepEndpoints checkStep checkPremise
  checkPremises checkForAll bindParameter)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (witnessCode lookup_computable mergeBindings_computable
  bindParameter_computable optionBEqSome tableOr_computable)
open CodeComputable

/-- A claim made at a step premise: the request it sends, the evidence for its step, and the candidate reached. -/
abbrev Claim := Pattern × Witness × Pattern

/-- The claims of the bodies of a quantified premise, when every body passes. -/
def collect : List (Option (Bindings × List Claim)) → Option (List Claim)
  | [] => some []
  | trace :: traces => trace.bind fun first => (collect traces).map fun rest => first.2 ++ rest

/-- The elements of a closed collection of any kind. -/
def elementsOf : Option Pattern → Option (List Pattern)
  | some (.collection _ elements none) => some elements
  | _ => none

section Traces

variable (relEnv : RelationEnv) (language : LanguageDef.Source)

/-- **The local trace of a premise**: what the public checker computes at a premise when the evidence for every
step it asks about is taken as recorded, with the claims it makes. -/
def premiseTrace (sites : Frame) (bindings : Bindings) : Premise → Witness → Option (Bindings × List Claim)
  | premise, .base result =>
      if isBase premise = true ∧ result ∈ ReferenceStep.Guard.observe (some sites) relEnv language bindings premise then
        some (result, [])
      else none
  | premise, .premiseStep step candidate matched result =>
      match stepEndpoints premise with
      | none => none
      | some (source, target) =>
          match Inputs.schematic.request? sites bindings (Inputs.schematic.level sites premise) source result with
          | none => none
          | some instantiated =>
              if matched ∈ Inputs.schematic.outputs sites (Inputs.schematic.level sites premise) target candidate
                    (Inputs.schematic.enter? bindings source result) ∧
                  Inputs.schematic.resolve? bindings source matched result = some result then
                some (result, [(instantiated, step, candidate)])
              else none
  | .forAll collection parameter body, .forAll bodies =>
      match elementsOf (bindings.lookup collection) with
      | some elements =>
          if elements.length = bodies.length then
            (collect (List.zipWith (fun element witness =>
              premiseTrace (Inputs.schematic.localSites sites collection parameter body)
                (bindParameter bindings parameter element) body witness) elements bodies)).map fun claims =>
              (bindings, claims)
          else none
      | none => none
  | _, _ => none
termination_by structural premise _ => premise

/-- The local trace of a list of premises. -/
def premisesTrace (sites : Frame) (bindings : Bindings) : List Premise → List Witness →
    Option (Bindings × List Claim)
  | [], [] => some (bindings, [])
  | premise :: premises, witness :: witnesses =>
      (premiseTrace relEnv language sites bindings premise witness).bind fun first =>
        (premisesTrace (Inputs.schematic.next sites) first.1 premises witnesses).map fun rest =>
          (rest.1, first.2 ++ rest.2)
  | _, _ => none

/-- The local trace of a rule instance. -/
def ruleTrace (rule : RewriteRule) (source : Pattern) (initial : Bindings) (witnesses : List Witness) :
    Option (Pattern × List Claim) :=
  if initial ∈ Inputs.schematic.matchLeft rule source then
    (premisesTrace relEnv language (Inputs.schematic.start rule) initial rule.premises witnesses).bind fun final =>
      (ReferenceStep.ruleReduct? rule final.1 .schematic).map fun target => (target, final.2)
  else none

/-- **The local trace of a step witness.** -/
def stepTrace (source : Pattern) : Witness → Option (Pattern × List Claim)
  | .rule index initial witnesses =>
      match language.rewrites[index]? with
      | none => none
      | some rule => ruleTrace relEnv language rule source initial witnesses
  | _ => none

/-- Every claim holds. -/
def Holds (claims : List Claim) : Prop :=
  ∀ claim ∈ claims, checkStep relEnv language claim.1 claim.2.1 = some claim.2.2

end Traces

/-! ## The checker is the local trace with its claims -/

section Decomposition

variable {relEnv : RelationEnv} {language : LanguageDef.Source}

theorem holds_nil : Holds relEnv language [] := fun _ member => absurd member List.not_mem_nil

theorem holds_append {first second : List Claim} :
    Holds relEnv language (first ++ second) ↔ Holds relEnv language first ∧ Holds relEnv language second := by
  simp only [Holds, List.mem_append]
  exact ⟨fun h => ⟨fun c m => h c (Or.inl m), fun c m => h c (Or.inr m)⟩,
    fun h c m => m.elim (h.1 c) (h.2 c)⟩

theorem forAll_decomposition {sites : Frame} {bindings : Bindings} {parameter : String} {body : Premise}
    (inner : ∀ (bindings : Bindings) (witness : Witness) (result : Bindings),
      checkPremise relEnv language sites bindings body witness = some result ↔
        ∃ claims, premiseTrace relEnv language sites bindings body witness = some (result, claims) ∧
          Holds relEnv language claims) :
    ∀ (elements : List Pattern) (bodies : List Witness),
      checkForAll relEnv language sites bindings parameter body elements bodies = true ↔
        elements.length = bodies.length ∧ ∃ claims, collect (List.zipWith (fun element witness =>
          premiseTrace relEnv language sites (bindParameter bindings parameter element) body witness) elements bodies) =
            some claims ∧ Holds relEnv language claims
  | [], [] => by simp [ReferenceStep.checkForAll, Inputs.checkForAll, collect, holds_nil]
  | [], _ :: _ => by simp [ReferenceStep.checkForAll, Inputs.checkForAll]
  | _ :: _, [] => by simp [ReferenceStep.checkForAll, Inputs.checkForAll]
  | element :: elements, witness :: witnesses => by
      have rest := forAll_decomposition (bindings := bindings) (parameter := parameter) inner elements witnesses
      have unfolded : checkForAll relEnv language sites bindings parameter body (element :: elements)
          (witness :: witnesses) =
          ((checkPremise relEnv language sites (bindParameter bindings parameter element) body witness).isSome &&
            checkForAll relEnv language sites bindings parameter body elements witnesses) := by
        simp [ReferenceStep.checkForAll, Inputs.checkForAll]
      rw [unfolded, Bool.and_eq_true, rest, List.zipWith_cons_cons, List.length_cons, List.length_cons]
      simp only [collect, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨checked, lengths, claims, collected, holds⟩
        obtain ⟨result, checkedEq⟩ := Option.isSome_iff_exists.mp checked
        obtain ⟨first, traced, firstHolds⟩ := (inner _ _ _).mp checkedEq
        refine ⟨lengths, first ++ claims, ?_, holds_append.mpr ⟨firstHolds, holds⟩⟩
        rw [traced, collected]
        rfl
      · rintro ⟨lengths, claims, collected, holds⟩
        cases traced : premiseTrace relEnv language sites (bindParameter bindings parameter element) body witness with
        | none => simp [traced] at collected
        | some first =>
            cases rest' : collect (List.zipWith (fun element witness => premiseTrace relEnv language sites
              (bindParameter bindings parameter element) body witness) elements witnesses) with
            | none => simp [traced, rest'] at collected
            | some later =>
                simp only [traced, rest', Option.bind_some, Option.map_some, Option.some.injEq] at collected
                subst collected
                obtain ⟨firstHolds, laterHolds⟩ := holds_append.mp holds
                exact ⟨Option.isSome_iff_exists.mpr ⟨first.1, (inner _ _ _).mpr ⟨first.2, traced, firstHolds⟩⟩,
                  lengths, later, rfl, laterHolds⟩

theorem base_decomposition (premise : Premise) (sites : Frame) (bindings recorded result : Bindings) :
    checkPremise relEnv language sites bindings premise (.base recorded) = some result ↔
      ∃ claims, premiseTrace relEnv language sites bindings premise (.base recorded) = some (result, claims) ∧
        Holds relEnv language claims := by
  simp only [ReferenceStep.checkPremise, Inputs.checkPremise, premiseTrace]
  by_cases observed : isBase premise = true ∧
      recorded ∈ ReferenceStep.Guard.observe (Inputs.schematic.scope sites) relEnv language bindings premise
  · have observed' : isBase premise = true ∧
        recorded ∈ ReferenceStep.Guard.observe (some sites) relEnv language bindings premise := observed
    rw [ite_eq_left_of_eq_true _ _ (eq_true observed), ite_eq_left_of_eq_true _ _ (eq_true observed')]
    constructor
    · intro same
      exact ⟨[], by rw [Option.some.inj same], holds_nil⟩
    · rintro ⟨claims, same, _⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      rw [same.1]
  · have observed' : ¬(isBase premise = true ∧
        recorded ∈ ReferenceStep.Guard.observe (some sites) relEnv language bindings premise) := observed
    rw [ite_eq_right_of_eq_false _ _ (eq_false observed), ite_eq_right_of_eq_false _ _ (eq_false observed')]
    simp

theorem premiseStep_decomposition (premise : Premise) (sites : Frame) (bindings : Bindings) (step : Witness)
    (candidate : Pattern) (matched recorded result : Bindings) :
    checkPremise relEnv language sites bindings premise (.premiseStep step candidate matched recorded) = some result ↔
      ∃ claims, premiseTrace relEnv language sites bindings premise (.premiseStep step candidate matched recorded) =
        some (result, claims) ∧ Holds relEnv language claims := by
  simp only [ReferenceStep.checkPremise, Inputs.checkPremise, premiseTrace]
  cases stepEndpoints premise with
  | none => simp
  | some endpoints =>
      obtain ⟨source, target⟩ := endpoints
      dsimp only
      cases Inputs.schematic.request? sites bindings (Inputs.schematic.level sites premise) source recorded with
      | none => simp
      | some instantiated =>
          dsimp only
          by_cases replied : matched ∈ Inputs.schematic.outputs sites (Inputs.schematic.level sites premise) target
                candidate (Inputs.schematic.enter? bindings source recorded) ∧
              Inputs.schematic.resolve? bindings source matched recorded = some recorded
          · rw [ite_eq_left_of_eq_true _ _ (eq_true replied)]
            by_cases inner : checkStep relEnv language instantiated step = some candidate
            · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨inner, replied⟩)]
              constructor
              · intro same
                refine ⟨[(instantiated, step, candidate)], by rw [Option.some.inj same], ?_⟩
                intro claim member
                rw [List.mem_singleton.mp member]
                exact inner
              · rintro ⟨claims, same, _⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at same
                rw [same.1]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false fun both => inner both.1)]
              constructor
              · intro impossible
                cases impossible
              · rintro ⟨claims, same, holds⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at same
                exact absurd (holds _ (same.2 ▸ List.mem_singleton_self _)) inner
          · rw [ite_eq_right_of_eq_false _ _ (eq_false replied), ite_eq_right_of_eq_false _ _ (eq_false fun both => replied both.2)]
            simp

theorem rule_decomposition (premise : Premise) (sites : Frame) (bindings : Bindings) (index : ℕ)
    (initial : Bindings) (witnesses : List Witness) (result : Bindings) :
    checkPremise relEnv language sites bindings premise (.rule index initial witnesses) = some result ↔
      ∃ claims, premiseTrace relEnv language sites bindings premise (.rule index initial witnesses) =
        some (result, claims) ∧ Holds relEnv language claims := by
  simp [ReferenceStep.checkPremise, Inputs.checkPremise, premiseTrace]

/-- **A premise passes exactly when its local trace does and every claim it makes holds.** -/
theorem premise_decomposition : ∀ (premise : Premise) (sites : Frame) (bindings : Bindings) (witness : Witness)
    (result : Bindings),
    checkPremise relEnv language sites bindings premise witness = some result ↔
      ∃ claims, premiseTrace relEnv language sites bindings premise witness = some (result, claims) ∧
        Holds relEnv language claims := by
  intro premise
  induction premise with
  | forAll collection parameter body recurse =>
      intro sites bindings witness result
      cases witness with
      | base recorded => exact base_decomposition _ _ _ _ _
      | premiseStep step candidate matched recorded => exact premiseStep_decomposition _ _ _ _ _ _ _ _
      | rule index initial witnesses => exact rule_decomposition _ _ _ _ _ _ _
      | forAll bodies =>
          have inner := forAll_decomposition (sites := Inputs.schematic.localSites sites collection parameter body)
            (bindings := bindings) (parameter := parameter) (fun b w r => recurse _ b w r)
          simp only [ReferenceStep.checkPremise, Inputs.checkPremise, premiseTrace]
          cases found : bindings.lookup collection with
          | none => simp [elementsOf]
          | some value =>
              cases value with
              | collection kind elements rest =>
                  cases rest with
                  | some _ => simp [elementsOf]
                  | none =>
                      simp only [elementsOf]
                      by_cases yes : checkForAll relEnv language
                          (Inputs.schematic.localSites sites collection parameter body) bindings parameter body
                          elements bodies = true
                      · obtain ⟨lengths, claims, collected, holds⟩ := (inner elements bodies).mp yes
                        rw [ite_eq_left_of_eq_true _ _ (eq_true yes), ite_eq_left_of_eq_true _ _ (eq_true lengths), collected]
                        constructor
                        · intro same
                          exact ⟨claims, by rw [Option.some.inj same]; rfl, holds⟩
                        · rintro ⟨found', same, _⟩
                          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
                          rw [same.1]
                      · rw [ite_eq_right_of_eq_false _ _ (eq_false yes)]
                        constructor
                        · intro impossible
                          cases impossible
                        · rintro ⟨claims, traced, holds⟩
                          by_cases lengths : elements.length = bodies.length
                          · rw [ite_eq_left_of_eq_true _ _ (eq_true lengths)] at traced
                            cases collected : collect (List.zipWith (fun element witness => premiseTrace relEnv
                                language (Inputs.schematic.localSites sites collection parameter body)
                                (bindParameter bindings parameter element) body witness) elements bodies) with
                            | none => rw [collected] at traced; cases traced
                            | some found' =>
                                rw [collected] at traced
                                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at traced
                                obtain ⟨_, rfl⟩ := traced
                                exact absurd ((inner elements bodies).mpr ⟨lengths, found', collected, holds⟩) yes
                          · rw [ite_eq_right_of_eq_false _ _ (eq_false lengths)] at traced
                            cases traced
              | _ => simp [elementsOf]
  | _ =>
      intro sites bindings witness result
      cases witness with
      | base recorded => exact base_decomposition _ _ _ _ _
      | premiseStep step candidate matched recorded => exact premiseStep_decomposition _ _ _ _ _ _ _ _
      | rule index initial witnesses => exact rule_decomposition _ _ _ _ _ _ _
      | forAll bodies => simp [ReferenceStep.checkPremise, Inputs.checkPremise, premiseTrace]

/-- **A list of premises passes exactly when its local trace does and every claim holds.** -/
theorem premises_decomposition : ∀ (premises : List Premise) (sites : Frame) (bindings : Bindings)
    (witnesses : List Witness) (result : Bindings),
    checkPremises relEnv language sites bindings premises witnesses = some result ↔
      ∃ claims, premisesTrace relEnv language sites bindings premises witnesses = some (result, claims) ∧
        Holds relEnv language claims
  | [], sites, bindings, [], result => by
      simp only [ReferenceStep.checkPremises, Inputs.checkPremises, premisesTrace]
      constructor
      · intro same
        exact ⟨[], by rw [Option.some.inj same], holds_nil⟩
      · rintro ⟨claims, same, _⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at same
        rw [same.1]
  | [], sites, bindings, _ :: _, result => by simp [ReferenceStep.checkPremises, Inputs.checkPremises, premisesTrace]
  | _ :: _, sites, bindings, [], result => by simp [ReferenceStep.checkPremises, Inputs.checkPremises, premisesTrace]
  | premise :: premises, sites, bindings, witness :: witnesses, result => by
      have head := premise_decomposition (relEnv := relEnv) (language := language) premise sites bindings witness
      simp only [ReferenceStep.checkPremises, Inputs.checkPremises, premisesTrace]
      cases checked : Inputs.checkPremise .schematic relEnv language sites bindings premise witness with
      | none =>
          dsimp only
          constructor
          · intro impossible
            cases impossible
          · rintro ⟨claims, traced, holds⟩
            cases first : premiseTrace relEnv language sites bindings premise witness with
            | none => rw [first] at traced; cases traced
            | some found =>
                rw [first, Option.bind_some] at traced
                cases rest : premisesTrace relEnv language (Inputs.schematic.next sites) found.1 premises witnesses with
                | none => rw [rest] at traced; cases traced
                | some later =>
                    rw [rest] at traced
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at traced
                    obtain ⟨_, rfl⟩ := traced
                    have passed := (head found.1).mpr ⟨found.2, first, (holds_append.mp holds).1⟩
                    cases passed.symm.trans checked
      | some middle =>
          dsimp only
          obtain ⟨firstClaims, first, firstHolds⟩ := (head middle).mp checked
          rw [first, Option.bind_some]
          refine (premises_decomposition premises (Inputs.schematic.next sites) middle witnesses result).trans ?_
          constructor
          · rintro ⟨claims, rest, holds⟩
            exact ⟨firstClaims ++ claims, by rw [rest]; rfl, holds_append.mpr ⟨firstHolds, holds⟩⟩
          · rintro ⟨claims, traced, holds⟩
            cases rest : premisesTrace relEnv language (Inputs.schematic.next sites) middle premises witnesses with
            | none => rw [rest] at traced; cases traced
            | some later =>
                rw [rest] at traced
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at traced
                obtain ⟨rfl, rfl⟩ := traced
                exact ⟨later.2, rfl, (holds_append.mp holds).2⟩

/-- **A step witness checks exactly when its local trace does and every claim holds.** -/
theorem step_decomposition (source : Pattern) (witness : Witness) (target : Pattern) :
    checkStep relEnv language source witness = some target ↔
      ∃ claims, stepTrace relEnv language source witness = some (target, claims) ∧ Holds relEnv language claims := by
  cases witness with
  | rule index initial witnesses =>
      simp only [ReferenceStep.checkStep, Inputs.checkStep, stepTrace]
      cases language.rewrites[index]? with
      | none => simp
      | some rule =>
          dsimp only
          simp only [ruleTrace]
          by_cases matched : initial ∈ Inputs.schematic.matchLeft rule source
          · rw [ite_eq_left_of_eq_true _ _ (eq_true matched), ite_eq_left_of_eq_true _ _ (eq_true matched)]
            have middle := premises_decomposition (relEnv := relEnv) (language := language) rule.premises
              (Inputs.schematic.start rule) initial witnesses
            cases checked : Inputs.checkPremises .schematic relEnv language (Inputs.schematic.start rule) initial
                rule.premises witnesses with
            | none =>
                simp only [Option.bind_none]
                constructor
                · intro impossible
                  cases impossible
                · rintro ⟨claims, traced, holds⟩
                  cases first : premisesTrace relEnv language (Inputs.schematic.start rule) initial rule.premises
                      witnesses with
                  | none => rw [first] at traced; cases traced
                  | some found =>
                      rw [first, Option.bind_some] at traced
                      cases reduct : ReferenceStep.ruleReduct? rule found.1 .schematic with
                      | none => rw [reduct] at traced; cases traced
                      | some reached =>
                          rw [reduct] at traced
                          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at traced
                          obtain ⟨_, rfl⟩ := traced
                          have passed := (middle found.1).mpr ⟨found.2, first, holds⟩
                          cases passed.symm.trans checked
            | some final =>
                obtain ⟨claims, first, holds⟩ := (middle final).mp checked
                rw [first, Option.bind_some, Option.bind_some]
                cases ReferenceStep.ruleReduct? rule final .schematic with
                | none => simp
                | some reached =>
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                    constructor
                    · rintro rfl
                      exact ⟨claims, ⟨rfl, rfl⟩, holds⟩
                    · rintro ⟨_, ⟨same, _⟩, _⟩
                      exact same
          · rw [ite_eq_right_of_eq_false _ _ (eq_false matched), ite_eq_right_of_eq_false _ _ (eq_false matched)]
            simp
  | _ => simp [ReferenceStep.checkStep, Inputs.checkStep, stepTrace]

theorem holds_iff (claims : List Claim) :
    Holds relEnv language claims ↔
      claims.map (fun claim => checkStep relEnv language claim.1 claim.2.1) = claims.map fun claim => some claim.2.2 :=
  List.map_inj_left.symm

end Decomposition

/-! ## Each claim is about a smaller witness -/

section Smaller

variable {relEnv : RelationEnv} {language : LanguageDef.Source}

theorem collect_member {traces : List (Option (Bindings × List Claim))} {claims : List Claim}
    (collected : collect traces = some claims) {claim : Claim} (member : claim ∈ claims) :
    ∃ found ∈ traces, ∃ result others, found = some (result, others) ∧ claim ∈ others := by
  induction traces generalizing claims with
  | nil =>
      simp only [collect, Option.some.injEq] at collected
      subst collected
      cases member
  | cons trace traces recurse =>
      cases trace with
      | none => simp [collect] at collected
      | some first =>
          cases rest : collect traces with
          | none => simp [collect, rest] at collected
          | some later =>
              simp only [collect, rest, Option.bind_some, Option.map_some, Option.some.injEq] at collected
              subst collected
              rcases List.mem_append.mp member with here | there
              · exact ⟨some first, List.mem_cons_self, first.1, first.2, rfl, here⟩
              · obtain ⟨found, inside, result, others, same, claimed⟩ := recurse rest there
                exact ⟨found, List.mem_cons_of_mem _ inside, result, others, same, claimed⟩

theorem zipWith_member {β δ ε : Type} {combine : β → δ → ε} :
    ∀ {lefts : List β} {rights : List δ} {found : ε}, found ∈ List.zipWith combine lefts rights →
      ∃ left right, right ∈ rights ∧ found = combine left right
  | [], _, _, member => by cases member
  | _ :: _, [], _, member => by cases member
  | left :: lefts, right :: rights, found, member => by
      rcases List.mem_cons.mp member with here | there
      · exact ⟨left, right, List.mem_cons_self, here⟩
      · obtain ⟨l, r, inside, same⟩ := zipWith_member there
        exact ⟨l, r, List.mem_cons_of_mem _ inside, same⟩

theorem premiseTrace_smaller : ∀ (premise : Premise) (sites : Frame) (bindings : Bindings) (witness : Witness)
    (result : Bindings) (claims : List Claim),
    premiseTrace relEnv language sites bindings premise witness = some (result, claims) →
      ∀ claim ∈ claims, witnessCode claim.2.1 < witnessCode witness := by
  intro premise
  induction premise with
  | forAll collection parameter body recurse =>
      intro sites bindings witness result claims traced claim member
      cases witness with
      | base recorded =>
          simp only [premiseTrace] at traced
          split at traced
          · simp only [Option.some.injEq, Prod.mk.injEq] at traced
            rw [← traced.2] at member
            cases member
          · cases traced
      | premiseStep step candidate matched recorded => simp [premiseTrace, stepEndpoints] at traced
      | rule index initial witnesses => simp [premiseTrace] at traced
      | forAll bodies =>
          simp only [premiseTrace] at traced
          cases found : elementsOf (bindings.lookup collection) with
          | none => rw [found] at traced; cases traced
          | some elements =>
              rw [found] at traced
              dsimp only at traced
              split at traced
              · cases collected : collect (List.zipWith (fun element witness =>
                    premiseTrace relEnv language (Inputs.schematic.localSites sites collection parameter body)
                      (bindParameter bindings parameter element) body witness) elements bodies) with
                | none => rw [collected] at traced; cases traced
                | some all =>
                    rw [collected] at traced
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at traced
                    rw [← traced.2] at member
                    obtain ⟨trace, inside, bodyResult, others, same, claimed⟩ := collect_member collected member
                    obtain ⟨element, bodyWitness, belongs, rfl⟩ := zipWith_member inside
                    exact (recurse _ _ _ _ _ same claim claimed).trans (Schematic.witnessCode_lt_forAll belongs)
              · cases traced
  | _ =>
      intro sites bindings witness result claims traced claim member
      cases witness with
      | base recorded =>
          simp only [premiseTrace] at traced
          split at traced
          · simp only [Option.some.injEq, Prod.mk.injEq] at traced
            rw [← traced.2] at member
            cases member
          · cases traced
      | premiseStep step candidate matched recorded =>
          simp only [premiseTrace] at traced
          split at traced
          · cases traced
          · split at traced
            · cases traced
            · split at traced
              · simp only [Option.some.injEq, Prod.mk.injEq] at traced
                rw [← traced.2, List.mem_singleton] at member
                rw [member]
                exact witnessCode_lt_step step candidate matched recorded
              · cases traced
      | rule index initial witnesses => simp [premiseTrace] at traced
      | forAll bodies => simp [premiseTrace] at traced

theorem premisesTrace_smaller : ∀ (premises : List Premise) (sites : Frame) (bindings : Bindings)
    (witnesses : List Witness) (result : Bindings) (claims : List Claim),
    premisesTrace relEnv language sites bindings premises witnesses = some (result, claims) →
      ∀ claim ∈ claims, ∃ witness ∈ witnesses, witnessCode claim.2.1 < witnessCode witness
  | [], _, _, [], _, claims, traced, claim, member => by
      simp only [premisesTrace, Option.some.injEq, Prod.mk.injEq] at traced
      rw [← traced.2] at member
      cases member
  | [], _, _, _ :: _, _, _, traced, _, _ => by simp [premisesTrace] at traced
  | _ :: _, _, _, [], _, _, traced, _, _ => by simp [premisesTrace] at traced
  | premise :: premises, sites, bindings, witness :: witnesses, result, claims, traced, claim, member => by
      simp only [premisesTrace] at traced
      cases first : premiseTrace relEnv language sites bindings premise witness with
      | none => rw [first] at traced; cases traced
      | some found =>
          rw [first, Option.bind_some] at traced
          cases rest : premisesTrace relEnv language (Inputs.schematic.next sites) found.1 premises witnesses with
          | none => rw [rest] at traced; cases traced
          | some later =>
              rw [rest] at traced
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at traced
              rw [← traced.2] at member
              rcases List.mem_append.mp member with here | there
              · exact ⟨witness, List.mem_cons_self, premiseTrace_smaller premise sites bindings witness found.1
                  found.2 first claim here⟩
              · obtain ⟨other, inside, smaller⟩ := premisesTrace_smaller premises _ _ witnesses later.1 later.2 rest
                  claim there
                exact ⟨other, List.mem_cons_of_mem _ inside, smaller⟩

/-- **Every claim of a local trace is about a smaller witness.** -/
theorem claim_smaller {source : Pattern} {witness : Witness} {target : Pattern} {claims : List Claim}
    (traced : stepTrace relEnv language source witness = some (target, claims)) :
    ∀ claim ∈ claims, witnessCode claim.2.1 < witnessCode witness := by
  intro claim member
  cases witness with
  | rule index initial witnesses =>
      simp only [stepTrace] at traced
      cases found : language.rewrites[index]? with
      | none => rw [found] at traced; cases traced
      | some rule =>
          rw [found] at traced
          simp only [ruleTrace] at traced
          split at traced
          · cases first : premisesTrace relEnv language (Inputs.schematic.start rule) initial rule.premises
                witnesses with
            | none => rw [first] at traced; cases traced
            | some found =>
                rw [first, Option.bind_some] at traced
                cases reduct : ReferenceStep.ruleReduct? rule found.1 .schematic with
                | none => rw [reduct] at traced; cases traced
                | some reached =>
                    rw [reduct] at traced
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at traced
                    rw [← traced.2] at member
                    obtain ⟨other, inside, smaller⟩ := premisesTrace_smaller _ _ _ _ _ _ first claim member
                    exact smaller.trans (witnessCode_lt_rule index initial inside)
          · cases traced
  | _ => simp [stepTrace] at traced

end Smaller

/-! ## The checker within a fuel -/

section Fuel

variable (relEnv : RelationEnv) (language : LanguageDef.Source)

/-- The calls of one round: the request and the evidence of every claim of the local trace. -/
def claimCalls (input : Pattern × Witness) : List (Pattern × Witness) :=
  match stepTrace relEnv language input.1 input.2 with
  | none => []
  | some traced => traced.2.map fun claim => (claim.1, claim.2.1)

/-- The verdict of one round from the answers to its calls. -/
def verdict (input : Pattern × Witness) (answers : List (Option Pattern)) : Option Pattern :=
  match stepTrace relEnv language input.1 input.2 with
  | none => none
  | some traced => if answers = traced.2.map (fun claim => some claim.2.2) then some traced.1 else none

theorem claimCalls_of_none {input : Pattern × Witness} (traced : stepTrace relEnv language input.1 input.2 = none) :
    claimCalls relEnv language input = [] := by
  simp [claimCalls, traced]

theorem claimCalls_of_some {input : Pattern × Witness} {found : Pattern × List Claim}
    (traced : stepTrace relEnv language input.1 input.2 = some found) :
    claimCalls relEnv language input = found.2.map fun claim => (claim.1, claim.2.1) := by
  simp [claimCalls, traced]

theorem verdict_of_none {input : Pattern × Witness} (traced : stepTrace relEnv language input.1 input.2 = none)
    (answers : List (Option Pattern)) : verdict relEnv language input answers = none := by
  simp [verdict, traced]

theorem verdict_of_some {input : Pattern × Witness} {found : Pattern × List Claim}
    (traced : stepTrace relEnv language input.1 input.2 = some found) (answers : List (Option Pattern)) :
    verdict relEnv language input answers =
      if answers = found.2.map (fun claim => some claim.2.2) then some found.1 else none := by
  simp [verdict, traced]

/-- **The public checker within a fuel**: each round checks the claims of the local trace with one less. -/
def checkWithin : ℕ → Pattern × Witness → Option Pattern
  | 0, _ => none
  | fuel + 1, input => verdict relEnv language input ((claimCalls relEnv language input).map (checkWithin fuel))

/-- **Beyond the code of the witness, the fuel no longer matters.** -/
theorem checkWithin_code : ∀ (fuel : ℕ) (source : Pattern) (witness : Witness), witnessCode witness < fuel →
    checkWithin relEnv language fuel (source, witness) = checkStep relEnv language source witness
  | 0, _, _, impossible => absurd impossible (Nat.not_lt_zero _)
  | fuel + 1, source, witness, bounded => by
      simp only [checkWithin]
      obtain traced | ⟨found, traced⟩ : stepTrace relEnv language source witness = none ∨
          ∃ found, stepTrace relEnv language source witness = some found := by
        cases stepTrace relEnv language source witness <;> simp
      · rw [verdict_of_none relEnv language (input := (source, witness)) traced]
        cases checked : checkStep relEnv language source witness with
        | none => rfl
        | some target =>
            obtain ⟨claims, found, _⟩ := (step_decomposition source witness target).mp checked
            rw [traced] at found
            cases found
      · rw [verdict_of_some relEnv language (input := (source, witness)) traced,
          claimCalls_of_some relEnv language (input := (source, witness)) traced]
        have answers : (found.2.map fun claim => (claim.1, claim.2.1)).map (checkWithin relEnv language fuel) =
            found.2.map fun claim => checkStep relEnv language claim.1 claim.2.1 := by
          rw [List.map_map]
          apply List.map_congr_left
          intro claim member
          have smaller := claim_smaller traced claim member
          exact checkWithin_code fuel claim.1 claim.2.1 (by omega)
        rw [answers]
        by_cases holds : (found.2.map fun claim => checkStep relEnv language claim.1 claim.2.1) =
            found.2.map fun claim => some claim.2.2
        · rw [ite_eq_left_of_eq_true _ _ (eq_true holds)]
          exact ((step_decomposition source witness found.1).mpr ⟨found.2, traced, (holds_iff found.2).mpr holds⟩).symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false holds)]
          cases checked : checkStep relEnv language source witness with
          | none => rfl
          | some target =>
              obtain ⟨claims, again, valid⟩ := (step_decomposition source witness target).mp checked
              rw [traced, Option.some.injEq] at again
              subst again
              exact absurd ((holds_iff _).mp valid) holds

end Fuel

/-! ## Computability on codes -/

section Computable

theorem bindings_injective : Function.Injective (code : Bindings → ℕ) :=
  Function.LeftInverse.injective bindings.read_code

theorem option_code_injective {β : Type} [Coded β] (injective : Function.Injective (code : β → ℕ)) :
    Function.Injective (code : Option β → ℕ) := by
  intro left right same
  cases left <;> cases right
  · rfl
  · simp at same
  · simp at same
  · simp only [code_some, Nat.add_right_cancel_iff] at same
    rw [injective same]

theorem list_code_injective {β : Type} [Coded β] (injective : Function.Injective (code : β → ℕ)) :
    Function.Injective (code : List β → ℕ) := by
  intro left right same
  rw [code_list, code_list] at same
  exact List.map_injective_iff.mpr injective (Encodable.encode_injective same)

theorem mem_computable {α β : Type} [Coded α] [Coded β] [DecidableEq β] [BEq β] [LawfulBEq β]
    (injective : Function.Injective (code : β → ℕ)) {members : α → List β} {element : α → β}
    (hMembers : CodeComputable members) (hElement : CodeComputable element) :
    CodeComputable fun a => decide (element a ∈ members a) :=
  (list_contains injective hMembers hElement).of_eq fun _ => Bool.eq_iff_iff.mpr (by simp)

theorem collect_eq_foldr : ∀ traces : List (Option (Bindings × List Claim)),
    collect traces = traces.foldr (fun trace rest => trace.bind fun first => rest.map fun later => first.2 ++ later)
      (some [])
  | [] => rfl
  | trace :: traces => by rw [collect, collect_eq_foldr traces]; rfl

theorem collect_computable : CodeComputable collect := by
  have extended : CodeComputable fun y : (List (Option (Bindings × List Claim)) × Option (Bindings × List Claim) ×
      Option (List Claim)) × (Bindings × List Claim) => y.1.2.2.map fun later => y.2.2 ++ later :=
    mapOf (fun (y : (List (Option (Bindings × List Claim)) × Option (Bindings × List Claim) × Option (List Claim)) ×
      (Bindings × List Claim)) later => y.2.2 ++ later) (snd.comp (snd.comp fst))
      (list_append (snd.comp (snd.comp fst)) snd)
  have step : CodeComputable fun input : List (Option (Bindings × List Claim)) × Option (Bindings × List Claim) ×
      Option (List Claim) => input.2.1.bind fun first => input.2.2.map fun later => first.2 ++ later :=
    bindOf (fun (input : List (Option (Bindings × List Claim)) × Option (Bindings × List Claim) ×
      Option (List Claim)) (first : Bindings × List Claim) => input.2.2.map fun later => first.2 ++ later)
      (fst.comp snd) extended
  exact (list_foldr (start := fun _ => some []) CodeComputable.id (const (some [])) step).of_eq fun traces =>
    (collect_eq_foldr traces).symm

theorem elementsOf_computable : CodeComputable elementsOf := by
  have onPattern : CodeComputable fun value : Pattern => elementsOf (some value) :=
    (casesOn (pattern := fun value : Pattern => value) (onBVar := fun _ _ => (none : Option (List Pattern)))
      (onFVar := fun _ _ => none) (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none)
      (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none)
      (onCollection := fun _ _ elements rest => if rest.isNone then some elements else none)
      CodeComputable.id (const none) (const none) (const none) (const none) (const none) (const none)
      (CodeComputable.ite (optionStringIsNone.comp (snd.comp (snd.comp snd))) (option_some (fst.comp (snd.comp snd)))
        (const none))).of_eq fun value => by
      cases value with
      | collection kind elements rest => cases rest <;> rfl
      | _ => rfl
  exact (option_casesOn (onNone := fun _ => (none : Option (List Pattern))) (onSome := fun _ value =>
    elementsOf (some value)) CodeComputable.id (const none) (onPattern.comp snd)).of_eq fun value => by
    cases value <;> rfl

end Computable

#print axioms premise_decomposition
#print axioms step_decomposition
#print axioms claim_smaller
#print axioms checkWithin_code

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
