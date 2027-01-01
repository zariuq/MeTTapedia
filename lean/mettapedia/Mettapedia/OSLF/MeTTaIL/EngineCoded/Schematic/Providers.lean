module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Checker
public import Mathlib.Computability.Halting

/-!
# Providers known through an enumeration

The public reading asks a provider only whether a tuple it returns admits a reading of a result
(`ReferenceStep.Guard.query`): every question is positive, and a freshness premise never asks the provider at all.
So the public relation grows with the provider (`checkStep_mono`), and a witness uses finitely many tuples.

An approximation of an environment by stages provides, at each stage, only tuples the environment provides, more
at later stages, and every provided tuple at some stage (`Approximation`). A witness checked in the environment
is checked at some stage (`checkStep_exhaust`). When the tuples an environment provides form a relation enumerable
on codes, the tuples accepted by a fixed program within a bound form such an approximation, whose stages are
computable on codes uniformly in the bound (`enumerated`, `stages_computable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness Frame Inputs isBase checkStep bindParameter)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (witnessCode)
open Nat.Partrec (Code)
open CodeComputable

/-! ## The public relation grows with the provider -/

section Monotone

variable {relEnv other : RelationEnv} {language : LanguageDef.Source}

theorem collect_of_pointwise {β δ : Type} {f g : β → δ → Option (Bindings × List Claim)}
    (pointwise : ∀ b d r, f b d = some r → g b d = some r) :
    ∀ (bs : List β) (ds : List δ) (claims : List Claim),
      collect (List.zipWith f bs ds) = some claims → collect (List.zipWith g bs ds) = some claims
  | [], _, _, collected => by simpa using collected
  | _ :: _, [], _, collected => by simpa using collected
  | b :: bs, d :: ds, claims, collected => by
      simp only [List.zipWith_cons_cons, collect] at collected ⊢
      cases first : f b d with
      | none => rw [first] at collected; cases collected
      | some found =>
          rw [first, Option.bind_some] at collected
          rw [pointwise b d found first, Option.bind_some]
          cases rest : collect (List.zipWith f bs ds) with
          | none => rw [rest] at collected; cases collected
          | some later =>
              rw [rest] at collected
              rw [collect_of_pointwise pointwise bs ds later rest]
              exact collected

variable (bigger : ∀ name request, relEnv.tuples name request ⊆ other.tuples name request)
include bigger

theorem baseTrace_mono (premise : Premise) (sites : Frame) (bindings recorded : Bindings)
    (result : Bindings × List Claim)
    (traced : premiseTrace relEnv language sites bindings premise (.base recorded) = some result) :
    premiseTrace other language sites bindings premise (.base recorded) = some result := by
  simp only [premiseTrace] at traced ⊢
  by_cases observed : isBase premise = true ∧
      recorded ∈ ReferenceStep.Guard.observe (some sites) relEnv language bindings premise
  · rw [ite_eq_left_of_eq_true _ _ (eq_true observed)] at traced
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨observed.1, ReferenceStep.Guard.observe_mono bigger observed.1
      observed.2⟩)]
    exact traced
  · rw [ite_eq_right_of_eq_false _ _ (eq_false observed)] at traced
    cases traced

theorem premiseTrace_mono : ∀ (premise : Premise) (sites : Frame) (bindings : Bindings) (witness : Witness)
    (result : Bindings × List Claim),
    premiseTrace relEnv language sites bindings premise witness = some result →
      premiseTrace other language sites bindings premise witness = some result := by
  intro premise
  induction premise with
  | forAll collection parameter body recurse =>
      intro sites bindings witness result traced
      cases witness with
      | base recorded => exact baseTrace_mono bigger _ _ _ _ _ traced
      | premiseStep step candidate matched recorded =>
          simp only [premiseTrace] at traced ⊢
          exact traced
      | rule index initial witnesses => simp [premiseTrace] at traced
      | forAll bodies =>
          simp only [premiseTrace] at traced ⊢
          cases found : elementsOf (bindings.lookup collection) with
          | none => rw [found] at traced; cases traced
          | some elements =>
              rw [found] at traced
              dsimp only at traced ⊢
              by_cases lengths : elements.length = bodies.length
              · rw [ite_eq_left_of_eq_true _ _ (eq_true lengths)] at traced ⊢
                cases collected : collect (List.zipWith (fun element witness => premiseTrace relEnv language
                    (Inputs.schematic.localSites sites collection parameter body)
                    (bindParameter bindings parameter element) body witness) elements bodies) with
                | none => rw [collected] at traced; cases traced
                | some claims =>
                    rw [collected] at traced
                    rw [collect_of_pointwise (fun _ _ _ h => recurse _ _ _ _ h) elements bodies claims collected]
                    exact traced
              · rw [ite_eq_right_of_eq_false _ _ (eq_false lengths)] at traced
                cases traced
  | _ =>
      intro sites bindings witness result traced
      cases witness with
      | base recorded => exact baseTrace_mono bigger _ _ _ _ _ traced
      | premiseStep step candidate matched recorded =>
          simp only [premiseTrace] at traced ⊢
          exact traced
      | rule index initial witnesses => simp [premiseTrace] at traced
      | forAll bodies => simp [premiseTrace] at traced

theorem premisesTrace_mono : ∀ (premises : List Premise) (sites : Frame) (bindings : Bindings)
    (witnesses : List Witness) (result : Bindings × List Claim),
    premisesTrace relEnv language sites bindings premises witnesses = some result →
      premisesTrace other language sites bindings premises witnesses = some result
  | [], _, _, [], _, traced => by simpa [premisesTrace] using traced
  | [], _, _, _ :: _, _, traced => by simp [premisesTrace] at traced
  | _ :: _, _, _, [], _, traced => by simp [premisesTrace] at traced
  | premise :: premises, sites, bindings, witness :: witnesses, result, traced => by
      simp only [premisesTrace] at traced ⊢
      cases first : premiseTrace relEnv language sites bindings premise witness with
      | none => rw [first] at traced; cases traced
      | some found =>
          rw [first, Option.bind_some] at traced
          rw [premiseTrace_mono bigger premise sites bindings witness found first, Option.bind_some]
          cases rest : premisesTrace relEnv language (Inputs.schematic.next sites) found.1 premises witnesses with
          | none => rw [rest] at traced; cases traced
          | some later =>
              rw [rest] at traced
              rw [premisesTrace_mono premises _ _ witnesses later rest]
              exact traced

theorem stepTrace_mono (source : Pattern) (witness : Witness) (result : Pattern × List Claim)
    (traced : stepTrace relEnv language source witness = some result) :
    stepTrace other language source witness = some result := by
  cases witness with
  | rule index initial witnesses =>
      simp only [stepTrace] at traced ⊢
      cases found : language.rewrites[index]? with
      | none => rw [found] at traced; cases traced
      | some rule =>
          rw [found] at traced
          dsimp only at traced ⊢
          simp only [ruleTrace] at traced ⊢
          by_cases matched : initial ∈ Inputs.schematic.matchLeft rule source
          · rw [ite_eq_left_of_eq_true _ _ (eq_true matched)] at traced ⊢
            cases first : premisesTrace relEnv language (Inputs.schematic.start rule) initial rule.premises
                witnesses with
            | none => rw [first] at traced; cases traced
            | some final =>
                rw [first] at traced
                rw [premisesTrace_mono bigger _ _ _ _ final first]
                exact traced
          · rw [ite_eq_right_of_eq_false _ _ (eq_false matched)] at traced
            cases traced
  | _ => simp [stepTrace] at traced

theorem checkStep_mono_within : ∀ (fuel : ℕ) (source : Pattern) (witness : Witness) (target : Pattern),
    witnessCode witness < fuel → checkStep relEnv language source witness = some target →
      checkStep other language source witness = some target
  | 0, _, _, _, impossible, _ => absurd impossible (Nat.not_lt_zero _)
  | fuel + 1, source, witness, target, bounded, checked => by
      obtain ⟨claims, traced, holds⟩ := (step_decomposition source witness target).mp checked
      refine (step_decomposition source witness target).mpr ⟨claims, stepTrace_mono bigger _ _ _ traced, ?_⟩
      intro claim member
      have smaller := claim_smaller traced claim member
      exact checkStep_mono_within fuel claim.1 claim.2.1 claim.2.2 (by omega) (holds claim member)

/-- **The public checker grows with the provider.** -/
theorem checkStep_mono {source : Pattern} {witness : Witness} {target : Pattern}
    (checked : checkStep relEnv language source witness = some target) :
    checkStep other language source witness = some target :=
  checkStep_mono_within bigger _ source witness target (Nat.lt_succ_self _) checked

end Monotone

/-! ## Approximation by stages -/

/-- **An approximation of an environment by stages**: each stage provides only tuples the environment provides,
later stages provide more, and every tuple the environment provides is provided at some stage. -/
structure Approximation (relEnv : RelationEnv) where
  stage : ℕ → RelationEnv
  sub : ∀ n name request, (stage n).tuples name request ⊆ relEnv.tuples name request
  mono : ∀ {n m : ℕ}, n ≤ m → ∀ name request, (stage n).tuples name request ⊆ (stage m).tuples name request
  exhaust : ∀ name request tuple, tuple ∈ relEnv.tuples name request → ∃ n, tuple ∈ (stage n).tuples name request

/-- Finitely many eventual properties, monotone in the stage, hold together from some stage on. -/
theorem eventually_all {β : Type} {P : β → ℕ → Prop} (mono : ∀ b n m, n ≤ m → P b n → P b m) :
    ∀ items : List β, (∀ b ∈ items, ∃ n, P b n) → ∃ n, ∀ b ∈ items, P b n
  | [], _ => ⟨0, fun _ member => absurd member List.not_mem_nil⟩
  | item :: items, each => by
      obtain ⟨first, holds⟩ := each item List.mem_cons_self
      obtain ⟨later, rest⟩ := eventually_all mono items fun b member => each b (List.mem_cons_of_mem _ member)
      refine ⟨max first later, fun b member => ?_⟩
      rcases List.mem_cons.mp member with same | inside
      · subst same
        exact mono _ _ _ (le_max_left _ _) holds
      · exact mono _ _ _ (le_max_right _ _) (rest b inside)

theorem collect_exhaust {β δ : Type} {f : β → δ → Option (Bindings × List Claim)}
    {g : ℕ → β → δ → Option (Bindings × List Claim)}
    (mono : ∀ n m b d r, n ≤ m → g n b d = some r → g m b d = some r)
    (each : ∀ b d r, f b d = some r → ∃ n, g n b d = some r) :
    ∀ (bs : List β) (ds : List δ) (claims : List Claim),
      collect (List.zipWith f bs ds) = some claims → ∃ n, collect (List.zipWith (g n) bs ds) = some claims
  | [], _, _, collected => ⟨0, by simpa using collected⟩
  | _ :: _, [], _, collected => ⟨0, by simpa using collected⟩
  | b :: bs, d :: ds, claims, collected => by
      simp only [List.zipWith_cons_cons, collect] at collected
      cases first : f b d with
      | none => rw [first] at collected; cases collected
      | some found =>
          rw [first, Option.bind_some] at collected
          cases rest : collect (List.zipWith f bs ds) with
          | none => rw [rest] at collected; cases collected
          | some later =>
              rw [rest] at collected
              obtain ⟨n₁, firstAt⟩ := each b d found first
              obtain ⟨n₂, restAt⟩ := collect_exhaust mono each bs ds later rest
              refine ⟨max n₁ n₂, ?_⟩
              simp only [List.zipWith_cons_cons, collect]
              rw [mono _ _ _ _ _ (le_max_left _ _) firstAt, Option.bind_some,
                collect_of_pointwise (fun b d r h => mono _ _ _ _ _ (le_max_right _ _) h) bs ds later restAt]
              exact collected

section Exhaust

variable {relEnv : RelationEnv} {language : LanguageDef.Source} (approx : Approximation relEnv)
include approx

theorem observe_exhaust {sites : Frame} {bindings recorded : Bindings} {premise : Premise}
    (base : isBase premise = true)
    (observed : recorded ∈ ReferenceStep.Guard.observe (some sites) relEnv language bindings premise) :
    ∃ n, recorded ∈ ReferenceStep.Guard.observe (some sites) (approx.stage n) language bindings premise := by
  cases premise with
  | freshness condition =>
      refine ⟨0, ?_⟩
      rw [ReferenceStep.Guard.read_fresh] at observed ⊢
      exact observed
  | relationQuery name arguments =>
      rw [ReferenceStep.Guard.read_query] at observed
      simp only [ReferenceStep.Guard.query, List.mem_flatMap] at observed
      obtain ⟨tuple, provided, accepted⟩ := observed
      simp only [ReferenceStep.Guard.provided] at provided
      cases offered : ReferenceStep.Guard.offer (some sites) bindings arguments with
      | none => rw [offered] at provided; cases provided
      | some request =>
          rw [offered] at provided
          rcases List.mem_append.mp provided with builtin | external
          · refine ⟨0, ?_⟩
            rw [ReferenceStep.Guard.read_query]
            simp only [ReferenceStep.Guard.query, ReferenceStep.Guard.provided, offered, List.mem_flatMap]
            exact ⟨tuple, List.mem_append_left _ builtin, accepted⟩
          · obtain ⟨n, inside⟩ := approx.exhaust name request tuple external
            refine ⟨n, ?_⟩
            rw [ReferenceStep.Guard.read_query]
            simp only [ReferenceStep.Guard.query, ReferenceStep.Guard.provided, offered, List.mem_flatMap]
            exact ⟨tuple, List.mem_append_right _ inside, accepted⟩
  | _ => simp [isBase] at base

theorem premiseTrace_exhaust : ∀ (premise : Premise) (sites : Frame) (bindings : Bindings) (witness : Witness)
    (result : Bindings × List Claim),
    premiseTrace relEnv language sites bindings premise witness = some result →
      ∃ n, premiseTrace (approx.stage n) language sites bindings premise witness = some result := by
  have base : ∀ (premise : Premise) (sites : Frame) (bindings recorded : Bindings) (result : Bindings × List Claim),
      premiseTrace relEnv language sites bindings premise (.base recorded) = some result →
        ∃ n, premiseTrace (approx.stage n) language sites bindings premise (.base recorded) = some result := by
    intro premise sites bindings recorded result traced
    simp only [premiseTrace] at traced
    by_cases observed : isBase premise = true ∧
        recorded ∈ ReferenceStep.Guard.observe (some sites) relEnv language bindings premise
    · rw [ite_eq_left_of_eq_true _ _ (eq_true observed)] at traced
      obtain ⟨n, observedAt⟩ := observe_exhaust approx observed.1 observed.2
      refine ⟨n, ?_⟩
      simp only [premiseTrace]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨observed.1, observedAt⟩)]
      exact traced
    · rw [ite_eq_right_of_eq_false _ _ (eq_false observed)] at traced
      cases traced
  intro premise
  induction premise with
  | forAll collection parameter body recurse =>
      intro sites bindings witness result traced
      cases witness with
      | base recorded => exact base _ _ _ _ _ traced
      | premiseStep step candidate matched recorded =>
          refine ⟨0, ?_⟩
          simp only [premiseTrace] at traced ⊢
          exact traced
      | rule index initial witnesses => simp [premiseTrace] at traced
      | forAll bodies =>
          simp only [premiseTrace] at traced
          cases found : elementsOf (bindings.lookup collection) with
          | none => rw [found] at traced; cases traced
          | some elements =>
              rw [found] at traced
              dsimp only at traced
              by_cases lengths : elements.length = bodies.length
              · rw [ite_eq_left_of_eq_true _ _ (eq_true lengths)] at traced
                cases collected : collect (List.zipWith (fun element witness => premiseTrace relEnv language
                    (Inputs.schematic.localSites sites collection parameter body)
                    (bindParameter bindings parameter element) body witness) elements bodies) with
                | none => rw [collected] at traced; cases traced
                | some claims =>
                    rw [collected] at traced
                    obtain ⟨n, collectedAt⟩ := collect_exhaust
                      (g := fun n element witness => premiseTrace (approx.stage n) language
                        (Inputs.schematic.localSites sites collection parameter body)
                        (bindParameter bindings parameter element) body witness)
                      (fun n m _ _ r le h => premiseTrace_mono (approx.mono le) _ _ _ _ r h)
                      (fun _ _ r h => recurse _ _ _ r h) elements bodies claims collected
                    refine ⟨n, ?_⟩
                    simp only [premiseTrace, found]
                    rw [ite_eq_left_of_eq_true _ _ (eq_true lengths), collectedAt]
                    exact traced
              · rw [ite_eq_right_of_eq_false _ _ (eq_false lengths)] at traced
                cases traced
  | _ =>
      intro sites bindings witness result traced
      cases witness with
      | base recorded => exact base _ _ _ _ _ traced
      | premiseStep step candidate matched recorded =>
          refine ⟨0, ?_⟩
          simp only [premiseTrace] at traced ⊢
          exact traced
      | rule index initial witnesses => simp [premiseTrace] at traced
      | forAll bodies => simp [premiseTrace] at traced

theorem premisesTrace_exhaust : ∀ (premises : List Premise) (sites : Frame) (bindings : Bindings)
    (witnesses : List Witness) (result : Bindings × List Claim),
    premisesTrace relEnv language sites bindings premises witnesses = some result →
      ∃ n, premisesTrace (approx.stage n) language sites bindings premises witnesses = some result
  | [], _, _, [], _, traced => ⟨0, by simpa [premisesTrace] using traced⟩
  | [], _, _, _ :: _, _, traced => by simp [premisesTrace] at traced
  | _ :: _, _, _, [], _, traced => by simp [premisesTrace] at traced
  | premise :: premises, sites, bindings, witness :: witnesses, result, traced => by
      simp only [premisesTrace] at traced
      cases first : premiseTrace relEnv language sites bindings premise witness with
      | none => rw [first] at traced; cases traced
      | some found =>
          rw [first, Option.bind_some] at traced
          cases rest : premisesTrace relEnv language (Inputs.schematic.next sites) found.1 premises witnesses with
          | none => rw [rest] at traced; cases traced
          | some later =>
              rw [rest] at traced
              obtain ⟨n₁, firstAt⟩ := premiseTrace_exhaust approx premise sites bindings witness found first
              obtain ⟨n₂, restAt⟩ := premisesTrace_exhaust premises _ _ witnesses later rest
              refine ⟨max n₁ n₂, ?_⟩
              simp only [premisesTrace]
              rw [premiseTrace_mono (approx.mono (le_max_left _ _)) _ _ _ _ _ firstAt, Option.bind_some,
                premisesTrace_mono (approx.mono (le_max_right _ _)) _ _ _ _ _ restAt]
              exact traced

theorem stepTrace_exhaust (source : Pattern) (witness : Witness) (result : Pattern × List Claim)
    (traced : stepTrace relEnv language source witness = some result) :
    ∃ n, stepTrace (approx.stage n) language source witness = some result := by
  cases witness with
  | rule index initial witnesses =>
      simp only [stepTrace] at traced
      cases found : language.rewrites[index]? with
      | none => rw [found] at traced; cases traced
      | some rule =>
          rw [found] at traced
          simp only [ruleTrace] at traced
          by_cases matched : initial ∈ Inputs.schematic.matchLeft rule source
          · rw [ite_eq_left_of_eq_true _ _ (eq_true matched)] at traced
            cases first : premisesTrace relEnv language (Inputs.schematic.start rule) initial rule.premises
                witnesses with
            | none => rw [first] at traced; cases traced
            | some final =>
                rw [first] at traced
                obtain ⟨n, firstAt⟩ := premisesTrace_exhaust approx _ _ _ _ final first
                refine ⟨n, ?_⟩
                simp only [stepTrace, found, ruleTrace]
                rw [ite_eq_left_of_eq_true _ _ (eq_true matched), firstAt]
                exact traced
          · rw [ite_eq_right_of_eq_false _ _ (eq_false matched)] at traced
            cases traced
  | _ => simp [stepTrace] at traced

theorem checkStep_exhaust_within : ∀ (fuel : ℕ) (source : Pattern) (witness : Witness) (target : Pattern),
    witnessCode witness < fuel → checkStep relEnv language source witness = some target →
      ∃ n, checkStep (approx.stage n) language source witness = some target
  | 0, _, _, _, impossible, _ => absurd impossible (Nat.not_lt_zero _)
  | fuel + 1, source, witness, target, bounded, checked => by
      obtain ⟨claims, traced, holds⟩ := (step_decomposition source witness target).mp checked
      obtain ⟨n₀, tracedAt⟩ := stepTrace_exhaust approx source witness (target, claims) traced
      obtain ⟨n₁, claimsAt⟩ := eventually_all
        (P := fun (claim : Claim) n => checkStep (approx.stage n) language claim.1 claim.2.1 = some claim.2.2)
        (fun _ _ _ le h => checkStep_mono (approx.mono le) h) claims
        (fun claim member => checkStep_exhaust_within fuel claim.1 claim.2.1 claim.2.2
          (by have := claim_smaller traced claim member; omega) (holds claim member))
      exact ⟨max n₀ n₁, (step_decomposition source witness target).mpr ⟨claims,
        stepTrace_mono (approx.mono (le_max_left _ _)) _ _ _ tracedAt,
        fun claim member => checkStep_mono (approx.mono (le_max_right _ _)) (claimsAt claim member)⟩⟩

/-- **A witness checked in the environment is checked at some stage.** -/
theorem checkStep_exhaust {source : Pattern} {witness : Witness} {target : Pattern}
    (checked : checkStep relEnv language source witness = some target) :
    ∃ n, checkStep (approx.stage n) language source witness = some target :=
  checkStep_exhaust_within approx _ source witness target (Nat.lt_succ_self _) checked

end Exhaust

/-! ## Stages enumerated by a program -/

/-- The pairs of numbers below a bound that a program accepts within that many steps. -/
def accepted (program : Code) (bound : ℕ) : List (ℕ × ℕ) :=
  ((List.range bound).flatMap fun a => (List.range bound).map fun b => (a, b)).filter fun p =>
    (program.evaln bound (Encodable.encode p)).isSome

theorem mem_accepted {program : Code} {bound : ℕ} {p : ℕ × ℕ} :
    p ∈ accepted program bound ↔ p.1 < bound ∧ p.2 < bound ∧ (program.evaln bound (Encodable.encode p)).isSome := by
  rcases p with ⟨a, b⟩
  simp [accepted, and_assoc]

theorem accepted_mono {program : Code} {bound bound' : ℕ} (le : bound ≤ bound') {p : ℕ × ℕ}
    (member : p ∈ accepted program bound) : p ∈ accepted program bound' := by
  obtain ⟨first, second, runs⟩ := mem_accepted.mp member
  obtain ⟨value, ran⟩ := Option.isSome_iff_exists.mp runs
  exact mem_accepted.mpr ⟨by omega, by omega,
    Option.isSome_iff_exists.mpr ⟨value, Nat.Partrec.Code.evaln_mono le ran⟩⟩

theorem accepted_sound {program : Code} {bound : ℕ} {p : ℕ × ℕ} (member : p ∈ accepted program bound) :
    (program.eval (Encodable.encode p)).Dom := by
  obtain ⟨_, _, runs⟩ := mem_accepted.mp member
  obtain ⟨value, ran⟩ := Option.isSome_iff_exists.mp runs
  exact Part.dom_iff_mem.mpr ⟨value, Nat.Partrec.Code.evaln_sound ran⟩

theorem accepted_complete {program : Code} {p : ℕ × ℕ} (halts : (program.eval (Encodable.encode p)).Dom) :
    ∃ bound, p ∈ accepted program bound := by
  obtain ⟨value, ran⟩ := Part.dom_iff_mem.mp halts
  obtain ⟨steps, within⟩ := Nat.Partrec.Code.evaln_complete.mp ran
  refine ⟨max steps (max p.1 p.2 + 1), mem_accepted.mpr ⟨by omega, by omega, ?_⟩⟩
  exact Option.isSome_iff_exists.mpr ⟨value, Nat.Partrec.Code.evaln_mono (le_max_left _ _) within⟩

theorem accepts_computable (program : Code) :
    CodeComputable₂ fun (bound : ℕ) (p : ℕ × ℕ) => (program.evaln bound (Encodable.encode p)).isSome := by
  have prim : Primrec fun n : ℕ => (program.evaln n.unpair.1 n.unpair.2).isSome :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.const program)).pair
        (Primrec.snd.comp Primrec.unpair)))
  refine ⟨fun n => cond ((program.evaln n.unpair.1 n.unpair.2).isSome) 1 0,
    (Primrec.cond prim (Primrec.const 1) (Primrec.const 0)).to_comp, fun input => ?_⟩
  rcases input with ⟨bound, a, b⟩
  simp only [code_pair, code_nat, Nat.unpair_pair]
  rw [show Encodable.encode (a, b) = Nat.pair a b from rfl]
  cases (program.evaln bound (Nat.pair a b)).isSome <;> rfl

theorem accepted_computable (program : Code) : CodeComputable (accepted program) :=
  list_filter (test := fun bound p => (program.evaln bound (Encodable.encode p)).isSome)
    (list_flatMap (image := fun bound a => (List.range bound).map fun b => (a, b)) (list_range CodeComputable.id)
      (list_map (image := fun (x : ℕ × ℕ) (b : ℕ) => (x.2, b)) (list_range fst) (pair (snd.comp fst) snd)))
    (accepts_computable program)

variable {ι : Type} [Coded ι]

/-- The tuples a program accepts within a bound for an index, a relation and a request. -/
def tuplesAt (program : Code) (index : ι) (bound : ℕ) (name : String) (request : List Pattern) :
    List (List Pattern) :=
  ((accepted program bound).filter fun p =>
    decide (p.1 = code (index, name, request)) && decide (code (patterns.read p.2) = p.2)).map
      fun p => patterns.read p.2

/-- The environment of an index at a stage. -/
def stageEnv (program : Code) (index : ι) (bound : ℕ) : RelationEnv := ⟨tuplesAt program index bound⟩

theorem mem_tuplesAt {program : Code} {index : ι} {bound : ℕ} {name : String} {request tuple : List Pattern} :
    tuple ∈ tuplesAt program index bound name request ↔
      (code (index, name, request), code tuple) ∈ accepted program bound := by
  simp only [tuplesAt, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨member, same, canonical⟩, rfl⟩
    simp only at same canonical member ⊢
    rw [canonical, ← same]
    exact member
  · intro member
    exact ⟨_, ⟨member, rfl, by rw [patterns.read_code]⟩, patterns.read_code tuple⟩

/-- **A program enumerating the tuples of a family approximates every environment of the family.** -/
def enumerated (env : ι → RelationEnv) (program : Code)
    (graph : ∀ (q : ι × String × List Pattern) (tuple : List Pattern),
      (program.eval (Encodable.encode (code q, code tuple))).Dom ↔ tuple ∈ (env q.1).tuples q.2.1 q.2.2)
    (index : ι) : Approximation (env index) where
  stage := stageEnv program index
  sub n name request tuple member :=
    (graph (index, name, request) tuple).mp (accepted_sound (mem_tuplesAt.mp member))
  mono le name request tuple member := mem_tuplesAt.mpr (accepted_mono le (mem_tuplesAt.mp member))
  exhaust name request tuple member := by
    obtain ⟨bound, inside⟩ := accepted_complete ((graph (index, name, request) tuple).mpr member)
    exact ⟨bound, mem_tuplesAt.mpr inside⟩

/-- **The stages are computable on codes**, uniformly in the index and the bound. -/
theorem stages_computable (program : Code) :
    TuplesComputable fun x : ι × ℕ => stageEnv program x.1 x.2 :=
  (list_map (image := fun (_ : (ι × ℕ) × String × List Pattern) (p : ℕ × ℕ) => patterns.read p.2)
    (list_filter (test := fun (input : (ι × ℕ) × String × List Pattern) (p : ℕ × ℕ) =>
        decide (p.1 = code (input.1.1, input.2.1, input.2.2)) && decide (code (patterns.read p.2) = p.2))
      ((accepted_computable program).comp (snd.comp fst))
      (and (nat_eq (fst.comp snd) (code'.comp (pair (fst.comp (fst.comp fst)) (snd.comp fst))))
        (nat_eq (code'.comp (patterns.computable.comp (snd.comp snd))) (snd.comp snd))))
    (patterns.computable.comp (snd.comp snd))).of_eq fun _ => rfl

#print axioms checkStep_mono
#print axioms checkStep_exhaust
#print axioms enumerated
#print axioms stages_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
