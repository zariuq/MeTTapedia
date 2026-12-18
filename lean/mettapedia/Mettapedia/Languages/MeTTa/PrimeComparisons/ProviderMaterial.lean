module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderExperiments
public import Mettapedia.Logic.HOL.Embedding.ZFSetIdentityTransport
public import Mettapedia.GSLT.Scope.AdaptiveReuse

/-!
# A material set of correlations for an open provider

A row records which second provider can accompany the first. The
relation is computed from the machine. Its proposed specification is
diagonal or full according to how many independent choices were made.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderMaterial
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Presentation PolarizedNeed PolarizedNeedMachine
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open ProviderDeclaration
open ProviderSemantics ProviderExperiments
open Mettapedia.Logic.HOL.Embedding ZFSetDependentProducts
open ZFSetGraphReadout Mettapedia.Computability.ContextualExperiments

def calls (h : List Event) : List Bool :=
  h.filterMap fun e => match e with
    | .called i => some i
    | .selecting => none

def pairs (p : Policy) (c : Candidate) :=
  (report p c).map (fun row => calls row.2)

theorem pairs_iff (p : Policy) (c : Candidate) (i j : Bool) :
    [i,j] ∈ pairs p c ↔ i = j ∨ p = .name ∨ p = .delayed := by
  unfold pairs
  rw [report_exact, List.map_map]
  change [i,j] ∈ (histories p).map calls ↔ _
  cases p <;> cases i <;> cases j <;> decide +kernel

abbrev carrier := Controls.two.{0}

def code : Bool → ZFSet.{0}
  | false => ∅
  | true => ZFSet.powerset ∅

theorem member : ∀ i, code i ∈ carrier
  | false => Controls.empty_mem_two
  | true => Controls.power_empty_mem_two

theorem injective : Function.Injective code := by
  have ne : code true ≠ code false := by
    have mem : (∅ : ZFSet.{0}) ∈ code true := by simp [code]
    intro h
    rw [h] at mem
    simp [code] at mem
  rintro (_|_) (_|_) h
  · rfl
  · exact (ne h.symm).elim
  · exact (ne h).elim
  · rfl

def observed (p : Policy) (c : Candidate) (x y : ZFSet.{0}) :=
  ∃ i j, code i = x ∧ code j = y ∧ [i,j] ∈ pairs p c

def meaning (p : Policy) (c : Candidate) :=
  relation carrier carrier (observed p c)

theorem formed (p : Policy) (c : Candidate) :
    meaning p c ∈ piSet carrier (fun _ => ZFSet.powerset carrier) :=
  ZFSetGraphReadout.typed ..

theorem reads (p : Policy) (c : Candidate) (i j : Bool) :
    code j ∈ (graphValue (b := fun _ => ZFSet.powerset carrier)
      ⟨_, formed p c⟩ ⟨code i, member i⟩).1 ↔ i = j ∨ p = .name ∨ p = .delayed := by
  unfold meaning
  rw [application, ZFSet.mem_sep, and_iff_right (member j), ← pairs_iff p c]
  constructor
  · rintro ⟨u, v, hu, hv, pair⟩
    rwa [← injective hu, ← injective hv]
  · exact fun h => ⟨i, j, rfl, rfl, h⟩

theorem material_iff (p q : Policy) (c d : Candidate) :
    meaning p c = meaning q d ↔ histories p = histories q := by
  constructor
  · intro eq
    have test := reads p c false true
    have same : (⟨meaning p c, formed p c⟩ :
        Elements (piSet carrier (fun _ => ZFSet.powerset carrier))) =
        ⟨meaning q d, formed q d⟩ := Subtype.ext eq
    rw [same, reads] at test
    cases p <;> cases q <;> simp [histories] at test ⊢
  · intro same
    have eq : pairs p c = pairs q d := by
      unfold pairs
      rw [report_exact, report_exact, List.map_map, List.map_map, same]
      rfl
    unfold meaning observed
    rw [eq]

/-- At fixed input, the graph and current authority number suffice even
for adaptive clients. The graph alone is not the answer to a request. -/
theorem full_abstraction (p q : Policy) (n m : Nat) (c : Candidate) :
    kernel protocol versionTests _ (instanceAt p n) (instanceAt q m) ↔
      meaning p c = meaning q c ∧ n = m := by
  rw [protocol_exact, material_iff]

theorem work_obstruction (c : Candidate) :
    meaning .eager c = meaning .need c ∧ clock .eager c ≠ clock .need c := by
  rw [material_iff, ne_eq, clock_iff]
  exact ⟨rfl, by decide⟩

/-- A witness exists, but extracting even its first coordinate
equivariantly from the relation is impossible. The ordered word has
extra structure; e.g., its first position breaks the symmetry. -/
theorem symmetric (p : Policy) (c : Candidate) :
    let possible := fun i j => [i,j] ∈ pairs p c
    (∃ i j, possible i j) ∧
    (fun i j => possible (!i) (!j)) = possible ∧
    ¬ ∃ choose : (Bool → Bool → Prop) → Bool,
      choose (fun i j => possible (!i) (!j)) = !(choose possible) := by
  intro possible
  have inv : (fun i j => possible (!i) (!j)) = possible := by
    funext i j
    simp [possible, pairs_iff]
  refine ⟨⟨true, true, (pairs_iff ..).mpr (.inl rfl)⟩, inv, ?_⟩
  rintro ⟨f, h⟩
  rw [inv] at h
  cases e : f possible <;> simp [e] at h

open ZFSetIdentityTransport _root_.CategoryTheory

/-- On the very set of provider names, a permutation is a valid path
while merging the providers is merely a function. -/
theorem provider_paths :
    let a : Elements carrier := ⟨_, member false⟩
    let b : Elements carrier := ⟨_, member true⟩
    path (exchange a b) ≠ path (𝟙 (point carrier)) ∧
    ¬ Nonempty (Mettapedia.TypeTheory.GroupoidIdentityElimination.RawBasedElimination
      (point carrier)) ∧
    ¬ ∃ w : point carrier ⟶ point carrier,
      path w = encodeFunction (b := fun _ => carrier) (fun _ => a) := by
  intro a b
  have ne : a ≠ b := fun eq => Bool.false_ne_true (injective (congrArg Subtype.val eq))
  have witness := different_routes a b ne
  exact ⟨witness.2.1, witness.2.2, constant_not_path a b ne⟩

section Payoffs

variable {R : Type} [Semiring R]

/-- Price the occurrences from a suspended receipt, rather than a
separate denotational list of draws. -/
noncomputable def price (p : Policy) (k : ProviderReplay.Key)
    (v : ProviderReplay.Key → ProviderReplay.Reading)
    (w : Bool → R) (pay : Bool → Bool → R) :=
  (((ProviderReplay.saved p k v).witness.map Prod.snd).map
    (TransformSharing.charge w pay)).sum

theorem price_as_total (p : Policy) (k : ProviderReplay.Key)
    (v : ProviderReplay.Key → ProviderReplay.Reading)
    (w : Bool → R) (pay : Bool → Bool → R) :
    price p k v w pay =
      TransformSharing.total w pay
        (if p = .need ∨ p = .eager then TransformSharing.outside else TransformSharing.inside) := by
  unfold price TransformSharing.total TransformSharing.eventWord
  rw [(ProviderReplay.resumption ..).1, attest_exact, List.map_map]
  cases p <;> simp [TransformSharing.opened_observations.1, TransformSharing.opened_observations.2,
    shared_provider_correlates, fresh_provider_selects_independently, histories]

theorem price_agreement (k : ProviderReplay.Key)
    (v : ProviderReplay.Key → ProviderReplay.Reading) (w : Bool → R) :
    (∀ pay, price .need k v w pay = price .name k v w pay) ↔
      (∀ i, w i * w i = w i) ∧ (∀ i j, i ≠ j → w i * w j = 0) := by
  simp only [price_as_total]
  exact TransformSharing.all_rewards_iff w

open Mettapedia.GSLT.Scope

/-- Under central weights the actual suspended workload with arbitrary
payoffs already separates every valuation distinguishable by any
well-founded adaptive client of these providers. -/
theorem complete_payoff_test (k : ProviderReplay.Key)
    (v : ProviderReplay.Key → ProviderReplay.Reading) (w : Bool → R)
    (central : ∀ i r, w i * r = r * w i) :
    (∀ pay, price .need k v w pay = price .name k v w pay) ↔
    (∀ p, AdaptiveReuse.need {false,true} w p = AdaptiveReuse.name {false,true} w p) := by
  rw [price_agreement, AdaptiveReuse.central_iff _ _ (fun i _ => central i),
    WeightedReadout.reuse_iff]
  have both : ∀ i : Bool, i ∈ ({false,true} : Finset Bool) := by decide
  simp only [both, true_implies]

/-- A terminal-payoff test on the retained workload decides whether
a cold valuation is a sufficient compositional summary. -/
theorem scalar_test (k : ProviderReplay.Key)
    (v : ProviderReplay.Key → ProviderReplay.Reading) (w : Bool → R)
    (central : ∀ i r, w i * r = r * w i) :
    (∀ pay, price .need k v w pay = price .name k v w pay) ↔
      (∀ p q, AdaptiveReuse.need {false,true} w p = AdaptiveReuse.need {false,true} w q →
        AdaptiveReuse.profile {false,true} w p = AdaptiveReuse.profile {false,true} w q) := by
  rw [complete_payoff_test k v w central, AdaptiveReuse.scalar_iff]

end Payoffs

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderMaterial
