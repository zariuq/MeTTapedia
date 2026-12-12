module

public import Mettapedia.CognitiveArchitecture.ActiveInferenceChoice

/-! # Revising a sensor model by replaying calibration trials

A trial records a known calibration input and the actual sensor reading.
The finite hypothesis library specifies a stationary response law per input.
For a fixed hypothesis, a reading's conditional law given the past and
the current intervention depends only on that intervention. The sequential
likelihood multiplies those response probabilities. An experimenter may choose
the next input from earlier readings. Replaying a prior ledger on a
new library conditions the new prior on the whole ledger.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.SensorModelRepair
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BayesianInference
open ActiveInferenceChoice
variable {H I O : Type*} [Fintype H] [Fintype O]

abbrev Library (H I O : Type*) [Fintype O] := H → I → Prob O

def likelihood (models : Library H I O) (log : List (I × O)) (h : H) : ℝ :=
  (log.map (fun io => (models h io.1).1 io.2)).prod

private theorem positive_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a*b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h => ⟨lt_of_le_of_ne ha (fun e => by rw [← e,zero_mul] at h; exact (lt_irrefl _ h)),
    lt_of_le_of_ne hb (fun e => by rw [← e,mul_zero] at h; exact (lt_irrefl _ h))⟩,
    fun ⟨x,y⟩ => mul_pos x y⟩

omit [Fintype H] in
theorem likelihood_nonneg (models : Library H I O) (log : List (I × O)) (h : H) :
    0 ≤ likelihood models log h := by
  induction log with
  | nil => exact zero_le_one
  | cons io rest ih => exact mul_nonneg ((models h io.1).2.1 io.2) ih

omit [Fintype H] in
theorem likelihood_pos_iff (models : Library H I O) (log : List (I × O)) (h : H) :
    0 < likelihood models log h ↔ ∀ io ∈ log, 0 < (models h io.1).1 io.2 := by
  induction log with
  | nil => simp [likelihood]
  | cons io rest ih =>
    change 0 < (models h io.1).1 io.2 * likelihood models rest h ↔ _
    rw [positive_product ((models h io.1).2.1 io.2) (likelihood_nonneg ..),ih,List.forall_mem_cons]

noncomputable def replay (models : Library H I O) (prior : Prob H) (log : List (I × O)) : Option (Prob H) :=
  if possible : 0 < evidence prior (likelihood models log) then
    some (posterior prior _ (likelihood_nonneg models log) possible)
  else none

theorem replay_possible_iff (models : Library H I O) (prior : Prob H) (log : List (I × O)) :
    (∃ next, replay models prior log = some next) ↔
      ∃ h, 0 < prior.1 h ∧ ∀ io ∈ log, 0 < (models h io.1).1 io.2 := by
  have pos : 0 < evidence prior (likelihood models log) ↔
      ∃ h, 0 < prior.1 h ∧ 0 < likelihood models log h := by
    unfold evidence
    rw [Finset.sum_pos_iff_of_nonneg (fun h _ => mul_nonneg (prior.2.1 h) (likelihood_nonneg ..))]
    simp only [Finset.mem_univ,true_and]
    exact exists_congr fun h => positive_product (prior.2.1 h) (likelihood_nonneg ..)
  simp only [← likelihood_pos_iff, ← pos]
  unfold replay
  split <;> simp_all

theorem posterior_support {models : Library H I O} {prior next : Prob H} {log}
    (rebuilt : replay models prior log = some next) (h : H) :
    0 < next.1 h ↔ 0 < prior.1 h ∧ ∀ io ∈ log, 0 < (models h io.1).1 io.2 := by
  unfold replay at rebuilt
  split at rebuilt
  next possible =>
    cases rebuilt
    rw [posterior_pos_iff,likelihood_pos_iff]
  next => contradiction

theorem posterior_odds {models : Library H I O} {prior next : Prob H} {log}
    (rebuilt : replay models prior log = some next) (h k : H) (den : 0 < next.1 k) :
    next.1 h / next.1 k = (prior.1 h * likelihood models log h) / (prior.1 k * likelihood models log k) := by
  unfold replay at rebuilt
  split at rebuilt
  next possible =>
    cases rebuilt
    simp only [posterior_apply] at den ⊢
    field_simp [ne_of_gt possible]
  next => contradiction

/-- The order of already recorded intervention/reading pairs has no further
likelihood contribution in the stationary, conditionally independent model. -/
theorem replay_perm (models : Library H I O) (prior : Prob H) {a b : List (I × O)} (same : a.Perm b) :
    replay models prior a = replay models prior b := by
  have eq : likelihood models a = likelihood models b := funext fun _ => (same.map _).prod_eq
  unfold replay
  simp only [eq]

/-- If all trials tried so far have the same likelihood under two supported
hypotheses, the data leave their relative odds exactly as they were. -/
theorem indistinguishable_odds {models : Library H I O} {prior post : Prob H} {log}
    (rebuilt : replay models prior log = some post) (h k : H) (supported : 0 < post.1 k)
    (same : ∀ io ∈ log, (models h io.1).1 io.2 = (models k io.1).1 io.2) :
    post.1 h / post.1 k = prior.1 h / prior.1 k := by
  have eq : likelihood models log h = likelihood models log k :=
    congrArg List.prod (List.map_congr_left same)
  obtain ⟨priorPos,trials⟩ := (posterior_support rebuilt k).mp supported
  have positive := (likelihood_pos_iff models log k).mpr trials
  rw [posterior_odds rebuilt h k supported,eq]
  field_simp [priorPos.ne',positive.ne']

theorem replay_nil (models : Library H I O) (prior : Prob H) : replay models prior [] = some prior := by
  have eq : likelihood models [] = fun _ => 1 := rfl
  have mass : evidence prior (likelihood models []) = 1 := by rw [eq,evidence_one]
  have pos : 0 < evidence prior (likelihood models []) := mass.symm ▸ zero_lt_one
  simp only [replay,dite_eq_left pos,Option.some.injEq]
  apply Subtype.ext
  funext h
  rw [posterior_apply,mass,eq,mul_one,div_one]

theorem replay_append_one (models : Library H I O) (prior : Prob H) (log : List (I × O)) (i : I) (o : O) :
    replay models prior (log ++ [(i,o)]) =
      (replay models prior log).bind (fun old => observe old (fun h => models h i) o) := by
  let l := likelihood models log
  let f := fun h => (models h i).1 o
  have tool : likelihood models (log ++ [(i,o)]) = fun h => l h * f h := by
    funext h; simp [likelihood,l,f]
  have nn := likelihood_nonneg models log
  have fn (h) : 0 ≤ f h := (models h i).2.1 o
  by_cases ok : 0 < evidence prior l
  · let old := posterior prior l nn ok
    have oldOk : replay models prior log = some old := by simp only [replay,← show l = likelihood models log from rfl,dite_eq_left ok]; rfl
    rw [oldOk, Option.bind_some]
    have odds : evidence old f = evidence prior (fun h => l h * f h) / evidence prior l := evidence_posterior ..
    by_cases nextOk : 0 < evidence old f
    · have positive := (div_pos_iff_of_pos_right ok).mp (odds ▸ nextOk)
      have right : observe old (fun h => models h i) o = some (posterior old f fn nextOk) := dite_eq_left nextOk
      rw [right]
      unfold replay
      simp only [tool,dite_eq_left positive,Option.some.injEq]
      exact (posterior_posterior prior l f nn fn ok nextOk).symm
    · have stopped : ¬0 < evidence prior (fun h => l h * f h) := fun h =>
        nextOk (odds.symm ▸ div_pos h ok)
      have right : observe old (fun h => models h i) o = none := dite_eq_right nextOk
      rw [right]
      unfold replay
      simp only [tool,dite_eq_right stopped]
  · have no : replay models prior log = none := by
      unfold replay; exact dite_eq_right ok
    rw [no,Option.bind_none]
    cases result : replay models prior (log ++ [(i,o)]) with
    | none => rfl
    | some next =>
      obtain ⟨h,priorPos,all⟩ := (replay_possible_iff ..).mp ⟨next,result⟩
      obtain ⟨_,revived⟩ := (replay_possible_iff models prior log).mpr
        ⟨h,priorPos,fun io mem => all io (List.mem_append_left _ mem)⟩
      rw [no] at revived
      contradiction

end Mettapedia.CognitiveArchitecture.SensorModelRepair
