module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedHelp
public import Mettapedia.CognitiveArchitecture.CollectiveAgency.TeamInformation
public import Mettapedia.UniversalAI.MultiAgent.ContextualHelping

/-!
# Who can distinguish a direct benefit term?

The observer and the helper are different roles. An observer knows only
its assigned comparisons, masked by the recipient-facing authorization
condition. An unpermitted record is independent of the preference being
studied and contributes no contrast. The observation here is an entire
response curve at nonnegative prices, not a finite list of actions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.CooperativeExperiments

open Mettapedia.Cybernetics Mettapedia.UniversalAI.MultiAgent
open TeamInformation ContextualHelping

variable {C P X I R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (study : Study C P X R) (permitted : X → Prop)
  (assigned : I → X → Prop) (team : Set I)

def offered := {x | permitted x ∧ ∃ i ∈ team, assigned i x}

def report (i : I) : Observer (Preference C P R) (Set (X × R)) where
  observe p := {c | assigned i c.1 ∧ permitted c.1 ∧
    0 ≤ c.2 ∧ c.2 ≤ threshold study p c.1}

def learns := possible (pool (report study permitted assigned) team)
  (fun p a => a = (0 < p.recipient))

omit [IsStrictOrderedRing R] in
theorem record_iff (p q : Preference C P R) :
    (pool (report study permitted assigned) team).observe p =
      (pool (report study permitted assigned) team).observe q ↔
    same study (offered permitted assigned team) p q := by
  rw [pooled_eq]
  constructor
  · intro eq x hx price le
    obtain ⟨ok,i,mem,here⟩ := hx
    have e := Set.ext_iff.mp (eq i mem) (x,price)
    simpa [report,here,ok,le] using e
  intro know i mem
  ext ⟨x,price⟩
  exact and_congr_right (fun here => and_congr_right
    (fun ok => and_congr_right (fun le => know x ⟨ok,i,mem,here⟩ price le)))

omit [IsStrictOrderedRing R] in
theorem learns_iff :
    learns study permitted assigned team ↔
      separated study (offered permitted assigned team) := by
  rw [learns,single_answer]
  constructor
  · intro detect p q obs
    have eq := (record_iff study permitted assigned team p q).mpr obs
    by_contra diff
    obtain ⟨i,mem,ne⟩ := detect p q (fun e => diff (iff_of_eq e))
    exact ne ((pooled_eq ..).mp eq i mem)
  intro exactSign p q diff
  by_contra! silent
  have cmp := (record_iff study permitted assigned team p q).mp
    ((pooled_eq ..).mpr fun i mem => Classical.byContradiction (silent i mem))
  exact diff (propext (exactSign p q cmp))

theorem coalition_iff :
    learns study permitted assigned team ↔
      ∃ (i : C ⊕ P) (loop : Path study (offered permitted assigned team) i i),
        signed study (offered permitted assigned team) study.benefit loop ≠ 0 :=
  (learns_iff ..).trans (loop_iff ..)

namespace TwoSettings

open Mettapedia.Ethics.RecipientCenteredCare.Controls
open AuthorizedHelp AuthorizedHelp.Example ContextualHelping.Crossed
open ContextualHelping.Controls (sample amount positive)

inductive Receipt where
  | valid
  | imposed
  | helperOnly
  | old
  deriving DecidableEq

def terms (x : Cell) : HelpingPreferences.Offer ℚ :=
  ⟨amount x,if x.2 then 1 else 0,positive _,by split <;> norm_num⟩

def proposal (r : Receipt) (x : Cell) : Request :=
  match r with
  | .valid => approved (terms x)
  | .imposed => imposed (terms x)
  | .helperOnly => forged (terms x)
  | .old => stale (terms x)

def licensed (history : Cell → Receipt) (x : Cell) :=
  allowed interface (proposal (history x) x)

theorem terms_retained (r : Receipt) (x : Cell) :
    (proposal r x).terms.benefit = sample.benefit x ∧
    (proposal r x).terms.repayment = (if sample.privateReturn x then 1 else 0) := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem license_iff (history : Cell → Receipt) (x : Cell) :
    licensed history x ↔ history x = .valid := by
  unfold licensed
  cases history x with
  | valid => exact iff_of_true (permission _) rfl
  | imposed => exact iff_of_false same_endpoint_without_participation_fails.2 (by decide)
  | helperOnly => exact iff_of_false helper_signature_cannot_replace_recipient_decision (by decide)
  | old => exact iff_of_false (fun h => stale_position_blocks_participation h.1) (by decide)

def atSite (i : Bool) (x : Cell) := i = x.1

theorem exact_team (history : Cell → Receipt) (team : Set Bool) :
    learns sample (licensed history) atSite team ↔
      team = Set.univ ∧ ∀ x, history x = .valid := by
  rw [learns_iff,ContextualHelping.Controls.complete_iff]
  constructor
  · intro all
    have entry (x : Cell) : x ∈ offered (licensed history) atSite team := by simp [all]
    refine ⟨Set.eq_univ_of_forall (fun i => ?_),fun x => (license_iff ..).mp (entry x).1⟩
    obtain ⟨j,mem,here⟩ := (entry (i,false)).2
    exact (show j = i from here) ▸ mem
  rintro ⟨rfl,all⟩
  exact Set.eq_univ_of_forall fun x =>
    ⟨(license_iff ..).mpr (all x),x.1,Set.mem_univ _,rfl⟩

theorem approved_team :
    learns sample (licensed (fun _ => .valid)) atSite Set.univ :=
  (exact_team ..).mpr ⟨rfl,fun _ => rfl⟩

theorem single_failure {r : Receipt} (bad : r ≠ .valid) (x : Cell) (observers : Set Bool) :
    ¬ learns sample (licensed (fun y => if y = x then r else .valid)) atSite observers :=
  fun ok => bad (by simpa using ((exact_team ..).mp ok).2 x)

end TwoSettings

end Mettapedia.CognitiveArchitecture.CollectiveAgency.CooperativeExperiments
