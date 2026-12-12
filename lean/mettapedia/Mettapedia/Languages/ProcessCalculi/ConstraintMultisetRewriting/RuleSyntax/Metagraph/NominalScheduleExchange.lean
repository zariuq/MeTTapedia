module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveTraceAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixSwapCertificate

/-! # Prefix-certified reordering of actual guarded first-order firings
An event identifier denotes the selected firing, not just its rule name.
Swapping steps is licensed against the state reached by its prefix. The
endpoint observer forgets equation insertion order, not multiplicities,
the identity of live occurrences, or their labels. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleExchange
open Mettapedia.Logic.LP
open FiniteOpeningObservation (World Event FO)
open NominalFiringRuns (Same EnabledRun finish)
open OneFrame (frames Terms)
variable {σ : LPSignature} {I O : Type} [DecidableEq O] {P : Program (Terms (Term σ))}
local notation "X" => frames (FO σ)

def observation (s : FiniteOpeningObservation.World σ O) : Multiset (Term σ × Term σ) × Finset O × (O → Option (Term σ)) :=
  ((s.knowledge : Multiset (Term σ × Term σ)),s.present,fun o => if o ∈ s.present then some (s.label o) else none)

theorem observation_iff (s t : FiniteOpeningObservation.World σ O) :
    observation s = observation t ↔ Same s t := by
  simp only [observation,Prod.mk.injEq,Multiset.coe_eq_coe]
  constructor
  · rintro ⟨words,live,values⟩
    exact ⟨words,live,fun o hs => by simpa [hs,show o ∈ t.present from live ▸ hs] using congrFun values o⟩
  · intro h
    refine ⟨h.knowledge,h.present,funext (fun o => ?_)⟩
    by_cases hs : o ∈ s.present
    · simp [hs,show o ∈ t.present from h.present ▸ hs,h.label o hs]
    · simp [hs,show o ∉ t.present from h.present ▸ hs]

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
/-- Executable comparison of exactly the finite endpoint observation,
without comparing labels of dead occurrences or the whole label function. -/
def agrees (s t : FiniteOpeningObservation.World σ O) :=
  decide (s.knowledge.Perm t.knowledge) && decide (s.present = t.present) &&
    decide (∀ i ∈ s.present, s.label i = t.label i)

theorem agrees_exact (s t : FiniteOpeningObservation.World σ O) :
    agrees s t = true ↔ Same s t := by
  simp only [agrees,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨fun ⟨⟨k,p⟩,l⟩ => ⟨k,p,l⟩,fun h => ⟨⟨h.knowledge,h.present⟩,h.label⟩⟩

variable (events : I → Event σ O P)

def fire (s : FiniteOpeningObservation.World σ O) (i : I) :=
  if FreshExchangeAdmission.ready s (events i).firing then some (GuardedNameExchange.after_ s (events i)) else none

def checkPair (s : FiniteOpeningObservation.World σ O) (i j : I) := FreshExchangeAdmission.check s (events i) (events j)

def test (s : FiniteOpeningObservation.World σ O) := PrefixExchange.atPrefix (fire events) (checkPair events) s

abbrev word (ids : List I) := ids.map (fun i => (events i).firing)

variable [Nontrivial (Term σ)]

theorem execution (s t : FiniteOpeningObservation.World σ O) (ids : List I) :
    JointRound.run (fire events) s ids = some t ↔ EnabledRun s (word events ids) ∧ finish s (word events ids) = t := by
  induction ids generalizing s with
  | nil => simp [JointRound.run,word,EnabledRun,finish]
  | cons i ids ih =>
    cases admitted : FreshExchangeAdmission.ready s (events i).firing
    · have denial : ¬(events i).firing.Admits X s := by simp [← FreshExchangeAdmission.ready_exact,admitted]
      simp [JointRound.run,fire,admitted,word,EnabledRun,denial]
    · have yes := (FreshExchangeAdmission.ready_exact ..).mp admitted
      simpa only [JointRound.run,fire,admitted,ite_true,Option.bind_some,word,List.map_cons,EnabledRun,finish,yes,true_and]
        using ih (GuardedNameExchange.after_ s (events i))

/-- No additional state-region assumption is needed: the swap checker itself tests both admissions. -/
theorem licence : PrefixExchange.LocalLicence (checkPair events) (fire events) (observation (σ:=σ) (O:=O)) (fun _ => True) where
  closed := fun _ _ => True.intro
  predicts := by
    intro s t _ _ eq i
    have same := (observation_iff s t).mp eq
    have iff_ := Scope.admits_iff_of_congruent same.congruent (events i).firing
    by_cases go : (events i).firing.Admits X s
    · have hs := (FreshExchangeAdmission.ready_exact ..).mpr go
      have ht := (FreshExchangeAdmission.ready_exact ..).mpr (iff_.mp go)
      simpa [fire,hs,ht] using (observation_iff ..).mpr (NominalFiringRuns.advance _ same go)
    · have hs : FreshExchangeAdmission.ready s (events i).firing = false := Bool.eq_false_iff.mpr (fun h => go ((FreshExchangeAdmission.ready_exact ..).mp h))
      have ht : FreshExchangeAdmission.ready t (events i).firing = false := Bool.eq_false_iff.mpr (fun h => go (iff_.mpr ((FreshExchangeAdmission.ready_exact ..).mp h)))
      simp [fire,hs,ht]
  swap := by
    intro s _ i j yes
    have ⟨lr,rl,same⟩ := GuardedNameExchange.square ((FreshExchangeAdmission.check_exact ..).mp yes)
    exact ⟨_,_,(execution events s _ [i,j]).mpr ⟨lr,rfl⟩,(execution events s _ [j,i]).mpr ⟨rl,rfl⟩,
      (observation_iff ..).mpr same⟩

theorem reached {s : FiniteOpeningObservation.World σ O} {l r : List I} (path : PrefixExchange.Reach (test events s) l r)
    (start : EnabledRun s (word events l)) :
    EnabledRun s (word events r) ∧ Same (finish s (word events l)) (finish s (word events r)) := by
  have eq := PrefixExchange.class_preserves (licence events) True.intro path
  rw [(execution events s _ l).mpr ⟨start,rfl⟩] at eq
  cases rt : JointRound.run (fire events) s r with
  | none => simp [rt] at eq
  | some t =>
    obtain ⟨legal,rfl⟩ := (execution events s t r).mp rt
    exact ⟨legal,(observation_iff ..).mp (Option.some.inj (by simpa only [rt,Option.map_some] using eq))⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleExchange

