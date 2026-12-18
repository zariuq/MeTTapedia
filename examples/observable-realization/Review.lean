import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicyCheck

/-!
Run one open native identity elimination with a typed proof-relevant
result and an independent article check. Split the computation just
before deciding how to obtain the second result. The programs below
are pure simulations; comparison of alternatives does not clone a
real external service.
-/

open CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId Presentation CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Mettapedia.Languages.MeTTa.PrimeComparisons
open DependentMotiveDemand (openMotive)
open ReviewImplementation (World authority)
open ScopedMotiveReview
open LateMotiveStrategy (checkpoint move)
open ReviewPolicyCheck
open Mettapedia.Machines.BranchLocalNeed

def path := openMotive.reflSection
def pending := checkpoint openMotive good bad path authority

def label : Policy → String
  | .cache => "cache"
  | .revisit => "revisit"
  | .renew => "renew"

def approvals (w : World) := (valid w good,valid w bad)
def modes : List Policy := [.cache,.revisit,.renew]

def checked (w : World) := modes.map fun wanted =>
  label (ReviewPolicyCheck.select openMotive good bad path authority w wanted (some (viaMethod openMotive)))

def proposed (w : World) := verify openMotive good bad path authority w .renew
  (transport path (some (delayed openMotive)))

#eval pending.map fun s => (NeedReference.isHalted s, (ScopedActionTrace.history s.world).length)
#eval [authority,revised].map approvals
#eval [authority,revised].map checked
#eval (verify openMotive good bad (𝟙 _) authority revised .renew (some (delayed openMotive)),
  proposed revised,proposed authority)

def verdict {m} : Tower.Tm m → Option Bool
  | .pair _ (.pair value (.refl _)) =>
    if value = decision true then some true
    else if value = decision false then some false
    else none
  | _ => none

def row {m} (s : State m) : Option (Bool × Bool) := do
  let some ⟨.pair x y,_⟩ := ScopedActionTrace.inspect s | none
  return (← verdict x,← verdict y)

def experiment (w : World) (p : Policy) := do
  let ss ← move p openMotive good bad w pending
  let rows ← ss.mapM row
  return (label p,ss.all NeedReference.isHalted,rows,(EffectOccurrences.visible watch ss).card)

#eval modes.map (experiment authority)
#eval modes.map (experiment revised)

#guard checked authority == ["cache","revisit","revisit"]
#guard checked revised == ["revisit","revisit","renew"]
#guard experiment revised .cache == some ("cache",true,[(true,true),(false,false)],2)
#guard experiment revised .revisit == some ("revisit",true,[(true,false),(false,false)],4)
#guard experiment revised .renew == some ("renew",true,
  [(true,false),(true,false),(false,false),(false,false)],6)
#guard proposed revised && !proposed authority

#check ReviewPolicyCheck.exact_iff
#check LateMotiveStrategy.late
#check MotiveReviewObservers.loss_on_restore
