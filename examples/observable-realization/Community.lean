import Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedPriceSearch
import Mettapedia.CognitiveArchitecture.CollectiveAgency.VisitCoalition
import Mettapedia.CognitiveArchitecture.CollectiveAgency.IndependentReadings

/-!
Run three independent examples. No actual person is being polled.
The price experiment observes a declared simulation with fixed permissions.
-/

open Mettapedia.CognitiveArchitecture.CollectiveAgency
open Mettapedia.UniversalAI.MultiAgent

namespace Community

open Mettapedia.Ethics.ReciprocalVisitChoice VisitCoalition

def canVisit (members : List Member) (n : ℕ) := (team members).solvable n initial

#eval (canVisit [.ari,.bea,.localGuide] 1, canVisit [.ari,.bea,.localGuide] 2,
       canVisit [.ari,.bea,.coordinator] 2, canVisit [.ari,.localGuide,.coordinator] 2)

open IndependentReadings IndependentReadings.Controls

#eval (decideSignal left allNodes readings 1,decideSignal right allNodes readings 1,
  decideSignal left [2,0,1,2,1,4,0] readings 1)

open ContextualHelping AuthorizedPriceSearch PairedPriceSearch

def explain (access : Access) (p : Preference Bool Bool ℚ) (n : ℕ) :=
  match perform access (ask (threshold ContextualHelping.Controls.sample p)) n with
  | none => ("not permitted",0)
  | some report => (if report.found then "positive certificate" else "unresolved", report.count)

#eval explain expired PairedPriceSearch.Controls.small 6
#eval (List.range 7).map (fun n => (n,explain ready PairedPriceSearch.Controls.small n))
#eval explain ready PairedPriceSearch.Controls.waiting 6

#guard explain expired PairedPriceSearch.Controls.small 6 = ("not permitted",0)
#guard explain ready PairedPriceSearch.Controls.small 6 = ("positive certificate",52)
#guard explain ready PairedPriceSearch.Controls.waiting 6 = ("unresolved",52)

end Community
