module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.CooperativeExperiments
public import Mettapedia.UniversalAI.MultiAgent.PairedPriceSearch

/-!
# An authorized finite inquiry with a one-sided conclusion

The calls below are read-only queries of a fixed simulation. Both
sites must authorize access to the four cells for the duration of a
stage. This assumption does not grant permission to intervene, replay
a real decision or retrieve a later version of the same record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedPriceSearch

open Mettapedia.UniversalAI.MultiAgent ContextualHelping Crossed
open ContextualHelping.Controls (sample)
open CooperativeExperiments TwoSettings PairedPriceSearch

structure Access where
  roster : List Bool
  history : Cell → Receipt

def eligible (a : Access) (x : Cell) :=
  x.1 ∈ a.roster ∧ licensed a.history x

def cleared (a : Access) : Bool :=
  cells.all fun x => decide (x.1 ∈ a.roster ∧ a.history x = .valid)

theorem covered (x : Cell) : x ∈ cells := by
  rcases x with ⟨_|_,_|_⟩ <;> decide

theorem cleared_iff (a : Access) : cleared a = true ↔ ∀ x, eligible a x := by
  simp only [cleared,List.all_eq_true,decide_eq_true_iff,eligible,license_iff]
  exact ⟨fun h x => h x (covered x), fun h x _ => h x⟩

theorem informative (a : Access) :
    cleared a = true ↔ learns sample (licensed a.history) atSite {i | i ∈ a.roster} := by
  rw [cleared_iff,exact_team]
  constructor
  · intro ok
    exact ⟨Set.eq_univ_of_forall (fun i => (ok (i,false)).1),
      fun x => (license_iff ..).mp (ok x).2⟩
  rintro ⟨all,valid⟩ x
  have hx : x.1 ∈ {i | i ∈ a.roster} := by rw [all]; exact Set.mem_univ _
  exact ⟨hx,(license_iff ..).mpr (valid x)⟩

/-- No record means the protocol was not enabled. Within a record,
    failure to find a certificate means unresolved, never refuted. -/
def perform (a : Access) (poll : Poll) (n : ℕ) : Option Record :=
  if cleared a then some (stage poll n) else none

def status (a : Access) (poll : Poll) (n : ℕ) :=
  (perform a poll n).map Record.found

theorem withheld (a : Access) (poll : Poll) (n : ℕ) :
    status a poll n = none ↔ ∃ x, ¬ eligible a x := by
  rw [← not_forall,← cleared_iff]
  unfold status perform
  cases cleared a <;> simp

theorem lawful {a : Access} {poll : Poll} {n : ℕ} {r : Record}
    (admitted : perform a poll n = some r) :
    r.count = 4 * (n+n+1) ∧ ∀ x, eligible a x ∧
      ∀ q ∈ r.observations x, 0 ≤ q.1 ∧ poll x q.1 = q.2 := by
  unfold perform at admitted
  split at admitted
  · rename_i ok
    cases admitted
    exact ⟨cost_exact ..,fun x => ⟨(cleared_iff _).mp ok x,issued_prices _ (by positivity) _ x⟩⟩
  contradiction

theorem positive_iff (a : Access) (p : Preference Bool Bool ℚ) :
    (∃ n, status a (ask (threshold sample p)) n = some true) ↔
      (∀ x, eligible a x) ∧ 0 < p.recipient := by
  rw [← eventually_found,← cleared_iff]
  cases e : cleared a <;> simp [status,perform,e]

def ready : Access := ⟨[false,true],fun _ => .valid⟩
def expired : Access := ⟨ready.roster,fun x => if x.1 && x.2 then .old else .valid⟩

theorem delayed :
    ∃ n, status ready (ask (threshold sample PairedPriceSearch.Controls.small)) n = some true :=
  (positive_iff ..).mpr ⟨(cleared_iff _).mp (by decide),by norm_num [PairedPriceSearch.Controls.small]⟩

theorem expired_stops (poll : Poll) (n : ℕ) : status expired poll n = none := by
  rw [status,perform,ite_eq_right (by decide : ¬ cleared expired = true)]
  rfl

theorem waiting (n : ℕ) :
    status ready (ask (threshold sample PairedPriceSearch.Controls.waiting)) n = some false := by
  simp only [status,perform,show cleared ready = true by decide,ite_true,Option.map_some,stage,
    PairedPriceSearch.Controls.never]

end Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedPriceSearch
