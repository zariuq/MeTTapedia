module

public import Mettapedia.Data.List.NatSums
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.ActivationReadback
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootWork
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.ActivationReadback

/-! # Work bounds for checked isolated probes

The checked activations fit the source work bound if their requests stay in the source catalogue.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.WorkBound

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep GeneralFirstOrderProjection
open Mettapedia.OSLF.NativeTypes.Generation.Occurrences (subterms subtermsList)
open Substitution (freeVars)
open Hosting.Premises CallTableReplay
open PrivateCalls.Source.RootCalls (Answer Code program entries premises clauseBody closed_root_walk_iff mergeReply)
open PrivateCalls.Queries.Root.ActivationReadback (Checked Charge ordinary)
open PrivateCalls.Queries.Root (plan)
open EvaluationPremiseMachine (Request table run replies)

theorem charge_bounded {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {asked : Pattern} (charge : Charge (ordinary language)) (visible : charge.input ∈ subterms asked) :
    charge.ticks ≤ activationCap language asked := by
  calc
    _ ≤ scanWork (plan language) charge.before.read charge.input := charge.bounded
    _ ≤ scanWork (plan language) (answers language) charge.input :=
      scanWork_mono _ charge.registry.read_unique (fun _ _ known => supported_answer source charge.supported known) _
    _ ≤ _ := List.le_max?_getD_of_mem (List.mem_map_of_mem visible)

/-- When a checked probe's keys belong to the source catalogue, the
source gives a work envelope for its complete and interrupted scans. -/
theorem checked_work_le {language : LanguageDef.Source} {asked : Pattern} {limit : Nat}
    (source : ClosedPremises.Program language) (checked : Checked language asked limit)
    (scope : checked.table.requests ⊆ subterms asked)
    (inspected : ∀ charge ∈ checked.charges, charge.input ∈ subterms asked) :
    checked.work ≤ cap language asked := by
  have requests := checked.registry.requests.length_le_of_subset scope
  have publications : checked.table.publications.length ≤ (possiblePublications language asked).length := by
    apply checked.registry.publications.length_le_of_subset
    rintro ⟨input,reply⟩ present
    refine List.mem_flatMap.mpr ⟨input, scope (checked.registry.registered _ present),?_⟩
    have justified := supported_answer source checked.supported ((Snapshot.mem_read ..).mpr present)
    exact List.mem_map_of_mem justified
  have polls := checked.chargedPolls.trans (checked.polls_le.trans (Nat.mul_le_mul requests (Nat.succ_le_succ publications)))
  have bounded := Mettapedia.Data.List.sum_le_mul (·.ticks) checked.charges (activationCap language asked)
    (fun charge present => charge_bounded source charge (inspected charge present))
  have result := bounded.trans (Nat.mul_le_mul_right (activationCap language asked) polls)
  have charged : (checked.charges.map (·.ticks)).sum = checked.work := checked.chargedWork
  rwa [charged] at result

/-- A replay that starts without an inherited cut and has more allowance
than the source cap must report a drain. -/
theorem checked_finishes {language : LanguageDef.Source} {asked : Pattern} {limit : Nat}
    (source : ClosedPremises.Program language) (checked : Checked language asked limit)
    (scope : checked.table.requests ⊆ subterms asked)
    (inspected : ∀ charge ∈ checked.charges, charge.input ∈ subterms asked)
    (initial : checked.schedule.inheritedCut = false)
    (slack : checked.schedule.prior + cap language asked < limit)
    {run : PrivateCalls.Schedule.Finished} (reported : run ∈ checked.schedule.state.finished) : run.closed = true :=
  checked.schedule.finished_with_slack initial
    ((Nat.add_le_add_left (checked_work_le source checked scope inspected) _).trans_lt slack) reported

def certify {language : LanguageDef.Source} {asked : Pattern} {limit : Nat}
    (source : ClosedPremises.Program language) (checked : Checked language asked limit) :
    Except String (PLift (checked.work ≤ cap language asked)) := do
  let inputs := subterms asked
  if covered : checked.table.requests.all (inputs.contains ·) = true then
    if inspected : checked.charges.all (fun charge => inputs.contains charge.input) = true then
      return ⟨checked_work_le source checked
        (fun _ found => List.contains_iff_mem.mp (List.all_eq_true.mp covered _ found))
        (fun _ found => List.contains_iff_mem.mp (List.all_eq_true.mp inspected _ found))⟩
    else throw "root activation lies outside the source subterm support"
  else throw "root request lies outside the source subterm support"

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.WorkBound
