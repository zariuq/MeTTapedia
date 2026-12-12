module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalSchedulePublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleSupply
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeControls

/-! # Three fresh-producing jobs and a dependent consumer
The jobs consume different occurrences of the very same atom. A guard
observes absence, each job leaves a fresh private name in its product,
and a fourth firing requires the first job's product. Alternative
allocators choose private names by schedule position rather than job ID. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleControls
open Mettapedia.Logic.LP
open FreshExchangeControls (sig mkPair)
open FiniteOpeningObservation (Event)
open OneFrame (Terms)
open NominalScheduleOpenings (Request History)
open NominalSchedulePublication (Authority Hop)

def guardPattern : Term sig := mkPair 9 (.var 0) (.const 0)
def product_ (v : Term sig) := mkPair 1 v (.const 0)
def result_ (v : Term sig) := mkPair 2 v (.const 0)
def job : Rule (Terms (Term sig)) :=
  ⟨(),⟨[.const 0],[],[(.var 0,.var 0)],[.predicate .none guardPattern],[product_ (.var 0)]⟩,[]⟩
def consumer : Rule (Terms (Term sig)) :=
  ⟨(),⟨[product_ (.var 0)],[],[],[],[result_ (.var 0)]⟩,[]⟩
def program : Program (Terms (Term sig)) := {job,consumer}
def opening (n : Nat) : Subst sig := fun x => if x=0 then .var n else .const 987

def choose (i : Nat) : Event sig Nat program :=
  if i=3 then ⟨consumer,⟨some PUnit.unit,rfl⟩,opening 23,⟨[10],[],[13]⟩,[]⟩
  else ⟨job,⟨none,rfl⟩,opening (20+i),⟨[i],[],[10+i]⟩,[]⟩

def start : NominalSchedulePublication.World sig Nat :=
  ⟨(),[(.var 40,.var 40)],{0,1,2},fun _ => .const 0⟩
def src := [0,1,2,3]
def endOrder := [2,1,0,3]
def requests (order : List Nat) (names : List Nat) : List (Request sig Nat) :=
  (order.zip names).map (fun (i,n) => (i,opening n))
def allocate (order : List Nat) := requests order ((List.range order.length).map (100+·))
def caller : Finset Nat := {50}
def previously : History sig := [(60,61)]
def openWriter : Authority sig Nat := fun _ => (fun _ => true,fun _ _ _ => true)
/-- Job 1 may not perform its take while all three original seeds are live. -/
def writer : Authority sig Nat := fun s =>
  (fun i => !(i == 1 && decide (0 ∈ s.present ∧ 2 ∈ s.present)),fun _ _ _ => true)
/-- This writer observes the actual term proposed, not just the occurrence. -/
def literalWriter : Authority sig Nat := fun _ =>
  (fun _ => true,fun _ o t => if o=10 then decide (t = product_ (.var 20)) else true)

def hop (index : Nat) (order : List Nat) : Hop sig Nat := ⟨index,allocate order⟩
def viaOne := [hop 0 [1,0,2,3],hop 1 [1,2,0,3],hop 0 endOrder]
def viaZero := [hop 1 [0,2,1,3],hop 0 [2,0,1,3],hop 1 endOrder]

def checkTrail (can : Authority sig Nat) (hops : List (Hop sig Nat)) :=
  NominalSchedulePublication.check choose start caller previously can src hops
def checkWord (swaps : List Nat) (ids : List Nat) (ns : List Nat) (history := previously) :=
  (NominalScheduleOpenings.verify choose start caller history src swaps (requests ids ns)).isSome

/-- This permission observes the newly published value at the first job.
It is intentionally not an alpha-invariant capability. -/
theorem value_sensitive :
    RootFiringAuthority.permits (OneFrame.frames (FiniteOpeningObservation.FO sig)) (literalWriter start) (choose 0).firing = true ∧
    RootFiringAuthority.permits (OneFrame.frames (FiniteOpeningObservation.FO sig)) (literalWriter start)
      (FiniteOpeningObservation.opening (choose 0) (opening 102)).firing = false := by decide +kernel

/-- This control concerns authority alone; successful matching is checked
separately by the guarded certificate. -/
theorem endpoint_only_misses_refusal :
    NominalSchedulePublication.permitted writer start (NominalScheduleExchange.word choose src) = true ∧
    NominalSchedulePublication.permitted writer start (NominalScheduleOpenings.actual choose (allocate endOrder)) = true ∧
    NominalSchedulePublication.permitted writer start (NominalScheduleOpenings.actual choose (allocate [1,0,2,3])) = false := by
  decide +kernel

theorem denied_route : checkTrail writer viaOne = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  obtain ⟨_,path⟩ := (NominalSchedulePublication.check_exact ..).mp allowed
  cases path with
  | cons _ _ issued _ =>
    have yes := ((NominalSchedulePublication.issued_exact ..).mp issued).2.2
    exact Bool.noConfusion (yes.symm.trans endpoint_only_misses_refusal.2.2)

/-- The state does not mention caller name 50. If both allocators produce
it, an identity comparison is no defence against reuse of a reserved name. -/
def reused (i : Nat) := FiniteOpeningObservation.opening (choose i) (opening 50)

theorem caller_capture_separates :
    (NominalScheduleOpenings.verify reused start caller [] [0] [] [(0,opening 50)]).isSome ∧
    (NominalScheduleSupply.verifyReserved reused start caller [] [0] [] [(0,opening 50)]).isNone ∧
    NominalScheduleSupply.spend caller [NominalScheduleSupply.sourceBlock reused 0] = false := by decide_cbv

/-- Count is unchanged when a matching occurrence is replaced by another.
The regional certificate conservatively refuses to commute this pair. -/
def replaceRule : Rule (Terms (Term sig)) := ⟨(),⟨[.const 0],[],[],[],[.const 0]⟩,[]⟩
def countRule : Rule (Terms (Term sig)) := ⟨(),⟨[],[],[],[.count (.const 0) 1],[]⟩,[]⟩
def countProgram : Program (Terms (Term sig)) := {replaceRule,countRule}
def countStart : NominalSchedulePublication.World sig Nat := ⟨(),[],{0},fun _ => .const 0⟩
def countEvent : Bool → Event sig Nat countProgram
  | false => ⟨replaceRule,⟨none,rfl⟩,Subst.id sig,⟨[0],[],[1]⟩,[]⟩
  | true => ⟨countRule,⟨some PUnit.unit,rfl⟩,Subst.id sig,⟨[],[],[]⟩,[]⟩

/-- When every possible occurrence is already a certain match, a count
guard needs no further unification to establish its upper bound. -/
private theorem count_capacity (answer : Subst sig) (label : Nat → Term sig)
    (world : Finset Nat) (pat : Term sig) (n : Nat) :
    ConstraintMultisetRewriting.FirstOrderLicence.check answer label world (.count pat n) =
      let sure := ConstraintMultisetRewriting.FirstOrderLicence.certain answer label world pat
      if sure.card ≠ n then false else if world.card = n then true else
        decide (ConstraintMultisetRewriting.FirstOrderLicence.potential answer label world pat ⊆ sure) := by
  let sure := ConstraintMultisetRewriting.FirstOrderLicence.certain answer label world pat
  change decide (sure.card=n ∧ ConstraintMultisetRewriting.FirstOrderLicence.potential answer label world pat ⊆ sure) =
    if sure.card ≠ n then false else if world.card = n then true else decide (_ ⊆ sure)
  by_cases size : sure.card=n
  · by_cases full : world.card=n
    · have eq : sure = world := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) (by omega)
      have bound : ConstraintMultisetRewriting.FirstOrderLicence.potential answer label world pat ⊆ sure :=
        eq ▸ Finset.filter_subset ..
      simp [size,full,bound]
    · simp [size,full]
  · simp [size]

attribute [local cbv_eval] count_capacity

theorem equal_end_is_not_a_certificate :
    let fire := NominalScheduleExchange.fire countEvent
    let l := JointRound.run fire countStart [false,true]
    let r := JointRound.run fire countStart [true,false]
    (l.bind (fun a => r.map (NominalScheduleExchange.agrees a))) = some true ∧
      NominalScheduleExchange.test countEvent countStart [] false true = false := by decide_cbv

theorem no_certified_route :
    ¬PrefixExchange.Reach (NominalScheduleExchange.test countEvent countStart) [false,true] [true,false] := by
  intro path
  have none : PrefixExchange.neighbors (NominalScheduleExchange.test countEvent countStart) [] [false,true] = [] := by
    simp [PrefixExchange.neighbors,equal_end_is_not_a_certificate.2]
  have bad := PrefixExchange.isolated _ _ none path
  cases bad

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleControls

