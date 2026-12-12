module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordAuxiliaryOrigins
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordAlphabet
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeWork
public import Mettapedia.GSLT.Compilation.DemandSaturation

/-! # Eventual exposure by the budgeted lambda outcomes runner

The physical store can retain work after a terminal control appears.
Reachable controls are finite. Every generated helper row projects into
a finite union of substitution tables. The physical size bound and the
finite alphabet then give finitely many physical rows over the entire
run. The first fixed point determines the exact work threshold.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeWork
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.Sestoft (Term)
open Readback (startRow observation)
open SetExecution (rounds consequence)
open Publication (isControl Supported)
open FiniteRounds (begin_ stage stoppedAt run)
open Hosting.Premises.Descent (nodes)
variable {lib : ModuleProgram.Library} {doc : LanguageDef.ModuleSource.Document} {mode : Control.Sestoft.Reading}
variable {name text : String} {image : Frames.CheckedReading mode text}
variable (verified : Frames.verifyReading lib doc mode name text = .ok image)
variable {t : Pattern} (well : Term image.functionLast t) (budget : Nat)

include verified well in
theorem finite_store : {a | ∃ j, a ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key t budget} j}.Finite := by
  classical
  let seed := startRow mode.key t budget
  let n := SestoftAgreement.names image.functionLast
  let plans := Inventory.expectedPlans image.source.program
  let inputs := AuxiliaryOrigins.inputs image t budget
  let symbols := ((seed :: image.installed.rows).flatMap Alphabet.leaves).toFinset
  have within : {v | PooledTables.Packed n inputs v}.Finite :=
    PooledTables.finite (AuxiliaryOrigins.finite_inputs verified well budget)
  let bound := within.toFinset.sup nodes
  have literals (j) := Alphabet.preserved (rows := symbols) (FiniteRounds.checked_export image) {seed} j
    (by intro a h z mem; obtain rfl := Finset.mem_singleton.mp h
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,mem⟩))
    (fun a h z mem => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,List.mem_cons_of_mem _ h,mem⟩))
  have valid : ∀ a ∈ ({seed} : Finset Atom), Supported (↑({seed} : Finset Atom) : Set Atom) a := by
    intro a h; obtain rfl := Finset.mem_singleton.mp h; trivial
  have data := (seed :: Protocol.betaFact n :: plans).toFinset.finite_toSet
  apply ((Readback.finite_controls verified well budget).union (data.union (Alphabet.finite_bounded symbols (4+2*bound)))).subset
  rintro a ⟨j,seen⟩
  rcases AuxiliaryOrigins.classified image t budget j a seen with ctrl | decl | ⟨v,read,packed⟩
  · exact .inl ⟨ctrl,j,seen⟩
  · apply Or.inr; apply Or.inl
    obtain fromSeed | fromBeta | fromPlan := DataOrigin.origin image {seed} valid j a seen decl
    · obtain rfl := Finset.mem_singleton.mp fromSeed; simp
    · simp [fromBeta,n]
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ fromPlan))
  · have size : nodes v ≤ bound := Finset.le_sup (f := nodes) (within.mem_toFinset.mpr packed)
    have raw := WireBound.row_bound read
    exact .inr (.inr ⟨literals j a seen,by omega⟩)

include verified well in
theorem eventually_stops : ∃ n, stoppedAt image.installed.rows [] (begin_ (initial image t budget)) n = true := by
  classical
  let live := finite_store verified well budget
  let code := image.installed.rows
  let seed := startRow mode.key t budget
  let P := fun j a => a ∈ rounds (consequence (code := code)) {seed} j
  obtain ⟨n,enough⟩ := DemandSaturation.exists_common_budget live.toFinset.toList P
    (fun h seen => SetExecution.round_mono _ _ h seen)
    (fun a h => live.mem_toFinset.mp (Finset.mem_toList.mp h))
  refine ⟨n,?_⟩
  change (stage code (begin_ (initial image t budget)) (n+1)).rows.all (stage code (begin_ (initial image t budget)) n).rows.contains = true
  apply List.all_eq_true.mpr
  intro a seen
  have member := (snapshot_bounds image t budget (n+1)).2 seen
  exact List.contains_iff_mem.mpr ((snapshot_bounds image t budget n).1
    (enough a (Finset.mem_toList.mpr (live.mem_toFinset.mpr ⟨_,member⟩))))

include verified well in
/-- Smaller work allowances expose no terminal store. Every sufficient
allowance exposes the same store and incurs exactly the same work. -/
theorem delivery_threshold :
    let code := image.installed.rows
    let s := begin_ (initial image t budget)
    ∃ n, (∀ k ≤ n, run code [] k s = ⟨k+1,k,none⟩) ∧
      (∀ extra, run code [] (n+1+extra) s = ⟨n+1,n+1,some (stage code s n).rows⟩) ∧
      ∃! obs : Bool × Atom × Atom, observation obs.1 obs.2.1 obs.2.2 ∈ (stage code s n).rows := by
  classical
  intro code s
  have stops := eventually_stops verified well budget
  let n := Nat.find stops
  have last : stoppedAt code [] s n = true := Nat.find_spec stops
  have earlier (j) (lt : j < n) : stoppedAt code [] s j = false := by
    cases h : stoppedAt code [] s j with
    | false => rfl
    | true => exact False.elim (Nat.find_min stops lt h)
  have receipt := FiniteRounds.finishes earlier last
  refine ⟨n,fun k h => FiniteRounds.exhausted (fun j lt => earlier j (lt_of_lt_of_le lt h)),receipt,?_⟩
  have terminal := terminal_iff image t budget (n+1+0) (congrArg FiniteRounds.Meter.outcome (receipt 0))
  obtain ⟨obs,exists_,unique⟩ := Readback.exactly_one verified well budget
  exact ⟨obs,(terminal _).mpr exists_,fun other h => unique other ((terminal _).mp h)⟩

theorem tail_stops {code halts s} (notYet : FiniteRounds.stopped halts s (FiniteRounds.advance code s) ≠ true)
    (eventual : ∃ n, stoppedAt code halts s n = true) :
    ∃ k, stoppedAt code halts (FiniteRounds.advance code s) k = true := by
  obtain ⟨n,ok⟩ := eventual
  cases n with
  | zero => exact False.elim (notYet ok)
  | succ k => exact ⟨k,ok⟩

private theorem earlier_stop {code halts s} (notYet : FiniteRounds.stopped halts s (FiniteRounds.advance code s) ≠ true)
    (eventual : ∃ n, stoppedAt code halts s n = true) :
    Nat.find (tail_stops notYet eventual) < Nat.find eventual := by
  have reached := Nat.find_spec eventual
  generalize eq : Nat.find eventual = n at reached ⊢
  cases n with
  | zero => exact False.elim (notYet reached)
  | succ n => exact Nat.lt_succ_of_le (Nat.find_min' _ (show stoppedAt code halts (FiniteRounds.advance code s) n = true from reached))

/-- Scan each successive store once until the first terminal inspection.
The existence witness is used exclusively to prove termination. -/
def settle (code halts : List Atom) (s : FiniteRounds.Scan) (eventual : ∃ n, stoppedAt code halts s n = true) :
    Nat × List Atom :=
  let next := FiniteRounds.advance code s
  if terminal : FiniteRounds.stopped halts s next then (1,s.rows) else
    let later := settle code halts next (tail_stops terminal eventual)
    (later.1 + 1,later.2)
termination_by Nat.find eventual
decreasing_by exact earlier_stop terminal eventual

theorem settle_first {code halts s} (eventual : ∃ i, stoppedAt code halts s i = true)
    (n : Nat) (first : ∀ j < n, stoppedAt code halts s j = false) (last : stoppedAt code halts s n = true) :
    settle code halts s eventual = (n+1,(stage code s n).rows) := by
  induction n generalizing s with
  | zero =>
    rw [settle]; change FiniteRounds.stopped halts s (FiniteRounds.advance code s) = true at last
    simp [last,stage]
  | succ n ih =>
    have early := first 0 (Nat.zero_lt_succ n)
    change FiniteRounds.stopped halts s (FiniteRounds.advance code s) = false at early
    rw [settle]; simp only [early,Bool.false_eq_true,dite_false]
    rw [ih _ (fun j lt => first (j+1) (by omega)) last]
    rfl

/-- Total executable reference for a qualified load at a finite guest
allowance. The returned count includes the final inspection. -/
def deliver {lib doc mode name text image} (checked : Frames.verifyReading lib doc mode name text = .ok image)
    {t} (term : Term image.functionLast t) (allowance : Nat) : Nat × List Atom :=
  settle image.installed.rows [] (begin_ (initial image t allowance)) (eventually_stops checked term allowance)

include verified well in
theorem deliver_spec :
    let result := deliver verified well budget
    let s := begin_ (initial image t budget)
    run image.installed.rows [] result.1 s = ⟨result.1,result.1,some result.2⟩ ∧
      (∀ k < result.1, run image.installed.rows [] k s = ⟨k+1,k,none⟩) ∧
      ∃! obs : Bool × Atom × Atom, observation obs.1 obs.2.1 obs.2.2 ∈ result.2 := by
  intro result s
  obtain ⟨n,cuts,done_,one⟩ := delivery_threshold verified well budget
  have reached := congrArg FiniteRounds.Meter.outcome (done_ 0)
  obtain ⟨j,bound,last,first,_⟩ := FiniteRounds.outcome_iff.mp reached
  have same : j = n := by
    by_contra unequal
    have low : j+1 ≤ n := by omega
    have yes := FiniteRounds.finishes first last 0
    rw [Nat.add_zero,cuts _ low] at yes
    have impossible := congrArg FiniteRounds.Meter.outcome yes
    cases impossible
  subst j
  have actual : result = (n+1,(stage image.installed.rows s n).rows) :=
    settle_first (eventually_stops verified well budget) n first last
  rw [actual]
  exact ⟨done_ 0,fun k lt => cuts k (Nat.le_of_lt_succ lt),one⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeWork
