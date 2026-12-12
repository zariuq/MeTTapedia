module

public import Mettapedia.GSLT.Memo.IndexedOccurrenceReuse
public import Mettapedia.GSLT.Memo.ReuseEconomics

/-!
# Pricing an index and retained answers on the same demand history

All four plans receive the same external edits and queries. The cost unit is
explicit: slot and posting visits, seeks, publication, revision tests, copying
and edit maintenance are distinct. A posting list includes retired candidates.
The history is an accounting oracle, not the algorithm used to measure itself.
Memory is not capacity-constrained here; copying costs are not a model of eviction.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Memo.IndexedReuseCost
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex
open Mettapedia.Machines.Cursor.OccurrenceQueryRevisions
open ReuseEconomics (Interval)
variable {K : Type} [DecidableEq K]

structure Prices where
  slot : Nat
  posting : Nat
  seek : Nat
  emit : Nat
  buildSlot : Nat
  upkeep : Nat
  check : Nat
  fill : Nat
  copy : Nat
  replay : Nat
  deriving Repr

inductive Event (K : Type) where
  | ask (key : K)
  | edit (e : Edit K)

/-- Common work is compulsory. A cold demand would pay 'save' to create an
entry. A warm demand can replace recomputation by a validated replay. -/
inductive Bill where
  | fixed (amount : Nat)
  | cold (body save : Nat)
  | warm (body serve : Nat)

def Bill.pay (memo : Bool) : Bill → Nat
  | .fixed n => n
  | .cold body save => if memo then body + save else body
  | .warm body serve => if memo then serve else body

abbrev Seen (K : Type) := Request K → Option Nat

def ledger (p : Prices) (column : Nat) (indexed : Bool) (s : State K) (seen : Seen K) :
    List (Event K) → List Bill
  | [] => []
  | .edit e :: rest =>
    .fixed (if indexed then p.upkeep else 0) :: ledger p column indexed (advance s e) seen rest
  | .ask key :: rest =>
    let q : Request K := (column,key)
    let rows := (observe s.store q).length
    let body := (if indexed then p.seek + p.posting *
      (desiredChain s.store s.store.next q.1 q.2).length else p.slot * s.store.next) + p.emit * rows
    let stamp := s.revision q
    (if seen q = some stamp then .warm body (p.check + p.replay * rows)
      else .cold body (p.check + p.fill + p.copy * rows)) ::
      ledger p column indexed s (Function.update seen q (some stamp)) rest

/-- A single prebuilt index covers the selected column workload, including
different lookup keys. The model prices a maintained column index, so other
columns must be priced separately. -/
def bills (p : Prices) (column : Nat) (indexed : Bool) (s : State K) (events : List (Event K)) : List Bill :=
  .fixed (if indexed then p.buildSlot * s.store.next else 0) ::
    ledger p column indexed s (fun _ => none) events

def cost (p : Prices) (column : Nat) (indexed memo : Bool) (s : State K) (events : List (Event K)) :=
  ((bills p column indexed s events).map (Bill.pay memo)).sum

/-- The posting visits in the ledger are the actual covered chain candidates
before visibility filtering, not the number of published answers. -/
theorem priced_postings (s : State K) (idx : Index K) (valid : Valid s.store idx)
    (covered : s.store.next ≤ idx.coverage) (column : Nat) (key : K) :
    (chainCandidates idx (Mettapedia.Machines.Cursor.StampedSnapshots.start s.store) column key).length =
      (desiredChain s.store s.store.next column key).length :=
  congrArg List.length (chain_candidates_exact _ _ valid _ covered _ _)

def interval : List Bill → Interval
  | [] => ⟨0,0,[]⟩
  | b :: rest =>
    let i := interval rest
    match b with
    | .fixed n => {i with cold := n + i.cold}
    | .cold body extra => {i with cold := body + i.cold, overhead := extra + i.overhead}
    | .warm body serve => {i with repeats := (body,serve) :: i.repeats}

theorem interval_exact (bs : List Bill) :
    (bs.map (Bill.pay false)).sum = (interval bs).plain ∧
      (bs.map (Bill.pay true)).sum = (interval bs).retain := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b rest ih =>
    rcases ih with ⟨h₀,h₁⟩
    cases b <;> simp only [List.map_cons, List.sum_cons, h₀, h₁, Bill.pay, Bool.false_eq_true,
      ite_false, ite_true, interval, Interval.plain, Interval.retain] <;> omega

theorem memo_profitable_iff (p : Prices) (column : Nat) (indexed : Bool) (s : State K) (events : List (Event K)) :
    let i := interval (bills p column indexed s events)
    cost p column indexed true s events < cost p column indexed false s events ↔
      i.overhead + (i.repeats.map Prod.snd).sum < (i.repeats.map Prod.fst).sum := by
  dsimp only
  obtain ⟨plain,retain⟩ := interval_exact (bills p column indexed s events)
  rw [cost, cost, retain, plain]
  exact ReuseEconomics.retain_wins_iff _

/-- Marginal savings of using postings instead of scanning. A memo hit
avoids the underlying lookup entirely; it earns no index saving. Updates
cost upkeep even when every query hits. Negative margin is meaningful. -/
def accessMargin (p : Prices) (column : Nat) (memo : Bool) (s : State K) (seen : Seen K) :
    List (Event K) → Int
  | [] => 0
  | .edit e :: rest => accessMargin p column memo (advance s e) seen rest - p.upkeep
  | .ask key :: rest =>
    let q := (column,key)
    let stamp := s.revision q
    let gain : Int := (p.slot * s.store.next : Nat) -
      ((p.seek + p.posting * (desiredChain s.store s.store.next column key).length : Nat) : Int)
    (if memo && decide (seen q = some stamp) then 0 else gain) +
      accessMargin p column memo s (Function.update seen q (some stamp)) rest

private theorem margin_exact (p : Prices) (column : Nat) (memo : Bool) (s : State K)
    (seen : Seen K) (es : List (Event K)) :
    ((((ledger p column false s seen es).map (Bill.pay memo)).sum : Nat) : Int) -
      (((ledger p column true s seen es).map (Bill.pay memo)).sum : Nat) =
        accessMargin p column memo s seen es := by
  induction es generalizing s seen with
  | nil => rfl
  | cons ev es ih =>
    cases ev with
    | edit e =>
      have tail := ih (advance s e) seen
      simp [ledger, Bill.pay, accessMargin, Nat.cast_add] at tail ⊢
      omega
    | ask k =>
      have tail := ih s (Function.update seen (column,k) (some (s.revision (column,k))))
      by_cases hit : seen (column,k) = some (s.revision (column,k)) <;>
        cases memo <;> simp [ledger, accessMargin, Bill.pay, hit, Nat.cast_add] at * <;> omega

theorem index_profitable_iff (p : Prices) (column : Nat) (memo : Bool) (s : State K)
    (events : List (Event K)) :
    cost p column true memo s events < cost p column false memo s events ↔
      ((p.buildSlot * s.store.next : Nat) : Int) < accessMargin p column memo s (fun _ => none) events := by
  rw [← margin_exact]
  simp only [cost, bills, Bill.pay, List.map_cons, List.sum_cons, Bool.false_eq_true,
    ite_false, ite_true, Nat.zero_add]
  omega

section Portfolio
variable (p : Prices) (col : Nat) (s : State K) (es : List (Event K))

/-- Choose independently for each access path: memoizing a scan and
memoizing a posting lookup have different thresholds. Ties do not retain. -/
def retainFor (indexed : Bool) : Bool :=
  let i := interval (bills p col indexed s es)
  ReuseEconomics.preferRetention i

private theorem retain_min (indexed other : Bool) :
    cost p col indexed (retainFor p col s es indexed) s es ≤ cost p col indexed other s es := by
  have eq := interval_exact (bills p col indexed s es)
  obtain ⟨plain,kept⟩ := eq
  unfold retainFor ReuseEconomics.preferRetention cost
  by_cases test : (interval (bills p col indexed s es)).retain < (interval (bills p col indexed s es)).plain <;>
    cases other <;> simp [test, plain, kept] <;> omega

/-- The winning fixed strategy for this finite known workload and the
stated prices. No claim about unknown future demand or other algorithms. -/
def bestPlan : Bool × Bool :=
  let on := retainFor p col s es true
  let off := retainFor p col s es false
  if cost p col true on s es < cost p col false off s es then (true,on) else (false,off)

theorem bestPlan_minimal (indexed memo : Bool) :
    let chosen := bestPlan p col s es
    cost p col chosen.1 chosen.2 s es ≤ cost p col indexed memo s es := by
  have on := retain_min p col s es true memo
  have off := retain_min p col s es false memo
  unfold bestPlan
  dsimp only
  split <;> cases indexed <;> dsimp only <;> omega
end Portfolio

def prices : Prices := ⟨5,1,1,1,2,3,2,8,1,2⟩
def four : State Nat := run initial [.put [0],.put [1],.put [2],.put [3]]
def ask (k : Nat) : Event Nat := .ask k
def portfolio (p : Prices) (s : State K) (es : List (Event K)) (column := 0) : List Nat :=
  [cost p column false false s es, cost p column true false s es,
   cost p column false true s es, cost p column true true s es]

/-- Scan, index, memo over scan, memo over index, respectively. All four
queries are distinct. There is no possible valid memo hit. -/
theorem index_without_repeats :
    portfolio prices four [ask 0,ask 1,ask 2,ask 3] = [84,20,128,64] := by decide

/-- Memoization helps a scan, but loses to the same index with memo off. -/
theorem indexing_reverses_retention :
    portfolio prices four [ask 0,ask 0] = [42,14,36,26] := by decide

theorem update_cost_and_stale_miss :
    portfolio prices four [ask 0,.edit (.put [0]),ask 0] = [48,19,71,42] := by decide

#print axioms memo_profitable_iff
#print axioms index_profitable_iff
#print axioms bestPlan_minimal
#print axioms indexing_reverses_retention
end Mettapedia.GSLT.Memo.IndexedReuseCost
