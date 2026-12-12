module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedExploration
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedExploration
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.StructuralBreadthFirst
/-! # An optional store capability on a bounded exploration

Permission belongs to one run. Its *use* is an observation of states already
published, not of program syntax or only of states removed from the queue.
The key predicate classifies a whole state (e.g. whether its bag contains
an open atom). Other causes of refusal, such as allocation failure, are not
part of this comparison. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EffectiveStoreAdmission
open Search.StructuralBreadthFirst AcknowledgedExploration
variable {K : Type} [LinearOrder K]

def marked (needs : K → Bool) (keys : Finset K) : Bool :=
  decide (∃ k ∈ keys, needs k = true)

def reader (raw : K → List K) (needs : K → Bool) (permit : Bool) : Reader K Bool :=
  fun used k =>
    let hit := (raw k).any needs
    if hit && !permit then none else some (used || hit,raw k)

def signal : Cut K Bool → Option Bool
  | .finished b | .budget b => some b
  | .refused _ => none

def verdict (permit used : Bool) : Option Bool :=
  if used && !permit then none else some used

def inspect (raw : K → List K) (needs : K → Bool) (permit : Bool) (n : Nat)
    (f : Frontier K) : Option Bool :=
  let initial := marked needs f.seen
  if initial && !permit then none else signal (run (reader raw needs permit) n f initial).cut

private theorem ext_mark (needs : K → Bool) (s : Finset K) (ks : List K) :
    marked needs (s ∪ ks.toFinset) = (marked needs s || ks.any needs) := by
  apply Bool.eq_iff_iff.mpr
  simp [marked, or_and_right, exists_or]

private theorem seen_grows (raw : K → List K) (f : Frontier K) :
    f.seen ⊆ (expand raw f).seen := by
  cases h : f.queue with
  | nil => simp [expand,h]
  | cons k ks => simp [expand,h]

theorem published_mark_persists (raw : K → List K) (needs : K → Bool) (n : Nat) (f : Frontier K)
    (h : marked needs f.seen = true) : marked needs (explore raw n f).seen = true := by
  induction n generalizing f with
  | zero => simpa [explore] using h
  | succ n ih =>
    rw [explore,Function.iterate_succ_apply]
    apply ih
    obtain ⟨k,mem,hit⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨k,seen_grows raw f mem,hit⟩

/-- Local checks made while publishing successors detect exactly the required
capability of the independently explored finite prefix. In particular a
revisit cannot charge the capability twice, and an unreachable open output
does not disable a ground-only provider. -/
theorem published_prefix (raw : K → List K) (needs : K → Bool) (permit : Bool) (n : Nat) (f : Frontier K) :
    inspect raw needs permit n f = verdict permit (marked needs (explore raw n f).seen) := by
  induction n generalizing f with
  | zero =>
    cases q : f.queue <;> simp [inspect,run,q,explore,signal,verdict]
  | succ n ih =>
    cases q : f.queue with
    | nil =>
      have idle : explore raw (n+1) f = f := Function.iterate_fixed (by simp [expand,q]) _
      simp [inspect,run,q,signal,verdict,idle]
    | cons k ks =>
      let next := expand raw f
      have same : expand (fun _ => raw k) f = next := by simp [next,expand,q]
      have nextMark : marked needs next.seen = (marked needs f.seen || (raw k).any needs) := by
        simpa [next,expand,q] using ext_mark needs f.seen (raw k)
      have walk : explore raw (n+1) f = explore raw n next := by
        simp [next,explore,Function.iterate_succ_apply]
      rw [walk]
      cases p : permit <;> cases a : marked needs f.seen <;> cases b : (raw k).any needs <;>
        simp [a,b] at nextMark <;>
        simpa [inspect,reader,run,q,signal,add,same,p,a,b,nextMark,verdict] using ih next

def erase (r : Report K Bool) : Report K Unit :=
  ⟨r.frontier,match r.cut with
    | .finished _ => .finished () | .budget _ => .budget () | .refused k => .refused k,
   r.work,r.published⟩

/-- Recording successful use does not change an edge, an outcome, the
budget cut, the amount of work charged, or the number of published steps. -/
theorem erase_grant (raw : K → List K) (needs : K → Bool) (n : Nat) (f : Frontier K) (used : Bool) :
    erase (run (reader raw needs true) n f used) =
      run (fun _ k => some ((),raw k)) n f () := by
  induction n generalizing f used with
  | zero => cases h : f.queue <;> simp [run,h,erase]
  | succ n ih =>
    cases h : f.queue with
    | nil => simp [run,h,erase]
    | cons k ks =>
      have commute (r : Report K Bool) : erase (add 1 r) = add 1 (erase r) := rfl
      simp [run,h,reader,commute,ih]

/-- An index and a scan may visit different orders and different numbers
of copies. For the structural graph observer, agreement on successor keys
suffices even at a refusal: the failed source and the already published
frontier agree. This does not identify occurrence-sensitive match streams. -/
theorem presentations_agree (left right : K → List K)
    (cover : ∀ k j, j ∈ left k ↔ j ∈ right k) (needs : K → Bool) (permit : Bool)
    (n : Nat) (f : Frontier K) (used : Bool) :
    run (reader left needs permit) n f used = run (reader right needs permit) n f used := by
  induction n generalizing f used with
  | zero => rfl
  | succ n ih =>
    cases q : f.queue with
    | nil => simp [run,q]
    | cons k ks =>
      have hit : (left k).any needs = (right k).any needs := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact exists_congr fun j => and_congr_left fun _ => cover k j
      have step : expand (fun _ => left k) f = expand (fun _ => right k) f :=
        expand_here q (raw := fun _ => right k) (cover k)
      cases permit <;> cases h : (right k).any needs <;>
        simp [run,q,reader,hit,h,step,ih]

def chain : Nat → List Nat | 0 => [1] | 1 => [2,2] | _ => []

/-- At the second cut state 2 has not been expanded, but already had to be
stored. At the first cut it did not. State 3 is never published. -/
theorem cut_controls :
    inspect chain (· == 2) false 1 (start 0) = some false ∧
    inspect chain (· == 2) false 2 (start 0) = none ∧
    inspect chain (· == 2) true 2 (start 0) = some true ∧
    inspect chain (· == 3) true 6 (start 0) = some false ∧
    inspect chain (· == 0) false 0 (start 0) = none := by decide +kernel

/-- Two proposals for state 2. Refusal identifies source 1 and publishes
neither proposal. With permission, the same work leaves one unexpanded
state 2 on the queue; it does not declare that state terminal. -/
theorem first_unsupported_edge :
    let limited := run (reader chain (· == 2) false) 2 (start 0) false
    let granted := run (reader chain (· == 2) true) 2 (start 0) false
    limited.cut = .refused 1 ∧ limited.frontier.queue = [1] ∧
    limited.frontier.edges = [(0,[1])] ∧ limited.work = 2 ∧ limited.published = 1 ∧
    granted.cut = .budget true ∧ granted.frontier.queue = [2] ∧
    granted.frontier.edges = [(0,[1]),(1,[2])] ∧ granted.frontier.terminals = [] ∧
    granted.work = 2 ∧ granted.published = 2 := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EffectiveStoreAdmission
