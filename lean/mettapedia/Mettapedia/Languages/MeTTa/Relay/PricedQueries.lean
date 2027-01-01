module

public import Mettapedia.Languages.MeTTa.Relay.FirstReply
public import Mettapedia.Machines.AdaptiveQueue

/-!
# The first delivery of a queue of adaptive reads

A program may choose its next key from the previous answer. Serve one
read per turn. Returning the answer takes a further turn. Keep a fixed
snapshot during a race. Different races can use different stores,
provided the comparisons account for the reads actually made.

This specializes the general search machine to independently reading
branches. Its early computation and settlement moves are still allowed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PricedQueries

open Mettapedia.Machines ReadOnlyQuery AdaptiveQueue

variable {K V A : Type}

/-- The queue has no view of future replies. A read enqueues its
continuation behind the other branches. -/
def machine : Search (Program K V A) K V A :=
  ⟨fun
    | .pure a => .pure ⟨[], [a]⟩
    | .read k next => .read k (fun v => .pure ⟨[next v], []⟩)⟩

/-- The independent whole-program reading gives the value and the
number of silent turns, including repeat visits to the same key. -/
def priced (σ : K → V) (q : Program K V A) : A × Nat :=
  let trace := run σ q
  (trace.answer,trace.reads.length)

def services (n : Nat) : List (Event K V) := List.replicate n (.turn .fair)

theorem play (σ : K → V) (n : Nat) (qs : List (Program K V A)) (prior : List A)
    (reads : Multiset (K × V)) (ts : Nat) (finish : Seen (Program K V A) K V A)
    (h : machine.play (services n) ⟨σ,qs,prior,reads,ts⟩ = some finish) :
    finish.out.head? = match (generalizing := false) prior with
      | a :: _ => some a
      | [] => FirstReply.visit n (qs.map (priced σ)) := by
  induction n generalizing qs prior reads ts with
  | zero =>
    simp [services, Search.play] at h
    subst finish
    cases prior <;> rfl
  | succ n ih =>
    rw [show services (K := K) (V := V) (n+1) = .turn .fair :: services n by
          simp [services,List.replicate_succ], Search.play] at h
    cases qs with
    | nil => simp [Search.after] at h
    | cons query rest =>
      cases query with
      | pure a =>
        have step := ih (rest ++ []) (prior ++ [a]) (reads + (↑([] : List (K × V)))) (ts+1) h
        rw [step]
        cases prior <;> rfl
      | read k next =>
        have step := ih (rest ++ [next (σ k)]) (prior ++ [])
          (reads + (↑([(k,σ k)] : List (K × V)))) (ts+1) h
        rw [step,List.append_nil,List.map_append]
        cases prior <;> rfl

variable {σ τ : K → V} {qs : List (Program K V A)} {policy : Policy} {n : Nat}
  {endState : Running (Program K V A) K V A}

/-- The first delivered answer after each possible cut, including
every permitted choice of speculative work and replay. -/
theorem first (h : machine.Runs policy (.start σ qs) (services n) endState) :
    endState.out.head? = FirstReply.visit n (qs.map (priced σ)) := by
  have served := (Search.observation h (Search.start_good _ _)).2
  rw [Search.start_seen] at served
  exact play σ n qs [] 0 0 _ served

/-- Projecting the result keeps multiplicity and moves neither the
service point nor a tie. Equal answers may have different prices. -/
theorem project {Y : Type} (f : A → Y) (n : Nat) (queue : List (A × Nat)) :
    FirstReply.visit n (queue.map (fun x => (f x.1,x.2))) =
      (FirstReply.visit n queue).map f := by
  induction n generalizing queue with
  | zero => rfl
  | succ n ih =>
    rcases queue with _ | ⟨⟨a,_ | k⟩,rest⟩
    · rfl
    · rfl
    · simpa only [List.map_append, List.map_cons, List.map_nil, FirstReply.visit] using
        ih (rest ++ [(a,k)])

/-- For an arbitrary queue of adaptive programs, the winner is the
first occurrence with fewest reads. Even an implementation that
computes everything in advance can first expose it only at this cut. -/
theorem first_at {left right : List (Program K V A)} {candidate : Program K V A}
    (h : machine.Runs policy (.start σ (left ++ candidate :: right)) (services n) endState)
    (earlier : ∀ q ∈ left, (run σ candidate).reads.length < (run σ q).reads.length)
    (later : ∀ q ∈ right, (run σ candidate).reads.length ≤ (run σ q).reads.length) :
    endState.out.head? =
      if (run σ candidate).reads.length * (left ++ candidate :: right).length + left.length < n
      then some (run σ candidate).answer else none := by
  let price := fun q : Program K V A => (run σ q).reads.length
  let read := fun q : Program K V A => (run σ q).answer
  have observed := project read n (FirstReply.jobs price (left ++ candidate :: right))
  rw [FirstReply.cut left right candidate _ price rfl earlier later] at observed
  rw [first h]
  unfold FirstReply.jobs at observed
  rw [List.map_map] at observed
  change FirstReply.visit n ((left ++ candidate :: right).map (priced σ)) = _ at observed
  rw [observed]
  unfold price
  split <;> rfl

/-- Two separate searches need not use the same snapshot. Agreement
on each old adaptive read path suffices even with different policies. -/
theorem unchanged {other : Running (Program K V A) K V A} {policy' : Policy}
    (h : machine.Runs policy (.start σ qs) (services n) endState)
    (g : machine.Runs policy' (.start τ qs) (services n) other)
    (kept : ∀ q ∈ qs, Agrees τ (run σ q).reads) :
    endState.out.head? = other.out.head? := by
  rw [first h,first g]
  apply congrArg (FirstReply.visit n)
  apply List.map_congr_left
  intro q hq
  simp only [priced,run_eq_of_agrees σ τ q (kept q hq)]

/-- Recomputing a whole query licenses one advance through precisely
its reads. The delivery turn remains outside the advance. -/
theorem advance (σ : K → V) (q : Program K V A) :
    machine.Leads σ (run σ q).reads.length q (.pure (run σ q).answer) (run σ q).reads := by
  induction q with
  | pure a => exact Search.leads_zero.mpr ⟨rfl,rfl⟩
  | read k next ih =>
    exact Search.leads_succ.mpr
      ⟨next (σ k),[(k,σ k)],_,rfl,ih (σ k),rfl⟩

section Revision

variable {State : Type} {S : Search State K V A}
  {start finish : Seen State K V A} {order : List Discipline}

/-- Check only the reads of the granted prefix. Include work which
has already been served in branches that have yet to publish. -/
def supports (τ : K → V) (reads : Multiset (K × V)) :=
  ∀ r ∈ reads, τ r.1 = r.2

private theorem agrees_with_run
    (h : S.play (order.map Event.turn) start = some finish)
    (initial : supports start.store start.read) :
    supports finish.store finish.read := by
  induction order generalizing start with
  | nil =>
    simp [Search.play] at h
    exact h ▸ initial
  | cons d ds ih =>
    rcases start with ⟨store,_ | ⟨s,ss⟩,prior,r,ts⟩
    · simp [Search.play,Search.after] at h
    simp only [List.map_cons,Search.play,Search.after,Option.bind_some] at h
    apply ih h
    intro kv member
    rcases Multiset.mem_add.mp member with old | new
    · exact initial kv old
    · exact run_agrees store (S.turn s) kv (Multiset.mem_coe.mp new)

private theorem replay
    (h : S.play (order.map Event.turn) start = some finish)
    (same : supports τ finish.read) :
    supports τ start.read ∧ S.play (order.map Event.turn) {start with store := τ} =
      some {finish with store := τ} := by
  induction order generalizing start with
  | nil =>
    simp [Search.play] at h
    subst finish
    exact ⟨same,rfl⟩
  | cons d ds ih =>
    rcases start with ⟨store,_ | ⟨s,ss⟩,prior,r,ts⟩
    · simp [Search.play,Search.after] at h
    simp only [List.map_cons,Search.play,Search.after,Option.bind_some] at h
    obtain ⟨kept,tail⟩ := ih h
    have read : Agrees τ (run store (S.turn s)).reads :=
      fun kv m => kept kv (Multiset.mem_add.mpr (.inr (Multiset.mem_coe.mpr m)))
    refine ⟨fun kv m => kept kv (Multiset.mem_add.mpr (.inl m)), ?_⟩
    simp only [List.map_cons,Search.play,Search.after,Option.bind_some,
      run_eq_of_agrees store τ (S.turn s) read]
    exact tail

/-- After arbitrary changes of scheduling discipline, exact recovery
of the visible queue at a new snapshot is equivalent to agreement on
the old reads so far. Include the read multiset in the observation.
The queue may have unfinished speculative calls. -/
theorem replay_iff {ss : List State} {y : Running State K V A}
    (h : S.Runs policy (.start σ ss) (order.map Event.turn) y) (τ : K → V) :
    S.play (order.map Event.turn) ⟨τ,ss,[],0,0⟩ = some {S.view y with store := τ} ↔
      supports τ (S.view y).read := by
  have plain := (Search.observation h (Search.start_good _ _)).2
  rw [Search.start_seen] at plain
  constructor
  · intro played
    exact agrees_with_run played (by simp [supports])
  · intro kept
    exact (replay plain kept).2

end Revision

end Mettapedia.Languages.MeTTa.Relay.PricedQueries
