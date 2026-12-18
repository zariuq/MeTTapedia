import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverUpdates

/-!
Two people start in disagreement. Each adopts the other's reply. Change
which replies become visible in one round, without changing either program.
Every table entry below is produced by invoking the typed dialogue.
-/

namespace Publishing

open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT Observer
open Mettapedia.Languages.MeTTa.PrimeComparisons ObserverRealizability
open Feedback Schedule ObserverUpdates.TwoCopies

def readBoth (y : Stream) := ((y 0).toNat,(y 1).toNat)

def state (s : Schedule) (n : ℕ) :=
  s.run (asks ∘ team) (fun _ => false) Copy.initial n

def trace (s : Schedule) := (List.range 5).map (fun n => readBoth (state s n))

#eval trace (Copy.alternating 0)
#eval trace (Copy.alternating 1)
#eval trace synchronous
#eval trace Copy.frozen

#guard trace (Copy.alternating 0) = [(0,1),(1,1),(1,1),(1,1),(1,1)]
#guard trace (Copy.alternating 1) = [(0,1),(0,0),(0,0),(0,0),(0,0)]
#guard trace synchronous = [(0,1),(1,0),(0,1),(1,0),(0,1)]
#guard trace Copy.frozen = [(0,1),(1,0),(1,0),(1,0),(1,0)]

def ask (s : Schedule) (n : ℕ) :=
  let env := pair (fun _ => false) (state s n)
  ((compile same).run env, (compile (encode (peer 0))).run env)

#eval [ask (Copy.alternating 0) 4, ask (Copy.alternating 1) 4]
#guard ask (Copy.alternating 0) 4 = (1,1)
#guard ask (Copy.alternating 1) 4 = (1,0)

/-- Try to decide the two questions before choosing a run. -/
def determined (d : ℕ) :=
  let resolves := fun q => Presentations.resolved (law (asks ∘ team)) port (asks q) d
  (resolves same,resolves (encode (peer 0)))

#eval [determined 0, determined 1]
#guard determined 0 = (false,false)
#guard determined 1 = (true,false)

#check agrees
#check winner
#check Copy.wrong_limit
#check ObserverUpdates.outcome_iff

open Attractors

/-- A ring of three. Two rounds are sufficient; one cannot work for both
outcomes, no matter which permitted local rules are chosen. -/
def trio (i : ℕ) :=
  encode (if i < 3 then peer (Triangle.neighbour i) else .answer false)

def ringTrace (i j : ℕ) :=
  let s := two (fun k => k == i) (fun k => k == j)
  let h := s.run (asks ∘ trio) (fun _ => false) Copy.initial
  (List.range 4).map (fun n => (List.range 3).map fun k => (h n k).toNat)

#eval (ringTrace 0 2,ringTrace 1 0)
#guard ringTrace 0 2 = [[0,1,0],[1,1,0],[1,1,1],[1,1,1]]
#guard ringTrace 1 0 = [[0,1,0],[0,0,0],[0,0,0],[0,0,0]]
#check Triangle.one_insufficient

/-- Cell i reports how many positive replies it has seen through position
i. Its type itself bounds the answer. No extra overflow case is needed. -/
def Count (i : ℕ) := Fin (i+2)

def tally (x : Stream) (v : Families.State Count) : Families.State Count
  | 0 => ⟨(x 0).toNat, by cases x 0 <;> decide⟩
  | i+1 => ⟨(v i).val + (x (i+1)).toNat, by
      have l : (v i).val < i+2 := (v i).isLt
      have : (x (i+1)).toNat ≤ 1 := by cases x (i+1) <;> decide
      omega⟩

def totals (s : Schedule) (n : ℕ) :=
  let v := s.evolve (tally (fun k => k % 2 == 0)) (fun _ => ⟨0, by omega⟩) n
  (List.range 6).map fun i => (v i).val

#eval (totals synchronous 6,totals Once.forward 6,totals Copy.frozen 6)
#guard totals synchronous 6 = [1,1,2,2,3,3]
#guard totals Once.forward 6 = [1,1,2,2,3,3]
#guard totals Copy.frozen 6 = [1,0,1,0,1,0]
#check Families.pair_iff
#check Families.always_iff
#check Families.memory

/-- Not just the tabulated cases: every fair fresh schedule settles to the
true count at each position. The initial proposed counts may be arbitrary. -/
theorem correct (x : Stream) (s : Schedule) (live : s.Fair) (fresh : s.Fresh) (i : ℕ) :
    ∃ n, ∀ t ≥ n, ∀ init : Families.State Count, (s.evolve (tally x) init t i).val =
      ∑ j ∈ Finset.range (i+1), (x j).toNat := by
  have reads : Families.respects (· < ·) (tally x) := by
    intro v w k same
    cases k with
    | zero => rfl
    | succ k =>
      apply Fin.ext
      simp only [tally,same k (Nat.lt_succ_self _)]
  have fin : Families.localReads (tally x) :=
    fun v k => ⟨k, fun w => reads w v k⟩
  obtain ⟨b,sol,_⟩ := Families.solves (fun _ => ⟨0, by omega⟩) Nat.lt_wfRel.wf reads
  have meaning (k) : (b k).val = ∑ j ∈ Finset.range (k+1), (x j).toNat := by
    induction k with
    | zero =>
      rw [← congrFun sol 0]
      simp [tally]
    | succ k ih =>
      rw [← congrFun sol (k+1),Finset.sum_range_succ]
      simp only [tally,ih]
  obtain ⟨n,done⟩ := Families.converges Nat.lt_wfRel.wf reads fin live fresh sol i
  exact ⟨n,fun t le init => by rw [done t le init,meaning]⟩

theorem one_pass (x : Stream) (init : Families.State Count) (i n : ℕ) (ready : i < n) :
    (Once.forward.evolve (tally x) init n i).val =
      ∑ j ∈ Finset.range (i+1), (x j).toNat := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Once.forward.follows_evolve]
    by_cases active : i = n
    · have act : Once.forward.active n i = true := decide_eq_true active
      rw [ite_eq_left act]
      subst n
      change ((tally x) (Once.forward.evolve (tally x) init i) i).val = _
      cases i with
      | zero => simp [tally]
      | succ i =>
        rw [Finset.sum_range_succ]
        simp only [tally,ih i (by omega)]
    have skip : ¬ Once.forward.active n i = true := fun e => active (of_decide_eq_true e)
    rw [ite_eq_right skip]
    exact ih i (by omega)

#print axioms correct
#print axioms one_pass

end Publishing
