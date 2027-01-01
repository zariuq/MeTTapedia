module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FirstWitness
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensFrontier
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensSourceRequests

/-!
# Where the written queens guard can stop

Reading a row asks whether it attacks the proposed column at this distance.
The position of the first attack determines the number of simultaneous
unfoldings needed for the two scoped equations, even for an arbitrary
interpretation below that depth. A successful scan needs the nil clause.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Guard

open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers ScopedSearch
open Mettapedia.OSLF.Binding TypeModel
open Mettapedia.Algorithms.NQueensSummary (ScanSafe)
open FirstWitness

abbrev Row := Int × Nat

def rows (d : Nat) : Board → List Row
  | [] => []
  | r :: xs => (r,d) :: rows (d+1) xs

def attack (q : Int) : World Row := fun (r,d) =>
  q == r || q == r + d || q == r - d

def depth (q : Int) (d : Nat) : Board → Nat
  | [] => 1
  | r :: xs => if attack q (r,d) then 1 else depth q (d+1) xs + 1

theorem measure (q : Int) (d k : Nat) (xs : Board) :
    (answer (attack q) k (rows d xs)).getD (k + xs.length) + 1 = k + depth q d xs := by
  induction xs generalizing d k with
  | nil => simp [rows,answer,depth]
  | cons r rs ih =>
    cases h : attack q (r,d)
    · simp only [rows,answer,depth,h,List.length_cons,Bool.false_eq_true,ite_false]
      rw [show k + (rs.length + 1) = k+1 + rs.length by omega, ih]
      omega
    · simp [rows,answer,depth,h]

theorem forget (q : Int) (d k : Nat) (xs : Board) :
    clear q xs d = (answer (attack q) k (rows d xs)).isNone := by
  induction xs generalizing k d with
  | nil => rfl
  | cons r rs ih =>
    have step : clear q (r :: rs) d =
        if attack q (r,d) then false else clear q rs (d+1) := by rw [clear]; rfl
    cases h : attack q (r,d) <;> simp [step, rows, answer, h, ih (d+1) (k+1)]

variable (base : ScopedSearch.Source) (ops : List Offer) (order : Order)

theorem one_more (cut : Methods List) (q r : Int) (d fuel : Nat) (rs : Board) :
    invoke₃ (Source.dispatch base ops order cut (fuel+1)) Source.guardName q d (r :: rs) =
      if attack q (r,d) then [false] else
        invoke₃ (Source.dispatch base ops order cut fuel) Source.guardName q ((d+1 : Nat) : Int) rs := by
  change ScopedSearch.run (Source.dispatch base ops order cut fuel) order
    Source.guardCode (q,(d : Int),r :: rs,.unit) = _
  rw [Source.run_guard]
  dsimp only
  rw [show (d : Int) + 1 = ((d+1 : Nat) : Int) by omega]
  rfl

/-- Sharp for all lower interpretations. At depth zero the empty
interpretation alone already refutes the proposed singleton. -/
theorem exact_depth (q : Int) (d fuel : Nat) (xs : Board) :
    (∀ cut : Methods List, invoke₃ (Source.dispatch base ops order cut fuel)
      Source.guardName q d xs = [clear q xs d]) ↔ depth q d xs ≤ fuel := by
  induction xs generalizing d fuel with
  | nil =>
    cases fuel with
    | zero =>
      constructor
      · intro h
        have impossible : ([] : List Bool) = [true] := h (fun _ _ => [])
        contradiction
      · simp [depth]
    | succ fuel =>
      exact ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),
        fun _ cut => Source.run_guard order (Source.dispatch base ops order cut fuel) q d []⟩
  | cons r rs ih =>
    cases fuel with
    | zero =>
      constructor
      · intro h
        have impossible : ([] : List Bool) = [_] := h (fun _ _ => [])
        contradiction
      · intro h
        cases hit : attack q (r,d) <;> simp [depth,hit] at h
    | succ fuel =>
      have step : clear q (r :: rs) d =
          if attack q (r,d) then false else clear q rs (d+1) := by rw [clear]; rfl
      cases h : attack q (r,d)
      · simp only [step, depth, h, Bool.false_eq_true, ite_false, Nat.succ_le_succ_iff]
        rw [← ih (d+1) fuel]
        apply forall_congr'
        intro cut
        rw [one_more base ops order cut q r d fuel rs, h]
        simp
      · simp [step, depth, h]
        intro cut
        rw [one_more base ops order cut q r d fuel rs, h]
        rfl

theorem row_equation (q d r : Nat) :
    attack q (r,d) = true ↔ q = r ∨ q = r+d ∨ r = q+d := by
  simp [attack]
  omega

open Natural (Clash Clear widen firstHit)

/-- The offset in the evidence names the very row at which the
signed comparisons stop. The starting number k can be chosen freely. -/
theorem first_row (q d k : Nat) (xs : List Nat) :
    answer (attack q) k (rows d (widen xs)) =
      (firstHit q d xs).map (fun h => k + h.offset) := by
  induction xs generalizing d k with
  | nil => rfl
  | cons r rs ih =>
    change answer (attack q) k (rows d ((r : Int) :: widen rs)) = _
    rw [rows,answer,firstHit]
    by_cases col : q = r
    · rw [ite_eq_left ((row_equation q d r).mpr (.inl col))]
      subst r
      simp [Clash.offset]
    rw [dite_eq_right col]
    by_cases up : q = r+d
    · rw [ite_eq_left ((row_equation q d r).mpr (.inr (.inl up)))]
      subst q
      simp [Clash.offset]
    rw [dite_eq_right up]
    by_cases down : r = q+d
    · rw [ite_eq_left ((row_equation q d r).mpr (.inr (.inr down)))]
      subst r
      simp [Clash.offset]
    have misses : attack q (r,d) ≠ true := by simp [row_equation,col,up,down]
    rw [dite_eq_right down,ite_eq_right misses,ih]
    cases firstHit q (d+1) rs with
    | none => rfl
    | some h => simp [Clash.offset]; omega

def position (q d : Nat) (xs : List Nat) := (firstHit q d xs).map Clash.offset

theorem position_eq (q d : Nat) (xs : List Nat) :
    answer (attack q) 0 (rows d (widen xs)) = position q d xs := by
  simp [first_row,position]

theorem clear_position (q d : Nat) (xs : List Nat) :
    position q d xs = none ↔ Nonempty (Clear q d xs) := by
  simp [position,Natural.no_hit]

/-- Every sufficient depth gives exactly the verdict obtained by
erasing the first conflict. Even a single smaller depth admits a
choice of interpretation at the cut for which this fails. -/
theorem source_position (q d fuel : Nat) (xs : List Nat) :
    (∀ cut : Methods List, invoke₃ (Source.dispatch base ops order cut fuel)
      Source.guardName q d (widen xs) = [(position q d xs).isNone]) ↔
      (position q d xs).getD xs.length < fuel := by
  have bound := measure q d 0 (widen xs)
  rw [position_eq] at bound
  simp only [widen,List.length_map,Nat.zero_add] at bound
  rw [← position_eq,← forget,exact_depth,← bound,position_eq]
  exact Nat.succ_le_iff

theorem revised (q d : Nat) (xs : List Nat) (v : World Row) :
    answer v 0 (rows d (widen xs)) = position q d xs ↔
      ∀ a ∈ log (attack q) (rows d (widen xs)), v a = attack q a := by
  rw [← position_eq, exact_reads]

theorem determined (q d : Nat) (xs : List Nat) (known : Reading Row) (law : Set (World Row)) :
    Decided law known (scan 0 (rows d (widen xs))) (position q d xs) ↔
      Possible law known ∧ ∀ v ∈ law, Extends known v →
        ∀ a ∈ log (attack q) (rows d (widen xs)), v a = attack q a := by
  rw [← position_eq, forced_iff]

/-- Erasing the offset hides the missing descending diagonal. -/
theorem later_attack :
    let v : World Row := fun (r,d) => 1 == r || 1 == r + d
    let ks := rows 1 (widen [2,1])
    position 1 1 [2,1] = some 0 ∧ answer v 0 ks = some 1 ∧
      (answer v 0 ks).isNone = clear 1 (widen [2,1]) 1 := by decide

theorem truncation :
    attack 0 (1,2) = false ∧ (0 : Nat) = 1 - 2 := by decide

/-- Ask about a single occupied row. Truncation hands the call to
the supplied interpretation, exactly as in the scoped source. -/
abbrev Key := Int × Row

def signed : World Key := fun (q,a) => attack q a

def visits (cut : Methods List) (q : Int) :
    Nat → Nat → Board → Program Key Replies Bool
  | d, 0, xs => choices (invoke₃ cut Source.guardName q d xs)
  | _, _+1, [] => .ret true
  | d, fuel+1, r :: rs => .ask (q,r,d) fun hit =>
      if hit then .ret false else visits cut q (d+1) fuel rs

def menu : RequestPaths.Menu (@Replies Key) := fun a => [signed a]

theorem visits_eq (cut : Methods List) (q : Int) (d fuel : Nat) (xs : Board) :
    execute menu (visits cut q d fuel xs) =
      invoke₃ (Source.dispatch base ops order cut fuel) Source.guardName q d xs := by
  induction fuel generalizing xs d with
  | zero =>
    rw [visits, execute_choices]
    rfl
  | succ fuel ih =>
    cases xs with
    | nil =>
      exact (Source.run_guard order (Source.dispatch base ops order cut fuel) q d []).symm
    | cons r rs =>
      rw [one_more base ops order cut q r d fuel rs,visits,execute]
      change [attack q (r,d)].flatMap _ = _
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split
      · rfl
      · exact ih _ _

/-- Only the entry of a queens placement is intercepted. No call
has to determine its own eventual stopping point in advance. -/
def probe (cut : Methods List) : Probe (@Replies Key) :=
  fun fuel name q i xs =>
    if name = "safe" ∧ i = 1 then some (visits cut q 1 fuel xs) else none

theorem agrees (cut : Methods List) :
    Agrees (Source.install base ops) order cut (probe cut) menu := by
  intro fuel name q i xs p hp
  unfold probe at hp
  split at hp
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    cases hp
    exact visits_eq base ops order cut q 1 fuel xs
  · contradiction

def staged (cut : Methods List) (fuel n k : Nat) (xs : Board) :
    Program Key Replies Board :=
  invoke₃ (stage (Source.install base ops) order cut (probe cut) fuel) Source.solver k n xs

/-- Equality of lists at every cut keeps order and repeated occurrences. -/
theorem ordered (cut : Methods List) (fuel n k : Nat) (xs : Board) :
    execute menu (staged base ops order cut fuel n k xs) =
      Source.direct base ops order cut fuel n k xs :=
  stage_order _ _ _ _ _ (agrees base ops order cut) fuel Source.solver
    ((k : Int),(n : Int),xs,.unit)

theorem dependencies (cut : Methods List) (q : Int) (d fuel : Nat) (xs : Board)
    (known : Reading Key) (enough : depth q d xs ≤ fuel) :
    Preserves (fun a => some (signed a)) known (visits cut q d fuel xs) ↔
      ∀ a ∈ log (attack q) (rows d xs), known (q,a) = some (attack q a) := by
  induction xs generalizing fuel d with
  | nil =>
    cases fuel
    · simp [depth] at enough
    · simp [visits,Preserves,rows,log]
  | cons r rs ih =>
    cases fuel with
    | zero => cases h : attack q (r,d) <;> simp [depth,h] at enough
    | succ fuel =>
      have atRow : signed (q,r,d) = attack q (r,d) := rfl
      cases h : attack q (r,d)
      · simp [depth,h] at enough
        simp [visits,Preserves,rows,log,atRow,h,ih (d+1) fuel enough]
      · simp [visits,Preserves,rows,log,atRow,h]

/-- At the signed guard, the reads required to reuse the computation
are exactly the observations that preserve the position of a clash. -/
theorem reuse (cut : Methods List) (q d fuel : Nat) (xs : List Nat)
    (v : World Key) (enough : depth q d (widen xs) ≤ fuel) :
    Preserves (fun a => some (signed a)) (fun a => some (v a))
        (visits cut q d fuel (widen xs)) ↔
      answer (fun a => v (q,a)) 0 (rows d (widen xs)) = position q d xs := by
  rw [dependencies _ _ _ _ _ _ enough, revised]
  simp

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Guard
