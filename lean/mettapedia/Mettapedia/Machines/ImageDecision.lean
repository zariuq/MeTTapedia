module

public import Mettapedia.Machines.RememberedImages

/-!
# Both answers of a bounded comparison with early reuse

A mismatch is a failed expansion. A limit is a different event, at
which the caller still owes the comparison. A cache can bypass an
obligation but cannot introduce one. Therefore the safety condition
on its hits is needed only for a positive answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Machine

variable {V T L State : Type}
  (M : Machine T V L) (cache : History V State)
  {s : State} {p : V × V} {fresh work : List (V × V)}

def inspect (space : Nat) : Nat → State → List (V × V) → Option Bool
  | _, _, [] => some true
  | 0, _, _ :: _ => none
  | fuel + 1, s, p :: tail =>
    match M.schedule cache s p with
    | none => some false
    | some next =>
      if next.length + tail.length ≤ space then
        inspect space fuel (cache.record s p next) (next ++ tail)
      else none

/-- Keeping only definite successes gives the earlier positive trial. -/
theorem forget (space fuel : Nat) (s : State) (work : List (V × V)) :
    (M.inspect cache space fuel s work).getD false = M.walk cache space fuel s work := by
  induction fuel generalizing s work with
  | zero => cases work <;> rfl
  | succ fuel ih =>
    cases work with
    | nil => rfl
    | cons p tail =>
      rw [inspect, walk]
      cases M.schedule cache s p with
      | none => rfl
      | some more =>
        dsimp only
        split
        · exact ih _ _
        · rfl

theorem no_false_difference (space fuel : Nat)
    (miss : M.inspect cache space fuel s work = some false) : ¬ M.Matches work := by
  intro valid
  induction fuel generalizing s work with
  | zero => cases work <;> simp [inspect] at miss
  | succ fuel ih =>
    cases work with
    | nil => simp [inspect] at miss
    | cons p tail =>
      obtain ⟨eq, rest⟩ := M.cons.mp valid
      obtain ⟨xs, step, ok, _⟩ := M.available cache (p := p) s eq
      simp only [inspect, step] at miss
      split at miss
      · exact ih miss (M.append.mpr ⟨ok, rest⟩)
      · contradiction

theorem scheduled_less (step : M.schedule cache s p = some fresh) :
    M.cost fresh < M.nodes (M.read p.1) := by
  unfold schedule at step
  split at step
  · cases step
    exact M.positive _
  · exact (M.expand_valid step).2

theorem sufficient {space fuel : Nat} (room : M.cost work ≤ space)
    (time : M.cost work ≤ fuel) (s : State) :
    ∃ b, M.inspect cache space fuel s work = some b := by
  induction fuel generalizing s work with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((M.stack_size work).trans time))]
    exact ⟨true,rfl⟩
  | succ fuel ih =>
    cases work with
    | nil => exact ⟨true,rfl⟩
    | cons p tail =>
      rw [inspect]
      cases step : M.schedule cache s p with
      | none => exact ⟨false,rfl⟩
      | some more =>
        have shrink : M.cost (more ++ tail) < M.cost (p :: tail) := by
          rw [cost_append,cost_cons]
          exact Nat.add_lt_add_right (M.scheduled_less cache step) _
        have fits := shrink.le.trans room
        have len := (M.stack_size _).trans fits
        rw [List.length_append] at len
        dsimp only
        rw [ite_eq_left len]
        exact ih fits (by omega) _

theorem stable {space fuel more later : Nat} {b : Bool} (room : space ≤ more) (time : fuel ≤ later)
    (hit : M.inspect cache space fuel s work = some b) :
    M.inspect cache more later s work = some b := by
  induction fuel generalizing s work later with
  | zero =>
    cases work with
    | nil => cases later <;> exact hit
    | cons => contradiction
  | succ fuel ih =>
    cases later with
    | zero => omega
    | succ later =>
      cases work with
      | nil => exact hit
      | cons p tail =>
        rw [inspect] at hit ⊢
        cases step : M.schedule cache s p with
        | none => simpa only [step] using hit
        | some more =>
          simp only [step] at hit ⊢
          split at hit
          · rename_i fits
            rw [ite_eq_left (fits.trans room)]
            exact ih (Nat.le_of_succ_le_succ time) hit
          · contradiction

def verdict (space fuel : Nat) (x y : V) :=
  M.inspect cache space fuel cache.start [(x,y)]

theorem positive_iff {space fuel : Nat} {x y : V} :
    M.verdict cache space fuel x y = some true ↔ M.attempt cache space fuel x y = true := by
  rw [verdict,attempt,← forget]
  cases M.inspect cache space fuel cache.start [(x,y)] <;> simp

theorem negative {space fuel : Nat} {x y : V}
    (no : M.verdict cache space fuel x y = some false) : M.read x ≠ M.read y := by
  intro same
  exact M.no_false_difference cache space fuel no (by simp [Matches,same])

theorem decides (safe : cache.hits ⊆ M.earlyRegion) {space fuel : Nat} {x y : V} {b : Bool}
    (yes : M.verdict cache space fuel x y = some b) : b = true ↔ M.read x = M.read y := by
  cases b with
  | true => exact iff_of_true rfl (M.attempt_sound cache safe ((M.positive_iff cache).mp yes))
  | false => exact iff_of_false (by decide) (M.negative cache yes)

theorem eventually (safe : cache.hits ⊆ M.earlyRegion) (x y : V) (b : Bool) :
    (∃ limit, M.verdict cache limit limit x y = some b) ↔ (b = true ↔ M.read x = M.read y) := by
  refine ⟨fun ⟨_,yes⟩ => M.decides cache safe yes,?_⟩
  intro exactAnswer
  obtain ⟨c,hit⟩ := M.sufficient cache (work := [(x,y)]) le_rfl le_rfl cache.start
  have eq := (M.decides cache safe hit).trans exactAnswer.symm
  have cb : c = b := Bool.eq_iff_iff.mpr eq
  subst c
  exact ⟨_,hit⟩

end Mettapedia.Machines.ImageAgreement.Machine
