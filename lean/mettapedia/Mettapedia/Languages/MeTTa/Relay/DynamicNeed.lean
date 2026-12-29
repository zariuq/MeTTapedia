module

public import Mettapedia.Languages.MeTTa.Relay.RequestPaths
public import Mettapedia.Languages.MeTTa.Relay.RequestFrontier
public import Mettapedia.Machines.BranchLocalNeed.DemandOffers

/-!
# Dynamic need as a Relay request program

Allocation and cache hits are not requests for new choices. A producer
with multiple rule occurrences asks for a position at its current attempt.
Reading one policy, enumerating all occurrences and suspending at missing
replies give three different observations of the same request program.
An answer at a depth cut is a whole machine, not necessarily a value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DynamicNeed

open Mettapedia.Machines.BranchLocalNeed
open NeedReference DemandOffers Handler AllResults RetainedAnswers
open RequestPaths (table)

variable {O L K U V F N E : Type}

local notation "M" => NeedReference.Machine O L K U V F N E

variable (ext : NeedLocalSteps.Extension O L K U V F N E)

def requests : ℕ → M → Program Site Reply M
  | 0, m => .ret m
  | fuel+1, m =>
    match offer ext m with
    | .next n => requests fuel n
    | .request q select => .ask q fun i => requests fuel (select i)

theorem one (m : M) :
    NeedLocalSteps.runFrontier ext 1 [m] = NeedLocalSteps.advance ext m := by
  cases h : m.control with
  | halted out => simp [NeedLocalSteps.runFrontier, isHalted, NeedLocalSteps.advance,
      NeedLocalSteps.step, NeedReference.step, h]
  | _ => simp [NeedLocalSteps.runFrontier, isHalted, h]

theorem distribute (fuel : ℕ) (states : List M) :
    NeedLocalSteps.runFrontier ext fuel states =
      states.flatMap fun s => NeedLocalSteps.runFrontier ext fuel [s] := by
  induction states with
  | nil => exact NeedLocalSteps.runFrontier_halted ext _ _ rfl
  | cons s rest ih =>
    rw [← List.singleton_append, NeedLocalSteps.runFrontier_append, ih]
    simp

/-- An independent list of positions, not the set of attainable
terminal values. Equal projected outputs can appear at many positions. -/
theorem ordered (fuel : ℕ) (m : M) :
    (table menu (requests ext fuel m)).map Prod.snd = NeedLocalSteps.runFrontier ext fuel [m] := by
  induction fuel generalizing m with
  | zero => rfl
  | succ fuel ih =>
    rw [Nat.add_comm fuel 1, NeedLocalSteps.runFrontier_add, one, ← offer_all, distribute,
        Nat.add_comm 1 fuel, requests]
    cases h : offer ext m with
    | next n => simpa [Turn.all] using ih n
    | request q f =>
      simp only [table, List.map_flatMap, List.map_map, Function.comp_def, RequestPaths.record,
        Turn.all, List.flatMap_map]
      simp only [ih]

theorem fresh (fuel : ℕ) (m : M) (past : List Site)
    (earlier : ∀ q ∈ past, q.prefixPath.length < m.world.path.length) :
    Fresh past (requests ext fuel m) := by
  induction fuel generalizing m past with
  | zero => trivial
  | succ fuel ih =>
    rw [requests]
    cases h : offer ext m with
    | next x =>
      have member : x ∈ NeedLocalSteps.advance ext m := by rw [← offer_all, h]; exact List.mem_singleton_self _
      exact ih x past fun q p => (earlier q p).trans_le (advance_grows ext m x member).length_le
    | request q f =>
      obtain ⟨here,there⟩ := request_shape ext h
      constructor
      · intro mem
        exact (Nat.lt_irrefl _) (by simpa only [here] using earlier q mem)
      · intro i
        apply ih
        intro site used
        rw [there, List.length_append, List.length_singleton]
        rcases List.mem_cons.mp used with eq | mem
        · rw [eq]; exact Nat.lt_succ_self _
        · rw [here]; exact Nat.lt_succ_of_lt (earlier site mem)

theorem walk_tail (w : Policy) (fuel : ℕ) (m : M) :
    walk ext w m (fuel+1) = walk ext w ((offer ext m).follow w) fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih => rw [walk, ih]; rfl

/-- A fixed choice policy yields exactly one state, even in a paused,
failed or already halted computation. -/
theorem one_world (w : Policy) (fuel : ℕ) (m : M) :
    observe (fixed w) (requests ext fuel m) = {Verdict.ok (walk ext w m fuel)} := by
  induction fuel generalizing m with
  | zero => rfl
  | succ fuel ih =>
    rw [requests, walk_tail]
    cases h : offer ext m with
    | next n => exact ih n
    | request q f =>
      rw [observe_fixed_ask]
      exact ih _

/-- A restriction on choice policies can be a law on the whole
computation, not just independent filters at individual forks. -/
theorem under_law (law : Set Policy) (known : Known Reply) (fuel : ℕ) (m n : M) :
    (Possible law known ∧ ∃ after, ByNeed law (requests ext fuel m) known n after) ↔
      ∃ w ∈ law, Extends known w ∧ walk ext w m fuel = n := by
  constructor
  · rintro ⟨ok, proof⟩
    obtain ⟨w, hw, goes, hit⟩ := (byNeed_iff ok).mp proof
    rw [one_world, Multiset.mem_singleton, Verdict.ok.injEq] at hit
    exact ⟨w, hw, goes, hit.symm⟩
  · rintro ⟨w, hw, goes, rfl⟩
    have ok : Possible law known := ⟨w,hw,goes⟩
    exact ⟨ok, (byNeed_iff ok).mpr ⟨w,hw,goes, by simp [one_world]⟩⟩

def allPositions : Server Reply := fun q => (menu q).map Verdict.ok

theorem position_mem {A : Type} (p : Program Site Reply A) (a : A) :
    a ∈ (table menu p).map Prod.snd ↔ Verdict.ok a ∈ observe allPositions p := by
  induction p with
  | ret | fail => simp [table, observe]
  | choose p q ip iq =>
    rw [table, List.map_append, List.mem_append, ip, iq, observe, Multiset.mem_add]
  | ask q k ih =>
    rw [table, observe, Multiset.mem_bind, List.map_flatMap]
    simp only [List.mem_flatMap, List.map_map, Function.comp_def, RequestPaths.record,
      allPositions, Multiset.mem_coe, List.mem_map (f := Verdict.ok)]
    constructor
    · rintro ⟨i, hi, hit⟩
      exact ⟨.ok i, ⟨i,hi,rfl⟩, (ih i).mp hit⟩
    · rintro ⟨_, ⟨i,hi,rfl⟩, hit⟩
      exact ⟨i, hi, (ih i).mpr hit⟩

/-- All cuts, not only terminating runs. The reverse implication uses the
first occurrence of each question along the path, not an independence
assumption about the values held in a heap. -/
theorem frontier_iff (fuel : ℕ) (m n : M) :
    n ∈ NeedLocalSteps.runFrontier ext fuel [m] ↔ ∃ w, walk ext w m fuel = n := by
  rw [← ordered, position_mem]
  constructor
  · intro hit
    obtain ⟨w, _, _, chosen⟩ := fix_path (fun q : Site => (⟨0, by omega⟩ : Reply q))
      (fresh ext fuel m [] (by simp)) hit
    rw [one_world, Multiset.mem_singleton, Verdict.ok.injEq] at chosen
    exact ⟨w,chosen.symm⟩
  · rintro ⟨w,rfl⟩
    apply grow (s := fixed w) _ _ _ (by simp [one_world])
    intro q v present
    rw [fixed, Multiset.mem_singleton] at present
    exact present ▸ (show Verdict.ok (w q) ∈ allPositions q by
      exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨w q, List.mem_finRange _, rfl⟩))

theorem cut (before more : ℕ) (m : M) :
    requests ext (before + more) m = continueWith (requests ext more) (requests ext before m) := by
  induction before generalizing m with
  | zero => simp [requests, continueWith]
  | succ n ih =>
    rw [Nat.succ_add, requests]
    conv_rhs => rw [requests]
    cases h : offer ext m with
    | next x => exact ih x
    | request q f =>
      rw [continueWith]
      exact congrArg (Program.ask q) (funext fun i => ih (f i))

/-- The two axes of progress commute for one retained computation.
The substitution goes underneath a waiting reply binder. -/
theorem wake_and_step (before more : ℕ) (m : M) {old later : Known Reply}
    (valid : Preserves old later (requests ext before m)) :
    ((run old (requests ext before m)).bind (wake later)).bind
        (sequence later (requests ext more)) =
      run later (requests ext (before + more) m) := by
  rw [RetainedAnswers.resume _ valid, cut, run_continue]

/-- Every unfinished occurrence can be continued without changing the
choices leading to that occurrence. The witness is one infinite path,
including the constant tail in the halted case. -/
theorem extend_cut (fuel : ℕ) (m n : M) :
    n ∈ NeedLocalSteps.runFrontier ext fuel [m] ↔
      ∃ s, Path ext s ∧ s 0 = m ∧ s fuel = n := by
  rw [frontier_iff]
  constructor
  · rintro ⟨w, reached⟩
    exact ⟨_, walk_path ext w m, rfl, reached⟩
  · rintro ⟨s, legal, rfl, rfl⟩
    obtain ⟨w, allSteps⟩ := (path_iff ext s).mp legal
    exact ⟨w, congrFun allSteps fuel⟩

/-- Keeping only completed outcomes is a separate observation. -/
theorem completed (fuel : ℕ) (m : M) (out : Produced V F N) :
    out ∈ NeedLocalSteps.answers ext fuel m ↔
      ∃ w, haltedOutcome (walk ext w m fuel) = some out := by
  rw [NeedLocalSteps.answers, List.mem_filterMap]
  constructor
  · rintro ⟨state, found, result⟩
    obtain ⟨w,rfl⟩ := (frontier_iff ext fuel m state).mp found
    exact ⟨w,result⟩
  · rintro ⟨w,result⟩
    exact ⟨_, (frontier_iff ext fuel m _).mpr ⟨w,rfl⟩,result⟩

end Mettapedia.Languages.MeTTa.Relay.DynamicNeed
