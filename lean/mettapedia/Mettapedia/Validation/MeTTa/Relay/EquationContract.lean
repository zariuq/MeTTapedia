module

public import Mettapedia.Languages.MeTTa.Relay.EquationSlice
public import Mettapedia.Validation.MeTTa.Relay.KernelReplay
meta import Mettapedia.Languages.MeTTa.Relay.EquationSlice
public import Mettapedia.Validation.MeTTa.Relay.EquationMethod
meta import Mettapedia.Validation.MeTTa.Relay.EquationMethod

/-!
# Postconditions on specialized equations

A writer sends a register plan for an old two-clause recursion. A
consumer has a different program and asks about a fixed parameter.
Transport only the observation on these inputs. In particular this
does not identify the two functions, their costs, or their proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.EquationContract

open Mettapedia.Languages.MeTTa.Relay
open EquationRecursion EquationSlice IntegerMethod
open Mettapedia.Validation.MeTTa.Relay.EquationMethod

structure Slice where
  base : EquationRecursion.Body false
  step : EquationRecursion.Body true
  fixed : ℕ

def Slice.value (s : Slice) (n : ℕ) := eval s.base s.step n s.fixed

def compatible (a b : Slice) (p : Plan) : Bool :=
  accepts a.base a.step a.fixed p &&
    decide (firstFour a.base a.step a.fixed = firstFour b.base b.step b.fixed)

def run (a : Slice) (p : Plan) (n fuel : ℕ) :=
  runOrRetry a.base a.step a.fixed p n fuel

variable {a b : Slice} {p : Plan}

/-- For a structurally checked plan this finite decision is necessary
as well as sufficient for exact realization on the requested inputs. -/
theorem compatible_iff : compatible a b p = true ↔
    accepts a.base a.step a.fixed p = true ∧
    ∀ n fuel v, run a p n fuel = some v ↔ n+2 ≤ fuel ∧ v = .num (b.value n) := by
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,four_iff]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun n fuel v => ?_⟩
    rw [run,retry_iff ok,h]
    rfl
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun n => ?_⟩
    have result := (h n (n+2) (.num (b.value n))).mpr ⟨le_rfl,rfl⟩
    have eq := ((retry_iff ok n (n+2) _).mp result).2
    exact Int.ofNat_inj.mp (Value.num.inj eq.symm)

/-- In particular, a proof about the requested output family can be
used at the actual numerical answer, without any equality of programs.
There is no need to identify the inhabitants of the family. -/
def transport {P : ℕ → ℕ → Sort*} (checked : compatible a b p = true)
    (evidence : ∀ i, P i (b.value i)) {n y fuel : ℕ}
    (answered : run a p n fuel = some (.num y)) : P n y := by
  have eq := ((compatible_iff.mp checked).2 n fuel _ |>.mp answered).2
  have e : y = b.value n := Int.ofNat_inj.mp (Value.num.inj eq)
  exact e.symm ▸ evidence n

/-- No two evidence sections are identified by moving them to
successful calls. Witnesses may carry data, not just truth values. -/
theorem faithful {P : ℕ → ℕ → Sort*} (checked : compatible a b p = true)
    {e f : ∀ i, P i (b.value i)}
    (same : ∀ (n y fuel : ℕ) (r : run a p n fuel = some (.num y)),
      transport checked e r = transport checked f r) : e = f := by
  funext n
  have yes := ((compatible_iff.mp checked).2 n (n+2) (.num (b.value n))).mpr ⟨le_rfl,rfl⟩
  have eq := same n (b.value n) (n+2) yes
  exact eq

/-- A witness selected on each successful run comes from exactly one
section over the requested function iff extra call allowance cannot
change the witness. The least successful allowance supplies the inverse. -/
theorem descent {P : ℕ → ℕ → Sort*} (checked : compatible a b p = true)
    (observe : ∀ (n y fuel : ℕ), run a p n fuel = some (.num y) → P n y) :
    (∃! e : ∀ i, P i (b.value i), ∀ (n y k : ℕ) (r : run a p n k = some (.num y)),
      transport checked e r = observe n y k r) ↔
    ∀ (n y k l : ℕ), k ≤ l →
      ∀ (r : run a p n k = some (.num y)) (s : run a p n l = some (.num y)),
        observe n y k r = observe n y l s := by
  constructor
  · rintro ⟨e,he,_⟩ n y k l _ r s
    rw [← he n y k r, ← he n y l s]
    rfl
  · intro agree
    have least (i : ℕ) : run a p i (i+2) = some (.num (b.value i)) :=
      ((compatible_iff.mp checked).2 _ _ _).mpr ⟨le_rfl,rfl⟩
    let e := fun i => observe i (b.value i) (i+2) (least i)
    have recovers : ∀ (n y k : ℕ) (r : run a p n k = some (.num y)),
        transport checked e r = observe n y k r := by
      intro n y k r
      obtain ⟨le,h⟩ := ((compatible_iff.mp checked).2 n k _).mp r
      have hy : y = b.value n := Int.ofNat_inj.mp (Value.num.inj h)
      subst y
      exact agree n _ _ _ le (least n) r
    exact ⟨e,recovers,fun other h =>
      faithful checked fun n y k r => (h n y k r).trans (recovers n y k r).symm⟩

open KernelReplay

/-- Check the caller's family before the source definition is in scope.
Only the second judgment can refer to the newly checked declarations. -/
def review {C I : Type} (r : Reader C I) (initial : Snapshot C)
    (a b : Slice) (p : Plan) (family : I) (rows : List I) (goal : I) : Result Unit := do
  if !compatible a b p then throw "Different"
  answer r initial family
  settle r initial ⟨rows,[goal]⟩

theorem review_iff {C I : Type} (r : Reader C I) (initial : Snapshot C)
    (family : I) (rows : List I) (goal : I) :
    review r initial a b p family rows goal = .ok () ↔
      (accepts a.base a.step a.fixed p = true ∧
        ∀ n fuel v, run a p n fuel = some v ↔ n+2 ≤ fuel ∧ v = .num (b.value n)) ∧
      Submitted r initial family ∧
      ∃ t, Entered r initial rows t ∧ Submitted r t goal := by
  rw [← compatible_iff, ← answer_iff]
  cases h : compatible a b p <;> cases f : answer r initial family <;>
    simp [review,h,f,Bind.bind,Except.bind,settle_iff]

/-- Check each plan exactly once. A missing input and a numerical
mismatch have different causes; only compatible entries need a
dependent judgment. -/
def screen (b : Slice) : Option (Slice × Plan) → Option Bool
  | none => none
  | some (a,p) => some (compatible a b p)

def verdict (proof : Result Unit) : Option Bool → Result Unit
  | none => .error "Outside"
  | some false => .error "Different"
  | some true => proof

def alternatives {C I : Type} (r : Reader C I) (direct lifted : Snapshot C)
    (b : Slice) (family : I) (rows : List I) (goal : I)
    (xs : List (Option (Slice × Plan))) : List (Result Unit) :=
  let tests := xs.map (screen b)
  let check := fun initial => do
    answer r initial family
    settle r initial ⟨rows,[goal]⟩
  let proof := if some true ∈ tests then check direct >>= fun _ => check lifted
               else .error "Outside"
  tests.map (verdict proof)

/-- The short circuit and sharing of the two translations change no
individual verdict, including when there are no compatible proposals. -/
theorem independent {C I : Type} (r : Reader C I) (direct lifted : Snapshot C)
    (b : Slice) (family : I) (rows : List I) (goal : I)
    (xs : List (Option (Slice × Plan))) :
    alternatives r direct lifted b family rows goal xs = xs.map (fun x =>
      match x with
      | none => .error "Outside"
      | some (a,p) => review r direct a b p family rows goal >>= fun _ =>
          review r lifted a b p family rows goal) := by
  unfold alternatives
  rw [List.map_map]
  apply List.map_congr_left
  rintro (_|⟨a,p⟩) inside
  · rfl
  · cases h : compatible a b p with
    | false =>
      simp [Function.comp_apply,screen,h,verdict,review]
      rfl
    | true =>
      have hit : some true ∈ xs.map (screen b) :=
        List.mem_map.mpr ⟨_,inside,by simp [screen,h]⟩
      simp [Function.comp_apply,screen,h,verdict,review,hit]

/-- Recording the supplied budget is not a witness on numerical
results, even for a plan that answers every input eventually. -/
theorem budget_visible (checked : compatible a b p = true) :
    ¬ ∃! e : ℕ → ℕ, ∀ (n y k : ℕ) (r : run a p n k = some (.num y)),
      transport (P := fun _ _ => ℕ) checked e r = k := by
  intro bad
  have stable := (descent (P := fun _ _ => ℕ) checked (fun _ _ k _ => k)).mp bad
  have atTwo := ((compatible_iff.mp checked).2 0 2 (.num (b.value 0))).mpr ⟨le_rfl,rfl⟩
  have atThree := ((compatible_iff.mp checked).2 0 3 (.num (b.value 0))).mpr ⟨by decide,rfl⟩
  exact (by decide : (2 : ℕ) ≠ 3) (stable 0 _ 2 3 (by decide) atTwo atThree)

namespace Controls

def first : Slice := ⟨.argument,addition,3⟩
def second : Slice := ⟨.succ (.succ (.succ .zero)),addition,0⟩

theorem fixed_transfer : (∀ n, first.value n = second.value n) ∧
    EquationRecursion.eval first.base first.step 0 0 ≠
      EquationRecursion.eval second.base second.step 0 0 :=
  ⟨four_iff.mp (by decide), by decide⟩

#guard compatible first second EquationMethod.Controls.plus
#guard !EquationMethod.reuse first.base first.step second.base second.step
  first.fixed EquationMethod.Controls.plus

theorem changed_input : compatible first {first with fixed := 4} EquationMethod.Controls.plus =
    false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have wrong := (compatible_iff.mp valid).2 0 2 (.num 4)
  have old := (retry_iff (compatible_iff.mp valid).1 0 2 (.num 3)).mpr ⟨le_rfl,by decide⟩
  have next := wrong.mpr ⟨le_rfl,by decide⟩
  unfold run at next
  rw [old] at next
  cases next

end Controls

end Mettapedia.Validation.MeTTa.Relay.EquationContract
