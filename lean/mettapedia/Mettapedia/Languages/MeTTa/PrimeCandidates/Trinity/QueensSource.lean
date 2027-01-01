module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensPartial
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensOrder
public import Mettapedia.Languages.MeTTa.Relay.SearchEquations

/-!
# From the scoped pick, safe and place equations to the queens search

The ordinary evaluator runs ordered equations and substitutes pattern
fields. A second interpretation can leave a guard unanswered. Depth
below measures simultaneous unfoldings of named calls, not elapsed time
or machine instructions. The theorem quantifies over the meaning of
every call below the cut.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Source

open Mettapedia.OSLF.Binding TypeModel
open Mettapedia.Algorithms NQueensSummary
open Mettapedia.Languages.MeTTa.Relay Handler RequestPaths AllResults ScopedSearch
open Kind

abbrev picker := Name.unary "pick"
abbrev guardName := Name.scan "safe"
abbrev solver := Name.loop "place" stack

/-- On (q,d,cell r rest) the head pattern binds rest, r, d, q
in order of increasing distance from the body. -/
def scanStep : Body [stack,num,num,num] flag :=
  let q := get (Γ := [stack,num,num,num]) (.succ (.succ (.succ .zero)))
  let d := get (Γ := [stack,num,num,num]) (.succ (.succ .zero))
  let r := get (Γ := [stack,num,num,num]) (.succ .zero)
  branch (op₂ .or (op₂ .or (op₂ .eq q r) (op₂ .eq q (op₂ .add r d)))
                    (op₂ .eq q (op₂ .sub r d)))
    (op₀ (.bool false))
    (op₃ (.user guardName) q (op₂ .add d (number 1)) (get .zero))

def guardCode : Equations [num,num,stack] flag :=
  [equation (.var (.var (.nil .done))) (op₀ (.bool true)),
   equation (.var (.var (.cell .done))) scanStep]

/-- At the producer the slots are xs, n, k. Under the let they
are q, xs, n, k. Both uses of q refer to precisely this occurrence. -/
def placement : Body [stack,num,num] stack :=
  branch (op₂ .eq (get (.succ (.succ .zero))) (number 0))
    (get .zero)
    (letE (op₁ (.user picker) (get (.succ .zero)))
      (branch (op₃ (.user guardName) (get .zero) (number 1) (get (.succ .zero)))
        (op₃ (.user solver)
          (op₂ .sub (get (.succ (.succ (.succ .zero)))) (number 1))
          (get (.succ (.succ .zero)))
          (op₂ .cell (get .zero) (get (.succ .zero)))) empty))

/-- The declarations in queens.metta. Other names stay with the
enclosing language. A different offer list can repeat a clause. -/
def install (base : ScopedSearch.Source) (ops : List Offer) : ScopedSearch.Source
  | _, _, .unary "pick" => Offer.code "pick" ops
  | _, _, .scan "safe" => guardCode
  | _, _, .loop "place" .stack => [loopArg placement]
  | _, _, name => base name

def written := [Offer.current, Offer.earlier]

variable (base : ScopedSearch.Source) (ops : List Offer) (order : Order) (cut : Methods List)

abbrev dispatch := unfoldCalls (install base ops) order cut

theorem pick_eq (n d : Nat) (enough : n < d) :
    invoke (dispatch base ops order cut d) picker n = Offer.menu (order.arrange ops) n :=
  Offer.run_menu _ "pick" ops rfl order cut n d enough

theorem menu_written (n : Nat) : Offer.menu written n = countdown n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | i+2 =>
      rw [Offer.menu, countdown, ih (i+1) (by omega)]
      simp [Offer.layer, written]

theorem menu_newest (n : Nat) :
    Offer.menu (Order.newest.arrange written) n = (countdown n).reverse := by
  rw [Order.arrange, Offer.newest_reverse, menu_written]

theorem run_guard (δ : Methods List) (q d : Int) (xs : Board) :
    run δ order guardCode (q,d,xs,.unit) =
      match xs with
      | [] => [true]
      | r :: rs =>
        if q == r || q == r + d || q == r - d then [false]
        else invoke₃ δ guardName q (d+1) rs := by
  cases xs with
  | nil => cases order <;> rfl
  | cons r rs =>
    have step : run δ order guardCode (q,d,r :: rs,.unit) =
        eval lists (link lists δ) scanStep
          (fun i v => lists.ret ((Valuation.cons (value := Val) (a := stack) rs
            (.cons (a := num) r (.cons (a := num) d (.cons (a := num) q .nil)))) i v)) := by
      cases order <;> simp [run, instances, guardCode, equation, Order.arrange, ScopedSearch.select, List.flatten_cons, Valuation.append]
      all_goals rfl
    rw [step]
    simp only [scanStep, number, eval_branch, eval_binary, eval_const, eval_ternary, eval_get,
      link, lists, Valuation.cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, invoke₃]

theorem scan_eq (q : Int) (xs : Board) (dist d : Nat) (enough : xs.length < d) :
    invoke₃ (dispatch base ops order cut d) guardName q dist xs = [clear q xs dist] := by
  induction xs generalizing dist d with
  | nil =>
    cases d with
    | zero => omega
    | succ d => exact run_guard order (dispatch base ops order cut d) q dist []
  | cons r rs ih =>
    cases d with
    | zero => omega
    | succ d =>
      change run (dispatch base ops order cut d) order guardCode (q,(dist : Int),r :: rs,.unit) = _
      rw [run_guard, clear]
      dsimp only
      simp only [List.length_cons] at enough
      rw [show (dist : Int) + 1 = ((dist+1 : Nat) : Int) by omega, ih (dist+1) d (by omega)]
      split <;> rfl

/-- Execute all ordinary equations, with no request or route
interpretation attached. -/
def direct (d n k : Nat) (xs : Board) : List Board :=
  invoke₃ (dispatch base ops order cut d) solver k n xs

def offers (ops : List Offer) (order : Order) (n : Nat) :=
  Offer.menu (order.arrange ops) n

theorem direct_zero (d n : Nat) (xs : Board) :
    direct base ops order cut (d+1) n 0 xs = [xs] := by
  change run (dispatch base ops order cut d) order [loopArg placement] (0,(n : Int),xs,.unit) = _
  rw [one_loop]
  rfl

theorem direct_step (d n k : Nat) (xs : Board) (width : n < d) (rows : xs.length < d) :
    direct base ops order cut (d+1) n (k+1) xs =
      (offers ops order n).flatMap (fun q =>
        if clear q xs 1 then direct base ops order cut d n k (q :: xs) else []) := by
  let δ : Methods List := dispatch base ops order cut d
  change run δ order [loopArg placement] (((k+1 : Nat) : Int),(n : Int),xs,.unit) = _
  rw [one_loop]
  simp only [placement, number, eval_branch, eval_binary, eval_unary, eval_ternary, eval_get,
    eval_let, eval_empty, eval_const, link, lists, localEnv, Valuation.cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have pos : (((k+1 : Nat) : Int) == 0) = false := by simp; omega
  simp only [pos, Bool.false_eq_true, ↓reduceIte]
  change (invoke δ picker n).flatMap _ = _
  rw [pick_eq base ops order cut n d width]
  apply List.flatMap_congr
  intro q _
  change (invoke₃ δ guardName q 1 xs).flatMap _ = _
  have scan : invoke₃ δ guardName q 1 xs = [clear q xs 1] :=
    scan_eq base ops order cut q xs 1 d rows
  rw [scan]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show ((k+1 : Nat) : Int) - 1 = k by omega]
  rfl

/-- Enough unfolded calls make the output independent of any cut.
Each step spends one unfolding and extends the stack by one. The
bound pays for a full guard scan at every possible starting stack. -/
theorem direct_order (d n k : Nat) (xs : Board)
    (enough : 2*k + n + xs.length < d) :
    direct base ops order cut d n k xs =
      values scanning (place (offers ops order n) k xs) := by
  induction k generalizing d xs with
  | zero =>
    cases d with
    | zero => omega
    | succ d => exact direct_zero base ops order cut d n xs
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [direct_step base ops order cut d n k xs (by omega) (by omega)]
      rw [operational, enumerateScan, scanChoices]
      have child (q : Int) := (ih d (q :: xs) (by simp only [List.length_cons]; omega)).trans
        (operational scanning _ _ _)
      have fold (cols : List Int) :
          cols.flatMap (fun q => if clear q xs 1 then
            direct base ops order cut d n k (q :: xs) else []) =
          (cols.filter (fun q => scanGuard q xs 1)).flatMap
            (fun q => enumerateScan (offers ops order n) k (q :: xs)) := by
        induction cols with
        | nil => rfl
        | cons q qs rest =>
          have safe := (clear_iff q xs 1).trans (Masks.clear_iff_safe _ _ _)
          rw [List.flatMap_cons, rest, List.filter_cons, scanGuard_eq_decide, child]
          simp only [decide_eq_true_eq, safe]
          split <;> simp
      exact fold _

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Source
