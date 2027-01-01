module

public import Mettapedia.Languages.MeTTa.Relay.SearchEquations

/-!
# Spending limits at every step and at the end

These are the bid, allocate and settle clauses in the same scoped
language as queens. The two tests occur in different positions. A
legal allocation is an ordered list of offer positions with bounded
sum. Distinct plans may have the same total.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Allocation

open Mettapedia.OSLF.Binding TypeModel
open Mettapedia.Languages.MeTTa.Relay ScopedSearch
open Kind

inductive Check where
  | every
  | last

def function : Check → String
  | .every => "allocate"
  | .last => "settle"

abbrev bid := Name.unary "bid"

def loop (check : Check) : Body [num,num,num] num :=
  let used := get (Γ := [num,num,num]) (s := num) .zero
  let limit := get (Γ := [num,num,num]) (s := num) (.succ .zero)
  let k := get (Γ := [num,num,num]) (s := num) (.succ (.succ .zero))
  let total : Body [num,num,num,num] num := op₂ .add (get (.succ .zero)) (get .zero)
  let nextLimit := get (Γ := [num,num,num,num]) (s := num) (.succ (.succ .zero))
  let next := op₃ (.user (.loop (function check) num))
    (op₂ .sub (get (.succ (.succ (.succ .zero)))) (number 1)) nextLimit total
  let base := match check with
    | .every => used
    | .last => branch (op₂ .le used limit) used empty
  let body := match check with
    | .every => branch (op₂ .le total nextLimit) next empty
    | .last => next
  branch (op₂ .eq k (number 0)) base (letE (op₁ (.user bid) limit) body)

def install (base : Source) (ops : List Offer) : Source
  | _, _, .unary "bid" => Offer.code "bid" ops
  | _, _, .loop "allocate" .num => [loopArg (loop .every)]
  | _, _, .loop "settle" .num => [loopArg (loop .last)]
  | _, _, name => base name

variable (base : Source) (ops : List Offer) (order : Order) (cut : Methods List)

abbrev dispatch := unfoldCalls (install base ops) order cut

theorem bid_eq (n d : Nat) (enough : n < d) :
    invoke (dispatch base ops order cut d) bid n = Offer.menu (order.arrange ops) n :=
  Offer.run_menu _ "bid" ops rfl order cut n d enough

def direct (check : Check) (d n k : Nat) (used : Int) : List Int :=
  invoke₃ (dispatch base ops order cut d) (.loop (function check) num) k n used

theorem evaluate (check : Check) (d n k : Nat) (used : Int) :
    direct base ops order cut check (d+1) n k used =
      eval lists (link lists (dispatch base ops order cut d)) (loop check)
        (localEnv lists (s := num) used n k) := by
  cases check <;> exact one_loop _ order _ _ _ _

theorem zero_every (d n : Nat) (used : Int) :
    direct base ops order cut .every (d+1) n 0 used = [used] := by
  rw [evaluate]
  rfl

theorem zero_last (d n : Nat) (used : Int) :
    direct base ops order cut .last (d+1) n 0 used =
      if used ≤ n then [used] else [] := by
  rw [evaluate]
  simp only [loop, number, eval_branch, eval_binary, eval_get, eval_empty, eval_const,
    link, lists, localEnv, Valuation.cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, decide_eq_true_eq]
  simp

def permitted : Check → Int → Int → Bool
  | .every, n, x => decide (x ≤ n)
  | .last, _, _ => true

theorem successor (check : Check) (d n k : Nat) (used : Int) (width : n < d) :
    direct base ops order cut check (d+1) n (k+1) used =
      (Offer.menu (order.arrange ops) n).flatMap (fun amount =>
        if permitted check n (used + amount) then
          direct base ops order cut check d n k (used + amount) else []) := by
  rw [evaluate]
  have pos : (((k+1 : Nat) : Int) == 0) = false := by simp; omega
  have previous : ((k+1 : Nat) : Int) - 1 = k := by omega
  have choose := bid_eq base ops order cut n d width
  unfold invoke at choose
  cases check <;>
    simp only [loop, number, eval_branch, eval_binary, eval_unary, eval_ternary, eval_get,
      eval_let, eval_empty, eval_const, link, lists, localEnv, Valuation.cons,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, pos, Bool.false_eq_true,
      ↓reduceIte, permitted, previous]
  all_goals rw [← choose]; rfl

/-- A plan records positions. Repetition of the same bid at two
positions remains observable. -/
inductive Plan (amounts : List Int) : Nat → Type where
  | stop : Plan amounts 0
  | pay {k : Nat} (i : Fin amounts.length) (rest : Plan amounts k) : Plan amounts (k+1)

namespace Plan

variable {amounts : List Int} {k : Nat}

def sum : {k : Nat} → Plan amounts k → Int
  | _, .stop => 0
  | _, .pay i more => amounts.get i + more.sum

/-- All assignments before the budget test. No speculative rejection. -/
def all (amounts : List Int) : (k : Nat) → List (Plan amounts k)
  | 0 => [.stop]
  | k+1 => (List.finRange amounts.length).flatMap fun i => (all amounts k).map (.pay i)

theorem covered (p : Plan amounts k) : p ∈ all amounts k := by
  induction p with
  | stop => simp [all]
  | pay i p ih =>
    rw [all, List.mem_flatMap]
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨p,ih,rfl⟩⟩

theorem once (amounts : List Int) (k : Nat) : (all amounts k).Nodup := by
  induction k with
  | zero => simp [all]
  | succ k ih =>
    rw [all, List.nodup_flatMap]
    refine ⟨fun i _ => ih.map (fun p q h => (Plan.pay.inj h).2), ?_⟩
    refine List.Pairwise.imp ?_ (List.nodup_finRange _)
    intro i j ne
    apply List.disjoint_left.mpr
    intro p l r
    obtain ⟨_,_,e⟩ := List.mem_map.mp l
    obtain ⟨_,_,f⟩ := List.mem_map.mp r
    exact ne (Plan.pay.inj (e.trans f.symm)).1

theorem nonnegative (h : ∀ a ∈ amounts, 0 ≤ a) (p : Plan amounts k) : 0 ≤ p.sum := by
  induction p with
  | stop => exact Int.le_refl _
  | pay i p ih => exact add_nonneg (h _ (List.get_mem _ _)) ih

/-- The arithmetic specification, using the final sum alone. -/
def totals (amounts : List Int) (n : Int) (k : Nat) (used : Int) : List Int :=
  (all amounts k).flatMap fun p =>
    if used + p.sum ≤ n then [used + p.sum] else []

theorem totals_iff (n used total : Int) :
    total ∈ totals amounts n k used ↔
      ∃ p : Plan amounts k, total = used + p.sum ∧ total ≤ n := by
  simp only [totals, List.mem_flatMap]
  constructor
  · rintro ⟨p, _, hm⟩
    split at hm
    · exact ⟨p, List.mem_singleton.mp hm, (List.mem_singleton.mp hm).symm ▸ (by assumption)⟩
    · contradiction
  · rintro ⟨p, rfl, fits⟩
    exact ⟨p, covered p, by simp [fits]⟩

theorem totals_step (amounts : List Int) (n : Int) (k : Nat) (used : Int) :
    totals amounts n (k+1) used =
      amounts.flatMap (fun x => totals amounts n k (used + x)) := by
  simp only [totals, all, List.flatMap_assoc, List.flatMap_map, sum,
    ← add_assoc]
  have indexed : (List.finRange amounts.length).map amounts.get = amounts := by
    apply List.ext_getElem <;> simp
  exact (List.flatMap_map (f := amounts.get) (l := List.finRange amounts.length)
    (g := fun x => totals amounts n k (used + x))).symm.trans (by rw [indexed]; rfl)

theorem too_late (h : ∀ a ∈ amounts, 0 ≤ a) {used n : Int} (excess : n < used) :
    totals amounts n k used = [] := by
  by_contra ne
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨p,rfl,fits⟩ := (totals_iff _ _ _).mp hb
  have := nonnegative h p
  omega

end Plan

/-- Every source clause in the countdown grammar contributes a
nonnegative amount. In particular a zero limit can offer zero. -/
theorem bids_nonnegative (actions : List Offer) (limit : Nat) :
    ∀ q ∈ Offer.menu actions limit, 0 ≤ q := by
  have layer (k : Nat) (prior : List Int) (h : ∀ q ∈ prior, 0 ≤ q) :
      ∀ q ∈ Offer.layer actions k prior, 0 ≤ q := by
    intro q found
    obtain ⟨clause, _, hit⟩ := List.mem_flatMap.mp found
    cases clause with
    | earlier => exact h q hit
    | current => cases List.mem_singleton.mp hit; omega
    | increment => cases List.mem_singleton.mp hit; omega
  induction limit using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact layer 0 [] (by simp)
    | 1 => exact layer 1 [] (by simp)
    | k+2 => exact layer (k+2) _ (ih (k+1) (by omega))

theorem final_balance (n k d : Nat) (used : Int) (depth : n + k < d) :
    direct base ops order cut .last d n k used =
      Plan.totals (Offer.menu (order.arrange ops) n) n k used := by
  induction k generalizing used d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => simp [zero_last, Plan.totals, Plan.all, Plan.sum]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [successor base ops order cut .last d n k used (by omega), Plan.totals_step]
      apply List.flatMap_congr
      intro q _
      exact ih d _ (by omega)

/-- A guard can run before the tail precisely here because no later
choice can recover from an excess. The proof compares lists rather than
just counting completed allocations. -/
theorem every_balance (n k d : Nat) (used : Int) (depth : n + k < d) (initial : used ≤ n) :
    direct base ops order cut .every d n k used =
      Plan.totals (Offer.menu (order.arrange ops) n) n k used := by
  induction k generalizing used d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => simp [zero_every, Plan.totals, Plan.all, Plan.sum, initial]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [successor base ops order cut .every d n k used (by omega), Plan.totals_step]
      apply List.flatMap_congr
      intro q _
      simp only [permitted, decide_eq_true_eq]
      split
      · exact ih d _ (by omega) (by assumption)
      · exact (Plan.too_late (bids_nonnegative _ _) (by omega)).symm

/-- Different control flow, the same answers including their order
and multiplicity. The two cuts may use entirely different methods. -/
theorem timing (other : Methods List) (n k d : Nat) (used : Int)
    (depth : n+k < d) (initial : used ≤ n) :
    direct base ops order cut .every d n k used =
      direct base ops order other .last d n k used := by
  rw [every_balance base ops order cut n k d used depth initial,
      final_balance base ops order other n k d used depth]

theorem support (n k d : Nat) (used total : Int)
    (depth : n+k < d) (initial : used ≤ n) :
    total ∈ direct base ops order cut .every d n k used ↔
      ∃ p : Plan (Offer.menu (order.arrange ops) n) k,
        total = used + p.sum ∧ total ≤ n := by
  rw [every_balance base ops order cut n k d used depth initial, Plan.totals_iff]

/-- At zero steps the early checker does not test the starting balance. -/
theorem outside_at_zero (n : Nat) :
    direct base ops order cut .every 1 n 0 (n+1) = [n+1] ∧
    direct base ops order cut .last 1 n 0 (n+1) = [] := by
  rw [zero_every, zero_last, ite_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

/-- One observed balance, two distinct occurrences. -/
theorem repeated_balance :
    direct base [.current,.earlier] .newest cut .every 6 3 2 0 = [2,3,3] := by
  rw [every_balance base _ _ cut 3 2 6 0 (by decide) (by decide)]
  decide +kernel

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Allocation

