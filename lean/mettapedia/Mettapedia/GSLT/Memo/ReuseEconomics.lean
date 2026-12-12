module

public import Mettapedia.GSLT.Memo.Recursion
public import Mettapedia.Machines.Order.RentOrBuy

/-!
# Exact observations and the price of retaining them

A sound key is a semantic property. Retaining its answer is a separate
decision over a validity interval, in a stated cost unit. The flat demand
model below compares retention with recomputation; the recursive model uses
the actual misses and lookups of the well-founded evaluator.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Memo.ReuseEconomics

open Mettapedia.GSLT.Dynamics.MemoizationObserver
open Mettapedia.Machines.Order.RentOrBuy (breakEven opt)

/-- Equal keys must preserve every admitted continuation's observation. -/
theorem contextual_key_iff {X K C O : Type*} (key : X → K) (observe : C → X → O) :
    SoundKey key (fun x c => observe c x) ↔ ∀ c, SoundKey key (observe c) := by
  constructor
  · intro h c x y same
    exact congrFun (h x y same) c
  · intro h x y same
    exact funext fun c => h c x y same

/-- The contextual observation itself realizes the coarsest partition.
This is a specification of equality, not a cheap way of computing a key. -/
theorem contextual_kernel {X K C O : Type*} (key : X → K) (observe : C → X → O) :
    (∀ c, SoundKey key (observe c)) ↔
      ∀ x y, key x = key y → (fun c => observe c x) = (fun c => observe c y) :=
  (contextual_key_iff key observe).symm

/-- Prices on a fixed sequence of opportunities for one already-computed
answer. The two traces are aligned at demand boundaries. Recompute and
serve costs can vary from one demand to the next. -/
structure Interval where
  cold : ℕ
  overhead : ℕ
  repeats : List (ℕ × ℕ)
deriving Repr

def Interval.plain (i : Interval) := i.cold + (i.repeats.map Prod.fst).sum
def Interval.retain (i : Interval) := i.cold + i.overhead + (i.repeats.map Prod.snd).sum

theorem retain_wins_iff (i : Interval) :
    i.retain < i.plain ↔
      i.overhead + (i.repeats.map Prod.snd).sum < (i.repeats.map Prod.fst).sum := by
  simp [Interval.retain, Interval.plain, Nat.add_assoc]

/-- With independent intervals and no shared capacity or setup cost, the
cheapest choice in each interval is globally optimal among all binary choices. -/
def scheduleCost : List Interval → (Interval → Bool) → ℕ
  | [], _ => 0
  | i :: rest, choose => (if choose i then i.retain else i.plain) + scheduleCost rest choose

def preferRetention (i : Interval) : Bool := decide (i.retain < i.plain)

theorem preferRetention_minimal (ds : List Interval) (choose : Interval → Bool) :
    scheduleCost ds preferRetention ≤ scheduleCost ds choose := by
  induction ds with
  | nil => rfl
  | cons i rest ih =>
    simp only [scheduleCost]
    apply Nat.add_le_add _ ih
    cases choose i <;> by_cases h : i.retain < i.plain <;> simp [preferRetention, h] <;> omega

theorem constant_break_even (cold overhead repeats body hit : ℕ) (h : hit ≤ body) :
    cold + overhead + repeats * hit < cold + repeats * body ↔
      overhead < repeats * (body - hit) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [Nat.mul_add]
  omega

/-- Unit marginal saving, fixed purchase price, no eviction, and common
costs charged to both policies. This is the rent-or-buy comparison, not a
claim for arbitrary online table admission. -/
theorem threshold_two_competitive (common opportunities price : ℕ) :
    common + breakEven opportunities price price ≤ 2 * (common + opt opportunities price) := by
  have h := Mettapedia.Machines.Order.RentOrBuy.breakEven_le_two_opt opportunities price
  omega

/-- Even granting an available result at the first repeat, buying then
has no uniform competitive factor when the price varies. One common
cold computation and one subsequent opportunity suffice. -/
theorem first_repeat_unbounded (factor : ℕ) :
    ∃ price : ℕ, factor * (1 + opt 1 price) < 1 + breakEven 1 0 price := by
  refine ⟨2 * factor + 1, ?_⟩
  simp [opt, breakEven]
  omega

/-! In the independent black-box demand model, the only way to learn an
answer is to evaluate its key. A hit can use an answer already learned.
There is no capacity bound, only completed answers, and no invalidation. -/
namespace BlackBox
variable {K : Type*} [DecidableEq K]

/-- A legal schedule, indexed by its initial known keys, required demands,
and list of evaluations actually paid for. A recomputation is always legal. -/
inductive Schedule : Finset K → List K → List K → Prop where
  | nil (seen : Finset K) : Schedule seen [] []
  | hit {seen k demands work} : k ∈ seen → Schedule seen demands work →
      Schedule seen (k :: demands) work
  | evaluate {seen k demands work} : Schedule (insert k seen) demands work →
      Schedule seen (k :: demands) (k :: work)

theorem Schedule.cover {seen : Finset K} {demands work : List K} (p : Schedule seen demands work) :
    ∀ k ∈ demands, k ∈ seen ∨ k ∈ work := by
  induction p with
  | nil => simp
  | hit known _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact Or.inl known
    · exact ih x later
  | evaluate _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact Or.inr (List.mem_cons_self ..)
    · rcases ih x later with found | paid
      · rcases Finset.mem_insert.mp found with rfl | known
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl known
      · exact Or.inr (List.mem_cons_of_mem _ paid)

/-- There is a legal schedule attaining one evaluation per as-yet unknown
demanded key. Hits are considered in order; no demands are fabricated. -/
theorem achievable (seen : Finset K) (ds : List K) :
    ∃ work, Schedule seen ds work ∧ work.Nodup ∧ work.toFinset = ds.toFinset \ seen := by
  induction ds generalizing seen with
  | nil => exact ⟨[], .nil _, by simp, by simp⟩
  | cons k ds ih =>
    by_cases h : k ∈ seen
    · obtain ⟨w, legal, nd, hw⟩ := ih seen
      refine ⟨w, .hit h legal, nd, ?_⟩
      rw [hw]
      ext x
      simp
      grind
    · obtain ⟨w, legal, nd, hw⟩ := ih (insert k seen)
      refine ⟨k :: w, .evaluate legal, List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
      · intro mem
        have := List.mem_toFinset.mpr mem
        rw [hw] at this
        simp at this
      · simp only [List.toFinset_cons, hw]
        ext x
        simp
        grind

/-- The minimum number of body evaluations, not a time bound. -/
theorem optimal_count (seen : Finset K) (ds : List K) :
    (∃ w, Schedule seen ds w ∧ w.length = (ds.toFinset \ seen).card) ∧
      ∀ w, Schedule seen ds w → (ds.toFinset \ seen).card ≤ w.length := by
  obtain ⟨w, legal, nd, hw⟩ := achievable seen ds
  refine ⟨⟨w, legal, by rw [← hw, List.toFinset_card_of_nodup nd]⟩, ?_⟩
  intro other schedule
  apply le_trans (Finset.card_le_card ?_) (List.toFinset_card_le (l := other))
  intro x hx
  obtain ⟨mem, unknown⟩ := Finset.mem_sdiff.mp hx
  exact List.mem_toFinset.mpr ((schedule.cover x (List.mem_toFinset.mp mem)).resolve_left unknown)
end BlackBox

/-- For recursive programs the demand trace can change on a hit. Count the
plain call tree and the actual filled ledger, using exclusive body costs
and charging lookup on every lookup, not just on hits. -/
theorem recursive_comparison {X K O : Type*} [DecidableEq K]
    (R : Recursion X O) (key : X → K) (sound : SoundKey key R.eval) (x : X)
    (body : X → ℕ) (lookup insert other : ℕ) :
    let filled := R.fill key x Recursion.Ledger.empty
    filled.1 = R.eval x ∧
      (((filled.2.missed.map body).sum + filled.2.lookups * lookup +
         filled.2.missed.length * insert + other < ((R.callList x).map body).sum) ↔
       (filled.2.lookups * lookup + filled.2.missed.length * insert + other <
         ((R.callList x).map body).sum - (filled.2.missed.map body).sum)) := by
  dsimp only
  exact ⟨R.fill_eval key sound x, by omega⟩

/-! Same observed value is not the same as a completed entry. -/
def countdownBody : ℕ → Calls ℕ ℕ ℕ
  | 0 => .pure 7
  | n+1 => .call n fun a => .pure a

def countdown : Recursion ℕ ℕ where
  below := (· < ·)
  wf := wellFounded_lt
  body := countdownBody
  decreasing
    | 0 => .pure _
    | n+1 => .call (by omega) fun _ => .pure _

private theorem countdown_value : countdown.eval = fun _ => 7 := by
  symm
  apply Recursion.eval_unique
  intro n
  cases n <;> rfl

theorem sound_class_reentered :
    SoundKey (fun _ : ℕ => ()) countdown.eval ∧
    (countdown.fill (fun _ => ()) 1 Recursion.Ledger.empty).2.missed = [1, 0] := by
  constructor
  · rw [countdown_value]
    intro _ _ _
    rfl
  · rw [countdown.fill_miss _ (by rfl)]
    simp only [countdown, countdownBody, Calls.thread]
    rw [Recursion.fill_miss _ _ (by rfl)]
    rfl

example : (Interval.mk 10 5 [(10, 2)]).retain < (Interval.mk 10 5 [(10, 2)]).plain := by decide
example : ¬ (Interval.mk 10 9 [(10, 2)]).retain < (Interval.mk 10 9 [(10, 2)]).plain := by decide

#print axioms contextual_kernel
#print axioms preferRetention_minimal
#print axioms constant_break_even
#print axioms threshold_two_competitive
#print axioms first_repeat_unbounded
#print axioms BlackBox.optimal_count
#print axioms recursive_comparison
#print axioms sound_class_reentered
end Mettapedia.GSLT.Memo.ReuseEconomics
