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

/-! A finite batch, with an initially empty table and a proposed key.
Inspecting the keys can itself be expensive. Before inspection we know
only the length. After paying for inspection we know the exact number
of distinct keys. Only then need we decide whether to pay for admission.
All costs use one unit, with uniform rates within the batch. -/

namespace Batch

structure Prices where
  setup : ℕ
  inspect : ℕ
  body : ℕ
  keep : ℕ
  hit : ℕ

inductive Route where
  | skip | direct | reuse | refused
  deriving DecidableEq

namespace Prices

variable (p : Prices)

def plain (n : ℕ) := n * p.body

def remaining (n d : ℕ) :=
  p.setup + d * (p.body + p.keep) + (n - d) * p.hit

/-- The cheaper of the two extremes, all equal and all distinct. -/
def best (n : ℕ) :=
  if n = 0 ∨ p.body + p.keep < p.hit then n else 1

def choose (n d : ℕ) (accepted : Bool) : Route :=
  if n * p.inspect + p.remaining n (p.best n) < p.plain n then
    if p.remaining n d < p.plain n then
      if accepted then .reuse else .refused
    else .direct
  else .skip

def cost (n d : ℕ) : Route → ℕ
  | .skip => p.plain n
  | .direct => n * p.inspect + p.plain n
  | .reuse => n * p.inspect + p.remaining n d
  | .refused => n * p.inspect + p.setup + p.plain n

def oracle (n d : ℕ) (accepted : Bool) : ℕ :=
  if accepted then min (p.plain n) (n * p.inspect + p.remaining n d)
  else p.plain n

private theorem exchange {n a b : ℕ} (le : a ≤ b) (fits : b ≤ n) :
    p.remaining n a + (b - a) * (p.body + p.keep) =
      p.remaining n b + (b - a) * p.hit := by
  have split : n - a = n - b + (b - a) := by omega
  have rise : b * (p.body + p.keep) =
      a * (p.body + p.keep) + (b - a) * (p.body + p.keep) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le le]
  unfold remaining
  rw [split, Nat.add_mul, rise]
  omega

theorem best_le {n d : ℕ} (fits : d ≤ n) (nonempty : 0 < n → 0 < d) :
    p.remaining n (p.best n) ≤ p.remaining n d := by
  unfold best
  split
  · next h =>
      rcases h with rfl | cheaper
      · have : d = 0 := by omega
        exact this ▸ Nat.le_refl _
      · have step := Nat.mul_le_mul_left (n - d) cheaper.le
        have := p.exchange fits (Nat.le_refl n)
        omega
  · next h =>
      have first : 1 ≤ d := by omega
      have step := Nat.mul_le_mul_left (d - 1) (show p.hit ≤ p.body + p.keep by omega)
      have := p.exchange first fits
      omega

/-- A declined proof can waste both the inspection and the check. Even
then the total is at most twice the better legal plan in hindsight. -/
theorem competitive {n d : ℕ} (fits : d ≤ n) (nonempty : 0 < n → 0 < d)
    (accepted : Bool) :
    p.cost n d (p.choose n d accepted) ≤ 2 * p.oracle n d accepted := by
  have best := p.best_le fits nonempty
  have setup : p.setup ≤ p.remaining n (p.best n) := by unfold remaining; omega
  cases accepted <;> unfold choose oracle <;> split_ifs <;> simp only [cost] <;> omega

/-- A proof that identifies a single key would save exactly n body
evaluations on n+1 rows. If their value exceeds the other charges,
the search is worth trying, whatever its eventual verdict. -/
theorem one_key (n : ℕ) (accepted : Bool) :
    p.choose (n + 1) 1 accepted =
      if p.setup + (n + 1) * p.inspect + p.keep + n * p.hit < n * p.body
        then if accepted then .reuse else .refused
        else .skip := by
  have lower := p.best_le (show 1 ≤ n + 1 by omega) (by omega)
  have gain : (n + 1) * p.inspect + p.remaining (n + 1) 1 < p.plain (n + 1) ↔
      p.setup + (n + 1) * p.inspect + p.keep + n * p.hit < n * p.body := by
    simp only [plain, remaining, Nat.add_sub_cancel, Nat.one_mul, Nat.add_mul]
    omega
  have cases' : p.best (n + 1) = 1 ∨
      p.plain (n + 1) ≤ p.remaining (n + 1) (p.best (n + 1)) := by
    unfold best
    split
    · right
      simp only [plain, remaining, Nat.mul_add]
      omega
    · exact Or.inl rfl
  simp only [← gain, choose]
  rcases cases' with eq | full
  · rw [eq]
    split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

/-- With n+2 distinct keys the ratio can be 2 - 1/(n+1).
Even a perfect decision after inspection cannot recover its cost. -/
theorem distinct_penalty (n : ℕ) :
    let q : Prices := ⟨0, n, n + 1, 0, 0⟩
    q.choose (n + 2) (n + 2) true = .direct ∧
    q.cost (n + 2) (n + 2) .direct + (n + 2) = 2 * q.oracle (n + 2) (n + 2) true := by
  simp [choose, best, remaining, plain, cost, oracle, Nat.mul_add]
  omega

/-! ### Repeated requests for a single factorization

An opportunity is the nonnegative saving of using an already checked
law once. The caller can still compute directly on an unprofitable
request. The analysis below prices one attempt per unchanged method,
with a fixed setup charge, known marginal savings and no partial hits.
Every request can have a different size. -/

def gain (n : ℕ) :=
  p.plain n - (n * p.inspect + ({p with setup := 0} : Prices).remaining n (p.best n))

/-- The arithmetic of the split example counts one saved call per cell.
Even the all-distinct price can be ignored if the hit price is too high. -/
theorem gain_cuts (n : ℕ) :
    p.gain (n + 1) = n * p.body - ((n + 1) * p.inspect + p.keep + n * p.hit) := by
  unfold gain best
  split
  · next h =>
      have hit : p.body ≤ p.hit := by omega
      have := Nat.mul_le_mul_left n hit
      simp only [plain, remaining, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
  · simp only [plain, remaining, Nat.add_sub_cancel, Nat.one_mul, Nat.add_mul]
    omega

/-- Some means defer and carry the unspent threshold. None means try
the proof now, before executing the current request. -/
def debit (left n : ℕ) : Option ℕ :=
  let direct := p.plain n
  let best := n * p.inspect + ({p with setup := left} : Prices).remaining n (p.best n)
  if direct ≤ best then some (min left (best - direct)) else none

theorem debit_eq (left n : ℕ) :
    p.debit left n = if p.gain n ≤ left then some (left - p.gain n) else none := by
  have fill : n * p.inspect + ({p with setup := left} : Prices).remaining n (p.best n) =
      n * p.inspect + ({p with setup := 0} : Prices).remaining n (p.best n) + left := by
    simp only [remaining]
    omega
  have step (direct cost : ℕ) :
      (if direct ≤ cost + left then some (min left (cost + left - direct)) else none) =
      (if direct - cost ≤ left then some (left - (direct - cost)) else none) := by
    by_cases ok : direct ≤ cost + left
    · have fits : direct - cost ≤ left := by omega
      simp only [ok, fits, ↓reduceIte, Option.some.injEq]
      by_cases helps : direct ≤ cost
      · rw [min_eq_left (by omega)]
        omega
      · rw [min_eq_right (by omega)]
        omega
    · have large : ¬direct - cost ≤ left := by omega
      simp [ok, large]
  simp only [debit, fill, gain]
  exact step _ _

/-- Every unfinished prefix has exactly this balance. In particular a
tie, an empty request or an expensive key cannot by itself trigger work. -/
theorem balance (left : ℕ) (ns : List ℕ) :
    ns.foldlM p.debit left =
      if (ns.map p.gain).sum ≤ left then some (left - (ns.map p.gain).sum) else none := by
  induction ns generalizing left with
  | nil => simp
  | cons n ns ih =>
    simp only [List.foldlM_cons, debit_eq, List.map_cons, List.sum_cons]
    split
    · change ns.foldlM p.debit (left - p.gain n) = _
      rw [ih]
      split_ifs <;> first | rfl | omega | exact congrArg some (by omega)
    · change none = _
      split <;> first | rfl | omega

/-- Cost above the per-request minimum, with delay counted in requests
served directly while waiting. A failed attempt pays both setup and
all direct costs. It is not retried. -/
def spent (accepted : Bool) (delay left : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: ns =>
    match p.debit left n with
    | some rest => p.gain n + spent accepted delay rest ns
    | none => p.setup + (if accepted then (((n :: ns).take delay).map p.gain).sum
                          else p.gain n + (ns.map p.gain).sum)

private theorem spent_le (accepted : Bool) (left : ℕ) (ns : List ℕ) :
    p.spent accepted 0 left ns ≤
      if accepted then breakEven (ns.map p.gain).sum left p.setup
      else (ns.map p.gain).sum + (if left < (ns.map p.gain).sum then p.setup else 0) := by
  induction ns generalizing left with
  | nil => simp [spent, breakEven]
  | cons n ns ih =>
    have step := ih (left - p.gain n)
    cases accepted <;>
      simp only [spent, debit_eq, breakEven, List.take_zero, List.map_nil, List.sum_nil,
        List.map_cons, List.sum_cons,
        Bool.false_eq_true, ↓reduceIte] at step ⊢ <;>
      split_ifs at step ⊢ <;> simp only <;> omega

/-- When checking finishes on the triggering request, no forecast of
the number of requests is needed. Compare with the better feasible
choice for every finite prefix. -/
theorem repeated (common : ℕ) (accepted : Bool) (ns : List ℕ) :
    common + p.spent accepted 0 p.setup ns ≤
      2 * (common + if accepted then opt (ns.map p.gain).sum p.setup else (ns.map p.gain).sum) := by
  have bound := p.spent_le accepted p.setup ns
  cases accepted
  · simp only [Bool.false_eq_true, ↓reduceIte] at bound ⊢
    split at bound <;> omega
  · exact (Nat.add_le_add_left bound common).trans (threshold_two_competitive _ _ _)

/-- The budget crosses on precisely the first request after `early`,
if any. While a successful proof is pending, the only extra cost is
the saving forfeited on those requests. All delays have the same cut. -/
theorem paused_cost (left : ℕ) (ns : List ℕ) :
    ∃ early later, ns = early ++ later ∧ (early.map p.gain).sum ≤ left ∧
      (∀ m ms, later = m :: ms → left < (early.map p.gain).sum + p.gain m) ∧
      ∀ delay, p.spent true delay left ns =
        p.spent true 0 left ns + ((later.take delay).map p.gain).sum := by
  induction ns generalizing left with
  | nil => exact ⟨[], [], by simp [spent]⟩
  | cons n ns ih =>
    by_cases small : p.gain n ≤ left
    · obtain ⟨early, later, eq, low, high, cost⟩ := ih (left - p.gain n)
      refine ⟨n :: early, later, by rw [eq, List.cons_append], ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        omega
      · intro m ms split
        have := high m ms split
        simp only [List.map_cons, List.sum_cons]
        omega
      · intro delay
        simp only [spent, debit_eq, small, ↓reduceIte]
        rw [cost delay, Nat.add_assoc]
    · refine ⟨[], n :: ns, rfl, by simp, ?_, ?_⟩
      · rintro m ms eq
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        simpa using Nat.lt_of_not_ge small
      · intro delay
        simp [spent, debit_eq, small]

end Prices

variable {X K O : Type*} [DecidableEq K]

/-- The number priced by the policy is the actual number of cold
evaluations in ordered sharing, including when inputs repeat. -/
theorem distinct_count (key : X → K) (obs : X → O) (xs : List X) :
    (batch key obs Table.empty xs).2.length = (xs.map key).toFinset.card := by
  have nd : (batch key obs Table.empty xs).2.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro k
    rw [batch_count]
    split <;> omega
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext k
  rw [List.mem_toFinset, List.mem_toFinset, ← List.count_pos_iff, batch_count]
  simp [Table.empty]
  split <;> simp_all

/-- Permission concerns the observation itself. Even an inaccurate price
cannot license an unsound key. The cost bound uses the supplied rates. -/
theorem observations (p : Prices) (key : X → K) (obs : X → O)
    (accepted : Bool) (permit : accepted = true → SoundKey key obs) (xs : List X) :
    let d := (xs.map key).toFinset.card
    let route := p.choose xs.length d accepted
    (if route = .reuse then (batch key obs Table.empty xs).1 else xs.map obs) = xs.map obs ∧
      p.cost xs.length d route ≤ 2 * p.oracle xs.length d accepted := by
  dsimp only
  constructor
  · split
    · next paid =>
        have yes : accepted = true := by
          unfold Prices.choose at paid
          split_ifs at paid
          simp_all
        exact batch_observations (permit yes) (coherent_empty key obs) xs
    · rfl
  · apply p.competitive
    · simpa using List.toFinset_card_le (l := xs.map key)
    · intro h
      cases xs with
      | nil => simp at h
      | cons x xs =>
        exact Finset.card_pos.mpr ⟨key x, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩

end Batch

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
#print axioms Batch.Prices.competitive
#print axioms Batch.Prices.one_key
#print axioms Batch.Prices.gain_cuts
#print axioms Batch.Prices.balance
#print axioms Batch.Prices.repeated
#print axioms Batch.Prices.paused_cost
#print axioms Batch.Prices.distinct_penalty
#print axioms Batch.distinct_count
#print axioms Batch.observations
#print axioms recursive_comparison
#print axioms sound_class_reentered
end Mettapedia.GSLT.Memo.ReuseEconomics
