module

public import Mettapedia.GSLT.Memo.Recursion
public import Mettapedia.Computability.CellularAutomata.Wolfram
public import Mathlib.Data.Finset.Prod

/-!
# Doubling: `2 ^ k` steps of a deterministic step, memoized

The temporal half of Hashlife. To advance a state `2 ^ (k + 1)` steps, advance it `2 ^ k` steps twice
(`recursion`: one call at level `k` for the state, a second for its result). The value is the iterate
(`eval_eq`), and the report's structural `doubling` with a table is the general recursion with a table
(`doubling_eq_evalWith`), so a sound table changes no result (`doubling_eq`).

## Cost

Keys are a level and a **hash-consed** state: the state's identity under an injective `intern`, so comparing
two keys compares a number and an identity (`key`). Counts:

* **without a table** the body is evaluated `2 ^ (k + 1) - 1` times (`length_callList`), `2 ^ k` of them at
  level zero, one step each (`applications_eq`);
* **with the table filled as it runs**, on an orbit with transient `τ` and period `p`, at most
  `(k + 1) * (τ + p)` bodies are evaluated, with at most two lookups per evaluation and one more
  (`fill_cost`). The cost is logarithmic in the horizon `2 ^ k` once states repeat.

## Controls

* **No repeat, no saving.** When the first `2 ^ k` states of the orbit are distinct, no two nodes of the call tree
  share a key (`nodup_callList`), so the table makes no hit and costs one lookup and one insertion per node on top
  of the plain recursion (`fill_no_saving`). Rule 30 on a ring of four cells from one live cell has eight distinct
  states (`rule30_ring4_distinct`); at `k = 3` all 15 nodes miss (`rule30_ring4_no_saving`).
* **A key without the level is unsound** (`levelless_key_wrong`): the state alone does not determine its advance.
* **Positive**: Rule 110 on the same ring repeats after two states with period two (`rule110_ring4_orbit`); at
  `k = 20` the table evaluates at most 84 bodies, against `2 ^ 21 - 1` without it (`rule110_ring4_cost`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.Doubling

open Mettapedia.GSLT.Dynamics.MemoizationObserver
open Mettapedia.Computability.CellularAutomata
open Recursion (Ledger)

universe u uI

variable {σ : Type u} (next : σ → σ)

/-- **The body of doubling**: one step at level zero; at level `k + 1`, the level-`k` advance of the level-`k`
advance. -/
def body : ℕ × σ → Calls (ℕ × σ) σ σ
  | (0, s) => .pure (next s)
  | (k + 1, s) => .call (k, s) fun m => .call (k, m) .pure

/-- **Doubling as a recursion**, by level. -/
def recursion : Recursion (ℕ × σ) σ where
  below a b := a.1 < b.1
  wf := InvImage.wf Prod.fst wellFounded_lt
  body := body next
  decreasing := by
    rintro ⟨_ | k, s⟩
    · exact .pure _
    · exact .call (Nat.lt_succ_self k) fun _ => .call (Nat.lt_succ_self k) fun _ => .pure _

theorem trace_zero (f : ℕ × σ → σ) (s : σ) : ((recursion next).body (0, s)).trace f = [] := rfl

theorem trace_succ (f : ℕ × σ → σ) (k : ℕ) (s : σ) :
    ((recursion next).body (k + 1, s)).trace f = [(k, s), (k, f (k, s))] := rfl

/-- **Doubling computes the iterate.** -/
theorem eval_eq (k : ℕ) (s : σ) : (recursion next).eval (k, s) = next^[2 ^ k] s := by
  induction k generalizing s with
  | zero => rw [Recursion.eval_eq]; rfl
  | succ k ih =>
      rw [Recursion.eval_eq]
      show (recursion next).eval (k, (recursion next).eval (k, s)) = _
      rw [ih, ih, ← Function.iterate_add_apply, pow_succ, mul_two]

/-! ## The structural form with a table -/

/-- A table of advances by level and state, as a table of the general recursion. -/
def memoTable (memo : ℕ → σ → Option σ) : Table (ℕ × σ) σ := fun ks => memo ks.1 ks.2

/-- **Doubling with a table**, by structural recursion on the level. -/
def doubling (memo : ℕ → σ → Option σ) : ℕ → σ → σ
  | 0, s => (memo 0 s).getD (next s)
  | k + 1, s => (memo (k + 1) s).getD (doubling memo k (doubling memo k s))

/-- The structural form is the general recursion with a table keyed by level and state. -/
theorem doubling_eq_evalWith (memo : ℕ → σ → Option σ) (k : ℕ) (s : σ) :
    doubling next memo k s = (recursion next).evalWith id (memoTable memo) (k, s) := by
  induction k generalizing s with
  | zero => rw [Recursion.evalWith_apply]; rfl
  | succ k ih =>
      rw [Recursion.evalWith_apply]
      show (memo (k + 1) s).getD (doubling next memo k (doubling next memo k s)) =
        (memo (k + 1) s).getD ((recursion next).evalWith id (memoTable memo)
          (k, (recursion next).evalWith id (memoTable memo) (k, s)))
      rw [ih, ih]

/-- **A sound table changes no result of doubling.** -/
theorem doubling_eq {memo : ℕ → σ → Option σ} (sound : ∀ k s v, memo k s = some v → v = next^[2 ^ k] s)
    (k : ℕ) (s : σ) : doubling next memo k s = next^[2 ^ k] s := by
  rw [doubling_eq_evalWith, Recursion.evalWith_eq, eval_eq]
  intro ks o found x same
  subst same
  rw [eval_eq]
  exact (sound x.1 x.2 o found).symm

/-! ## Keys on hash-consed states -/

/-- **The key of a level and a state**: the level and the state's identity. -/
def key {I : Type uI} (intern : σ → I) (ks : ℕ × σ) : ℕ × I := (ks.1, intern ks.2)

theorem key_injective {I : Type uI} {intern : σ → I} (inj : Function.Injective intern) :
    Function.Injective (key intern) := by
  rintro ⟨k, s⟩ ⟨k', s'⟩ same
  simp only [key, Prod.mk.injEq] at same
  rw [same.1, inj same.2]

theorem soundKey_key {I : Type uI} {intern : σ → I} (inj : Function.Injective intern) :
    SoundKey (key intern) (recursion next).eval :=
  fun _ _ same => by rw [key_injective inj same]

/-! ## Cost without a table -/

theorem callList_zero (s : σ) : (recursion next).callList (0, s) = [(0, s)] := by
  rw [Recursion.callList_eq, trace_zero]; rfl

theorem callList_succ (k : ℕ) (s : σ) :
    (recursion next).callList (k + 1, s) =
      (k + 1, s) :: ((recursion next).callList (k, s) ++ (recursion next).callList (k, next^[2 ^ k] s)) := by
  rw [Recursion.callList_eq, trace_succ, eval_eq]
  simp

/-- **Without a table the body is evaluated `2 ^ (k + 1) - 1` times.** -/
theorem length_callList (k : ℕ) (s : σ) : ((recursion next).callList (k, s)).length = 2 ^ (k + 1) - 1 := by
  induction k generalizing s with
  | zero => rw [callList_zero]; rfl
  | succ k ih =>
      rw [callList_succ, List.length_cons, List.length_append, ih, ih, pow_succ 2 (k + 1)]
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      omega

/-- **Without a table the step is applied `2 ^ k` times**: one per body at level zero. -/
theorem applications_eq (k : ℕ) (s : σ) :
    (((recursion next).callList (k, s)).filter fun y => y.1 == 0).length = 2 ^ k := by
  induction k generalizing s with
  | zero => rw [callList_zero]; rfl
  | succ k ih =>
      rw [callList_succ]
      simp only [List.filter_cons, List.filter_append, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte,
        List.length_append, ih, pow_succ, mul_two]

/-! ## Cost with the table filled as it runs -/

/-- **The inputs the run reaches are levels at most `k` and states of the orbit.** -/
theorem reaches_orbit {k : ℕ} {s : σ} {y : ℕ × σ} (h : (recursion next).Reaches (k, s) y) :
    y.1 ≤ k ∧ ∃ i, y.2 = next^[i] s := by
  induction h with
  | refl => exact ⟨le_rfl, 0, rfl⟩
  | @tail b c _ step ih =>
      obtain ⟨level, i, state⟩ := ih
      obtain ⟨_ | j, t⟩ := b
      · simp [Recursion.CallsAt, trace_zero] at step
      · simp only [Recursion.CallsAt, trace_succ, List.mem_cons, List.not_mem_nil, or_false] at step
        simp only at level state
        rcases step with rfl | rfl
        · exact ⟨by simp only; omega, i, state⟩
        · refine ⟨by simp only; omega, 2 ^ j + i, ?_⟩
          simp only
          rw [eval_eq, state, Function.iterate_add_apply]

/-- **On an orbit with transient `τ` and period `p`, every state is one of the first `τ + p`.** -/
theorem iterate_mem_orbit {s : σ} {τ p : ℕ} (hp : 0 < p) (orbit : next^[τ + p] s = next^[τ] s) :
    ∀ i, ∃ i' < τ + p, next^[i] s = next^[i'] s := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      by_cases small : i < τ + p
      · exact ⟨i, small, rfl⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + (τ + p) := ⟨i - (τ + p), by omega⟩
        obtain ⟨i', lt, same⟩ := ih (j + τ) (by omega)
        refine ⟨i', lt, ?_⟩
        rw [← same, Function.iterate_add_apply, orbit, ← Function.iterate_add_apply]

/-- Every body of doubling makes at most two calls. -/
theorem body_atMost (ks : ℕ × σ) : ((recursion next).body ks).AtMost 2 := by
  obtain ⟨_ | k, s⟩ := ks
  · exact .pure 2 _
  · exact .call fun _ => .call fun _ => .pure 0 _

/-- **Doubling with a table filled as it runs**, keyed by level and hash-consed state: on an orbit with transient
`τ` and period `p`, the result is the iterate, at most `(k + 1) * (τ + p)` bodies are evaluated, and the lookups
are at most two per evaluation and one more. -/
theorem fill_cost [DecidableEq σ] {I : Type uI} [DecidableEq I] (intern : σ → I) (inj : Function.Injective intern)
    (s : σ) {τ p : ℕ} (hp : 0 < p) (orbit : next^[τ + p] s = next^[τ] s) (k : ℕ) :
    ((recursion next).fill (key intern) (k, s) Ledger.empty).1 = next^[2 ^ k] s ∧
      ((recursion next).fill (key intern) (k, s) Ledger.empty).2.missed.length ≤ (k + 1) * (τ + p) ∧
      ((recursion next).fill (key intern) (k, s) Ledger.empty).2.lookups ≤ 1 + 2 * ((k + 1) * (τ + p)) := by
  have sound : SoundKey (fun y : Subtype (fun _ : ℕ × σ => True) => key intern y.1)
      (fun y => (recursion next).eval y.1) := fun a b same => soundKey_key next inj a.1 b.1 same
  have closed : ∀ x : ℕ × σ, True → ∀ y, (recursion next).CallsAt x y → True := fun _ _ _ _ => trivial
  have misses : ((recursion next).fill (key intern) (k, s) Ledger.empty).2.missed.length ≤ (k + 1) * (τ + p) := by
    refine ((recursion next).fill_misses_le (key intern) (fun _ => True) closed sound trivial
      (Finset.range (k + 1) ×ˢ (Finset.range (τ + p)).image fun i => next^[i] s) ?_).trans ?_
    · intro y reach
      obtain ⟨level, i, state⟩ := reaches_orbit next reach
      obtain ⟨i', lt, same⟩ := iterate_mem_orbit next hp orbit i
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_image]
      exact ⟨by omega, i', lt, by rw [state, same]⟩
    · rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (Finset.card_range _).le)
  refine ⟨?_, misses, ?_⟩
  · rw [(recursion next).fill_eval (key intern) (soundKey_key next inj), eval_eq]
  · exact ((recursion next).fill_lookups_le (key intern) (fun _ => True) closed sound trivial 2
      (body_atMost next)).trans (by omega)

/-! ## No repeat, no saving -/

/-- The nodes of the call tree at `(k, next^[a] s)` are levels at most `k` and states at offsets below `2 ^ k`. -/
theorem mem_callList {s : σ} : ∀ {k a : ℕ} {y : ℕ × σ}, y ∈ (recursion next).callList (k, next^[a] s) →
    ∃ j o, y = (j, next^[a + o] s) ∧ j ≤ k ∧ o < 2 ^ k
  | 0, a, y, member => by
      rw [callList_zero, List.mem_singleton] at member
      exact ⟨0, 0, member, le_rfl, by simp⟩
  | k + 1, a, y, member => by
      rw [callList_succ, List.mem_cons, List.mem_append] at member
      rcases member with rfl | member | member
      · exact ⟨k + 1, 0, rfl, le_rfl, Nat.two_pow_pos _⟩
      · obtain ⟨j, o, rfl, level, offset⟩ := mem_callList member
        exact ⟨j, o, rfl, by omega, offset.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
      · rw [← Function.iterate_add_apply] at member
        obtain ⟨j, o, rfl, level, offset⟩ := mem_callList member
        refine ⟨j, 2 ^ k + o, ?_, by omega, ?_⟩
        · rw [show 2 ^ k + a + o = a + (2 ^ k + o) by omega]
        · rw [pow_succ]
          generalize 2 ^ k = d at *
          omega

/-- **Distinct states give distinct keys**: when the first `2 ^ K` states of the orbit are distinct, no two nodes
of the call tree at `(K, s)` coincide. -/
theorem nodup_callList {s : σ} {K : ℕ}
    (distinct : ∀ i i', i < 2 ^ K → i' < 2 ^ K → next^[i] s = next^[i'] s → i = i') :
    ∀ k a, a + 2 ^ k ≤ 2 ^ K → ((recursion next).callList (k, next^[a] s)).Nodup := by
  intro k
  induction k with
  | zero => intro a _; rw [callList_zero]; exact List.nodup_singleton _
  | succ k ih =>
      intro a fits
      have half : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      rw [half] at fits
      rw [callList_succ, ← Function.iterate_add_apply]
      have first : a + 2 ^ k ≤ 2 ^ K := by generalize 2 ^ k = d at *; generalize 2 ^ K = D at *; omega
      have second : 2 ^ k + a + 2 ^ k ≤ 2 ^ K := by
        generalize 2 ^ k = d at *; generalize 2 ^ K = D at *; omega
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨ih a first, ih (2 ^ k + a) second, ?_⟩⟩
      · intro member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨j, o, same, level, -⟩ := mem_callList next member
          simp only [Prod.mk.injEq] at same; omega
        · obtain ⟨j, o, same, level, -⟩ := mem_callList next member
          simp only [Prod.mk.injEq] at same; omega
      · intro y first y' second same
        subst same
        obtain ⟨j, o, rfl, -, offset⟩ := mem_callList next first
        obtain ⟨j', o', same, -, offset'⟩ := mem_callList next second
        simp only [Prod.mk.injEq] at same
        have firstLt : a + o < 2 ^ K := by generalize 2 ^ k = d at *; generalize 2 ^ K = D at *; omega
        have secondLt : 2 ^ k + a + o' < 2 ^ K := by
          generalize 2 ^ k = d at *; generalize 2 ^ K = D at *; omega
        have := distinct (a + o) (2 ^ k + a + o') firstLt secondLt same.2
        generalize 2 ^ k = d at *
        omega

/-- **No repeat, no saving.** When the first `2 ^ k` states of the orbit are distinct, the table filled as the run
goes makes no hit: it evaluates the body `2 ^ (k + 1) - 1` times, as the plain recursion does, and pays one
lookup and one insertion per evaluation on top. -/
theorem fill_no_saving [DecidableEq σ] {I : Type uI} [DecidableEq I] (intern : σ → I)
    (inj : Function.Injective intern) (s : σ) (k : ℕ)
    (distinct : ∀ i i', i < 2 ^ k → i' < 2 ^ k → next^[i] s = next^[i'] s → i = i')
    (bodyCost lookupCost insertCost : ℕ) :
    ((recursion next).fill (key intern) (k, s) Ledger.empty).2.missed.length = 2 ^ (k + 1) - 1 ∧
      ((recursion next).fill (key intern) (k, s) Ledger.empty).2.lookups =
        ((recursion next).fill (key intern) (k, s) Ledger.empty).2.missed.length ∧
      ((recursion next).fill (key intern) (k, s) Ledger.empty).2.missed.length * bodyCost +
          ((recursion next).fill (key intern) (k, s) Ledger.empty).2.lookups * lookupCost +
          ((recursion next).fill (key intern) (k, s) Ledger.empty).2.missed.length * insertCost =
        (2 ^ (k + 1) - 1) * bodyCost + (2 ^ (k + 1) - 1) * (lookupCost + insertCost) := by
  have nodup : ((recursion next).callList (k, s)).Nodup := nodup_callList next distinct k 0 (by omega)
  have keys : (((recursion next).callList (k, s)).map (key intern)).Nodup := nodup.map (key_injective inj)
  obtain ⟨count, hits, cost⟩ :=
    (recursion next).fill_cost_no_repeats (key intern) (k, s) keys bodyCost lookupCost insertCost
  rw [length_callList] at count cost
  exact ⟨count, hits, cost⟩

/-! ## Controls on a ring of four cells -/

/-- One live cell, the last of four. -/
def lastOfFour : ZMod 4 → Bool := fun k => k == 3

/-- The four cells of a ring state, in order. -/
def cells (ring : ZMod 4 → Bool) : List Bool := ([0, 1, 2, 3] : List (ZMod 4)).map ring

theorem cells_injective : Function.Injective cells := by
  intro f g same
  funext k
  simp only [cells, List.map_cons, List.map_nil, List.cons.injEq] at same
  obtain ⟨h0, h1, h2, h3, -⟩ := same
  fin_cases k <;> assumption

/-- **Rule 30 on the ring of four cells, from one live cell: eight distinct states.** -/
theorem rule30_ring4_distinct :
    ∀ i i', i < 2 ^ 3 → i' < 2 ^ 3 →
      (ringTick rule30)^[i] lastOfFour = (ringTick rule30)^[i'] lastOfFour → i = i' := by
  have listed : ((List.range 8).map fun i => cells ((ringTick rule30)^[i] lastOfFour)).Nodup := by
    decide +kernel
  intro i i' lt lt' same
  have := (List.nodup_map_iff_inj_on (List.nodup_range)).mp listed i (List.mem_range.mpr lt) i'
    (List.mem_range.mpr lt') (by simp only [same])
  exact this

/-- **Rule 30, the negative control**: doubling to `2 ^ 3` generations on the ring of four cells evaluates all
15 bodies with the table, as without it, and makes no hit. -/
theorem rule30_ring4_no_saving :
    ((recursion (ringTick rule30)).fill (key (@id (ZMod 4 → Bool))) (3, lastOfFour)
        Ledger.empty).2.missed.length = 15 ∧
      ((recursion (ringTick rule30)).fill (key (@id (ZMod 4 → Bool))) (3, lastOfFour)
        Ledger.empty).2.lookups = 15 := by
  obtain ⟨count, hits, -⟩ := fill_no_saving (ringTick rule30) (@id (ZMod 4 → Bool)) Function.injective_id lastOfFour 3
    rule30_ring4_distinct 0 0 0
  exact ⟨count, hits.trans count⟩

/-- **Rule 110 on the ring of four cells repeats**: transient two, period two. -/
theorem rule110_ring4_orbit : (ringTick rule110)^[2 + 2] lastOfFour = (ringTick rule110)^[2] lastOfFour :=
  cells_injective (by decide +kernel)

/-- **Rule 110, the positive case**: `2 ^ 20` generations with at most 84 bodies evaluated by the table, against
`2 ^ 21 - 1` without it. -/
theorem rule110_ring4_cost :
    ((recursion (ringTick rule110)).fill (key (@id (ZMod 4 → Bool))) (20, lastOfFour)
        Ledger.empty).1 = (ringTick rule110)^[2 ^ 20] lastOfFour ∧
      ((recursion (ringTick rule110)).fill (key (@id (ZMod 4 → Bool))) (20, lastOfFour)
        Ledger.empty).2.missed.length ≤ 84 ∧
      ((recursion (ringTick rule110)).callList (20, lastOfFour)).length = 2 ^ 21 - 1 := by
  obtain ⟨value, misses, -⟩ := fill_cost (ringTick rule110) (@id (ZMod 4 → Bool)) Function.injective_id lastOfFour (by norm_num)
    rule110_ring4_orbit 20
  exact ⟨value, misses, length_callList _ 20 lastOfFour⟩

/-- **A key without the level is unsound**: the state alone does not determine its advance. On the ring of four
cells under Rule 110, a table holding the one-step advance of the start state answers the two-step advance with
it. -/
theorem levelless_key_wrong :
    (recursion (ringTick rule110)).evalWith (fun ks : ℕ × (ZMod 4 → Bool) => ks.2)
        (store (fun ks : ℕ × (ZMod 4 → Bool) => ks.2) (recursion (ringTick rule110)).eval Table.empty
          (0, lastOfFour)) (1, lastOfFour) ≠ (recursion (ringTick rule110)).eval (1, lastOfFour) := by
  refine ((recursion (ringTick rule110)).evalWith_forgetful (fun ks : ℕ × (ZMod 4 → Bool) => ks.2)
    (x := (0, lastOfFour)) (y := (1, lastOfFour)) rfl ?_).2
  rw [eval_eq, eval_eq]
  intro same
  have := congrArg cells same
  revert this
  decide +kernel

#print axioms eval_eq
#print axioms doubling_eq
#print axioms length_callList
#print axioms applications_eq
#print axioms fill_cost
#print axioms nodup_callList
#print axioms fill_no_saving
#print axioms rule30_ring4_distinct
#print axioms rule30_ring4_no_saving
#print axioms rule110_ring4_orbit
#print axioms rule110_ring4_cost
#print axioms levelless_key_wrong

end Mettapedia.GSLT.Memo.Doubling
