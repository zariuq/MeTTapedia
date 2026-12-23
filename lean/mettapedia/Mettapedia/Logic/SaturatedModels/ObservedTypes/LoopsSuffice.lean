module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-!
# Loops suffice

`endless.metta` checks types of endless runs on loops: a finite start followed
by a finite cycle repeated for ever. There are only countably many loops and
uncountably many endless runs. This file proves that nothing is lost: for a
finite observer of finite logs, every endless run looks exactly like some loop,
so a type inclusion that holds for all loops holds for all endless runs.

The argument is the classical one for regular sets of infinite words (Buchi
1962, by an additive form of Ramsey's theorem); the formulation follows the
library, where a question about an endless run is answered from the state of a
start and the common state of the pieces after it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObservedTypes.Endless

variable {Event State ι : Type*}

/-! ## 1. Cutting an endless run into pieces of one state -/

section Ramsey

variable (c : ℕ → ℕ → State)

/-- From some point on, two starting positions give the same states. -/
def Merge (i j : ℕ) : Prop := ∃ k, i < k ∧ j < k ∧ c i k = c j k

variable {c} {mul : State → State → State}

theorem Merge.later (add : ∀ i j k, i < j → j < k → c i k = mul (c i j) (c j k))
    {i j k : ℕ} (hi : i < k) (hj : j < k) (same : c i k = c j k) {n : ℕ} (hn : k ≤ n) :
    c i n = c j n := by
  rcases hn.eq_or_lt with rfl | hn
  · exact same
  · rw [add i k n hi hn, add j k n hj hn, same]

theorem merge_equivalence (add : ∀ i j k, i < j → j < k → c i k = mul (c i j) (c j k)) :
    Equivalence (Merge c) where
  refl i := ⟨i + 1, by omega, by omega, rfl⟩
  symm := fun ⟨k, hi, hj, h⟩ => ⟨k, hj, hi, h.symm⟩
  trans := by
    rintro i j l ⟨k, hi, hj, h⟩ ⟨m, hj', hl, h'⟩
    refine ⟨max k m, by omega, by omega, ?_⟩
    rw [Merge.later add hi hj h (le_max_left k m), Merge.later add hj' hl h' (le_max_right k m)]

/-- **Additive Ramsey theorem.** If states of adjacent pieces determine the
state of the joined piece, some infinite sequence of cuts gives all pieces
between cuts the same state. -/
theorem exists_uniform_cuts [Finite State]
    (add : ∀ i j k, i < j → j < k → c i k = mul (c i j) (c j k)) :
    ∃ (cut : ℕ → ℕ) (e : State), StrictMono cut ∧ ∀ m n, m < n → c (cut m) (cut n) = e := by
  classical
  let S : Setoid ℕ := ⟨Merge c, merge_equivalence add⟩
  -- There are at most as many classes of positions as states.
  have finite : Finite (Quotient S) := by
    by_contra infinite
    rw [not_finite_iff_infinite] at infinite
    obtain ⟨f⟩ := Fintype.ofFinite State |> fun _ =>
      (⟨Infinite.natEmbedding (Quotient S)⟩ : Nonempty (ℕ ↪ Quotient S))
    have _ := Fintype.ofFinite State
    let N := Fintype.card State + 1
    let far := (Finset.univ.sup fun i : Fin N => (f i).out) + 1
    have below : ∀ i : Fin N, (f i).out < far := fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin N => (f i).out) (Finset.mem_univ i))
    have inj : Function.Injective fun i : Fin N => c (f i).out far := by
      intro i j h
      have : (f i).out ≈ (f j).out := ⟨far, below i, below j, h⟩
      have := Quotient.sound this
      rw [Quotient.out_eq, Quotient.out_eq] at this
      exact Fin.ext (f.injective this)
    have := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin, N] at this
    omega
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (Quotient.mk S)
  obtain ⟨⟨i₀, h₀⟩⟩ : Nonempty (Quotient.mk S ⁻¹' {y}) := inferInstance
  -- Among the later positions of this class, infinitely many see one state from `i₀`.
  let later := {j : ℕ // Quotient.mk S j = y ∧ i₀ < j}
  have : Infinite later := by
    have big : (Quotient.mk S ⁻¹' {y} \ Set.Iic i₀).Infinite :=
      (Set.infinite_coe_iff.1 hy).sdiff (Set.finite_Iic i₀)
    refine Set.infinite_coe_iff (s := {j | Quotient.mk S j = y ∧ i₀ < j}).2 (big.mono ?_)
    rintro j ⟨hj, hlt⟩
    exact ⟨hj, not_le.1 hlt⟩
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber fun j : later => c i₀ j
  let H : Set ℕ := {j | Quotient.mk S j = y ∧ i₀ < j ∧ c i₀ j = e}
  have big : H.Infinite := by
    have image : (Subtype.val '' ((fun j : later => c i₀ j) ⁻¹' {e})).Infinite :=
      (Set.infinite_coe_iff.1 he).image Subtype.val_injective.injOn
    refine image.mono ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j.2.1, j.2.2, hj⟩
  -- From each such position, the later ones of `H` see the state `e` too.
  have next : ∀ j : H, ∃ k : H, ∀ n : H, (k : ℕ) ≤ n → j.1 < n ∧ c j n = e := by
    rintro ⟨j, hj, lt, hc⟩
    obtain ⟨k, hk, hk', same⟩ : Merge c i₀ j := Quotient.exact (h₀.trans hj.symm)
    obtain ⟨m, hm, far⟩ := big.exists_gt k
    refine ⟨⟨m, hm⟩, fun n hn => ⟨lt_of_lt_of_le (hk'.trans far) hn, ?_⟩⟩
    rw [← Merge.later add hk hk' same (far.le.trans hn)]
    exact n.2.2.2
  choose step hstep using next
  obtain ⟨start, hs⟩ := big.nonempty
  let cut : ℕ → H := fun n => step^[n] ⟨start, hs⟩
  have succ : ∀ n, cut (n + 1) = step (cut n) := fun n => Function.iterate_succ_apply' step n _
  have mono : StrictMono fun n => (cut n : ℕ) :=
    strictMono_nat_of_lt_succ fun n => (hstep (cut n) (cut (n + 1)) (by rw [succ])).1
  refine ⟨fun n => cut n, e, mono, fun m n h => (hstep (cut m) (cut n) ?_).2⟩
  rw [← succ]
  exact mono.monotone h

end Ramsey

/-! ## 2. Every endless run looks like a loop -/

/-- The events of a run at positions `i ≤ n < j`. -/
def piece (w : ℕ → Event) (i j : ℕ) : List Event := (List.range' i (j - i)).map w

theorem mem_piece {w : ℕ → Event} {i j : ℕ} {x : Event} :
    x ∈ piece w i j ↔ ∃ n, i ≤ n ∧ n < j ∧ w n = x := by
  simp only [piece, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨n, ⟨h, h'⟩, rfl⟩
    exact ⟨n, h, by omega, rfl⟩
  · rintro ⟨n, h, h', rfl⟩
    exact ⟨n, ⟨h, by omega⟩, rfl⟩

theorem piece_append (w : ℕ → Event) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    piece w i j ++ piece w j k = piece w i k := by
  simp only [piece, ← List.map_append]
  congr 1
  have := List.range'_append_1 (s := i) (m := j - i) (n := k - j)
  rwa [show i + (j - i) = j by omega, show j - i + (k - j) = k - i by omega] at this

theorem piece_length (w : ℕ → Event) (i j : ℕ) : (piece w i j).length = j - i := by
  simp [piece]

/-- The endless run `start cycle cycle cycle ...` -/
def loop (start cycle : List Event) (h : cycle ≠ []) (n : ℕ) : Event :=
  if hn : n < start.length then start[n]
  else cycle[(n - start.length) % cycle.length]'(Nat.mod_lt _ (List.length_pos_iff.2 h))

/-- The run splits into a start of state `s` and pieces that all have state `e`. -/
structure Splits (see : List Event → State) (w : ℕ → Event) (s e : State) where
  cut : ℕ → ℕ
  mono : StrictMono cut
  start : see (piece w 0 (cut 0)) = s
  rest : ∀ m, see (piece w (cut m) (cut (m + 1))) = e

theorem exists_splits [Finite State] {see : List Event → State} {mul : State → State → State}
    (join : ∀ u v, see (u ++ v) = mul (see u) (see v)) (w : ℕ → Event) :
    ∃ s e, Nonempty (Splits see w s e) := by
  obtain ⟨cut, e, mono, same⟩ := exists_uniform_cuts (c := fun i j => see (piece w i j))
    (mul := mul) fun i j k hij hjk => by
      rw [← join, piece_append w hij.le hjk.le]
  exact ⟨_, e, ⟨cut, mono, rfl, fun m => same m (m + 1) (Nat.lt_succ_self m)⟩⟩

theorem piece_loop_start (u v : List Event) (h : v ≠ []) :
    piece (loop u v h) 0 u.length = u := by
  refine List.ext_getElem (by simp [piece_length]) fun n hn _ => ?_
  rw [piece_length] at hn
  simp [piece, loop, show n < u.length by omega]

theorem piece_loop_cycle (u v : List Event) (h : v ≠ []) (m : ℕ) :
    piece (loop u v h) (u.length + m * v.length) (u.length + (m + 1) * v.length) = v := by
  have len : u.length + (m + 1) * v.length - (u.length + m * v.length) = v.length := by
    rw [Nat.succ_mul]; omega
  refine List.ext_getElem (by rw [piece_length, len]) fun n hn hv => ?_
  simp only [piece, loop, List.getElem_map, List.getElem_range', one_mul]
  rw [dite_eq_right (by omega)]
  congr 1
  rw [show u.length + m * v.length + n - u.length = n + m * v.length by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- A loop splits in the way it is written. -/
def loopSplits (see : List Event → State) (u v : List Event) (h : v ≠ []) :
    Splits see (loop u v h) (see u) (see v) where
  cut m := u.length + m * v.length
  mono := strictMono_nat_of_lt_succ fun m => by
    have := List.length_pos_iff.2 h
    rw [Nat.succ_mul]; omega
  start := by simp only [Nat.zero_mul, Nat.add_zero, piece_loop_start]
  rest m := by rw [piece_loop_cycle]

/-- The observer answers question `q` from the two states of any splitting. -/
def Answers (see : List Event → State) (q : (ℕ → Event) → Prop) (table : State → State → Prop) :
    Prop :=
  ∀ w s e, Splits see w s e → (q w ↔ table s e)

/-- **Loops suffice.** For a finite observer whose states compose, every
endless run agrees with some loop on all questions the observer answers. -/
theorem exists_loop_alike [Finite State] {see : List Event → State}
    {mul : State → State → State} (join : ∀ u v, see (u ++ v) = mul (see u) (see v))
    {q : ι → (ℕ → Event) → Prop} {table : ι → State → State → Prop}
    (answers : ∀ i, Answers see (q i) (table i)) (w : ℕ → Event) :
    ∃ u v, ∃ h : v ≠ [], ∀ i, q i w ↔ q i (loop u v h) := by
  obtain ⟨s, e, ⟨split⟩⟩ := exists_splits join w
  have cycle : piece w (split.cut 0) (split.cut 1) ≠ [] := by
    rw [← List.length_pos_iff, piece_length]
    have := split.mono (Nat.lt_succ_self 0)
    simp only [Nat.succ_eq_add_one, zero_add] at this
    omega
  refine ⟨piece w 0 (split.cut 0), piece w (split.cut 0) (split.cut 1), cycle, fun i => ?_⟩
  have looped := loopSplits see (piece w 0 (split.cut 0)) _ cycle
  rw [split.start, show see (piece w (split.cut 0) (split.cut 1)) = e from split.rest 0] at looped
  exact (answers i w s e split).trans (answers i _ s e looped).symm

/-- A claim about types, that is about any combinations `S` and `T` of the
questions, holds for all endless runs as soon as it holds for all loops. -/
theorem subtype_of_loops [Finite State] {see : List Event → State}
    {mul : State → State → State} (join : ∀ u v, see (u ++ v) = mul (see u) (see v))
    {q : ι → (ℕ → Event) → Prop} {table : ι → State → State → Prop}
    (answers : ∀ i, Answers see (q i) (table i)) (S T : (ι → Prop) → Prop)
    (loops : ∀ u v, ∀ h : v ≠ [], S (fun i => q i (loop u v h)) → T fun i => q i (loop u v h))
    (w : ℕ → Event) : S (fun i => q i w) → T fun i => q i w := by
  obtain ⟨u, v, h, same⟩ := exists_loop_alike join answers w
  rw [show (fun i => q i w) = fun i => q i (loop u v h) from funext fun i => propext (same i)]
  exact loops u v h

/-! ## 3. The world of `endless.metta` -/

namespace Requests

inductive Occurs | idle | req | ans
  deriving DecidableEq
/-- What a finite log leaves behind: nothing new, an open request, or none open. -/
inductive Last | same | opened | shut
  deriving DecidableEq

instance : Fintype Last := ⟨{.same, .opened, .shut}, fun l => by cases l <;> decide⟩

/-- `(last, has a request, has an answer)`, the answer of `watch` on finite logs. -/
abbrev Log := Last × Bool × Bool

def one : Occurs → Log
  | .idle => (.same, false, false)
  | .req => (.opened, true, false)
  | .ans => (.shut, false, true)

def then_ (x y : Log) : Log :=
  (if y.1 = .same then x.1 else y.1, x.2.1 || y.2.1, x.2.2 || y.2.2)

def watch (u : List Occurs) : Log := u.foldr (fun x s => then_ (one x) s) (.same, false, false)

theorem watch_append (u v : List Occurs) : watch (u ++ v) = then_ (watch u) (watch v) := by
  have assoc : ∀ x y z : Log, then_ (then_ x y) z = then_ x (then_ y z) := by decide +kernel
  have unit : ∀ x : Log, then_ (.same, false, false) x = x := by decide +kernel
  induction u with
  | nil => exact (unit _).symm
  | cons x u ih =>
      change then_ (one x) (watch (u ++ v)) = then_ (then_ (one x) (watch u)) (watch v)
      rw [ih, assoc]

theorem watch_req (u : List Occurs) : (watch u).2.1 = true ↔ .req ∈ u := by
  induction u with
  | nil => simp [watch]
  | cons x u ih =>
      change ((one x).2.1 || (watch u).2.1) = true ↔ _
      cases x <;> simp [one, ih]

theorem watch_ans (u : List Occurs) : (watch u).2.2 = true ↔ .ans ∈ u := by
  induction u with
  | nil => simp [watch]
  | cons x u ih =>
      change ((one x).2.2 || (watch u).2.2) = true ↔ _
      cases x <;> simp [one, ih]

/-! The four questions, about all functions from positions to events. -/
def Busy (w : ℕ → Occurs) : Prop := ∀ n, ∃ m, n ≤ m ∧ w m = .req
def Answering (w : ℕ → Occurs) : Prop := ∀ n, ∃ m, n ≤ m ∧ w m = .ans
def Served (w : ℕ → Occurs) : Prop := ∀ n, w n = .req → ∃ m, n < m ∧ w m = .ans

variable {w : ℕ → Occurs} {s e : Log}

theorem piece_succ (w : ℕ → Occurs) (n : ℕ) : piece w 0 (n + 1) = piece w 0 n ++ [w n] := by
  rw [← piece_append w (Nat.zero_le n) (Nat.le_succ n)]
  simp [piece]

/-- The first component says whether a request is still open. -/
theorem watch_open (w : ℕ → Occurs) (n : ℕ) : (watch (piece w 0 n)).1 = .opened ↔
    ∃ i < n, w i = .req ∧ ∀ j, i < j → j < n → w j ≠ .ans := by
  induction n with
  | zero => simp [piece, watch]
  | succ n ih =>
      rw [piece_succ, watch_append]
      have single : watch [w n] = one (w n) := by cases h : w n <;> decide
      rw [single]
      cases h : w n with
      | idle =>
          simp only [then_, one, ite_true, ih]
          constructor
          · rintro ⟨i, hi, hr, hf⟩
            refine ⟨i, by omega, hr, fun j hj hn => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
            · exact hf j hj hn
            · simp [h]
          · rintro ⟨i, hi, hr, hf⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
            · exact ⟨i, hi, hr, fun j hj hn => hf j hj (by omega)⟩
            · simp [h] at hr
      | req =>
          simp only [then_, one, reduceCtorEq, ite_false, true_iff]
          exact ⟨n, by omega, h, fun j hj hn => by omega⟩
      | ans =>
          simp only [then_, one, reduceCtorEq, ite_false, false_iff]
          rintro ⟨i, hi, hr, hf⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact hf n hi (by omega) h
          · simp [h] at hr

/-- Every position after the start lies in a piece. -/
theorem in_piece (split : Splits watch w s e) {n : ℕ} (h : split.cut 0 ≤ n) :
    ∃ m, split.cut m ≤ n ∧ n < split.cut (m + 1) := by
  classical
  have ex : ∃ m, n < split.cut m := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) split.mono.le_apply⟩
  have pos : Nat.find ex ≠ 0 := fun hz => by
    have := Nat.find_spec ex
    rw [hz] at this
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨m, not_lt.1 (Nat.find_min ex (by omega)), ?_⟩
  have := Nat.find_spec ex
  rwa [hm] at this

/-- An event in the common state occurs for ever; one that is not in it never
occurs after the start. -/
theorem forever_or_never (split : Splits watch w s e) (x : Occurs) (bit : Log → Bool)
    (means : ∀ u, bit (watch u) = true ↔ x ∈ u) :
    (bit e = true → ∀ n, ∃ m, n ≤ m ∧ w m = x) ∧
      (bit e = false → ∀ n, split.cut 0 ≤ n → w n ≠ x) := by
  constructor
  · intro h n
    have := (means (piece w (split.cut n) (split.cut (n + 1)))).1 (by rw [split.rest]; exact h)
    obtain ⟨m, hm, _, hx⟩ := mem_piece.1 this
    exact ⟨m, split.mono.le_apply.trans hm, hx⟩
  · intro h n hn hx
    obtain ⟨m, hm, hm'⟩ := in_piece split hn
    have := (means _).2 (mem_piece.2 ⟨n, hm, hm', hx⟩)
    rw [split.rest, h] at this
    cases this

theorem busy_answers : Answers watch Busy fun _ e => e.2.1 = true := by
  intro w s e split
  have := forever_or_never split .req (fun x => x.2.1) watch_req
  refine ⟨fun h => ?_, this.1⟩
  by_contra no
  obtain ⟨m, hm, hx⟩ := h (split.cut 0)
  exact this.2 (Bool.eq_false_iff.2 no) m hm hx

theorem answering_answers : Answers watch Answering fun _ e => e.2.2 = true := by
  intro w s e split
  have := forever_or_never split .ans (fun x => x.2.2) watch_ans
  refine ⟨fun h => ?_, this.1⟩
  by_contra no
  obtain ⟨m, hm, hx⟩ := h (split.cut 0)
  exact this.2 (Bool.eq_false_iff.2 no) m hm hx

theorem served_answers : Answers watch Served fun s e =>
    e.2.2 = true ∨ (e.2.1 = false ∧ s.1 ≠ .opened) := by
  intro w s e split
  have answers := forever_or_never split .ans (fun x => x.2.2) watch_ans
  have requests := forever_or_never split .req (fun x => x.2.1) watch_req
  have opened := watch_open w (split.cut 0)
  rw [split.start] at opened
  constructor
  · intro served
    by_cases a : e.2.2 = true
    · exact .inl a
    · have never := answers.2 (Bool.eq_false_iff.2 a)
      refine .inr ⟨Bool.eq_false_iff.2 fun r => ?_, fun o => ?_⟩
      · obtain ⟨m, hm, hx⟩ := requests.1 r (split.cut 0)
        obtain ⟨n, hn, hy⟩ := served m hx
        exact never n (hm.trans hn.le) hy
      · obtain ⟨i, _, hr, none⟩ := opened.1 o
        obtain ⟨n, hn, hy⟩ := served i hr
        rcases lt_or_ge n (split.cut 0) with h | h
        · exact none n hn h hy
        · exact never n h hy
  · rintro (a | ⟨r, o⟩) n hn
    · obtain ⟨m, hm, hx⟩ := answers.1 a (n + 1)
      exact ⟨m, hm, hx⟩
    · rcases lt_or_ge n (split.cut 0) with h | h
      · by_contra none
        push Not at none
        exact o (opened.2 ⟨n, h, hn, fun j hj _ => none j hj⟩)
      · exact absurd hn (requests.2 r n h)

/-- The verdicts of `endless.metta`, for all endless runs, loops or not. -/
theorem served_and_busy_are_answering (w : ℕ → Occurs) :
    Served w → Busy w → Answering w := by
  obtain ⟨s, e, ⟨split⟩⟩ := exists_splits watch_append w
  rw [served_answers w s e split, busy_answers w s e split, answering_answers w s e split]
  rintro (a | ⟨r, _⟩) b
  · exact a
  · rw [b] at r; cases r

theorem served_is_not_answering : ∃ w, Served w ∧ ¬ Answering w := by
  refine ⟨loop [] [.idle] (by simp), ?_, ?_⟩
  · rw [served_answers _ _ _ (loopSplits watch _ _ _)]
    exact .inr (by decide)
  · rw [answering_answers _ _ _ (loopSplits watch _ _ _)]
    decide


/-- A deterministic productive machine. Repeating an output alone
does not suffice: the full state must recur. No fairness is assumed. -/
theorem period_certificate {S : Type*} (step : S → S) (emit : S → Occurs)
    (s : ℕ → S) (run : ∀ i, s (i+1) = step (s i))
    {start period : ℕ} (pos : 0 < period)
    (repeatState : s (start + period) = s start) :
    let w := emit ∘ s
    let u := watch (piece w 0 start)
    let v := watch (piece w start (start + period))
    Served w ↔ v.2.2 = true ∨ (v.2.1 = false ∧ u.1 ≠ .opened) := by
  let w := emit ∘ s
  have repeats (i j : ℕ) (eq : s i = s j) (k : ℕ) :
      s (i + k) = s (j + k) := by
    induction k with
    | zero => exact eq
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, run, run (j+k), ih]
  have at_cut (m : ℕ) : s (start + m * period) = s start := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (repeats _ _ ih period).trans repeatState
  apply served_answers
  refine ⟨fun m => start + m * period, ?_, by simp, ?_⟩
  · exact strictMono_nat_of_lt_succ fun m => by rw [Nat.succ_mul]; omega
  · intro m
    congr 1
    rw [Nat.succ_mul, ← Nat.add_assoc]
    simp only [piece, Nat.add_sub_cancel_left, List.range'_eq_map_range, List.map_map]
    apply List.map_congr_left
    intro i _
    exact congrArg emit (repeats _ _ (at_cut m) i)

/-- Even unboundedly long prefixes that contain a request leave open
whether it is eventually answered. -/
theorem prefix_never_suffices (n : ℕ) :
    ∃ good bad : ℕ → Occurs, good 0 = .req ∧
      (∀ i ≤ n, good i = bad i) ∧ Served good ∧ ¬ Served bad := by
  let bad : ℕ → Occurs := fun i => if i = 0 then .req else .idle
  let good : ℕ → Occurs := fun i => if i ≤ n then bad i else .ans
  refine ⟨good, bad, by simp [good,bad], fun i h => by simp [good, h], ?_, ?_⟩
  · exact fun i _ => ⟨i + n + 1, by omega, by simp [good, show ¬ i+n+1 ≤ n by omega]⟩
  · intro h
    obtain ⟨j, hj, hj'⟩ := h 0 rfl
    simp [bad, hj.ne'] at hj'

#print axioms period_certificate
#print axioms prefix_never_suffices
end Requests

#print axioms exists_uniform_cuts
#print axioms exists_loop_alike
#print axioms subtype_of_loops
#print axioms Requests.busy_answers
#print axioms Requests.served_answers
#print axioms Requests.served_and_busy_are_answering
#print axioms Requests.served_is_not_answering

end Mettapedia.Logic.SaturatedModels.ObservedTypes.Endless
