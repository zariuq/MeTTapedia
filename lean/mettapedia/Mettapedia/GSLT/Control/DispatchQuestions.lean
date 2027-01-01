module

public import Mettapedia.GSLT.Control.Dispatch
public import Mettapedia.GSLT.Control.Questions
public import Mettapedia.Machines.Step.LowerBounds
public import Mathlib.Data.Finset.Sort

/-!
# How many questions decide a case

`Dispatch.firstMatch` says what a case means: the first arm that fits. Here it is asked what it costs to find that arm,
in questions about the key (`Questions`).

* `compiled` finds the first arm that fits (`compiled_run`), for arms that wait for constants and arms that take
  everything, in whatever order they are written, with at most `⌈log₂ n⌉ + 1` questions (`compiled_asks`). The constant can
  be the constructor of the key, with variables for its fields; then this is the first match of `Dispatch`
  (`firstMatch_flat`).
* **It is close to the best** (`compiled_close`, `compiled_close_on_average`): no machine that is right, whatever its
  questions with two replies are, saves more than one question in the worst case, or two on average if the arms are taken
  equally often. A question with more replies than two can do it at once: reading the key and jumping learns exactly as
  much as is needed (`table_run`, `table_meets`).
* `gap`: one arm after the other is worse by any factor, if there are arms enough. Each of its questions can turn out
  either way, and yet a "no" tells next to nothing.
* `conditions_in_order`: if the arms are conditions of which nothing else is known, one after the other is best, for each
  key. So conditions are asked in order and constants aren't.
* **Several columns** (`byColumns_run`, `byColumns_asks`): if the arms look at several fields, the fields are read one
  after the other, each at most once. What is left of the arms gets smaller, and the questions add up. A field where no
  arm that is left has a constant costs nothing. Every machine that is right has to ask about each field that matters
  (`field_asked`).

**A key with several answers, or none.** Each answer goes to its own first arm. The arm for "no answer" is taken when the
key is done and there was none. An answer has been given when it is certain what it is (`InteractionLaws/HalfComputed`).

* `said_stays`: then nothing that has been said is ever taken back while the key goes on.
* `Controls.too_early`: if that arm doesn't wait for the key to be done, it is.
* `one_bit`, `bit_is_needed`: of all the answers one bit has to be kept: whether there was one.

What isn't said here: `compiled` doesn't know how often each arm is taken. If one is taken nearly always, the entropy is
small, and who knows it can ask less (`Controls.always_the_same`). And `byColumns` reads the fields in the order in which
they stand. Another order can be better, and the best decision tree is hard to find: L. Hyafil and R. L. Rivest,
*Constructing optimal binary decision trees is NP-complete*, Information Processing Letters 5 (1976).

Binary search and its optimality: D. E. Knuth, *The Art of Computer Programming*, volume 3, section 6.2.1. Decision trees
for nested patterns: L. Maranget, *Compiling pattern matching to good decision trees*, ML Workshop 2008; the correctness
of such a compiler is `OrderedPatternMatrixCompilation`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.DispatchQuestions

open Questions

universe u v w x

/-! ## Arms that wait for constants -/

section Meaning

variable {K : Type u} [DecidableEq K] {B : Type x}

/-- An arm waits for a constant, or it takes everything, as a variable does. -/
def fits (key : K) (arm : Option K × B) : Bool := arm.1.all fun c => decide (c = key)

/-- **The meaning of the arms**: the first that fits. -/
def firstArm (arms : List (Option K × B)) (key : K) : Option B := (arms.find? (fits key)).map Prod.snd

/-- The arm that was dispatched. -/
def dispatchedArm {Label Result : Type} : Resolution Label Result → Option Label
  | .dispatched label _ => some label
  | _ => none

/-- An arm of a dispatch group whose pattern is a variable, or a constructor with variables for its fields. -/
def flatArm {V : TermView} {sig : SortedSignature V} {Question Label : Type} (arity : V.Con → ℕ)
    (arm : Option V.Con × Label) : Arm sig Label Question (List V.Term) where
  label := arm.2
  shape := arm.1.elim .hole fun c => .con c (Shape.holes (arity c))
  premises := []
  result := id

private theorem bindsArgs_holes {V : TermView} [DecidableEq V.Con] (ts : List V.Term) :
    Shape.bindsArgs (V := V) (Shape.holes ts.length) ts = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Shape.holes, List.length_cons, List.replicate_succ, Shape.bindsArgs_cons]
    exact ⟨[t], ts, rfl, ih, rfl⟩

/-- **It is the first match of `Dispatch`.** There the arms are patterns over terms. If they are flat, the key counts only
by its constructor, and that is the constant which the arms wait for. -/
theorem firstMatch_flat {V : TermView} [DecidableEq V.Con] {sig : SortedSignature V} {Question Label : Type}
    (answer : Question → Option V.Term) (arity : V.Con → ℕ) (arms : List (Option V.Con × Label)) (c : V.Con)
    (fields : List V.Term) (fitting : fields.length = arity c) :
    dispatchedArm (firstMatch (sig := sig) answer (arms.map (flatArm arity)) (V.build c fields)) = firstArm arms c := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    obtain ⟨_ | c', label⟩ := arm
    · rw [List.map_cons, firstMatch_fire answer (σ := [V.build c fields]) (σ' := [V.build c fields]) (by simp [flatArm,
        Shape.binds]) (run_nil answer _)]
      simp [dispatchedArm, firstArm, fits, flatArm]
    · by_cases same : c' = c
      · subst same
        have bound : (flatArm (sig := sig) (Question := Question) arity (some c', label)).shape.binds (V.build c' fields) =
            some fields := by
          simp [flatArm, Shape.binds, V.view_build, ← fitting, bindsArgs_holes]
        rw [List.map_cons, firstMatch_fire answer bound (run_nil answer _)]
        simp [dispatchedArm, firstArm, fits, flatArm]
      · have unbound : (flatArm (sig := sig) (Question := Question) arity (some c', label)).shape.binds (V.build c fields) =
            none := by
          simp [flatArm, Shape.binds, V.view_build, same]
        rw [List.map_cons, firstMatch_skip answer unbound, ih, firstArm, firstArm,
          List.find?_cons_of_neg (by simp [fits, same])]

end Meaning

section Constants

variable {K : Type u} [LinearOrder K] {B : Type x}

/-- What is asked about a key: two comparisons with a constant. -/
inductive Comparison (K : Type u) where
  | below (c : K)
  | equal (c : K)

/-- The reply to a comparison. -/
def compare : Comparison K → K → Bool
  | .below c, key => decide (key < c)
  | .equal c, key => decide (key = c)

/-- One arm after the other. -/
def oneByOne : List (Option K × B) → Tree (fun _ : Comparison K => Bool) (Option B)
  | [] => .leaf none
  | (none, b) :: _ => .leaf (some b)
  | (some c, b) :: rest => .ask (.equal c) fun yes => if yes then .leaf (some b) else oneByOne rest

theorem oneByOne_run (arms : List (Option K × B)) (key : K) : (oneByOne arms).run compare key = firstArm arms key := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    obtain ⟨_ | c, b⟩ := arm
    · simp [oneByOne, Tree.run, firstArm, fits]
    · by_cases same : key = c
      · simp [oneByOne, Tree.run, firstArm, fits, compare, same]
      · rw [oneByOne, Tree.run]
        simp only [compare, same, decide_false, Bool.false_eq_true, ite_false]
        rw [ih, firstArm, firstArm, List.find?_cons_of_neg (by simp [fits, Ne.symm same])]

/-- Halve the constants that are left, `d` times, and then ask whether it is this one. -/
def halving {O : Type x} (c : ℕ → K) (n : ℕ) (found : ℕ → O) (other : O) :
    ℕ → ℕ → Tree (fun _ : Comparison K => Bool) O
  | 0, low => .ask (.equal (c low)) fun yes => .leaf (if yes then found low else other)
  | d + 1, low =>
      if low + 2 ^ d < n then
        .ask (.below (c (low + 2 ^ d))) fun yes =>
          if yes then halving c n found other d low else halving c n found other d (low + 2 ^ d)
      else halving c n found other d low

section Halving

variable {O : Type x} {c : ℕ → K} {n : ℕ} {found : ℕ → O} {other : O}

theorem halving_found (increasing : ∀ i j, i < j → j < n → c i < c j) (d low : ℕ) {i : ℕ} (from_ : low ≤ i)
    (upTo : i < low + 2 ^ d) (inside : i < n) : (halving c n found other d low).run compare (c i) = found i := by
  induction d generalizing low with
  | zero =>
    obtain rfl : i = low := by simp at upTo; omega
    simp [halving, Tree.run, compare]
  | succ d ih =>
    rw [pow_succ] at upTo
    rw [halving]
    split
    case isTrue there =>
      rw [Tree.run]
      by_cases left : i < low + 2 ^ d
      · simpa [compare, increasing _ _ left there] using ih low from_ left
      · have : ¬ c i < c (low + 2 ^ d) := by
          rcases Nat.lt_or_eq_of_le (not_lt.mp left) with less | same
          · exact not_lt.mpr (increasing _ _ less inside).le
          · exact same ▸ lt_irrefl _
        simpa [compare, this] using ih (low + 2 ^ d) (not_lt.mp left) (by omega)
    case isFalse => exact ih low from_ (by omega)

theorem halving_other (d low : ℕ) {key : K} (within : low < n) (no : ∀ i < n, c i ≠ key) :
    (halving c n found other d low).run compare key = other := by
  induction d generalizing low with
  | zero => simp [halving, Tree.run, compare, (no low within).symm]
  | succ d ih =>
    rw [halving]
    split
    case isTrue there =>
      rw [Tree.run]
      split
      · exact ih low within
      · exact ih _ there
    case isFalse => exact ih low within

theorem halving_asks (d low : ℕ) (key : K) : ((halving c n found other d low).asked compare key).length ≤ d + 1 := by
  induction d generalizing low with
  | zero => simp [halving, Tree.asked]
  | succ d ih =>
    rw [halving]
    split
    · rw [Tree.asked, List.length_cons]
      split
      · exact Nat.succ_le_succ (ih _)
      · exact Nat.succ_le_succ (ih _)
    · exact (ih _).trans (Nat.le_succ _)

end Halving

/-- The constants that some arm waits for, each once, in increasing order. -/
def constants (arms : List (Option K × B)) : List K := (arms.filterMap Prod.fst).toFinset.sort (· ≤ ·)

theorem mem_constants {arms : List (Option K × B)} {key : K} :
    key ∈ constants arms ↔ ∃ b, (some key, b) ∈ arms := by
  simp [constants]

theorem constants_length_le (arms : List (Option K × B)) : (constants arms).length ≤ arms.length := by
  rw [constants, Finset.length_sort]
  exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

omit [LinearOrder K] in
private theorem getD_at (l : List K) (c : K) {i : ℕ} (inside : i < l.length) : l.getD i c = l[i] := by
  simp [List.getD_eq_getElem?_getD, inside]

/-- **Which of some constants the key is**, if it is one of them. -/
def search : List K → Tree (fun _ : Comparison K => Bool) (Option K)
  | [] => .leaf none
  | c :: cs => halving (fun i => (c :: cs).getD i c) (c :: cs).length (fun i => some ((c :: cs).getD i c)) none
      (Nat.clog 2 (c :: cs).length) 0

theorem search_run {cs : List K} (increasing : cs.Pairwise (· < ·)) (key : K) :
    (search cs).run compare key = if key ∈ cs then some key else none := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    split
    case isTrue there =>
      obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp there
      have at_i : (c :: cs).getD i c = (c :: cs)[i] := getD_at _ _ inside
      rw [← at_i]
      refine halving_found (c := fun i => (c :: cs).getD i c) (found := fun i => some ((c :: cs).getD i c))
        (fun i j less there => ?_) _ 0 (Nat.zero_le _) ?_ inside
      · rw [getD_at _ _ there, getD_at _ _ (less.trans there)]
        exact List.pairwise_iff_getElem.mp increasing _ _ _ _ less
      · rw [Nat.zero_add]
        exact inside.trans_le (Nat.le_pow_clog one_lt_two _)
    case isFalse no =>
      refine halving_other (c := fun i => (c :: cs).getD i c) _ 0 (by simp) fun i inside same => no ?_
      rw [← same, getD_at _ _ inside]
      exact List.getElem_mem inside

/-- What a search among `n` constants costs: nothing if there are none. -/
def price (n : ℕ) : ℕ := if n = 0 then 0 else Nat.clog 2 n + 1

theorem price_mono {m n : ℕ} (le : m ≤ n) : price m ≤ price n := by
  unfold price
  split
  · exact Nat.zero_le _
  · rw [ite_eq_right (by omega)]
    exact Nat.succ_le_succ (Nat.clog_mono_right 2 le)

theorem search_asks (cs : List K) (key : K) : ((search cs).asked compare key).length ≤ price cs.length := by
  cases cs with
  | nil => simp [search, Tree.asked]
  | cons c cs => exact halving_asks _ _ _

/-- **The case, compiled.** What each constant leads to is found beforehand, from the text. What is left to ask is which
constant the key is. -/
def compiled (arms : List (Option K × B)) : Tree (fun _ : Comparison K => Bool) (Option B) :=
  (search (constants arms)).bind fun found =>
    .leaf (found.elim ((arms.find? fun arm => arm.1.isNone).map Prod.snd) (firstArm arms))

/-- A key that no arm waits for goes to the first arm that takes everything. -/
theorem firstArm_other {arms : List (Option K × B)} {key : K} (no : key ∉ constants arms) :
    firstArm arms key = (arms.find? fun arm => arm.1.isNone).map Prod.snd := by
  rw [firstArm]
  congr 1
  refine List.find?_congr fun arm mem => ?_
  obtain ⟨_ | c, b⟩ := arm
  · rfl
  · have : c ≠ key := fun same => no (mem_constants.mpr ⟨b, same ▸ mem⟩)
    simp [fits, this]

/-- **It finds the first arm that fits**, whatever the order in which they are written. -/
theorem compiled_run (arms : List (Option K × B)) (key : K) : (compiled arms).run compare key = firstArm arms key := by
  rw [compiled, Tree.bind_run, Tree.run, search_run (cs := constants arms) (Finset.sortedLT_sort _).pairwise]
  split
  case isTrue => rfl
  case isFalse no => exact (firstArm_other no).symm

/-- **And it asks at most `⌈log₂ n⌉ + 1` questions.** -/
theorem compiled_asks (arms : List (Option K × B)) (key : K) :
    ((compiled arms).asked compare key).length ≤ Nat.clog 2 arms.length + 1 := by
  rw [compiled, Tree.bind_asked, Tree.asked, List.append_nil]
  refine (search_asks _ _).trans ((price_mono (constants_length_le arms)).trans ?_)
  unfold price
  split <;> omega

/-- Read the key once and jump: one question, with a reply for each constant and one more. -/
def table (arms : List (Option K × B)) : Tree (fun _ : Unit => Option (Fin (constants arms).length)) (Option B) :=
  .ask () fun found => .leaf (found.elim ((arms.find? fun arm => arm.1.isNone).map Prod.snd)
    fun i => firstArm arms (constants arms)[i])

/-- Which of the constants the key is. -/
def which (arms : List (Option K × B)) : Unit → K → Option (Fin (constants arms).length) :=
  fun _ key => (constants arms).finIdxOf? key

theorem table_run (arms : List (Option K × B)) (key : K) : (table arms).run (which arms) key = firstArm arms key := by
  rw [table, Tree.run, Tree.run, which]
  cases found : (constants arms).finIdxOf? key with
  | none => exact (firstArm_other (List.finIdxOf?_eq_none_iff.mp found)).symm
  | some i => exact congrArg (firstArm arms) (List.finIdxOf?_eq_some_iff.mp found).1

/-! ### Nobody does much better -/

/-- Arms that wait for constants. -/
def waiting (arms : List (K × B)) : List (Option K × B) := arms.map fun arm => (some arm.1, arm.2)

/-- One key for each arm, and one that fits none. -/
def eachOnce (arms : List (K × B)) (other : K) : Finset K := insert other (arms.map Prod.fst).toFinset

section Close

variable {arms : List (K × B)} {other : K}

theorem eachOnce_card (constants_differ : (arms.map Prod.fst).Nodup) (fits_none : other ∉ arms.map Prod.fst) :
    (eachOnce arms other).card = arms.length + 1 := by
  rw [eachOnce, Finset.card_insert_of_notMem (by simpa using fits_none), List.toFinset_card_of_nodup constants_differ,
    List.length_map]

theorem firstArm_waiting (constants_differ : (arms.map Prod.fst).Nodup) {c : K} {b : B} (mem : (c, b) ∈ arms) :
    firstArm (waiting arms) c = some b := by
  induction arms with
  | nil => cases mem
  | cons arm rest ih =>
    obtain ⟨c', b'⟩ := arm
    rw [List.map_cons, List.nodup_cons] at constants_differ
    rcases List.mem_cons.mp mem with same | later
    · cases same
      simp [waiting, firstArm, fits]
    · have : c' ≠ c := fun same => constants_differ.1 (List.mem_map.mpr ⟨_, later, same.symm⟩)
      rw [waiting, List.map_cons, firstArm, List.find?_cons_of_neg (by simp [fits, this])]
      exact ih constants_differ.2 later

theorem firstArm_none {key : K} (no : key ∉ arms.map Prod.fst) : firstArm (waiting arms) key = none := by
  rw [firstArm, Option.map_eq_none_iff, List.find?_eq_none]
  intro arm mem
  obtain ⟨⟨c, b⟩, here, rfl⟩ := List.mem_map.mp mem
  simp only [fits, Option.all_some, decide_eq_true_eq]
  exact fun same => no (List.mem_map.mpr ⟨_, here, same⟩)

/-- These keys all lead to different results. -/
theorem results_differ (constants_differ : (arms.map Prod.fst).Nodup) (results_differ : (arms.map Prod.snd).Nodup)
    (fits_none : other ∉ arms.map Prod.fst) : Set.InjOn (firstArm (waiting arms)) (eachOnce arms other) := by
  have result : ∀ key ∈ arms.map Prod.fst, ∃ b, (key, b) ∈ arms ∧ firstArm (waiting arms) key = some b := fun key mem => by
    obtain ⟨⟨c, b⟩, here, rfl⟩ := List.mem_map.mp mem
    exact ⟨b, here, firstArm_waiting constants_differ here⟩
  intro key mem key' mem' same
  simp only [eachOnce, Finset.coe_insert, List.coe_toFinset, Set.mem_insert_iff, Set.mem_ofPred_eq] at mem mem'
  rcases mem with rfl | mem <;> rcases mem' with rfl | mem'
  · rfl
  · obtain ⟨b, _, is⟩ := result _ mem'
    rw [firstArm_none fits_none, is] at same
    cases same
  · obtain ⟨b, _, is⟩ := result _ mem
    rw [firstArm_none fits_none, is] at same
    cases same
  · obtain ⟨b, here, is⟩ := result _ mem
    obtain ⟨b', here', is'⟩ := result _ mem'
    rw [is, is'] at same
    cases same
    exact congrArg Prod.fst (List.inj_on_of_nodup_map results_differ here here' rfl)

variable {Q : Type v} {reply : Q → K → Bool}

/-- **Nobody saves more than one question in the worst case.** Let the arms wait for different constants and give
different results, and let some key fit none. Take any machine that is right for all keys, whatever its questions are, if
only each has two replies. Then there is a key for which it asks at most one question less than `compiled` ever asks. -/
theorem compiled_close (constants_differ : (arms.map Prod.fst).Nodup) (results_differ' : (arms.map Prod.snd).Nodup)
    (fits_none : other ∉ arms.map Prod.fst) (t : Tree (fun _ : Q => Bool) (Option B))
    (right : ∀ key, t.run reply key = firstArm (waiting arms) key) :
    ∃ hard, ∀ key, ((compiled (waiting arms)).asked compare key).length ≤ (t.asked reply hard).length + 1 := by
  classical
  obtain ⟨hard, _, many⟩ := somebody_asks (reply := reply) t (eachOnce arms other) ⟨other, Finset.mem_insert_self _ _⟩
    id (by simpa only [id, right] using results_differ constants_differ results_differ' fits_none)
  rw [eachOnce_card constants_differ fits_none] at many
  refine ⟨hard, fun key => (compiled_asks _ key).trans (Nat.succ_le_succ ((Nat.clog_mono_right 2 ?_).trans many))⟩
  simp [waiting]

/-- **Nor more than two on average**, if each arm is taken as often as the others and as none. -/
theorem compiled_close_on_average (constants_differ : (arms.map Prod.fst).Nodup)
    (results_differ' : (arms.map Prod.snd).Nodup) (fits_none : other ∉ arms.map Prod.fst)
    (t : Tree (fun _ : Q => Bool) (Option B)) (right : ∀ key, t.run reply key = firstArm (waiting arms) key) :
    ∑ key ∈ eachOnce arms other, ((compiled (waiting arms)).asked compare key).length ≤
      ∑ key ∈ eachOnce arms other, (t.asked reply key).length + 2 * (arms.length + 1) := by
  classical
  have average := everybody_asks (reply := reply) t (eachOnce arms other) id (by
    simpa only [id, right] using results_differ constants_differ results_differ' fits_none)
  rw [eachOnce_card constants_differ fits_none] at average
  have lower : (arms.length + 1) * Nat.log 2 (arms.length + 1) ≤ ∑ key ∈ eachOnce arms other, (t.asked reply key).length := by
    have := mul_le_mul_of_nonneg_left (Real.natLog_le_logb (arms.length + 1) 2)
      (Nat.cast_nonneg (α := ℝ) (arms.length + 1))
    exact_mod_cast this.trans average
  have each : ∀ key ∈ eachOnce arms other, ((compiled (waiting arms)).asked compare key).length ≤
      Nat.log 2 (arms.length + 1) + 2 := fun key _ => by
    refine (compiled_asks _ key).trans (Nat.succ_le_succ (Nat.clog_le_of_le_pow ?_))
    have : arms.length + 1 < 2 ^ (Nat.log 2 (arms.length + 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    simp only [waiting, List.length_map]
    omega
  refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
  rw [eachOnce_card constants_differ fits_none, smul_eq_mul, Nat.mul_add, Nat.mul_comm (arms.length + 1) 2]
  exact Nat.add_le_add_right lower _

/-- **The table tells exactly as much as is needed**, so the bound can't be raised. -/
theorem table_meets [DecidableEq B] (constants_differ : (arms.map Prod.fst).Nodup) (results_differ' : (arms.map Prod.snd).Nodup)
    (fits_none : other ∉ arms.map Prod.fst) :
    ∑ key ∈ eachOnce arms other, (table (waiting arms)).information (which (waiting arms)) key =
      variety (eachOnce arms other) fun key => (table (waiting arms)).run (which (waiting arms)) key := by
  have length : (constants (waiting arms)).length = arms.length := by
    have : (waiting arms).filterMap Prod.fst = arms.map Prod.fst := by
      rw [waiting, List.filterMap_map, ← List.filterMap_eq_map]
      rfl
    rw [constants, Finset.length_sort, this, List.toFinset_card_of_nodup constants_differ, List.length_map]
  simp only [table_run]
  rw [variety_of_injective _ _ (results_differ constants_differ results_differ' fits_none),
    eachOnce_card constants_differ fits_none]
  simp [Tree.information, table, Tree.asked, length, eachOnce_card constants_differ fits_none]

end Close

end Constants

/-! ### Several columns -/

section Columns

variable {K : Type u} [LinearOrder K] {B : Type x}

/-- A row fits if the constants it has stand in the fields of the key. -/
def fitsRow : List K → List (Option K) → Bool
  | [], [] => true
  | k :: key, p :: ps => p.all (fun c => decide (c = k)) && fitsRow key ps
  | _, _ => false

/-- **The meaning**: the first row that fits. -/
def firstRow (rows : List (List (Option K) × B)) (key : List K) : Option B :=
  (rows.find? fun row => fitsRow key row.1).map Prod.snd

/-- The constants in a column. -/
def column (rows : List (List (Option K) × B)) (i : ℕ) : Finset K := (rows.filterMap fun row => row.1[i]?.join).toFinset

/-- What is left of a row when the first field has been read, and is one of the constants or none of them. -/
def leftOf (found : Option K) (row : List (Option K) × B) : Option (List (Option K) × B) :=
  match row with
  | ([], _) => none
  | (p :: ps, b) => if p.all fun c => decide (found = some c) then some (ps, b) else none

/-- The questions about a field. -/
def inColumn {O : Type w} (i : ℕ) : Tree (fun _ : Comparison K => Bool) O → Tree (fun _ : ℕ × Comparison K => Bool) O
  | .leaf result => .leaf result
  | .ask q next => .ask (i, q) fun yes => inColumn i (next yes)

/-- The reply to a question about a field. -/
def compareField (q : ℕ × Comparison K) (key : List K) : Bool := key[q.1]?.any (compare q.2)

theorem inColumn_run {O : Type w} (t : Tree (fun _ : Comparison K => Bool) O) {key : List K} {i : ℕ} {k : K}
    (field : key[i]? = some k) : (inColumn i t).run compareField key = t.run compare k := by
  induction t with
  | leaf => rfl
  | ask q next ih => rw [inColumn, Tree.run, Tree.run, ← ih]; simp [compareField, field]

theorem inColumn_asked {O : Type w} (t : Tree (fun _ : Comparison K => Bool) O) {key : List K} {i : ℕ} {k : K}
    (field : key[i]? = some k) : ((inColumn i t).asked compareField key).length = (t.asked compare k).length := by
  induction t with
  | leaf => rfl
  | ask q next ih =>
    rw [inColumn, Tree.asked, Tree.asked, List.length_cons, List.length_cons, ← ih]; simp [compareField, field]

/-- **The columns one after the other**: find out which constant of the first column the first field is, if any, and go on
with what is left of the rows. -/
def byColumns : ℕ → ℕ → List (List (Option K) × B) → Tree (fun _ : ℕ × Comparison K => Bool) (Option B)
  | 0, _, rows => .leaf (firstRow rows [])
  | n + 1, i, rows =>
      (inColumn i (search ((column rows 0).sort (· ≤ ·)))).bind fun found => byColumns n (i + 1) (rows.filterMap (leftOf found))

theorem firstRow_left (rows : List (List (Option K) × B)) (k : K) (key : List K) :
    firstRow rows (k :: key) = firstRow (rows.filterMap (leftOf (if k ∈ column rows 0 then some k else none))) key := by
  suffices general : ∀ found : Option K, (∀ row ∈ rows, ∀ c, row.1[0]? = some (some c) → (found = some c ↔ c = k)) →
      firstRow rows (k :: key) = firstRow (rows.filterMap (leftOf found)) key by
    refine general _ fun row mem c first => ?_
    have there : c ∈ column rows 0 := by
      simp only [column, List.mem_toFinset, List.mem_filterMap]
      exact ⟨row, mem, by simp [first]⟩
    split
    case isTrue => simp [eq_comm]
    case isFalse no => simpa using fun same : c = k => no (same ▸ there)
  intro found right
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have later := ih fun row mem => right row (List.mem_cons_of_mem _ mem)
    obtain ⟨_ | ⟨_ | c, ps⟩, b⟩ := row
    · rw [firstRow, List.find?_cons_of_neg (by simp [fitsRow]), List.filterMap_cons_none (by rfl)]
      exact later
    · rw [List.filterMap_cons_some (b := (ps, b)) (by simp [leftOf])]
      by_cases this : fitsRow key ps
      · simp [firstRow, fitsRow, this]
      · rw [firstRow, firstRow, List.find?_cons_of_neg (by simp [fitsRow, this]), List.find?_cons_of_neg (by simpa using this)]
        exact later
    · have first := right _ List.mem_cons_self c rfl
      by_cases same : c = k
      · rw [List.filterMap_cons_some (b := (ps, b)) (by simp [leftOf, first.mpr same])]
        by_cases this : fitsRow key ps
        · simp [firstRow, fitsRow, this, same]
        · rw [firstRow, firstRow, List.find?_cons_of_neg (by simp [fitsRow, this]),
            List.find?_cons_of_neg (by simpa using this)]
          exact later
      · rw [firstRow, List.find?_cons_of_neg (by simp [fitsRow, same]),
          List.filterMap_cons_none (by simp [leftOf, mt first.mp same])]
        exact later

theorem byColumns_run (n : ℕ) (rows : List (List (Option K) × B)) (before key : List K) (length : key.length = n) :
    (byColumns n before.length rows).run compareField (before ++ key) = firstRow rows key := by
  induction n generalizing rows before key with
  | zero => rw [List.length_eq_zero_iff.mp length]; rfl
  | succ n ih =>
    obtain ⟨k, key, rfl⟩ := List.exists_cons_of_length_eq_add_one length
    rw [byColumns, Tree.bind_run, inColumn_run _ (k := k) (by simp), search_run (Finset.sortedLT_sort _).pairwise]
    simp only [Finset.mem_sort]
    have := ih (rows.filterMap (leftOf (if k ∈ column rows 0 then some k else none))) (before ++ [k]) key (by simpa using length)
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
      List.nil_append] at this
    rw [firstRow_left, ← this]

private theorem column_left (rows : List (List (Option K) × B)) (found : Option K) (i : ℕ) :
    column (rows.filterMap (leftOf found)) i ⊆ column rows (i + 1) := by
  intro c mem
  simp only [column, List.mem_toFinset, List.mem_filterMap] at mem ⊢
  obtain ⟨_, ⟨⟨_ | ⟨p, ps⟩, b⟩, here, left⟩, is⟩ := mem
  · cases left
  · simp only [leftOf] at left
    split at left
    · cases left
      exact ⟨_, here, by simpa using is⟩
    · cases left

/-- **The questions add up over the columns**, and each column is read at most once. -/
theorem byColumns_asks (n : ℕ) (rows : List (List (Option K) × B)) (before key : List K) (length : key.length = n) :
    ((byColumns n before.length rows).asked compareField (before ++ key)).length ≤
      ∑ i ∈ Finset.range n, price (column rows i).card := by
  induction n generalizing rows before key with
  | zero => simp [byColumns, Tree.asked]
  | succ n ih =>
    obtain ⟨k, key, rfl⟩ := List.exists_cons_of_length_eq_add_one length
    rw [byColumns, Tree.bind_asked, List.length_append, inColumn_asked _ (k := k) (by simp), Finset.sum_range_succ', Nat.add_comm]
    refine Nat.add_le_add ?_ (by simpa using search_asks ((column rows 0).sort (· ≤ ·)) k)
    generalize (inColumn before.length (search ((column rows 0).sort (· ≤ ·)))).run compareField (before ++ k :: key) = found
    have := ih (rows.filterMap (leftOf found)) (before ++ [k]) key (by simpa using length)
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
      List.nil_append] at this
    exact this.trans (Finset.sum_le_sum fun i _ => price_mono (Finset.card_le_card (column_left rows found i)))

/-- **Everybody has to ask about a field that matters**: if the key goes to another arm when only this field is changed,
every machine that is right asks something about it. -/
theorem field_asked {Q : Type v} (reply : ℕ × Q → List K → Bool)
    (local_ : ∀ i q (key key' : List K), key[i]? = key'[i]? → reply (i, q) key = reply (i, q) key')
    (t : Tree (fun _ : ℕ × Q => Bool) (Option B)) {rows : List (List (Option K) × B)}
    (right : ∀ key, t.run reply key = firstRow rows key) {key : List K} {i : ℕ} {k : K}
    (another : firstRow rows (key.set i k) ≠ firstRow rows key) : ∃ q ∈ t.asked reply key, q.1 = i := by
  refine t.matters reply (fun q => q.1 = i) (s' := key.set i k) (fun q not => ?_) (by rw [right, right]; exact another.symm)
  exact local_ _ _ _ _ (by rw [List.getElem?_set_ne (Ne.symm not)])

end Columns

/-! ### How much one after the other loses -/

section Gap

/-- `n` arms that wait for `0`, `1`, ... -/
def numbered (n : ℕ) : List (Option ℕ × ℕ) := (List.range n).map fun i => (some i, i)

private theorem oneByOne_numbered (from_ n key : ℕ) (low : from_ ≤ key) (high : key < from_ + n) :
    ((oneByOne ((List.range' from_ n).map fun i => (some i, i))).asked compare key).length = key - from_ + 1 := by
  induction n generalizing from_ with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, oneByOne, Tree.asked, List.length_cons]
    by_cases same : key = from_
    · simp [compare, same, Tree.asked]
    · simp only [compare, same, decide_false, Bool.false_eq_true, ite_false]
      rw [ih (from_ + 1) (by omega) (by omega)]
      omega

/-- If each of the `n` arms is taken once, one after the other asks `n (n + 1) / 2` questions. -/
theorem oneByOne_total (n : ℕ) :
    2 * ∑ key ∈ Finset.range n, ((oneByOne (numbered n)).asked compare key).length = n * (n + 1) := by
  have each : ∀ key ∈ Finset.range n, ((oneByOne (numbered n)).asked compare key).length = key + 1 := fun key mem => by
    have := oneByOne_numbered 0 n key (Nat.zero_le _) (by simpa using mem)
    rwa [← List.range_eq_range'] at this
  rw [Finset.sum_congr rfl each, Finset.sum_add_distrib, Nat.mul_add, Nat.mul_comm 2 (∑ i ∈ Finset.range n, i),
    Finset.sum_range_id_mul_two]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel]; ring

/-- **The gap is as large as you like.** -/
theorem gap (factor : ℕ) : ∃ n,
    factor * ∑ key ∈ Finset.range n, ((compiled (numbered n)).asked compare key).length <
      ∑ key ∈ Finset.range n, ((oneByOne (numbered n)).asked compare key).length := by
  refine ⟨2 ^ (2 * factor + 5), ?_⟩
  set j := 2 * factor + 5 with hj
  have upper : ∑ key ∈ Finset.range (2 ^ j), ((compiled (numbered (2 ^ j))).asked compare key).length ≤ 2 ^ j * (j + 1) := by
    refine (Finset.sum_le_card_nsmul _ _ (j + 1) fun key _ => ?_).trans (by simp)
    simpa [numbered] using compiled_asks (numbered (2 ^ j)) key
  have total := oneByOne_total (2 ^ j)
  have grows : factor + 1 ≤ 2 ^ factor := Nat.lt_two_pow_self
  have large : 2 * (factor * (j + 1)) < 2 ^ j + 1 := by
    have : 2 ^ j = 32 * (2 ^ factor * 2 ^ factor) := by rw [hj, pow_add, two_mul, pow_add]; ring
    rw [this, hj]
    nlinarith [Nat.mul_le_mul grows grows]
  have pos : 0 < 2 ^ j := by positivity
  have := Nat.mul_le_mul_left factor upper
  nlinarith [Nat.mul_lt_mul_of_pos_left large pos]

end Gap

/-! ### Arms that are conditions -/

section Conditions

open Mettapedia.Machines.Step.LowerBounds (DTree)

/-- A machine whose questions have two replies is a decision tree over the questions. -/
def _root_.Mettapedia.GSLT.Control.Questions.Tree.toDTree {Q : Type v} {O : Type x} : Tree (fun _ : Q => Bool) O → DTree Q O
  | .leaf result => .leaf result
  | .ask q next => .ask q (next false).toDTree (next true).toDTree

theorem _root_.Mettapedia.GSLT.Control.Questions.Tree.toDTree_eval {Q : Type v} {O : Type x} (t : Tree (fun _ : Q => Bool) O) (s : Q → Bool) :
    t.toDTree.eval s = t.run (fun q s => s q) s := by
  induction t with
  | leaf => rfl
  | ask q next ih => cases h : s q <;> simp [Tree.toDTree, DTree.eval, Tree.run, h, ih]

theorem _root_.Mettapedia.GSLT.Control.Questions.Tree.toDTree_asked {Q : Type v} {O : Type x} (t : Tree (fun _ : Q => Bool) O) (s : Q → Bool) :
    t.toDTree.asked s = t.asked (fun q s => s q) s := by
  induction t with
  | leaf => rfl
  | ask q next ih => cases h : s q <;> simp [Tree.toDTree, DTree.asked, Tree.asked, h, ih]

/-- One condition after the other. -/
def inOrder : List ℕ → Tree (fun _ : ℕ => Bool) (Option ℕ)
  | [] => .leaf none
  | i :: rest => .ask i fun yes => if yes then .leaf (some i) else inOrder rest

theorem inOrder_run (arms : List ℕ) (holds : ℕ → Bool) : (inOrder arms).run (fun i s => s i) holds = arms.find? holds := by
  induction arms with
  | nil => rfl
  | cons i rest ih => cases h : holds i <;> simp [inOrder, Tree.run, h, ih]

/-- **Conditions are asked in order, and nobody does better.** Whoever finds the first of `n` conditions that holds, and
knows nothing else about them, asks everything that is asked by going through them in order, whichever hold. -/
theorem conditions_in_order (t : Tree (fun _ : ℕ => Bool) (Option ℕ)) (n : ℕ)
    (right : ∀ holds, t.run (fun i s => s i) holds = (List.range n).find? holds) (holds : ℕ → Bool) :
    ((inOrder (List.range n)).asked (fun i s => s i) holds).length ≤ (t.asked (fun i s => s i) holds).length := by
  have all : ∀ from_ m, from_ + m = n → (∀ j < from_, holds j = false) →
      ∀ i ∈ (inOrder (List.range' from_ m)).asked (fun i s => s i) holds, i ∈ t.asked (fun i s => s i) holds := by
    intro from_ m
    induction m generalizing from_ with
    | zero => simp [inOrder, Tree.asked]
    | succ m ih =>
      intro sum before i mem
      rw [List.range'_succ, inOrder, Tree.asked, List.mem_cons] at mem
      rcases mem with rfl | mem
      · rw [← t.toDTree_asked]
        exact Mettapedia.Machines.Step.LowerBounds.first_match_asks_prefix t.toDTree n
          (fun x => by rw [t.toDTree_eval, right]) holds i (by omega) before
      · cases h : holds from_ with
        | true => simp [h, Tree.asked] at mem
        | false =>
          simp only [h, Bool.false_eq_true, ite_false] at mem
          refine ih (from_ + 1) (by omega) (fun j less => ?_) i mem
          rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
          · exact before j less
          · exact h
  have once : ∀ from_ m, ((inOrder (List.range' from_ m)).asked (fun i s => s i) holds).Sublist (List.range' from_ m) := by
    intro from_ m
    induction m generalizing from_ with
    | zero => exact .refl _
    | succ m ih =>
      rw [List.range'_succ, inOrder, Tree.asked]
      cases h : holds from_
      · simpa using (ih (from_ + 1)).cons_cons from_
      · simp [Tree.asked]
  rw [List.range_eq_range']
  exact ((List.subperm_of_subset ((once 0 n).nodup List.nodup_range') (all 0 n (by omega) (by simp))).length_le)

end Conditions

/-! ## A key with several answers, or none -/

section Keys

variable {V : Type u} {O : Type x}

/-- What a key has given so far, and whether it is done. -/
structure Key (V : Type u) where
  given : List V
  done : Bool

/-- How it goes on: as long as it isn't done, more answers may come. -/
def Key.Later (before after : Key V) : Prop :=
  after = before ∨ before.done = false ∧ before.given <+: after.given

/-- **What a case says**: each answer goes to its arm, which gives any number of results. The arm for "no answer" is taken
when the key is done and there was none. -/
def said (arm : V → List O) (empty : List O) (key : Key V) : List O :=
  key.given.flatMap arm ++ if key.done && key.given.isEmpty then empty else []

/-- **What has been said is never taken back.** -/
theorem said_stays (arm : V → List O) (empty : List O) {before after : Key V} (later : before.Later after) :
    said arm empty before <+: said arm empty after := by
  rcases later with rfl | ⟨going_on, more, rest⟩
  · exact List.prefix_rfl
  · rw [said, said, going_on, ← rest, List.flatMap_append]
    simp

/-- **One bit is kept of all the answers**: whether there was one. -/
theorem one_bit (arm : V → List O) (empty : List O) (given : List V) :
    said arm empty ⟨given, true⟩ = given.flatMap arm ++ if given.isEmpty then empty else [] := by
  simp [said]

/-- **And that bit is needed**: whoever has the arms' results, and decides about the last arm from what was kept, has to
keep something else when there was no answer than after any answer whose arm gives nothing. -/
theorem bit_is_needed {M : Type w} (arm : V → List O) (empty : List O) (some : empty ≠ []) (keep : List V → M)
    (last : M → List O) (right : ∀ given, said arm empty ⟨given, true⟩ = given.flatMap arm ++ last (keep given))
    (v : V) : keep [] ≠ keep [v] := by
  intro same
  have none := right []
  have one := right [v]
  rw [same] at none
  simp only [said, List.flatMap_nil, List.nil_append, List.isEmpty_nil, List.isEmpty_cons, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ite_true, ite_false, List.append_nil] at none one
  exact some (none.trans (List.self_eq_append_right.mp one))

end Keys

/-! ## Controls -/

namespace Controls

/-- 128 arms: one after the other up to 128 questions, by halving at most 8. Nobody can do with fewer than 8 for all of
them and a key that fits none. -/
theorem many_arms :
    ((oneByOne (numbered 128)).asked compare 127).length = 128 ∧
      (∀ key, ((compiled (numbered 128)).asked compare key).length ≤ 8) ∧ Nat.clog 2 129 = 8 := by
  refine ⟨by decide +kernel, fun key => (compiled_asks _ key).trans ?_, by decide +kernel⟩
  simp [numbered]
  decide +kernel

/-- The order in which arms are written decides what they mean: the first of two arms for `1` is taken, and nothing after
an arm that takes everything. -/
theorem first_counts :
    firstArm [(some 1, 10), (some 1, 11), (none, 12), (some 2, 13)] 1 = some 10 ∧
      firstArm [(some 1, 10), (some 1, 11), (none, 12), (some 2, 13)] 2 = some 12 := by
  decide +kernel

/-- Four arms over two fields: `(1, 1)`, `(1, _)`, `(_, 2)` and `(_, _)`. -/
def twoFields : List (List (Option ℕ) × ℕ) :=
  [([some 1, some 1], 10), ([some 1, none], 11), ([none, some 2], 12), ([none, none], 13)]

/-- There is one constant in the first field and there are two in the second. So three questions are enough, and which arm
is found is the first that fits, though the third arm fits `(1, 2)` as well as the second does. -/
theorem two_fields (key : List ℕ) (length : key.length = 2) :
    ((byColumns 2 0 twoFields).asked compareField key).length ≤ 3 ∧
      (byColumns 2 0 twoFields).run compareField [1, 2] = some 11 := by
  refine ⟨(byColumns_asks 2 twoFields [] key length).trans (by decide +kernel), ?_⟩
  exact (byColumns_run 2 twoFields [] [1, 2] rfl).trans (by decide +kernel)

/-- What a machine asks that reads the program anew in each round: is the word at the call this one? And then about the
key. -/
def forgetful (words : ℕ) : Tree (fun _ : Bool ⊕ ℕ => Bool) Bool :=
  (List.range words).foldr (fun w rest => .ask (.inr w) fun _ => rest) (.ask (.inl true) .leaf)

/-- The word at the call is in the text; whether the key is `true` isn't. -/
def look : Bool ⊕ ℕ → ℕ × Bool → Bool
  | .inl b, s => s.2 == b
  | .inr w, s => s.1 == w

/-- **Everything but one question is wasted.** With 130 words it asks 131 questions in each round, and 130 of them are
settled. -/
theorem forgetful_wastes (words text : ℕ) (key : Bool) :
    ((forgetful words).asked look (text, key)).length = words + 1 ∧
      (((forgetful words).knowing look (sameText text)).asked look (text, key)).length = 1 := by
  have length : ((forgetful words).asked look (text, key)).length = words + 1 := by
    rw [forgetful]
    induction words with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldr_append]
      clear ih
      suffices general : ∀ (l : List ℕ) (t : Tree (fun _ : Bool ⊕ ℕ => Bool) Bool),
          ((l.foldr (fun w rest => Tree.ask (.inr w) fun _ => rest) t).asked look (text, key)).length =
            l.length + (t.asked look (text, key)).length by
        rw [general]; simp [Tree.asked]
      intro l t
      induction l with
      | nil => simp
      | cons w l ih => rw [List.foldr_cons, Tree.asked, List.length_cons, ih, List.length_cons]; omega
  refine ⟨length, ?_⟩
  have settled : ∀ w, Settled look (sameText (Key := Bool) text) (.inr w) := fun w =>
    ⟨text == w, fun s same => by rw [look, (same : s.1 = text)]⟩
  have open_ : ¬ Settled look (sameText (Key := Bool) text) (.inl true) := fun ⟨a, same⟩ => by
    have yes := same (text, true) rfl
    have no := same (text, false) rfl
    exact absurd (yes.trans no.symm) (by simp [look])
  suffices general : ∀ l : List ℕ, ((l.foldr (fun w rest => Tree.ask (.inr w) fun _ => rest)
      (Tree.ask (A := fun _ : Bool ⊕ ℕ => Bool) (.inl true) .leaf)).knowing look (sameText text)) =
        (Tree.ask (A := fun _ : Bool ⊕ ℕ => Bool) (O := Bool) (.inl true) .leaf).knowing look (sameText text) by
    rw [forgetful, general, Tree.knowing, dite_eq_right open_]
    rfl
  intro l
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.foldr_cons, Tree.knowing, dite_eq_left (settled w), ih]

/-- If the same arm is taken every time, the results don't differ at all, and the bound says nothing: whoever knows how
often each arm is taken can ask less than `compiled`. -/
theorem always_the_same (rounds : Finset ℕ) : variety rounds (fun _ => (0 : ℕ)) = 0 := by
  rcases rounds.eq_empty_or_nonempty with rfl | some
  · simp [variety]
  · simp [variety, Finset.image_const some]

/-- An arm for "no answer" that doesn't wait for the key to be done takes back what it said. -/
theorem too_early : let hasty : Key ℕ → List ℕ := fun key => key.given.flatMap (fun v => [v]) ++ if key.given.isEmpty then [0] else []
    ∃ before after : Key ℕ, before.Later after ∧ ¬ hasty before <+: hasty after :=
  ⟨⟨[], false⟩, ⟨[7], false⟩, .inr ⟨rfl, List.nil_prefix⟩, by decide +kernel⟩

/-- An answer whose arm gives nothing isn't "no answer". -/
theorem nothing_is_not_no_answer :
    said (fun _ : ℕ => ([] : List ℕ)) [0] ⟨[7], true⟩ = [] ∧ said (fun _ : ℕ => ([] : List ℕ)) [0] ⟨[], true⟩ = [0] := by
  decide +kernel

end Controls

end Mettapedia.GSLT.Control.DispatchQuestions
