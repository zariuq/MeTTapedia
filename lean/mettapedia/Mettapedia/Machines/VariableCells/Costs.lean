module

public import Mettapedia.Machines.VariableCells.OneBranch
public import Mettapedia.Machines.VariableCells.SmallTerms
public import Mettapedia.Machines.Step.LowerBounds
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# What bindings cost: any store, cells with a log, and versions

Costs are counted in words of a memory that are read and written. What it costs to read and to build terms is
not counted.

**Any store** (`HoldsFor`). A store is given by how it answers a question: it reads words, one after the
other, and the next address can depend on what was read (`ReadOnlyQuery.Program`). Nothing is said about how
it writes.
* A question about a variable whose value is not always the same reads at least one word
  (`question_reads`), and a binding that changes something writes at least one (`change_writes`).
* **It is not true of every store that going back writes one word for each binding that is undone.** With
  versions it is one word, however many bindings are undone (`versions_go_back_with_one_write`,
  `one_write_undoes_many`).
* It is true of every store that answers each question with a single read, with a word of its own for
  each variable (`direct_writes`). And if a word cannot hold two values, the words are its own
  (`own_word`, `two_in_a_word`).

**Cells with a log** (`cells_cost`). Take a run that hands out nothing. Each question reads one word, and all
the rest is paid by the bindings: at most three words written for each, namely the cell, the record, and
the cell again when it is undone, and one read. So over the whole run the cells are within a constant factor
of any store, also of one with versions, although a single going back can be dearer
(`cells_near_any_store`). Copies, alternatives that go on by themselves and tidying the log come on top
(`Branch.spendsAside`).

**Two alternatives in turn.** They have `d` bindings each and are resumed in turn, `m` times. What is written:
* on **one** set of cells, which holds the alternative whose turn it is, at least `2 * d * m` words
  (`turns_on_cells`), and this can be reached (`turns_on_cells_attained`);
* with versions `2 * d + m` (`turns_on_versions`). But a question then goes through the versions that came
  after the binding, up to `d + 1` words (`versions_read_the_chain`);
* with a set of cells for each alternative, which is what `Op.detach` makes, one word for each variable of
  each alternative and then `m` (`turns_on_own_cells`). A question reads two words.

**Copying against moving.** A term goes out. A copy writes one cell for each variable that the term reaches
(`copied`). Moving writes only for those that have not moved yet (`moving`), and as long as the branch does
not go back, each variable moves once (`each_variable_moves_once`). So `n` terms with the same `s`
variables cost `n * s` copies and `s` moves (`same_variables_again`). If the branch goes back in between,
the moves are undone and made again (`moves_again`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.MarkedUndoLog.Logged (restore)
open Mettapedia.Machines.ReadOnlyQuery (Program)
open Mettapedia.Machines.Step.LowerBounds (applyWrites applyWrites_of_notMem writes_lower_bound)

universe u v w

/-! ## Any store -/

section Questions

variable {A W R : Type*}

/-- The answer of a question from the memory `m`. -/
def answer (m : A → W) (p : Program A W R) : R := (ReadOnlyQuery.run m p).answer

/-- The addresses that the question reads. -/
def addresses (m : A → W) (p : Program A W R) : List A := (ReadOnlyQuery.run m p).reads.map Prod.fst

@[simp] theorem answer_pure (m : A → W) (r : R) : answer m (.pure r) = r := rfl

@[simp] theorem answer_read (m : A → W) (a : A) (next : W → Program A W R) :
    answer m (.read a next) = answer m (next (m a)) := rfl

@[simp] theorem addresses_pure (m : A → W) (r : R) : addresses m (.pure r : Program A W R) = [] := rfl

@[simp] theorem addresses_read (m : A → W) (a : A) (next : W → Program A W R) :
    addresses m (.read a next) = a :: addresses m (next (m a)) := rfl

/-- Memories that agree on what is read give the same answer. -/
theorem answer_congr {m m' : A → W} (p : Program A W R) (agree : ∀ a ∈ addresses m p, m a = m' a) :
    answer m p = answer m' p := by
  refine congrArg _ (ReadOnlyQuery.run_eq_of_agrees m m' p fun read mem => ?_).symm
  rw [← agree read.1 (List.mem_map_of_mem mem)]
  exact ReadOnlyQuery.run_agrees m p read mem

end Questions

section AnyStore

variable {A W X V : Type*} {ask : X → Program A W V} {m m' : A → W} {e e' : X → V}

/-- The memory `m` holds the values `e`, for somebody who asks in the way `ask`. -/
def HoldsFor (ask : X → Program A W V) (m : A → W) (e : X → V) : Prop := ∀ x, answer m (ask x) = e x

/-- **One read for each question**: if a store can hold two values for `x`, a question about `x` reads at
least one word, in every memory. -/
theorem question_reads (one : HoldsFor ask m e) (two : HoldsFor ask m' e') {x : X} (differ : e x ≠ e' x)
    (now : A → W) : 1 ≤ (addresses now (ask x)).length := by
  have first := one x
  have second := two x
  cases h : ask x with
  | pure r =>
    rw [h] at first second
    exact absurd (first.symm.trans second) differ
  | read a next => simp

/-- **One write for each binding** that changes a value. -/
theorem change_writes [DecidableEq A] {ws : List (A × W)} (before : HoldsFor ask m e)
    (after : HoldsFor ask (applyWrites ws m) e') (differ : e ≠ e') : 1 ≤ ws.length := by
  rcases ws with _ | ⟨w, ws⟩
  · exact absurd (funext fun x => (before x).symm.trans (after x)) differ
  · simp

/-- **A store that answers with a single read writes one word for each value that changes**, whatever the
reason for the change: a binding, or going back. Every variable has a word of its own, `place x`. -/
theorem direct_writes [DecidableEq A] [DecidableEq X] {place : X → A}
    (single : ∀ x m, ∀ a ∈ addresses m (ask x), a = place x) (own : Function.Injective place)
    {ws : List (A × W)} (before : HoldsFor ask m e) (after : HoldsFor ask (applyWrites ws m) e')
    (changed : Finset X) (differ : ∀ x ∈ changed, e x ≠ e' x) : changed.card ≤ ws.length := by
  rw [← Finset.card_image_of_injective changed own]
  refine writes_lower_bound ws m _ fun a mem same => ?_
  obtain ⟨x, inside, rfl⟩ := Finset.mem_image.1 mem
  refine differ x inside ((before x).symm.trans (Eq.trans ?_ (after x)))
  exact answer_congr (ask x) fun a reads => by rw [single x m a reads, same]

/-- **A word that has no room for two values belongs to one variable.** If single reads answer every
question, and every pair of values can occur, then two variables share a word only if words have as many
contents as there are pairs of values. -/
theorem own_word [Fintype W] [Fintype V] {place : X → A}
    (single : ∀ x m, ∀ a ∈ addresses m (ask x), a = place x) {x y : X}
    (every : ∀ p q : V, ∃ m, answer m (ask x) = p ∧ answer m (ask y) = q)
    (room : Fintype.card W < Fintype.card V * Fintype.card V) : place x ≠ place y := by
  intro same
  choose memory first second using every
  have : Function.Injective fun p : V × V => memory p.1 p.2 (place x) := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ equal
    have one := answer_congr (m := memory p q) (m' := memory p' q') (ask x)
      fun a reads => by rw [single x _ a reads]; exact equal
    have two := answer_congr (m := memory p q) (m' := memory p' q') (ask y)
      fun a reads => by rw [single y _ a reads, ← same]; exact equal
    rw [first, first] at one
    rw [second, second] at two
    exact Prod.ext one two
  have := Fintype.card_le_of_injective _ this
  rw [Fintype.card_prod] at this
  omega

/-- **With room for two values two variables can share a word**, although every question is a single read and
every pair of values occurs. So the condition on the room cannot be left out. -/
theorem two_in_a_word :
    let ask : Bool → Program Unit (Bool × Bool) Bool := fun x => .read () fun w => .pure (bif x then w.2 else w.1)
    (∀ x m, ∀ a ∈ addresses m (ask x), a = ()) ∧
      ∀ p q : Bool, ∃ m, answer m (ask false) = p ∧ answer m (ask true) = q :=
  ⟨fun _ _ _ _ => rfl, fun p q => ⟨fun _ => (p, q), rfl, rfl⟩⟩

/-- What a memory has at the places of a list after they were written, each with a word that depends only on
the place. -/
theorem applyWrites_map {K : Type*} [DecidableEq A] [DecidableEq K] {place : K → A}
    (own : Function.Injective place) (word : K → W) (l : List K) (m : A → W) (k : K) :
    applyWrites (l.map fun k => (place k, word k)) m (place k) = if k ∈ l then word k else m (place k) := by
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    show applyWrites (l.map fun k => (place k, word k)) (Function.update m (place j) (word j)) (place k) = _
    rw [ih]
    by_cases later : k ∈ l
    · simp [later]
    · by_cases same : k = j
      · subst same; simp
      · have : place k ≠ place j := fun eq => same (own eq)
        simp [later, same, this]

end AnyStore

/-! ## Versions in a memory -/

section VersionMemory

variable {X V : Type*} [DecidableEq X]

/-- A word of a memory with versions: the number of the present version, or a node, which says what was
added to which older version. -/
inductive Word (X V : Type*) where
  | version (n : ℕ)
  | node (older : ℕ) (x : X) (c : V)
  | empty

/-- Look for `x` in version `n`, whose newest node has the address `n`. Version 0 has nothing in it. -/
def lookIn (free : V) (x : X) : ℕ → ℕ → Program ℕ (Word X V) V
  | 0, _ => .pure free
  | steps + 1, n =>
    if n = 0 then .pure free
    else .read n fun
      | .node older y c => if y = x then .pure c else lookIn free x steps older
      | _ => .pure free

/-- Read the number of the present version at address 0, and look there. -/
def askVersion (free : V) (x : X) : Program ℕ (Word X V) V :=
  .read 0 fun
    | .version n => lookIn free x n n
    | _ => .pure free

/-- The values in version `n` of a memory. -/
def valuesIn (free : V) (m : ℕ → Word X V) (n : ℕ) (x : X) : V := answer m (lookIn free x n n)

theorem lookIn_reads (free : V) (x : X) (m : ℕ → Word X V) (steps n : ℕ) :
    ∀ a ∈ addresses m (lookIn free x steps n), a ≠ 0 := by
  induction steps generalizing n with
  | zero => simp [lookIn]
  | succ steps ih =>
    unfold lookIn
    split
    · simp
    · next some =>
      intro a mem
      rw [addresses_read] at mem
      rcases List.mem_cons.1 mem with rfl | later
      · exact some
      · cases h : m n with
        | node older y c =>
          rw [h] at later
          simp only at later
          split at later
          · cases later
          · exact ih older a later
        | version k => rw [h] at later; cases later
        | empty => rw [h] at later; cases later

/-- **With versions one write takes back any number of bindings.** Whatever the memory holds, writing the
number of a version makes its values the present ones. -/
theorem versions_go_back_with_one_write (free : V) (m : ℕ → Word X V) (n : ℕ) :
    HoldsFor (askVersion free) (applyWrites [(0, .version n)] m) (valuesIn free m n) := by
  intro x
  have agree := answer_congr (m := m) (m' := applyWrites [(0, .version n)] m) (lookIn free x n n)
    fun a reads => by
      have other := lookIn_reads free x m n n a reads
      simp [applyWrites, other]
  simp only [askVersion, answer_read, valuesIn, agree]
  simp [applyWrites]

end VersionMemory

/-! ## Two alternatives in turn -/

/-- The first alternative binds the variables `0` to `d - 1`, the second one `d` to `2 * d - 1`. -/
def firstBinds (d x : ℕ) : Option Unit := if x < d then some () else none
def secondBinds (d x : ℕ) : Option Unit := if d ≤ x ∧ x < 2 * d then some () else none

/-- Whose turn it is: the first alternative has the even turns. -/
def turn (d k : ℕ) : ℕ → Option Unit := if k % 2 = 0 then firstBinds d else secondBinds d

/-- Neither alternative has a variable beyond these. -/
private theorem turn_beyond {d k x : ℕ} (beyond : ¬ x < 2 * d) : turn d k x = none := by
  have : ¬ x < d := by omega
  unfold turn
  split <;> simp [firstBinds, secondBinds, beyond, this]

/-- **One set of cells for both alternatives.** A store answers every question with a single read, from a
word of its own for each variable. So at every moment it holds the values of one alternative only. It is
asked by two alternatives with `d` bindings each, in turn. Then it writes at least `2 * d` words for every
change of turn, so `2 * d * m` for `m` changes, however it does it. -/
theorem turns_on_cells {A W : Type*} [DecidableEq A] {ask : ℕ → Program A W (Option Unit)} {place : ℕ → A}
    (single : ∀ x m, ∀ a ∈ addresses m (ask x), a = place x) (own : Function.Injective place) (d m : ℕ)
    (memory : ℕ → A → W) (writes : ℕ → List (A × W))
    (next : ∀ k < m, memory (k + 1) = applyWrites (writes k) (memory k))
    (right : ∀ k ≤ m, HoldsFor ask (memory k) (turn d k)) :
    2 * d * m ≤ ∑ k ∈ Finset.range m, (writes k).length := by
  have one : ∀ k ∈ Finset.range m, 2 * d ≤ (writes k).length := by
    intro k mem
    have lt := Finset.mem_range.1 mem
    have after := right (k + 1) lt
    rw [next k lt] at after
    have count := direct_writes single own (right k lt.le) after (Finset.range (2 * d)) fun x mem => by
      have below := Finset.mem_range.1 mem
      rcases Nat.mod_two_eq_zero_or_one k with even | odd
      · have odd' : (k + 1) % 2 = 1 := by omega
        by_cases first : x < d
        · have : ¬ d ≤ x := by omega
          simp [turn, even, odd', firstBinds, secondBinds, first, this]
        · have : d ≤ x := by omega
          simp [turn, even, odd', firstBinds, secondBinds, first, this, below]
      · have even' : (k + 1) % 2 = 0 := by omega
        by_cases first : x < d
        · have : ¬ d ≤ x := by omega
          simp [turn, odd, even', firstBinds, secondBinds, first, this]
        · have : d ≤ x := by omega
          simp [turn, odd, even', firstBinds, secondBinds, first, this, below]
    simpa using count
  calc 2 * d * m = ∑ _k ∈ Finset.range m, 2 * d := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum one

/-- **This number of writes is enough**: one word for each variable, and at each change of turn the words of the
`2 * d` variables are written. -/
theorem turns_on_cells_attained (d m : ℕ) :
    ∃ (memory : ℕ → ℕ → Option Unit) (writes : ℕ → List (ℕ × Option Unit)),
      (∀ k < m, memory (k + 1) = applyWrites (writes k) (memory k)) ∧
        (∀ k ≤ m, HoldsFor (fun x => .read x .pure) (memory k) (turn d k)) ∧
          ∑ k ∈ Finset.range m, (writes k).length = 2 * d * m := by
  refine ⟨turn d, fun k => (List.range (2 * d)).map fun x => (x, turn d (k + 1) x), fun k _ => ?_,
    fun _ _ _ => rfl, by simp [Nat.mul_comm]⟩
  funext x
  have there := applyWrites_map (place := id) Function.injective_id (turn d (k + 1)) (List.range (2 * d))
    (turn d k) x
  simp only [id, List.mem_range] at there
  rw [there]
  split
  · rfl
  · next beyond => rw [turn_beyond beyond, turn_beyond beyond]

/-- The nodes of both alternatives. Node `i + 1` binds variable `i`, and the first node of the second
alternative starts from the empty version. -/
def bothChains (d : ℕ) : List (ℕ × Word ℕ (Option Unit)) :=
  (List.range (2 * d)).map fun i => (i + 1, .node (if i = d then 0 else i) i (some ()))

/-- A change of turn: the version number is written. -/
def turnTo (d k : ℕ) : List (ℕ × Word ℕ (Option Unit)) :=
  [(0, .version (if k % 2 = 0 then d else 2 * d))]

/-- The memory after the bindings are made and `k` changes of turn. -/
def turned (d : ℕ) : ℕ → ℕ → Word ℕ (Option Unit)
  | 0 => applyWrites (bothChains d) fun _ => .empty
  | k + 1 => applyWrites (turnTo d k) (turned d k)

private theorem chains_at (d i : ℕ) (below : i < 2 * d) :
    applyWrites (bothChains d) (fun _ => .empty) (i + 1) = .node (if i = d then 0 else i) i (some ()) := by
  rw [bothChains, applyWrites_map (place := (· + 1)) (add_left_injective 1)
    fun i => (.node (if i = d then 0 else i) i (some ()) : Word ℕ (Option Unit))]
  simp [below]

private theorem turned_node (d k i : ℕ) (below : i < 2 * d) :
    turned d k (i + 1) = .node (if i = d then 0 else i) i (some ()) := by
  induction k with
  | zero => exact chains_at d i below
  | succ k ih => simpa [turned, turnTo, applyWrites] using ih

private theorem first_values (d k x n : ℕ) (le : n ≤ d) : ∀ steps ≥ n,
    answer (turned d k) (lookIn (none : Option Unit) x steps n) = if x < n then some () else none := by
  induction n with
  | zero => intro steps _; cases steps <;> simp [lookIn]
  | succ n ih =>
    intro steps enough
    obtain ⟨steps, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
    have node := turned_node d k n (by omega)
    have notFirst : n ≠ d := by omega
    rw [ite_eq_right notFirst] at node
    simp only [lookIn, Nat.succ_ne_zero, ite_false, answer_read, node]
    by_cases here : n = x
    · subst here; simp
    · rw [ite_eq_right here, ih (by omega) steps (by omega)]
      have : x < n + 1 ↔ x < n := by omega
      simp [this]

private theorem second_values (d k x n : ℕ) (le : n ≤ d) : ∀ steps ≥ d + n, n ≠ 0 →
    answer (turned d k) (lookIn (none : Option Unit) x steps (d + n)) =
      if d ≤ x ∧ x < d + n then some () else none := by
  induction n with
  | zero => exact fun _ _ zero => absurd rfl zero
  | succ n ih =>
    intro steps enough _
    obtain ⟨steps, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
    have node := turned_node d k (d + n) (by omega)
    have some : d + (n + 1) ≠ 0 := by omega
    have shift : d + (n + 1) = d + n + 1 := by omega
    simp only [lookIn, some, ite_false, answer_read]
    rw [shift, node]
    by_cases here : d + n = x
    · subst here; simp
    · simp only [here, ite_false]
      by_cases last : n = 0
      · subst last
        have none : ¬ (d ≤ x ∧ x < d + 0 + 1) := by omega
        rw [ite_eq_left (by omega), ite_eq_right none]
        cases steps <;> simp [lookIn]
      · rw [ite_eq_right (by omega), ih (by omega) steps (by omega) last]
        have : (d ≤ x ∧ x < d + n) ↔ (d ≤ x ∧ x < d + n + 1) := by omega
        simp [this]

/-- **The same with versions**: `2 * d` words for the bindings, each of which is made once, and one word
for each turn. After every turn the memory holds the bindings of the alternative that has it. -/
theorem turns_on_versions (d m : ℕ) :
    (bothChains d).length + ∑ k ∈ Finset.range m, (turnTo d k).length = 2 * d + m ∧
      ∀ k, HoldsFor (askVersion none) (turned d (k + 1)) (turn d k) := by
  refine ⟨by simp [bothChains, turnTo], fun k x => ?_⟩
  have node : turned d (k + 1) 0 = .version (if k % 2 = 0 then d else 2 * d) := by
    simp [turned, turnTo, applyWrites]
  simp only [askVersion, answer_read, node]
  by_cases even : k % 2 = 0
  · simp only [even, ite_true, turn, firstBinds]
    exact first_values d (k + 1) x d le_rfl d le_rfl
  · simp only [even, ite_false, turn, secondBinds]
    by_cases some : d = 0
    · subst some
      simp [lookIn]
    · have := second_values d (k + 1) x d le_rfl (2 * d) (by omega) some
      rwa [← Nat.two_mul] at this

private theorem chain_reads (d k x n : ℕ) (le : n ≤ d) (inside : x < n) : ∀ steps ≥ n,
    (addresses (turned d k) (lookIn (none : Option Unit) x steps n)).length = n - x := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro steps enough
    obtain ⟨steps, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
    have node := turned_node d k n (by omega)
    have notFirst : n ≠ d := by omega
    rw [ite_eq_right notFirst] at node
    simp only [lookIn, Nat.succ_ne_zero, ite_false, addresses_read, node, List.length_cons]
    by_cases here : n = x
    · subst here; simp
    · rw [ite_eq_right here, ih (by omega) (by omega) steps (by omega)]
      omega

/-- **What a question costs with versions.** In a turn of the first alternative, a question about variable `x`
goes back to the version in which it was bound, one word for each binding that came later: `d - x` words,
and one for the number of the version. For the variable that was bound first these are `d + 1`. A cell
is read with one. -/
theorem versions_read_the_chain {d k x : ℕ} (even : k % 2 = 0) (bound : x < d) :
    (addresses (turned d (k + 1)) (askVersion (none : Option Unit) x)).length = d - x + 1 := by
  have node : turned d (k + 1) 0 = .version d := by simp [turned, turnTo, applyWrites, even]
  simp only [askVersion, addresses_read, node, List.length_cons]
  rw [chain_reads d (k + 1) x d le_rfl bound d le_rfl]

/-- **One write can take back any number of bindings.** For every `d` there is a memory that holds `d`
bindings, and after one write it holds none. So the claim that every store restores one word for each
binding that is undone is false. -/
theorem one_write_undoes_many (d : ℕ) :
    ∃ (m : ℕ → Word ℕ (Option Unit)) (w : ℕ × Word ℕ (Option Unit)),
      HoldsFor (askVersion none) m (firstBinds d) ∧
        HoldsFor (askVersion none) (applyWrites [w] m) (fun _ => none) ∧
        ∀ x < d, firstBinds d x ≠ none :=
  ⟨turned d 1, (0, .version 0), (turns_on_versions d 1).2 0,
    versions_go_back_with_one_write none (turned d 1) 0, fun x below => by simp [firstBinds, below]⟩

/-! ### A set of cells for each alternative -/

/-- The places of a memory with a set of cells for each alternative, and a word that says whose turn it is. -/
inductive Place where
  | turn
  | cell (second : Bool) (x : ℕ)
  deriving DecidableEq

/-- Read whose turn it is, and then the cell of that alternative. -/
def askOwn (x : ℕ) : Program Place (Option Unit ⊕ Bool) (Option Unit) :=
  .read .turn fun
    | .inr second => .read (.cell second x) fun
      | .inl c => .pure c
      | .inr _ => .pure none
    | .inl _ => .pure none

/-- Each alternative gets its own cells for all `2 * d` variables. -/
def bothSets (d : ℕ) : List (Place × (Option Unit ⊕ Bool)) :=
  ((List.range (2 * d)).map (Prod.mk false) ++ (List.range (2 * d)).map (Prod.mk true)).map fun c =>
    (.cell c.1 c.2, .inl (turn d c.1.toNat c.2))

/-- A change of turn: one word says who has it. -/
def turnOwn (k : ℕ) : List (Place × (Option Unit ⊕ Bool)) := [(.turn, .inr (decide (k % 2 = 1)))]

/-- The memory after the cells are filled and `k` changes of turn. -/
def turnedOwn (d : ℕ) : ℕ → Place → Option Unit ⊕ Bool
  | 0 => applyWrites (bothSets d) fun _ => .inl none
  | k + 1 => applyWrites (turnOwn k) (turnedOwn d k)

private theorem turnedOwn_cell (d k : ℕ) (second : Bool) (x : ℕ) :
    turnedOwn d k (.cell second x) = .inl (turn d second.toNat x) := by
  induction k with
  | zero =>
    have own : Function.Injective fun c : Bool × ℕ => Place.cell c.1 c.2 := by
      rintro ⟨_, _⟩ ⟨_, _⟩ eq
      cases eq
      rfl
    have there := applyWrites_map own (fun c => (.inl (turn d c.1.toNat c.2) : Option Unit ⊕ Bool))
      ((List.range (2 * d)).map (Prod.mk false) ++ (List.range (2 * d)).map (Prod.mk true))
      (fun _ => .inl none) (second, x)
    refine there.trans ?_
    by_cases below : x < 2 * d
    · have mem : (second, x) ∈ (List.range (2 * d)).map (Prod.mk false) ++
          (List.range (2 * d)).map (Prod.mk true) := by cases second <;> simp [below]
      rw [ite_eq_left mem]
    · rw [turn_beyond below]
      split <;> rfl
  | succ k ih => simpa [turnedOwn, turnOwn, applyWrites] using ih

/-- **Two alternatives with cells of their own**, as `Op.detach` makes them. The copies cost one word for each
variable that an alternative has, here `2 * d` for each of the two, bound or free. Then a change of turn
writes one word, and every question reads two. -/
theorem turns_on_own_cells (d m : ℕ) :
    (bothSets d).length + ∑ k ∈ Finset.range m, (turnOwn k).length = 4 * d + m ∧
      ∀ k, HoldsFor askOwn (turnedOwn d (k + 1)) (turn d k) ∧
        ∀ x, (addresses (turnedOwn d (k + 1)) (askOwn x)).length = 2 := by
  refine ⟨by simp [bothSets, turnOwn]; omega, fun k => ?_⟩
  have who : turnedOwn d (k + 1) .turn = .inr (decide (k % 2 = 1)) := by
    simp [turnedOwn, turnOwn, applyWrites]
  have same : turn d (decide (k % 2 = 1)).toNat = turn d k := by
    rcases Nat.mod_two_eq_zero_or_one k with even | odd
    · simp [turn, even]
    · simp [turn, odd]
  constructor
  · intro x
    simp only [askOwn, answer_read, who, turnedOwn_cell, answer_pure, same]
  · intro x
    simp only [askOwn, addresses_read, who, turnedOwn_cell, addresses_pure, List.length_cons,
      List.length_nil]

/-! ## Cells with a log -/

section CellsWithLog

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X] (store : Versions X T S)
  (vars : T → List X)

/-- How many variables a copy of `t` has. One cell is written for each. -/
def Branch.copied (b : Branch X T S) (t : T) : ℕ := b.known.countP fun x => decide (x ∈ b.reached store vars t)

/-- How many variables move if `t` goes out itself: those that it reaches and that have not moved yet. -/
def Branch.moving (b : Branch X T S) (t : T) : ℕ :=
  b.known.countP fun x => decide (x ∈ b.reached store vars t) && !(b.cells.store x).gone

/-- What a branch reads and writes for one operation, in words.

* A question reads the cell. A new variable writes its cell. A binding writes the cell, and the record if
  the variable is older than the newest alternative.
* What is kept for an alternative counts as one word. Going back reads it, reads each record since then,
  and writes the cell of each record again.
* A copy reads and writes a cell for each variable that the term reaches.
* An alternative that goes on by itself gets a copy of the cells that it has, and the records since its
  mark are undone in the copy.
* Tidying the log reads the records since the newest alternative and writes those that stay.
* An escape reads what the term reaches. For each variable that moves it writes the note in the cell and the
  entry in the version, and the record if the variable is older than the newest alternative.

For a branch whose variables are in cells this is all. What it costs to read a version is not counted
here (`versions_read_the_chain`). -/
def Branch.spends (b : Branch X T S) : Op X T → ℕ × ℕ
  | .make _ => (0, 1)
  | .bind x _ => (0, if b.older x then 2 else 1)
  | .read _ => (1, 0)
  | .leave => (0, 1)
  | .back => match b.left with
    | [] => (0, 0)
    | a :: _ => ((b.cells.log.drop a.mark).length + 1, (b.cells.log.drop a.mark).length)
  | .cut _ => (0, 0)
  | .copy t =>
    if ∀ y ∈ vars t, y ∈ b.known then (b.copied store vars t, b.copied store vars t) else (0, 0)
  | .detach n => match b.left[n]? with
    | none => (0, 0)
    | some a => (a.known.length + (b.cells.log.drop a.mark).length,
        a.known.length + (b.cells.log.drop a.mark).length)
  | .tidy => match b.left with
    | [] => (0, 0)
    | a :: _ => ((b.cells.log.drop a.mark).length, (b.tidy.cells.log.drop a.mark).length)
  | .escape t =>
    if ∀ y ∈ vars t, y ∈ b.known then
      (b.copied store vars t, 2 * b.moving store vars t + b.known.countP fun x =>
        decide (x ∈ b.reached store vars t) && !(b.cells.store x).gone && b.older x)
    else (0, 0)

/-- The same for a whole run of one branch. -/
def Branch.spendsIn (b : Branch X T S) : List (Op X T) → ℕ × ℕ
  | [] => (0, 0)
  | op :: ops => b.spends store vars op + (b.step store vars op).1.spendsIn ops

/-- The operations of a search that takes one alternative after the other, and hands out nothing. -/
def Op.serial : Op X T → Bool
  | .make _ | .bind _ _ | .read _ | .leave | .back | .cut _ => true
  | _ => false

omit [DecidableEq X] in
theorem Op.stays_of_serial {op : Op X T} (serial : op.serial = true) : op.escapes = false := by
  cases op <;> first | rfl | cases serial

/-- What a run spends on everything else: on copies, on alternatives that go on by themselves, and on tidying
the log. -/
def Branch.spendsAside (b : Branch X T S) : List (Op X T) → ℕ × ℕ
  | [] => (0, 0)
  | op :: ops => (if op.serial then (0, 0) else b.spends store vars op) +
      (b.step store vars op).1.spendsAside ops

theorem Branch.spendsAside_serial (b : Branch X T S) {ops : List (Op X T)}
    (serial : ∀ op ∈ ops, op.serial = true) : b.spendsAside store vars ops = (0, 0) := by
  induction ops generalizing b with
  | nil => rfl
  | cons op ops ih =>
    simp only [Branch.spendsAside, serial op List.mem_cons_self, ite_true,
      ih _ fun op' mem => serial op' (List.mem_cons_of_mem _ mem)]
    rfl

/-- Kinds of operations, to count them. -/
def Op.isMake : Op X T → Bool
  | .make _ => true
  | _ => false
def Op.isBind : Op X T → Bool
  | .bind _ _ => true
  | _ => false
def Op.isRead : Op X T → Bool
  | .read _ => true
  | _ => false
def Op.isLeave : Op X T → Bool
  | .leave => true
  | _ => false
def Op.isBack : Op X T → Bool
  | .back => true
  | _ => false

private theorem log_step {b : Branch X T S} (cells : InCells store b)
    (marks : ∀ a ∈ b.left, a.mark ≤ b.cells.log.length) {op : Op X T} (stays : op.escapes = false) :
    let b' := (b.step store vars op).1
    let aside := if op.serial then (0, 0) else b.spends store vars op
    (b.spends store vars op).1 + b'.cells.log.length ≤ b.cells.log.length +
        ((if op.isRead then 1 else 0) + (if op.isBack then 1 else 0) + (if op.isBind then 1 else 0)) + aside.1 ∧
      (b.spends store vars op).2 + b'.cells.log.length ≤ b.cells.log.length +
        ((if op.isMake then 1 else 0) + (if op.isLeave then 1 else 0) + 3 * if op.isBind then 1 else 0) +
          aside.2 := by
  cases op with
  | make x =>
    simp only [Branch.step]
    split <;> simp [Branch.spends, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave,
      ObservedUndoLog.replace] <;> omega
  | bind x t =>
    simp only [Branch.step]
    split
    · rw [cells.bind_eq]
      cases older : b.older x <;>
        simp [Branch.spends, Branch.write, older, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake,
          Op.isLeave, ObservedUndoLog.replace, MarkedUndoLog.Logged.write] <;> omega
    · cases older : b.older x <;>
        simp [Branch.spends, older, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave] <;>
          omega
  | read x =>
    simp [Branch.step, Branch.spends, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave]
    omega
  | leave =>
    simp [Branch.step, Branch.spends, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave]
    omega
  | back =>
    simp only [Branch.step, Branch.back, Branch.spends]
    cases left : b.left with
    | nil => simp [Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave]
    | cons a rest =>
      have fits := marks a (left ▸ List.mem_cons_self)
      simp only [MarkedUndoLog.Logged.rollback, List.length_take, List.length_drop, Nat.min_eq_left fits,
        Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave]
      constructor <;> simp <;> omega
  | cut n =>
    simp [Branch.step, Branch.spends, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave]
  | escape t => simp [Op.escapes] at stays
  | copy t =>
    simp only [Branch.step, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave,
      Bool.false_eq_true, ite_false]
    constructor <;> omega
  | detach n =>
    have same : (b.step store vars (.detach n)).1.cells = b.cells := by
      simp only [Branch.step]
      split <;> rfl
    simp only [same, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave, Bool.false_eq_true,
      ite_false]
    constructor <;> omega
  | tidy =>
    have shorter : b.tidy.cells.log.length ≤ b.cells.log.length := by
      unfold Branch.tidy
      split
      · simp
      · next a _ _ =>
        have := (b.cells.log.drop a.mark).length_filter_le fun r => decide (r.1 ∈ a.known)
        simp only [List.length_append, List.length_take, List.length_drop] at this ⊢
        omega
    simp only [Branch.step, Op.serial, Op.isRead, Op.isBack, Op.isBind, Op.isMake, Op.isLeave,
      Bool.false_eq_true, ite_false]
    constructor <;> omega

/-- **What cells with a log cost.** Over a whole run in which the branch hands out no term itself it reads
at most one word for each question, for each time that it goes back, and for each binding, and it writes at
most one for each variable that it makes, for each alternative that it leaves, and three for each
binding: the undoing is paid by the binding that is undone. Copies, alternatives that go on by themselves
and tidying come on top. -/
theorem cells_cost {b : Branch X T S} {s : Separate X T} (r : Represents store vars b s)
    (cells : InCells store b) {ops : List (Op X T)} (stays : ∀ op ∈ ops, op.escapes = false) :
    (b.spendsIn store vars ops).1 ≤ b.cells.log.length +
        (ops.countP Op.isRead + ops.countP Op.isBack + ops.countP Op.isBind) +
          (b.spendsAside store vars ops).1 ∧
      (b.spendsIn store vars ops).2 ≤ b.cells.log.length +
        (ops.countP Op.isMake + ops.countP Op.isLeave + 3 * ops.countP Op.isBind) +
          (b.spendsAside store vars ops).2 := by
  induction ops generalizing b s with
  | nil => simp [Branch.spendsIn, Branch.spendsAside]
  | cons op ops ih =>
    have here := stays op List.mem_cons_self
    obtain ⟨reads, writes⟩ := log_step store vars cells (fun a mem => (r.marks a mem).1) here
    obtain ⟨moreReads, moreWrites⟩ := ih (step_represents r op).1 (cells.step (vars := vars) here).1
      fun op' mem => stays op' (List.mem_cons_of_mem _ mem)
    simp only [Branch.spendsIn, Branch.spendsAside, List.countP_cons, Prod.fst_add, Prod.snd_add] at *
    constructor <;> omega

end CellsWithLog

/-! ## Any store on the same run -/

section SameRun

variable {X : Type u} {T : Type v} {S : Type w} {A W : Type*} [DecidableEq X] [DecidableEq A]
  {vars : T → List X}

open Classical in
/-- How many operations of a run change the value of a variable. -/
noncomputable def changes (vars : T → List X) (s : Separate X T) : List (Op X T) → ℕ
  | [] => 0
  | op :: ops => (if (s.step vars op).1.now.value = s.now.value then 0 else 1) +
      changes vars (s.step vars op).1 ops

/-- Words that a question reads. -/
def questionReads (ask : X → Program A W (Option T)) (m : A → W) : Op X T → ℕ
  | .read x => (addresses m (ask x)).length
  | _ => 0

/-- **A store follows a branch**: at every moment its memory holds the values that the branch has. It may
write whatever it likes after each operation. The two numbers count the words that it reads for the
questions and the words that it writes. -/
inductive Follows (vars : T → List X) (ask : X → Program A W (Option T)) :
    Separate X T → (A → W) → List (Op X T) → ℕ → ℕ → Prop
  | nil {s : Separate X T} {m : A → W} : HoldsFor ask m s.now.value → Follows vars ask s m [] 0 0
  | cons {s : Separate X T} {m : A → W} {op : Op X T} {ops : List (Op X T)} {ws : List (A × W)}
      {reads writes : ℕ} : HoldsFor ask m s.now.value →
      Follows vars ask (s.step vars op).1 (applyWrites ws m) ops reads writes →
      Follows vars ask s m (op :: ops) (questionReads ask m op + reads) (ws.length + writes)

theorem Follows.holds {ask : X → Program A W (Option T)} {s : Separate X T} {m : A → W}
    {ops : List (Op X T)} {reads writes : ℕ} (follows : Follows vars ask s m ops reads writes) :
    HoldsFor ask m s.now.value := by
  cases follows with
  | nil holds => exact holds
  | cons holds _ => exact holds

/-- **The least that any store can do**: one word written for each operation that changes a value, and one
read for each question, if every variable can have more than one value. -/
theorem least_cost {ask : X → Program A W (Option T)} {s : Separate X T} {m : A → W} {ops : List (Op X T)}
    {reads writes : ℕ} (follows : Follows vars ask s m ops reads writes)
    (varies : ∀ x, ∃ m m' : A → W, answer m (ask x) ≠ answer m' (ask x)) :
    ops.countP Op.isRead ≤ reads ∧ changes vars s ops ≤ writes := by
  induction follows with
  | nil => simp [changes]
  | @cons s m op ops ws reads writes holds rest ih =>
    obtain ⟨moreReads, moreWrites⟩ := ih
    constructor
    · rw [List.countP_cons]
      cases op with
      | read x =>
        obtain ⟨m₁, m₂, differ⟩ := varies x
        have one := question_reads (ask := ask) (m := m₁) (m' := m₂) (e := fun x => answer m₁ (ask x))
          (e' := fun x => answer m₂ (ask x)) (fun _ => rfl) (fun _ => rfl) differ m
        simp only [Op.isRead, questionReads, ite_true]
        omega
      | _ => simpa [Op.isRead, questionReads] using moreReads
    · simp only [changes]
      split
      · omega
      · next differ =>
        have one := change_writes holds rest.holds fun same => differ same.symm
        omega

/-- Does every binding of the run give a value to a free variable? -/
def bindsFree (vars : T → List X) (s : Separate X T) : List (Op X T) → Bool
  | [] => true
  | op :: ops => (match op with
      | .bind x t =>
        decide (x ∈ s.now.known ∧ ∀ y ∈ vars t, y ∈ s.now.known) && (s.now.value x).isNone
      | _ => true) && bindsFree vars (s.step vars op).1 ops

/-- A run that binds each variable only when it is free has at most as many bindings as changes. -/
theorem binds_le_changes {ops : List (Op X T)} {s : Separate X T} (free : bindsFree vars s ops = true) :
    ops.countP Op.isBind ≤ changes vars s ops := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.1 free
    have later := ih rest
    rw [List.countP_cons, changes]
    cases op with
    | bind x t =>
      obtain ⟨can, none⟩ := Bool.and_eq_true_iff.1 here
      have differ : (s.step vars (.bind x t)).1.now.value ≠ s.now.value := by
        simp only [Separate.step]
        rw [ite_eq_left (of_decide_eq_true can)]
        intro same
        have := congrFun same x
        simp only [Env.bind, Function.update_self] at this
        rw [← this] at none
        cases none
      simp only [Op.isBind, ite_true, differ, ite_false]
      omega
    | _ => simp only [Op.isBind, Bool.false_eq_true, ite_false]; omega

/-- **Cells with a log are within a constant factor of every store.** The branch starts with no variable,
takes one alternative after the other and hands out nothing, and it has at most as many bindings as changes of
values, for instance because it binds only free variables (`binds_le_changes`). Whatever store follows it, the
cells read at most as many words as that store reads and writes together, and one for each time that
the branch goes back, and they write at most three times as many as that store writes, and one for each
variable and each alternative. -/
theorem cells_near_any_store (store : Versions X T S) {ops : List (Op X T)}
    (serial : ∀ op ∈ ops, op.serial = true) (binds : ops.countP Op.isBind ≤ changes vars {} ops)
    {ask : X → Program A W (Option T)} {m : A → W} {reads writes : ℕ}
    (follows : Follows vars ask {} m ops reads writes)
    (varies : ∀ x, ∃ m m' : A → W, answer m (ask x) ≠ answer m' (ask x)) :
    let spent := Branch.spendsIn store vars {shared := store.start} ops
    spent.1 ≤ reads + writes + ops.countP Op.isBack ∧
      spent.2 ≤ 3 * writes + ops.countP Op.isMake + ops.countP Op.isLeave := by
  have start : Represents store vars {shared := store.start} {} :=
    (List.forall₂_cons.1 (begin_represents (store := store) (vars := vars))).1
  have cost := cells_cost store vars start (begin_in_cells _ (List.mem_singleton_self _))
    fun op mem => Op.stays_of_serial (serial op mem)
  have least := least_cost follows varies
  simp only [Branch.spendsAside_serial store vars _ serial, List.length_nil, Nat.zero_add,
    Nat.add_zero] at cost
  constructor <;> omega

/-- A memory with one word for each variable, which holds its value, follows a branch if the words are written
whose value changes. -/
theorem Follows.direct {s : Separate X T} {op : Op X T} {ops : List (Op X T)} {ws : List (X × Option T)}
    {reads writes : ℕ} (written : applyWrites ws s.now.value = (s.step vars op).1.now.value)
    (rest : Follows vars (fun x => .read x .pure) (s.step vars op).1 (s.step vars op).1.now.value ops
      reads writes) :
    Follows vars (fun x => .read x .pure) s s.now.value (op :: ops)
      (questionReads (fun x => .read x .pure) s.now.value op + reads) (ws.length + writes) :=
  .cons (fun _ => rfl) (by rw [written]; exact rest)

end SameRun

/-! ## Copying against moving -/

section CopyOrMove

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X] (store : Versions X T S)
  (vars : T → List X)

/-- How many variables of the branch have moved. -/
def Branch.gone (b : Branch X T S) : ℕ := b.known.countP fun x => (b.cells.store x).gone

/-- The variables that move because a term goes out in this operation. -/
def Branch.movedBy (b : Branch X T S) : Op X T → ℕ
  | .escape t => if ∀ y ∈ vars t, y ∈ b.known then b.moving store vars t else 0
  | _ => 0

/-- The cells that are written if a copy goes out in its place. -/
def Branch.copiedBy (b : Branch X T S) : Op X T → ℕ
  | .escape t => if ∀ y ∈ vars t, y ∈ b.known then b.copied store vars t else 0
  | _ => 0

/-- The variables that move in a run of one branch, when terms go out. -/
def Branch.movedIn (b : Branch X T S) : List (Op X T) → ℕ
  | [] => 0
  | op :: ops => b.movedBy store vars op + (b.step store vars op).1.movedIn ops

/-- The cells that are written in the same run if a copy goes out each time. -/
def Branch.copiedIn (b : Branch X T S) : List (Op X T) → ℕ
  | [] => 0
  | op :: ops => b.copiedBy store vars op + (b.step store vars op).1.copiedIn ops

variable {store vars}

/-- A term that goes out itself moves at most as many variables as a copy has. -/
theorem moving_le_copied (b : Branch X T S) (t : T) : b.moving store vars t ≤ b.copied store vars t :=
  List.countP_mono_left fun x _ both => by
    simp only [Bool.and_eq_true] at both
    exact both.1

theorem movedIn_le_copiedIn (b : Branch X T S) (ops : List (Op X T)) :
    b.movedIn store vars ops ≤ b.copiedIn store vars ops := by
  induction ops generalizing b with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    refine Nat.add_le_add ?_ (ih _)
    cases op with
    | escape t =>
      simp only [Branch.movedBy, Branch.copiedBy]
      split
      · exact moving_le_copied b t
      · exact Nat.le_refl _
    | _ => exact Nat.le_refl _

private theorem fold_facts (l : List X) (b : Branch X T S) :
    let b' := l.foldl (Branch.moveOne store) b
    b'.known = b.known ∧ (∀ y, b'.cells.store y = if y ∈ l then .moved else b.cells.store y) ∧
      ∀ y, content store b'.cells.store b'.shared y = content store b.cells.store b.shared y := by
  induction l generalizing b with
  | nil => exact ⟨rfl, by simp, fun _ => rfl⟩
  | cons x l ih =>
    obtain ⟨known, cells, reads⟩ := ih (b.moveOne store x)
    refine ⟨known.trans (moveOne_known store b x), fun y => ?_,
      fun y => (reads y).trans (moveOne_content store b x y)⟩
    rw [List.foldl_cons, cells, moveOne_store]
    by_cases same : y = x
    · subst same; simp
    · simp [same]

private theorem move_facts (b : Branch X T S) (R : Finset X) :
    (b.move store R).known = b.known ∧
      (∀ y ∈ b.known, (b.move store R).cells.store y = if y ∈ R then .moved else b.cells.store y) ∧
      (b.move store R).look store = b.look store := by
  obtain ⟨known, cells, reads⟩ := fold_facts (store := store) (b.known.filter (· ∈ R)) b
  refine ⟨known, fun y mem => by rw [Branch.move, cells]; simp [mem], ?_⟩
  funext y
  simp only [Branch.look, Branch.move, known, reads]

private theorem countP_split {α : Type*} {l : List α} {p q r : α → Bool}
    (all : ∀ x ∈ l, r x = (p x || q x) ∧ (p x && q x) = false) :
    l.countP r = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨same, apart⟩ := all x List.mem_cons_self
    have rest := ih fun y mem => all y (List.mem_cons_of_mem _ mem)
    simp only [List.countP_cons, rest, same]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at apart ⊢ <;> omega

private theorem gone_move (b : Branch X T S) (t : T) :
    (b.move store (b.reached store vars t)).gone = b.gone + b.moving store vars t := by
  obtain ⟨known, cells, _⟩ := move_facts (store := store) b (b.reached store vars t)
  simp only [Branch.gone, Branch.moving, known]
  refine countP_split fun x mem => ?_
  rw [cells x mem]
  by_cases found : x ∈ b.reached store vars t <;> cases (b.cells.store x) <;> simp [found, Cell.gone]

/-- **As long as the branch does not go back, each variable moves once.** So over such a run no more
variables move than the branch has at the end, however many terms go out. -/
theorem each_variable_moves_once (b : Branch X T S) {ops : List (Op X T)}
    (onward : ∀ op ∈ ops, op.isBack = false) :
    b.gone + b.movedIn store vars ops ≤
        (ops.foldl (fun b op => (b.step store vars op).1) b).gone ∧
      b.movedIn store vars ops ≤ (ops.foldl (fun b op => (b.step store vars op).1) b).known.length := by
  suffices h : b.gone + b.movedIn store vars ops ≤
      (ops.foldl (fun b op => (b.step store vars op).1) b).gone from
    ⟨h, ((Nat.le_add_left _ _).trans h).trans List.countP_le_length⟩
  induction ops generalizing b with
  | nil => simp [Branch.movedIn]
  | cons op ops ih =>
    refine Nat.le_trans ?_ (ih (b.step store vars op).1 fun op' mem => onward op' (List.mem_cons_of_mem _ mem))
    have here := onward op List.mem_cons_self
    suffices h : b.gone + b.movedBy store vars op ≤ (b.step store vars op).1.gone by
      simp only [Branch.movedIn]
      omega
    cases op with
    | make x =>
      simp only [Branch.step, Branch.movedBy, Nat.add_zero]
      split
      · exact Nat.le_refl _
      · next new =>
        simp only [Branch.gone, List.countP_cons]
        refine Nat.le_trans (List.countP_mono_left fun y mem gone => ?_) (Nat.le_add_right _ _)
        have other : y ≠ x := by rintro rfl; exact new mem
        simpa [ObservedUndoLog.replace, other] using gone
    | bind x t =>
      simp only [Branch.step, Branch.movedBy, Nat.add_zero]
      split
      · unfold Branch.bind
        split
        · show _ ≤ (b.move store (b.reached store vars t)).gone
          rw [gone_move]
          exact Nat.le_add_right _ _
        · next still =>
          refine List.countP_mono_left fun y _ gone => ?_
          have other : y ≠ x := by
            rintro rfl
            cases cell : b.cells.store y with
            | moved => exact still cell
            | _ => simp [cell, Cell.gone] at gone
          simpa [write_store, other] using gone
      · exact Nat.le_refl _
    | escape t =>
      simp only [Branch.step, Branch.movedBy]
      split
      · rw [gone_move]
      · exact Nat.le_refl _
    | back => simp [Op.isBack] at here
    | detach n =>
      simp only [Branch.step, Branch.movedBy, Nat.add_zero]
      split <;> exact Nat.le_refl _
    | tidy =>
      simp only [Branch.step, Branch.tidy, Branch.movedBy, Nat.add_zero]
      split <;> exact Nat.le_refl _
    | _ => exact Nat.le_refl _

/-- **The same variables again.** `n` terms go out one after the other that all reach what `t` reaches, here
`t` itself. The copies have `n` times as many cells as one, and only the first term moves
anything. -/
theorem same_variables_again (b : Branch X T S) {t : T} (has : ∀ y ∈ vars t, y ∈ b.known) (n : ℕ) :
    b.copiedIn store vars (List.replicate n (.escape t)) = n * b.copied store vars t ∧
      b.movedIn store vars (List.replicate (n + 1) (.escape t)) = b.moving store vars t := by
  have step : ∀ (b : Branch X T S), (∀ y ∈ vars t, y ∈ b.known) →
      let b' := (b.step store vars (.escape t)).1
      (∀ y ∈ vars t, y ∈ b'.known) ∧ b'.copied store vars t = b.copied store vars t ∧
        b'.moving store vars t = 0 := by
    intro b has
    have eq : (b.step store vars (.escape t)).1 = b.move store (b.reached store vars t) := by
      simp only [Branch.step]
      rw [ite_eq_left has]
    obtain ⟨known, cells, look⟩ := move_facts (store := store) b (b.reached store vars t)
    have same : (b.move store (b.reached store vars t)).reached store vars t = b.reached store vars t := by
      show VariableCells.reached vars ((b.move store (b.reached store vars t)).look store)
        (b.move store (b.reached store vars t)).known.length t = _
      rw [look, known]
      rfl
    simp only [eq]
    refine ⟨by rw [known]; exact has, by simp only [Branch.copied, same, known], ?_⟩
    rw [Branch.moving, List.countP_eq_zero, known, same]
    intro x mem
    rw [cells x mem]
    by_cases found : x ∈ b.reached store vars t <;> simp [found, Cell.gone]
  constructor
  · induction n generalizing b with
    | zero => simp [Branch.copiedIn]
    | succ n ih =>
      obtain ⟨has', copies, _⟩ := step b has
      have rest := ih _ has'
      rw [List.replicate_succ, Branch.copiedIn, rest, copies, Branch.copiedBy, ite_eq_left has]
      ring
  · have none : ∀ (n : ℕ) (b : Branch X T S), (∀ y ∈ vars t, y ∈ b.known) → b.moving store vars t = 0 →
        b.movedIn store vars (List.replicate n (.escape t)) = 0 := by
      intro n
      induction n with
      | zero => exact fun _ _ _ => rfl
      | succ n ih =>
        intro b has zero
        obtain ⟨has', _, zero'⟩ := step b has
        rw [List.replicate_succ, Branch.movedIn, ih _ has' zero', Branch.movedBy, ite_eq_left has, zero]
    obtain ⟨has', _, zero'⟩ := step b has
    rw [List.replicate_succ, Branch.movedIn, none n _ has' zero', Branch.movedBy, ite_eq_left has,
      Nat.add_zero]

/-- **Going back takes back every move**: after an alternative was left, a term went out and the branch
went back, it is what it was before. -/
theorem back_takes_back (b : Branch X T S) (t : T) :
    (((b.step store vars .leave).1.step store vars (.escape t)).1.step store vars .back).1 = b := by
  set l : Branch X T S := (b.step store vars .leave).1
  have undone : ∀ (vs : List X) (c : Branch X T S), (∀ v ∈ vs, v ∈ b.known) →
      c.left = l.left → MarkedUndoLog.Logged.Undoes restore b.cells c.cells →
      (vs.foldl (Branch.moveOne store) c).left = l.left ∧
        MarkedUndoLog.Logged.Undoes restore b.cells (vs.foldl (Branch.moveOne store) c).cells := by
    intro vs
    induction vs with
    | nil => exact fun c _ left undo => ⟨left, undo⟩
    | cons v vs ih =>
      intro c inside left undo
      refine ih _ (fun w mem => inside w (List.mem_cons_of_mem _ mem)) ?_ ?_
      · unfold Branch.moveOne
        split <;> exact left
      · unfold Branch.moveOne
        split
        · exact undo
        · have older : c.older v = true := by
            simpa [Branch.older, left, l, Branch.step] using inside v List.mem_cons_self
          show MarkedUndoLog.Logged.Undoes restore b.cells (c.write v .moved).cells
          simp only [Branch.write, older, ite_true]
          exact MarkedUndoLog.Logged.Undoes.trans restore undo (c.cells.write_undoes v .moved)
  have back : ∀ c : Branch X T S, c.left = l.left →
      MarkedUndoLog.Logged.Undoes restore b.cells c.cells → c.back = b := by
    intro c left undo
    have shape : c.left = ⟨b.cells.log.length, b.known, b.shared⟩ :: b.left := left
    unfold Branch.back
    rw [shape]
    simp only
    rw [MarkedUndoLog.Logged.rollback_restores restore undo]
  simp only [Branch.step]
  split
  · obtain ⟨left, undo⟩ := undone (l.known.filter (· ∈ l.reached store vars t)) l
      (fun v mem => (List.mem_filter.1 mem).1) rfl (.refl restore b.cells)
    exact back _ left undo
  · exact back l rfl (.refl restore b.cells)

/-- **If the branch goes back each time, the moves are made again each time**, as often as copies. -/
theorem moves_again (b : Branch X T S) {t : T} (has : ∀ y ∈ vars t, y ∈ b.known) (n : ℕ) :
    b.movedIn store vars (List.replicate n [.leave, .escape t, .back]).flatten =
      n * b.moving store vars t := by
  induction n with
  | zero => simp [Branch.movedIn]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    simp only [List.cons_append, List.nil_append, Branch.movedIn, back_takes_back, ih]
    have same : (b.step store vars .leave).1.moving store vars t = b.moving store vars t := rfl
    have has' : ∀ y ∈ vars t, y ∈ (b.step store vars .leave).1.known := has
    simp only [Branch.movedBy]
    rw [ite_eq_left has', same]
    ring

end CopyOrMove

/-! ## Examples -/

section
open Controls

/-- Two variables are made, an alternative is left, both are bound, one is read, and the branch goes
back. -/
def bindTwo : List (Op ℕ Tiny) :=
  [.make 0, .make 1, .leave, .bind 0 (.num 3), .bind 1 (.num 4), .read 0, .back]

/-- **Counted.** Reads: one for the question, one for what was kept for the alternative, and two records.
Writes: two for the new variables, one for the alternative, four for the bindings with their records, and
two to set the cells free again. If the variables are made after the alternative is left, there are no
records and nothing is set free. -/
theorem counted :
    Branch.spendsIn Versions.lists Tiny.vars {shared := []} bindTwo = (4, 9) ∧
      Branch.spendsIn Versions.lists Tiny.vars {shared := []}
        [.leave, .make 0, .make 1, .bind 0 (.num 3), .bind 1 (.num 4), .read 0, .back] = (2, 5) := by
  decide

private theorem update_same {f : ℕ → Option Tiny} {x : ℕ} {c : Option Tiny} (same : f x = c) :
    Function.update f x c = f := by rw [← same, Function.update_eq_self]

/-- **A store that follows this run**: one word for each variable, written when the value changes. It reads one
word and writes four, two for the bindings and two for going back. -/
theorem bindTwo_followed :
    Follows Tiny.vars (fun x => .read x .pure) {} (fun _ : ℕ => (none : Option Tiny)) bindTwo 1 4 := by
  refine Follows.direct (ws := []) (reads := 1) (writes := 4) (update_same rfl).symm ?_
  refine Follows.direct (ws := []) (reads := 1) (writes := 4) (update_same rfl).symm ?_
  refine Follows.direct (ws := []) (reads := 1) (writes := 4) rfl ?_
  refine Follows.direct (ws := [(0, some (.num 3))]) (reads := 1) (writes := 3) rfl ?_
  refine Follows.direct (ws := [(1, some (.num 4))]) (reads := 1) (writes := 2) rfl ?_
  refine Follows.direct (ws := []) (reads := 0) (writes := 2) rfl ?_
  refine Follows.direct (ws := [(0, none), (1, none)]) (reads := 0) (writes := 0) ?_ (.nil fun _ => rfl)
  funext x
  match x with
  | 0 => rfl
  | 1 => rfl
  | x + 2 => rfl

/-- **Compared with that store**: the cells read 4 words, where the bound is `1 + 4 + 1`, and they write 9, where it
is `3 * 4 + 2 + 1`. All conditions of `cells_near_any_store` are met. -/
theorem bindTwo_near :
    let spent := Branch.spendsIn Versions.lists Tiny.vars {shared := []} bindTwo
    spent = (4, 9) ∧ spent.1 ≤ 1 + 4 + 1 ∧ spent.2 ≤ 3 * 4 + 2 + 1 := by
  exact ⟨counted.1, cells_near_any_store (vars := Tiny.vars) Versions.lists (ops := bindTwo) (by decide)
    (binds_le_changes (by decide)) bindTwo_followed
    fun x => ⟨fun _ => none, fun _ => some (.num 0), nofun⟩⟩

/-- **A binding that changes nothing is paid by nobody else.** A variable gets the same value four times. The cells
write five words, and another store writes one. So `cells_near_any_store` needs that there are not more
bindings than changes. -/
theorem same_value_again :
    let again : List (Op ℕ Tiny) := .make 0 :: List.replicate 4 (.bind 0 (.num 3))
    Follows Tiny.vars (fun x => .read x .pure) {} (fun _ : ℕ => (none : Option Tiny)) again 0 1 ∧
      (Branch.spendsIn Versions.lists Tiny.vars {shared := []} again).2 = 5 ∧ ¬ 5 ≤ 3 * 1 + 1 + 0 := by
  refine ⟨?_, by decide, by decide⟩
  refine Follows.direct (ws := []) (reads := 0) (writes := 1) (update_same rfl).symm ?_
  refine Follows.direct (ws := [(0, some (.num 3))]) (reads := 0) (writes := 0) rfl ?_
  refine Follows.direct (ws := []) (reads := 0) (writes := 0) (update_same (Function.update_self ..)).symm ?_
  refine Follows.direct (ws := []) (reads := 0) (writes := 0) (update_same (Function.update_self ..)).symm ?_
  refine Follows.direct (ws := []) (reads := 0) (writes := 0) (update_same (Function.update_self ..)).symm ?_
  exact .nil fun _ => rfl

/-- **A question whose answer is always the same costs another store nothing.** Nothing is ever bound in this run,
and a store that knows this answers without reading, but the cell is read. So `cells_near_any_store` needs
that every variable can have more than one value. -/
theorem known_answer :
    Follows Tiny.vars (fun _ : ℕ => (.pure none : Program ℕ (Option Tiny) (Option Tiny))) {} (fun _ => none)
        [.make 0, .read 0] 0 0 ∧
      (Branch.spendsIn Versions.lists Tiny.vars {shared := []} [.make 0, .read 0]).1 = 1 := by
  have free : ∀ x, (none : Option Tiny) = Function.update (fun _ : ℕ => (none : Option Tiny)) 0 none x :=
    fun x => (congrFun (update_same (f := fun _ => none) (x := 0) rfl) x).symm
  exact ⟨.cons (ws := []) (reads := 0) (writes := 0) (fun _ => rfl)
    (.cons (ws := []) (reads := 0) (writes := 0) free (.nil free)), by decide⟩

/-- A term with two variables, one of them bound to a term with a third. -/
def reachesThree : List (Op ℕ Tiny) :=
  [.make 0, .make 1, .make 2, .bind 1 (.pair (.var 2) (.num 5))]

/-- **Copies are not free**, so `cells_near_any_store` cannot speak of runs with copies. Here the branch hands out
three copies of a term that reaches three variables. No value changes, so another store has nothing to
write, but nine cells are written. An alternative that goes on by itself costs its variables too. -/
theorem copies_come_on_top :
    let out : List (Op ℕ Tiny) := [.copy (.pair (.var 0) (.var 1))]
    let b : Cells := reachesThree.foldl (fun b op => (b.step Versions.lists Tiny.vars op).1) {shared := []}
    b.spendsIn Versions.lists Tiny.vars (out ++ out ++ out) = (9, 9) ∧
      b.spendsAside Versions.lists Tiny.vars (out ++ out ++ out) = (9, 9) ∧
      b.spendsIn Versions.lists Tiny.vars [.leave, .bind 0 (.num 1), .detach 0] = (4, 7) := by
  decide

/-- **Three times the same term.** It reaches three variables. Three copies have nine cells, and three
variables move. If the branch goes back after each time, nine variables move. -/
theorem three_times :
    let out : List (Op ℕ Tiny) := [.escape (.pair (.var 0) (.var 1))]
    let again : List (Op ℕ Tiny) := [.leave, .escape (.pair (.var 0) (.var 1)), .back]
    let b : Cells := reachesThree.foldl (fun b op => (b.step Versions.lists Tiny.vars op).1) {shared := []}
    b.copiedIn Versions.lists Tiny.vars (out ++ out ++ out) = 9 ∧
      b.movedIn Versions.lists Tiny.vars (out ++ out ++ out) = 3 ∧
      b.movedIn Versions.lists Tiny.vars (again ++ again ++ again) = 9 := by
  decide

end

end Mettapedia.Machines.VariableCells
