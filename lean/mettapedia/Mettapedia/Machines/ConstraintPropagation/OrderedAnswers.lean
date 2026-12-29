module

public import Mettapedia.Logic.WorldModel.ConditionalJoin
public import Mettapedia.Machines.ConstraintPropagation.VisibleProjection

/-!
# Ordered observation and folding with unresolved inputs

Every occurrence has a set of worlds. Both sides of a composition use
the same world. Intermediate accumulator states form a different kind
of list. Exactly one state is live at a time, so equal states can share
a guard even when equal input occurrences must be kept separate.

An accumulator may remember a position as well as a value. The fold
needs neither commutativity nor idempotence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.OrderedAnswers

open Classical Mettapedia.Logic.WorldModel

noncomputable section

variable {W A B S : Type*}

abbrev Rows (W A : Type*) := List (A × Set W)

def resolve (w : W) (xs : Rows W A) : List A :=
  (xs.filter fun x => decide (w ∈ x.2)).map Prod.fst

@[simp] theorem resolve_nil (w : W) : resolve (A := A) w [] = [] := by
  simp [resolve]

theorem resolve_cons (w : W) (x : A × Set W) (xs : Rows W A) :
    resolve w (x :: xs) = if w ∈ x.2 then x.1 :: resolve w xs else resolve w xs := by
  by_cases h : w ∈ x.2 <;> simp [resolve, h]

@[simp] theorem resolve_append (w : W) (xs ys : Rows W A) :
    resolve w (xs ++ ys) = resolve w xs ++ resolve w ys := by
  simp [resolve]

/-- Forgetting order gives exactly the occurrence counts in the fixed world. -/
theorem forget_order (w : W) (xs : Rows W A) :
    (resolve w xs : Multiset A) = ConditionalCounts.observe {w} xs := by
  induction xs with
  | nil => simp [ConditionalCounts.observe]
  | cons x xs ih =>
    have live : (x.2 ∩ {w}).Nonempty ↔ w ∈ x.2 := by simp
    rw [resolve_cons, ConditionalCounts.observe, ← Multiset.cons_coe]
    unfold ConditionalCounts.observe at ih
    by_cases h : w ∈ x.2
    · rw [ite_eq_left h, ← Multiset.cons_coe, Multiset.filter_cons_of_pos _,
        Multiset.map_cons, ih]
      exact live.mpr h
    · rw [ite_eq_right h, Multiset.filter_cons_of_neg _, ih]
      exact mt live.mp h

def attach (guard : Set W) (xs : Rows W A) : Rows W A :=
  xs.map fun x => (x.1, guard ∩ x.2)

theorem resolve_attach (w : W) (guard : Set W) (xs : Rows W A) :
    resolve w (attach guard xs) = if w ∈ guard then resolve w xs else [] := by
  induction xs with
  | nil => simp [attach]
  | cons x xs ih =>
    change resolve w ((x.1, guard ∩ x.2) :: attach guard xs) = _
    rw [resolve_cons, ih, resolve_cons]
    by_cases h : w ∈ guard <;> simp [h]

def follow (xs : Rows W A) (f : A → Rows W B) : Rows W B :=
  xs.flatMap fun x => attach x.2 (f x.1)

/-- The two passes share the unresolved choices, also when a continuation
returns equal payloads in different positions. -/
theorem resolve_follow (w : W) (xs : Rows W A) (f : A → Rows W B) :
    resolve w (follow xs f) = (resolve w xs).flatMap fun a => resolve w (f a) := by
  induction xs with
  | nil => simp [follow]
  | cons x xs ih =>
    change resolve w (attach x.2 (f x.1) ++ follow xs f) = _
    rw [resolve_append, resolve_attach, ih, resolve_cons]
    by_cases h : w ∈ x.2 <;> simp [h]

section Projection

open DomainProjection VisibleProjection
variable {Q : Type*} {V : Q → Type*}

theorem resolve_visible (scope : Set Q) (xs : Rows (∀ q, V q) A) (w : ∀ q, V q) :
    resolve w (xs.map fun x => (x.1, visible scope x.2)) = reopen scope xs w := by
  simp [resolve, reopen, List.filter_map, Function.comp_def]

theorem plain_iff (scope : Set Q) (xs : Rows (∀ q, V q) A) (readers : Law V) :
    (∀ w ∈ readers, resolve w (xs.map fun x => (x.1, visible scope x.2)) =
      xs.map Prod.fst) ↔ ∀ x ∈ xs, readers ⊆ visible scope x.2 := by
  simp only [resolve_visible, erase_iff]

end Projection

/-- Insert one possible state, sharing an existing representative if present. -/
def combine (x : S × Set W) : Rows W S → Rows W S
  | [] => [x]
  | y :: ys =>
    if x.1 = y.1 then (x.1, x.2 ∪ y.2) :: ys else y :: combine x ys

theorem combine_absent {w : W} {x : S × Set W} (absent : w ∉ x.2) (ys : Rows W S) :
    resolve w (combine x ys) = resolve w ys := by
  induction ys with
  | nil => simp [combine, resolve_cons, absent]
  | cons y ys ih =>
    by_cases eq : x.1 = y.1
    · simp [combine, eq, resolve_cons, absent]
    · simp [combine, eq, resolve_cons, ih]

theorem combine_present {w : W} {x : S × Set W} (live : w ∈ x.2)
    {ys : Rows W S} (dead : resolve w ys = []) :
    resolve w (combine x ys) = [x.1] := by
  induction ys with
  | nil => simp [combine, resolve_cons, live]
  | cons y ys ih =>
    rw [resolve_cons] at dead
    split at dead
    · contradiction
    next hy =>
      by_cases eq : x.1 = y.1 <;> simp [combine, eq, resolve_cons, live, hy, dead, ih dead]

def compact (xs : Rows W S) : Rows W S :=
  xs.foldr (fun x ys => if x.2.Nonempty then combine x ys else ys) []

/-- Only alternative states can be coalesced this way. The premise is
local to one world and includes the case of no reachable state. -/
theorem compact_exact (w : W) (xs : Rows W S) (one : (resolve w xs).length ≤ 1) :
    resolve w (compact xs) = resolve w xs := by
  induction xs with
  | nil => simp [compact]
  | cons x xs ih =>
    change resolve w (if x.2.Nonempty then combine x (compact xs) else compact xs) = _
    rw [resolve_cons] at one ⊢
    by_cases hx : w ∈ x.2
    · have h : x.2.Nonempty := ⟨w, hx⟩
      simp [hx] at one
      rw [ite_eq_left h, ite_eq_left hx, combine_present hx ((ih (by simp [one])).trans one), one]
    · rw [ite_eq_right hx] at one ⊢
      split
      · rw [combine_absent hx, ih one]
      · exact ih one

/-- Staying put and taking the input are disjoint, exhaustive alternatives. -/
def divide (step : S → A → S) (x : A × Set W) (state : S × Set W) : Rows W S :=
  [(state.1, state.2 \ x.2), (step state.1 x.1, state.2 ∩ x.2)]

def advance (step : S → A → S) (states : Rows W S) (x : A × Set W) : Rows W S :=
  compact (states.flatMap (divide step x))

theorem resolve_divide (step : S → A → S) (w : W) (states : Rows W S) (x : A × Set W) :
    resolve w (states.flatMap (divide step x)) =
      (resolve w states).map (fun s => if w ∈ x.2 then step s x.1 else s) := by
  induction states with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, resolve_append, ih]
    by_cases hx : w ∈ x.2 <;> by_cases hy : w ∈ y.2 <;>
      simp [divide, resolve_cons, hx, hy]

theorem resolve_advance (step : S → A → S) {w : W} {states : Rows W S} {s : S}
    (one : resolve w states = [s]) (x : A × Set W) :
    resolve w (advance step states x) = [if w ∈ x.2 then step s x.1 else s] := by
  unfold advance
  rw [compact_exact, resolve_divide, one, List.map_singleton]
  simp [resolve_divide, one]

theorem resolve_steps (step : S → A → S) {w : W} {states : Rows W S} {s : S}
    (one : resolve w states = [s]) (xs : Rows W A) :
    resolve w (xs.foldl (advance step) states) = [(resolve w xs).foldl step s] := by
  induction xs generalizing states s with
  | nil => simpa using one
  | cons x xs ih =>
    rw [List.foldl_cons, ih (resolve_advance step one x), resolve_cons]
    by_cases h : w ∈ x.2 <;> simp [h]

def retain (step : S → A → S) (s : S) (xs : Rows W A) : Rows W S :=
  xs.foldl (advance step) [(s, Set.univ)]

/-- A finite symbolic fold has exactly one state in each world. Resolving
first and applying the ordinary transition gives that state. -/
theorem resolve_fold (step : S → A → S) (w : W) (s : S) (xs : Rows W A) :
    resolve w (retain step s xs) = [(resolve w xs).foldl step s] := by
  apply resolve_steps step
  simp [resolve_cons]

section ByKey

variable {K P : Type*}

def forKey (k : K) : Rows W (K × A) → Rows W A
  | [] => []
  | ((key, a), g) :: xs =>
    if key = k then (a, g) :: forKey k xs else forKey k xs

def update (step : S → A → S) (states : K → S) (x : K × A) (k : K) : S :=
  if x.1 = k then step (states k) x.2 else states k

/-- Folding the entire stream and then looking up a key has the same
effect as running only the transitions for that key. -/
theorem factor (step : S → A → S) (w : W) (states : K → S)
    (xs : Rows W (K × A)) (k : K) :
    (resolve w xs).foldl (update step) states k =
      (resolve w (forKey k xs)).foldl step (states k) := by
  induction xs generalizing states with
  | nil => simp [forKey]
  | cons x xs ih =>
    obtain ⟨⟨key, a⟩, guard⟩ := x
    by_cases same : key = k <;> by_cases live : w ∈ guard <;>
      simp [forKey, resolve_cons, same, live, ih, update]

/-- A result is placed at the position of its most recent change.
The positions themselves can carry any ordered occurrence identity. -/
def atPosition (k : K) (p : P) : Option (P × A) → List (K × A)
  | none => []
  | some (q, a) => if p = q then [(k, a)] else []

def certain (xs : List A) : Rows W A := xs.map fun a => (a, Set.univ)

@[simp] theorem resolve_certain (w : W) (xs : List A) :
    resolve w (certain xs) = xs := by
  simp [certain, resolve, List.filter_map, Function.comp_def]

def publish (step : Option (P × A) → P × A → Option (P × A))
    (xs : Rows W (K × P × A)) (positions : List (K × P)) : Rows W (K × A) :=
  positions.flatMap fun i =>
    follow (retain step none (forKey i.1 xs)) (fun s => certain (atPosition i.1 i.2 s))

/-- The partitions can be computed independently, in any key order.
Emission follows the supplied traversal of positions. The specification
on the right uses one ordinary table over the resolved input. -/
theorem ordered_table (step : Option (P × A) → P × A → Option (P × A))
    (w : W) (xs : Rows W (K × P × A)) (positions : List (K × P)) :
    resolve w (publish step xs positions) =
      positions.flatMap fun i => atPosition i.1 i.2
        ((resolve w xs).foldl (update step) (fun _ => none) i.1) := by
  induction positions with
  | nil => simp [publish]
  | cons i positions ih =>
    unfold publish at ih ⊢
    rw [List.flatMap_cons, resolve_append, ih, resolve_follow, resolve_fold]
    simp [factor]

def change (join : A → A → A) : Option (P × A) → P × A → Option (P × A)
  | none, x => some x
  | some (p, a), (q, b) =>
    let c := join a b
    if c = a then some (p, a) else some (q, c)

/-- Skipping a second occurrence on equality of the operands requires
idempotence. Equality of the computed result with the old accumulator
always suffices to keep the old publication position. -/
theorem skip_equal_iff (join : A → A → A) (p q : P) :
    (∀ a, change join (some (p,a)) (q,a) = some (p,a)) ↔ ∀ a, join a a = a := by
  constructor
  · intro skip a
    by_contra changed
    have same := skip a
    simp [change, changed] at same
  · intro idem a
    simp [change, idem]

theorem change_value (join : A → A → A) (p q : P) (a b : A) :
    (change join (some (p,a)) (q,b)).map Prod.snd = some (join a b) := by
  by_cases e : join a b = a <;> simp [change, e]

end ByKey

section Decisions

/-- Low and high branches are observations under the two possible
answers to the same question. -/
def branch (q low high : Set W) : Set W := (low \ q) ∪ (high ∩ q)

theorem reduce (q s : Set W) : branch q s s = s := by
  simp [branch]

theorem complement (q a b : Set W) :
    (branch q a b)ᶜ = branch q aᶜ bᶜ := by
  ext w
  by_cases h : w ∈ q <;> simp [branch, h]

theorem conjoin (q a b c d : Set W) :
    branch q a b ∩ branch q c d = branch q (a ∩ c) (b ∩ d) := by
  ext w
  by_cases h : w ∈ q <;> simp [branch, h]

end Decisions

section Questions

variable {Q K : Type*}

/-- Two uses of one open premise can acquire different arguments later.
A proposed key must respect every such distinction visible under the law. -/
def Respects (law : Set W) (answer : W → Q → Bool) (key : Q → K) : Prop :=
  ∀ w ∈ law, ∀ x y, key x = key y → answer w x = answer w y

inductive Decision (Q : Type*) where
  | accept
  | reject
  | ask (q : Q) (low high : Decision Q)

def decideAt (answer : Q → Bool) : Decision Q → Bool
  | .accept => true
  | .reject => false
  | .ask q low high => if answer q then decideAt answer high else decideAt answer low

/-- Build supports using only the answers represented by keys. -/
def support (key : Q → K) (read : W → K → Bool) : Decision Q → Set W
  | .accept => Set.univ
  | .reject => ∅
  | .ask q low high =>
    branch {w | read w (key q) = true} (support key read low) (support key read high)

theorem support_exact {key : Q → K} {answer : W → Q → Bool} {read : W → K → Bool}
    {w : W} (agrees : ∀ q, read w (key q) = answer w q) (test : Decision Q) :
    w ∈ support key read test ↔ decideAt (answer w) test = true := by
  induction test with
  | accept => simp [support, decideAt]
  | reject => simp [support, decideAt]
  | ask q low high ih₀ ih₁ =>
    cases h : answer w q <;> simp [support, decideAt, branch, ih₀, ih₁, agrees, h]

/-- A guard representation exists for all tests precisely when no key
identifies two instances that some admissible world distinguishes.
Even the necessity direction needs only one question at a time. -/
theorem representation_iff (law : Set W) (answer : W → Q → Bool) (key : Q → K) :
    (∃ read : W → K → Bool, ∀ w ∈ law, ∀ t,
      w ∈ support key read t ↔ decideAt (answer w) t = true) ↔
      Respects law answer key := by
  constructor
  · rintro ⟨read, exactAt⟩ w hw x y same
    have single (q : Q) : read w (key q) = answer w q := by
      have h := exactAt w hw (.ask q .reject .accept)
      apply Bool.eq_iff_iff.mpr
      simpa [support, branch, decideAt] using h
    rw [← single x, ← single y, same]
  · intro h
    let read (w : W) (k : K) :=
      if hk : ∃ q, key q = k then answer w hk.choose else false
    refine ⟨read, fun w hw => support_exact ?_⟩
    intro q
    have existsHere : ∃ x, key x = key q := ⟨q, rfl⟩
    unfold read
    rw [dite_eq_left existsHere]
    exact h w hw _ _ existsHere.choose_spec

def supportedRows (key : Q → K) (read : W → K → Bool) (xs : List (A × Decision Q)) :
    Rows W A := xs.map fun x => (x.1, support key read x.2)

/-- The value-only specification decides at each occurrence, in order.
The symbolic computation folds before any of the questions is resolved. -/
theorem fold_specialized {key : Q → K} {answer : W → Q → Bool} {read : W → K → Bool}
    {w : W} (agrees : ∀ q, read w (key q) = answer w q)
    (step : S → A → S) (s : S) (xs : List (A × Decision Q)) :
    resolve w (retain step s (supportedRows key read xs)) =
      [xs.foldl (fun u x => if decideAt (answer w) x.2 then step u x.1 else u) s] := by
  rw [resolve_fold]
  induction xs generalizing s with
  | nil => simp [supportedRows]
  | cons x xs ih =>
    change [(resolve w ((x.1, support key read x.2) ::
      supportedRows key read xs)).foldl step s] = _
    rw [resolve_cons, support_exact agrees]
    by_cases h : decideAt (answer w) x.2 = true <;> simp [h, List.foldl_cons, ih]

end Questions

section Effects

variable {E : Type*}

/-- In a sequential scope an exit is final. A state or exception may
include everything already emitted by the computation. -/
def tick (step : S → A → Except E S) : Except E S → A → Except E S
  | .ok s, a => step s a
  | .error e, _ => .error e

/-- Test a row before invoking its action. The scope owns one finalizer
on either exit, including when every row is absent. -/
def visit (step : S → A → Except E S) (close : Except E S → B) (w : W) :
    S → Rows W A → B
  | s, [] => close (.ok s)
  | s, x :: xs =>
    if w ∈ x.2 then
      match step s x.1 with
      | .ok t => visit step close w t xs
      | .error e => close (.error e)
    else visit step close w s xs

theorem after_exit (step : S → A → Except E S) (e : E) (xs : List A) :
    xs.foldl (tick step) (.error e) = .error e := by
  induction xs <;> simp_all [tick]

/-- Visiting live occurrences with immediate unwinding implements the
resolved sequential fold followed by a single cleanup. No commutation of
actions or distribution of cleanup over alternatives is required. -/
theorem visit_exact (step : S → A → Except E S) (close : Except E S → B)
    (w : W) (s : S) (xs : Rows W A) :
    visit step close w s xs = close ((resolve w xs).foldl (tick step) (.ok s)) := by
  induction xs generalizing s with
  | nil => simp [visit]
  | cons x xs ih =>
    rw [visit, resolve_cons]
    by_cases h : w ∈ x.2
    · rw [ite_eq_left h, ite_eq_left h, List.foldl_cons, tick]
      cases r : step s x.1 with
      | ok t => exact ih t
      | error e => simp [after_exit]
    · rw [ite_eq_right h, ite_eq_right h, ih]

end Effects

namespace Replay

/-! A producer can revisit a branch when an input grows. A path names
the ordered rows read from growing inputs. Number proofs with that path
in encounter order within one round. The same ticket therefore denotes
the same input on replay, while two copies in one round are distinct.
The delimiter between rounds is none. There is no assumption about the
order in which paths are interleaved or the number of times they recur. -/

variable {K : Type*}

def bump (counts : K → Nat) (k : K) (j : K) : Nat :=
  if j = k then counts j + 1 else counts j

/-- Explicit occurrence names in the stream before removing replays. -/
def number : (K → Nat) → List (Option K) → List (K × Nat)
  | _, [] => []
  | _, none :: rest => number (fun _ => 0) rest
  | counts, some k :: rest => (k, counts k) :: number (bump counts k) rest

/-- Keep a ledger of every ticket, consulting it on each delivery. -/
def fresh (ledger : List (K × Nat)) : List (K × Nat) → List (K × Nat)
  | [] => []
  | t :: ts =>
    if t ∈ ledger then fresh ledger ts else t :: fresh (t :: ledger) ts

/-- Two counters per path suffice. Only the within-round count resets. -/
def emit (high : K → Nat) : (K → Nat) → List (Option K) → List (K × Nat)
  | _, [] => []
  | _, none :: rest => emit high (fun _ => 0) rest
  | counts, some k :: rest =>
    if counts k < high k then emit high (bump counts k) rest
    else (k, counts k) :: emit (bump high k) (bump counts k) rest

theorem fresh_mem (ledger : List (K × Nat)) (xs : List (K × Nat)) (x : K × Nat) :
    x ∈ fresh ledger xs ↔ x ∈ xs ∧ x ∉ ledger := by
  induction xs generalizing ledger with
  | nil => simp [fresh]
  | cons y ys ih =>
    rw [fresh]
    split
    · rename_i prior
      by_cases eq : x = y
      · subst y
        simp [ih, prior]
      · simp [eq, ih]
    · rename_i new
      by_cases eq : x = y
      · simp [eq, new]
      · simp [eq, ih]

theorem fresh_once (ledger : List (K × Nat)) (xs : List (K × Nat)) :
    (fresh ledger xs).Nodup := by
  induction xs generalizing ledger with
  | nil => simp [fresh]
  | cons y ys ih =>
    rw [fresh]
    split
    · exact ih _
    · exact List.nodup_cons.mpr ⟨by simp [fresh_mem], ih _⟩

theorem counters (high counts : K → Nat) (ledger : List (K × Nat))
    (bounded : ∀ k, counts k ≤ high k)
    (initial : ∀ k i, (k,i) ∈ ledger ↔ i < high k)
    (xs : List (Option K)) :
    emit high counts xs = fresh ledger (number counts xs) := by
  induction xs generalizing high counts ledger with
  | nil => simp [emit, number, fresh]
  | cons key rest ih =>
    cases key with
    | none => exact ih high (fun _ => 0) ledger (fun _ => Nat.zero_le _) initial
    | some k =>
      rw [emit, number, fresh]
      by_cases old : counts k < high k
      · rw [ite_eq_left old, ite_eq_left ((initial _ _).mpr old)]
        refine ih _ _ _ ?_ initial
        intro j
        by_cases eq : j = k
        · subst j
          simpa [bump] using old
        · simpa [bump,eq] using bounded j
      · have atEnd := Nat.le_antisymm (bounded k) (Nat.le_of_not_gt old)
        rw [ite_eq_right old, ite_eq_right (mt (initial _ _).mp old)]
        congr 1
        apply ih
        · intro j
          have h := bounded j
          unfold bump
          split <;> omega
        · intro j i
          by_cases eq : j = k
          · subst j
            simp only [List.mem_cons, Prod.mk.injEq, true_and, initial, bump, ite_true]
            omega
          · simp [bump, eq, initial]

theorem emit_exact (xs : List (Option K)) :
    emit (fun _ => 0) (fun _ => 0) xs = fresh [] (number (fun _ => 0) xs) := by
  apply counters <;> simp

theorem once_per_ticket (xs : List (Option K)) :
    (emit (fun _ => 0) (fun _ => 0) xs).Nodup ∧
      ∀ t, t ∈ emit (fun _ => 0) (fun _ => 0) xs ↔ t ∈ number (fun _ => 0) xs := by
  rw [emit_exact]
  exact ⟨fresh_once _ _, fun t => by simp [fresh_mem]⟩

/-- Payloads can coincide and can be conditional. Output order matters
even if the callback has effects, fails or stops at its first exception. -/
theorem observe_once {E : Type*} (input : K × Nat → A × Set W)
    (act : S → A → Except E S) (close : Except E S → B) (w : W) (s : S)
    (xs : List (Option K)) :
    visit act close w s ((emit (fun _ => 0) (fun _ => 0) xs).map input) =
      close ((resolve w ((fresh [] (number (fun _ => 0) xs)).map input)).foldl
        (tick act) (.ok s)) := by
  rw [emit_exact, visit_exact]

theorem repeated_round :
    let xs := [some true, some true, none, some true, some false, some true, some true]
    emit (fun _ => 0) (fun _ => 0) xs = [(true,0),(true,1),(false,0),(true,2)] := by
  simp [emit, bump]

end Replay

namespace Controls

theorem source_alone_loses_arguments :
    ¬ Respects Set.univ (fun w (q : Nat × Bool) => decide (q.2 = w)) Prod.fst := by
  intro h
  have wrong := h true (Set.mem_univ _) (7, true) (7, false) rfl
  simp at wrong

theorem including_arguments (law : Set W) (a : W → Nat → Bool → Bool) :
    Respects law (fun w (q : Nat × Bool × Nat) => a w q.1 q.2.1)
      (fun q => (q.1, q.2.1)) := by
  intro w _ x y same
  obtain ⟨h, k⟩ := Prod.mk.inj same
  change a w x.1 x.2.1 = a w y.1 y.2.1
  rw [h, k]

theorem two_or_zero (a : A) :
    let rows : Rows Bool A := [(a, {true}), (a, {true})]
    resolve true rows = [a, a] ∧ resolve false rows = [] ∧
      resolve true (compact rows) ≠ resolve true rows := by
  simp [resolve_cons, compact, combine]

theorem incompatible (a : A) (b : B) (w : Bool) :
    resolve w (follow [(a, {true}), (a, {true})] fun _ => [(b, {false})]) = [] := by
  cases w <;> simp [resolve_follow, resolve_cons]

theorem both_orders (w : Bool) :
    let g : Set Bool := {true}
    let choose := fun (s : Option Nat) (x : Nat) => some (min (s.getD x) x)
    resolve w (retain choose none [(4, Set.univ), (2, g)]) =
        [some (if w then 2 else 4)] ∧
      resolve w (retain choose none [(2, g), (4, Set.univ)]) =
        [some (if w then 2 else 4)] := by
  cases w <;> simp [resolve_fold, resolve_cons]

/-- Each copy has the same premise. A sum consumes both or neither.
The minimum remains at the first occurrence in the very same worlds. -/
theorem repeated_operands (w : Bool) :
    let xs : Rows Bool (Nat × Nat) := [((0,1), {true}), ((1,1), {true})]
    resolve w (retain (change Nat.add) none xs) =
        [if w then some (1,2) else none] ∧
      resolve w (retain (change Nat.min) none xs) =
        [if w then some (0,1) else none] := by
  cases w <;> simp [resolve_fold, resolve_cons, change]

/-- The first and last occurrences of the same key and value have
disjoint conditions. Moving both to one slot reverses one observation. -/
theorem separated :
    let xs : Rows Bool (Bool × Nat × Nat) :=
      [((true, 0, 4), {true}), ((false, 1, 5), Set.univ), ((true, 2, 4), Set.univ)]
    let rows := publish (change Nat.min) xs [(true, 0), (false, 1), (true, 2)]
    resolve true rows = [(true,4), (false,5)] ∧
      resolve false rows = [(false,5), (true,4)] := by
  simp [ordered_table, resolve_cons, update, change, atPosition]

/-- The first action is skipped, a second one aborts, and the final
action never runs. The order of the preserved effects is observable. -/
theorem close_on_throw :
    let act := fun (s : List Nat) (x : Nat) =>
      if x = 2 then Except.error (s ++ [x]) else Except.ok (s ++ [x])
    let finish := fun e : Except (List Nat) (List Nat) => match e with
      | .ok s => s ++ [8]
      | .error s => s ++ [9]
    visit act finish true [] [(0, {false}), (1, {true}), (2, {true}), (3, {true})] =
      [1, 2, 9] := by
  simp [visit_exact, resolve_cons, tick]

end Controls

end

end Mettapedia.Machines.ConstraintPropagation.OrderedAnswers
