module

public import Mettapedia.Languages.MeTTa.Bridges.MeasuredRows
public import Mettapedia.Languages.MeTTa.Relay.LinkedEquations
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Factoring a measured operand before a shared call

A binary expression is parameterized by its arithmetic operations. First
interpret these by recursive clauses, then by the receiver's eliminators,
then by natural arithmetic. The same factorization law transfers between
the three. It gives a cursor refinement for any certified producer, even
when a linear analysis of the original expression declines.

The final computation must be a total pure function of the measurement.
Physical arithmetic bounds, active definitions and observers of work still
have to be checked at admission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Bridges.FactoredMeasure

open Mettapedia.Algebra.NaturalPolynomialLinearity
open Mettapedia.Machines.Cursor
open Mettapedia.Languages.MeTTa.Relay.LinkedEquations.Arithmetic
open LetMemoization LetRowInvariant MeasuredRows

/-- An arithmetic context abstracts over its addition and multiplication. -/
abbrev Context (V : Type) := Map₂ → Map₂ → V

def source {V : Type} (e : Context V) : V :=
  e (addLib.meaning 0) (arithmetic.meaning 0)

noncomputable def plus (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun y => y)
    (fun _ ih y => Nat.succ (ih y)) m n

noncomputable def times (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih y => plus y (ih y)) m n

noncomputable def receiver {V : Type} (e : Context V) : V := e plus times

def scalar {V : Type} (e : Context V) : V := e (· + ·) (· * ·)

theorem read_source {V : Type} (e : Context V) : source e = scalar e := by
  apply congrArg₂ e
  · funext m n
    exact (plus_value m n).trans (Nat.add_comm n m)
  · funext m n
    exact product m n

theorem read_receiver {V : Type} (e : Context V) : receiver e = scalar e := by
  have add : ∀ m n, plus m n = m + n := by
    intro m n
    induction m with
    | zero => exact (Nat.zero_add n).symm
    | succ m ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add m n).symm
  apply congrArg₂ e
  · exact funext fun m => funext (add m)
  · funext m n
    induction m with
    | zero => exact (Nat.zero_mul n).symm
    | succ m ih =>
      change plus n (times m n) = _
      rw [add, ih, Nat.succ_mul, Nat.add_comm]

/-! The infix operators iterate with a fixed second argument. The
declared operators above iterate to a function of that argument.
Keep the two presentations separate until both laws are established. -/

noncomputable def addAt (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n (fun _ s => Nat.succ s) m

noncomputable def mulAt (m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ s => addAt n s) m

theorem addAt_eq (m n : Nat) : addAt m n = plus m n := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem mulAt_eq (m n : Nat) : mulAt m n = times m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change addAt n (mulAt m n) = plus n (times m n)
    exact (addAt_eq n _).trans (congrArg (plus n) ih)

/-- The first pair of operations stands for infix uses, the second
for named uses. A single term may mix them at any depth. -/
def interpret {V : Type} (e : Context (Context V)) : Context V :=
  fun add mul => e add mul add mul

/-- Two pointwise laws suffice under every surrounding expression.
Conversely, using either operator alone recovers its required law. -/
theorem interpretation_iff (add mul : Map₂) :
    (∀ {V : Type} (e : Context (Context V)),
      receiver (e add mul) = receiver (interpret e)) ↔
    (∀ m n, add m n = plus m n) ∧ (∀ m n, mul m n = times m n) := by
  constructor
  · intro h
    exact ⟨fun i j => h (fun a _ _ _ => a i j), fun i j => h (fun _ b _ _ => b i j)⟩
  · rintro ⟨ha, hm⟩ V e
    rw [show add = plus from funext fun m => funext (ha m),
        show mul = times from funext fun m => funext (hm m)]
    rfl

/-- The two sides can have different arities. State their relation
before transferring them, including which arguments the caller sees. -/
theorem mixed_transport {V W : Type} (left : Context (Context V)) (right : Context (Context W))
    (claim : V → W → Prop) :
    claim (receiver (left addAt mulAt)) (receiver (right addAt mulAt)) ↔
    claim (receiver (interpret left)) (receiver (interpret right)) := by
  rw [(interpretation_iff addAt mulAt).mpr ⟨addAt_eq, mulAt_eq⟩ left,
      (interpretation_iff addAt mulAt).mpr ⟨addAt_eq, mulAt_eq⟩ right]

/-- At input (2,2) even multiplication appears to implement addition.
The interpretation accepting that replacement fails on open terms. -/
theorem one_sample :
    mulAt 2 2 = plus 2 2 ∧
    ¬ (∀ {V : Type} (e : Context (Context V)),
        receiver (e mulAt mulAt) = receiver (interpret e)) := by
  refine ⟨by rw [mulAt_eq]; decide, ?_⟩
  intro h
  have wrong := ((interpretation_iff _ _).mp h).1 1 1
  rw [mulAt_eq] at wrong
  exact (by decide : times 1 1 ≠ plus 1 1) wrong

#print axioms addAt_eq
#print axioms mulAt_eq
#print axioms interpretation_iff
#print axioms mixed_transport
#print axioms one_sample

variable (body : Context Map₂) (factor : Context (Nat → Nat))

/-- The factor need not be linear. The operand of the resulting unary
call is the sum of the two lengths. -/
theorem transport :
    (∀ l r, source body l r = source factor (addLib.meaning 0 l r)) ↔
    (∀ l r, receiver body l r = receiver factor (plus l r)) := by
  have h (l r : Nat) : addLib.meaning 0 l r = plus l r :=
    (read_source (fun add _ => add l r)).trans (read_receiver (fun add _ => add l r)).symm
  simp only [read_source, read_receiver, h]

theorem lowered
    (law : ∀ l r, receiver body l r = receiver factor (plus l r)) (l r : Nat) :
    scalar body l r = scalar factor (l + r) := by
  have e := (transport body factor).mpr law l r
  rwa [read_source, read_source, plus_value, Nat.add_comm r] at e

/-- The only producer information needed is conservation of total
length for each emitted occurrence. -/
def admit {α V : Type} {q : Producer} (ok : q.check = true)
    (law : ∀ l r, receiver body l r = receiver factor (plus l r))
    (xs : List α) (compute : Nat → V) :
    Hom (memoized (Row := {p // p ∈ q.rows xs}) (fun _ => compute (scalar factor xs.length)))
        (perRow (fun p => compute (scalar body p.val.1.length p.val.2.length))) :=
  reuse _ _ fun p => congrArg compute (by
    rw [lowered body factor law, Producer.conserves ok xs p.val p.property])

/-- A source law for mixed notation authorizes reuse of a pure score
only after the producer supplies conservation for every emitted row. -/
def mixedAdmit {α V : Type} {q : Producer} (ok : q.check = true)
    (binary : Context (Context Map₂)) (unary : Context (Context (Nat → Nat)))
    (law : ∀ l r, receiver (binary addAt mulAt) l r = receiver (unary addAt mulAt) (addAt l r))
    (xs : List α) (compute : Nat → V) :
    Hom (memoized (Row := {p // p ∈ q.rows xs})
          (fun _ => compute (scalar (interpret unary) xs.length)))
        (perRow (fun p => compute (scalar (interpret binary) p.val.1.length p.val.2.length))) := by
  refine admit _ _ ok ?_ xs compute
  apply (mixed_transport binary unary (fun f g => ∀ l r, f l r = g (plus l r))).mp
  simpa only [addAt_eq] using law

#print axioms mixedAdmit

def expanded : Context Map₂ := fun add mul l r =>
  add (add (mul l l) (add (mul l r) (mul l r))) (mul r r)

def square : Context (Nat → Nat) := fun _ mul n => mul n n

theorem square_law (l r : Nat) :
    receiver expanded l r = receiver square (plus l r) := by
  have add : plus l r = l + r := read_receiver (fun a _ => a l r)
  rw [read_receiver, read_receiver, add]
  simp only [scalar, expanded, square]
  ring

theorem linear_analysis_declines : probe (scalar expanded) = none := by decide

def squareReuse {α V : Type} (xs : List α) (compute : Nat → V) :=
  admit expanded square (q := splitRows) (by decide) square_law xs compute

/-- Changing only the cross coefficient from two to three separates
two rows of the actual producer. No constant result can replace both. -/
def changed : Context Map₂ := fun add mul l r =>
  add (expanded add mul l r) (mul l r)

theorem changed_refused (build : Unit → Nat) :
    let rows := splitRows.rows [7, 5, 7]
    ¬ ∃ h : Hom (memoized (Row := {p // p ∈ rows}) build)
          (perRow (fun p => scalar changed p.val.1.length p.val.2.length)),
        ∀ xs : List {p // p ∈ rows},
          h.map (base := ()) (index := ()) (start build xs) = xs := by
  dsimp only
  intro allowed
  have rule := (reuse_iff _ _).mp allowed
  have edge := rule ⟨([], [7, 5, 7]), by decide⟩
  have middle := rule ⟨([7], [5, 7]), by decide⟩
  have clash : 9 = (11 : Nat) := edge.trans middle.symm
  contradiction

/-! ### Counting by the first position

The remaining choices can depend on the total length. The two sides
partition the choices of the first position, even when elements repeat.
No linearity of the remaining count is required. -/

def bySide (rest : Context (Nat → Nat)) : Context Map₂ := fun add mul l r =>
  let ways := rest add mul (add l r)
  add (mul l ways) (mul r ways)

def together (rest : Context (Nat → Nat)) : Context (Nat → Nat) := fun add mul n =>
  mul n (rest add mul n)

theorem bySide_law (rest : Context (Nat → Nat)) (l r : Nat) :
    receiver (bySide rest) l r = receiver (together rest) (plus l r) := by
  have add : plus l r = l + r := read_receiver (fun a _ => a l r)
  rw [read_receiver, read_receiver, add]
  exact (Nat.add_mul _ _ _).symm

/-- A caller still groups by the side containing the first position.
Exactly which changes to the helper for the remaining positions
preserve the old score input on a chosen set of total lengths? -/
theorem helper_agreement_iff (before after : Context (Nat → Nat)) (sizes : Set Nat) :
    (∀ l r, l + r ∈ sizes →
      scalar (bySide after) l r = scalar (together before) (l + r)) ↔
    ∀ n ∈ sizes, n ≠ 0 → scalar after n = scalar before n := by
  constructor
  · intro h n hn pos
    have same := h n 0 (by simpa using hn)
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero pos)
    simpa only [scalar, bySide, together, Nat.add_zero, Nat.zero_mul] using same
  · intro h l r hit
    rw [lowered _ _ (bySide_law after)]
    change (l + r) * scalar after (l + r) = (l + r) * scalar before (l + r)
    by_cases zero : l + r = 0
    · simp [zero]
    · rw [h _ hit zero]

/-- Replacing a square by doubling is invisible exactly at sizes zero
and two, even to a caller that checks every cut at those sizes. -/
theorem square_to_double_iff (sizes : Set Nat) :
    (∀ l r, l + r ∈ sizes →
      scalar (bySide (fun add _ n => add n n)) l r = scalar (together square) (l + r)) ↔
    sizes ⊆ {0, 2} := by
  rw [helper_agreement_iff]
  constructor
  · intro h n hn
    by_cases zero : n = 0
    · exact Or.inl zero
    · right
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero zero)
      rw [Nat.mul_two]
      exact (h n hn zero).symm
  · intro h n hn pos
    have only : n = 0 ∨ n = 2 := h hn
    rw [only.resolve_left pos]
    decide

#print axioms helper_agreement_iff
#print axioms square_to_double_iff

/-- Count a nonempty sequence of positions, allowing repetition. -/
def slots : Nat → Context (Nat → Nat)
  | 0 => fun _ _ n => n
  | k + 1 => fun add mul n => mul n (slots k add mul n)

theorem slots_power (k n : Nat) : scalar (slots k) n = n ^ (k + 1) := by
  induction k with
  | zero => simp [slots, scalar]
  | succ k ih =>
    change n * scalar (slots k) n = _
    rw [ih, pow_succ _ (k + 1), Nat.mul_comm]

/-- Ordered tuples of length k+2. Both the partitioned count from the
equation and the count after factoring denote the same finite cardinal. -/
theorem bySide_card (k l r : Nat) :
    let side := Fin l ⊕ Fin r
    let tail := Fin (k + 1) → side
    let grouped := (Fin l × tail) ⊕ (Fin r × tail)
    Fintype.card grouped = source (bySide (slots k)) l r ∧
      source (bySide (slots k)) l r = Fintype.card (Fin (k + 2) → side) := by
  dsimp only
  rw [read_source]
  change _ = l * scalar (slots k) (l + r) + r * scalar (slots k) (l + r) ∧
    l * scalar (slots k) (l + r) + r * scalar (slots k) (l + r) = _
  rw [slots_power]
  constructor
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin]
  · rw [Fintype.card_pi_const, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        ← Nat.add_mul, pow_succ _ (k + 1), Nat.mul_comm]

/-- At every emitted occurrence of a conserving producer, the score
depends only on the input length. The count can be used by any client. -/
theorem bySide_rows {α : Type} {q : Producer} (ok : q.check = true)
    (xs : List α) (p : Row α) (member : p ∈ q.rows xs) (k : Nat) :
    scalar (bySide (slots k)) p.1.length p.2.length = xs.length ^ (k + 2) := by
  rw [lowered _ _ (bySide_law _), Producer.conserves ok xs p member]
  change xs.length * scalar (slots k) xs.length = _
  rw [slots_power, pow_succ _ (k + 1), Nat.mul_comm]

theorem triples_declined : probe (scalar (bySide (slots 1))) = none := by decide

/-- Both end cuts still agree after restricting the last two positions
on the right to the right side. The middle cut refutes factorization. -/
def restricted : Context Map₂ := fun add mul l r =>
  add (mul l (mul (add l r) (add l r))) (mul r (mul r r))

theorem ends_insufficient :
    (∀ n, scalar restricted n 0 = n ^ 3 ∧ scalar restricted 0 n = n ^ 3) ∧
    ¬ ∃ f : Nat → Nat, ∀ l r, scalar restricted l r = f (l + r) := by
  constructor
  · intro n
    simp [scalar, restricted]
    ring
  · rintro ⟨f, law⟩
    have same := (law 1 1).trans (law 2 0).symm
    exact (by decide : scalar restricted 1 1 ≠ scalar restricted 2 0) same

#print axioms bySide_law
#print axioms bySide_card
#print axioms bySide_rows
#print axioms triples_declined
#print axioms ends_insufficient

end Mettapedia.Languages.MeTTa.Bridges.FactoredMeasure
