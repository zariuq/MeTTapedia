module

public import Mettapedia.Machines.Cursor.OrderedAlternatives
public import Mathlib.Tactic.Linarith

/-!
# When the first answer of a computed search can stop its enumeration

The ordinary evaluator collects every reply with its effects before testing
the candidates against the resulting store. A later error or write can
invalidate the answer that looked first. A column certificate can discharge
this obligation for an entire posting, including candidates that have not
yet been opened. Deletions preserve a universal bound. Additions need new
evidence. The observation here excludes a quantitative work budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.FirstPublication

open OrderedAlternatives

variable {S X R Y E A : Type}

/-- Collect answers left to right, retaining the state even at a fault. -/
def gather (ask : S → X → S × Except E (List Y)) :
    S → List X → S × Except E (List Y)
  | s, [] => (s, .ok [])
  | s, x :: xs =>
    match ask s x with
    | (t, .error e) => (t, .error e)
    | (t, .ok ys) =>
      match gather ask t xs with
      | (u, .error e) => (u, .error e)
      | (u, .ok zs) => (u, .ok (ys ++ zs))

/-- The state used by admission is the state *after* enumeration. -/
def batch (ask : S → X → S × Except E (List Y)) (admit : S → Y → Option A)
    (s : S) (xs : List X) : S × Except E (Option A) :=
  match gather ask s xs with
  | (t, .error e) => (t, .error e)
  | (t, .ok ys) => (t, .ok (ys.findSome? (admit t)))

theorem gather_stable (ask : S → X → S × Except E (List Y)) (s : S)
    (produce : X → List Y) (xs : List X)
    (certified : ∀ x ∈ xs, ask s x = (s, .ok (produce x))) :
    gather ask s xs = (s, .ok (xs.flatMap produce)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [gather, certified x (by simp)]
    simp [ih (fun y hy => certified y (by simp [hy]))]

theorem first_flat (xs : List X) (produce : X → List Y) (admit : Y → Option A) :
    (xs.flatMap produce).findSome? admit =
      xs.findSome? (fun x => (produce x).findSome? admit) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.findSome?_append]
    conv => rhs; rw [List.findSome?]
    cases h : (produce x).findSome? admit <;> simp [ih]

/-- It suffices to classify a superset of the possible solutions.
The port cursor may stop at the very first valid result of a row.
Both a rejected row and an empty collection of solutions are allowed. -/
theorem first_publication (ask : S → X → S × Except E (List Y)) (s : S)
    (admit : S → Y → Option A) (produce : X → List Y)
    (ps : List (Port X R)) (x : X) (covers : X → Prop)
    (included : ∀ y ∈ run ps x, covers y)
    (total : ∀ y, covers y → ask s y = (s, .ok (produce y))) :
    batch ask admit s (run ps x) =
      (s, .ok (first? (fun y => (produce y).findSome? (admit s)) ps x)) := by
  rw [batch, gather_stable ask s produce _ (fun y hy => total y (included y hy))]
  simp only [first_correct, first_flat]

/-- The certificate for one coordinate is the intersection of its
row predicates. Missing and non-integral fields contribute false. -/
def small : Option Int → Bool
  | some i => decide (-2147483648 ≤ i ∧ i ≤ 2147483647)
  | none => false

def column (read : X → Option Int) (xs : List X) : Bool :=
  xs.all (fun x => small (read x))

theorem column_mono {read : X → Option Int} {xs ys : List X}
    (h : column read xs = true) (cover : ∀ y ∈ ys, y ∈ xs) :
    column read ys = true := by
  rw [column, List.all_eq_true] at h ⊢
  exact fun y hy => h y (cover y hy)

theorem column_append (read : X → Option Int) (xs ys : List X) :
    column read (xs ++ ys) = (column read xs && column read ys) := by
  simp [column]

theorem field_bound {read : X → Option Int} {xs : List X} {x : X}
    (h : column read xs = true) (inRow : x ∈ xs) :
    ∃ n, read x = some n ∧ -2147483648 ≤ n ∧ n ≤ 2147483647 := by
  rw [column, List.all_eq_true] at h
  have hx := h x inRow
  cases v : read x with
  | none => simp [v, small] at hx
  | some n => exact ⟨n, rfl, by simpa [small, v] using hx⟩

def fits (z : Int) : Prop := -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807

theorem scalar_bounds {x y : Int} (hx : -2147483648 ≤ x ∧ x ≤ 2147483647)
    (hy : -2147483648 ≤ y ∧ y ≤ 2147483647) :
    fits (x + y) ∧ fits (x - y) ∧ fits (x * y) := by
  have a := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)
  have b := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.2)
  have c := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.1)
  have d := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  unfold fits
  refine ⟨by omega, by omega, ?_⟩
  constructor <;> linarith

/-- A concrete partial computation. It raises a fault for a missing
operand or an out-of-range product and otherwise returns one answer. -/
def product (left right : X → Option Int) (s : S) (x : X) :
    S × Except String (List Int) :=
  match left x, right x with
  | some a, some b =>
    if -9223372036854775808 ≤ a * b ∧ a * b ≤ 9223372036854775807 then
      (s, .ok [a * b])
    else (s, .error "overflow")
  | _, _ => (s, .error "missing")

def operands (left right : X → Option Int) (x : X) : Option Int := do
  let a ← left x
  let b ← right x
  return a * b

theorem first_product (s : S) (left right : X → Option Int)
    (admit : S → Int → Option A) (ps : List (Port X R)) (x : X) (rows : List X)
    (posting : ∀ y ∈ run ps x, y ∈ rows)
    (hl : column left rows = true) (hr : column right rows = true) :
    batch (product left right) admit s (run ps x) =
      (s, .ok (first? (fun y => (operands left right y).bind (admit s)) ps x)) := by
  have ok : ∀ y ∈ rows, product left right s y =
      (s, .ok (operands left right y).toList) := by
    intro y hy
    obtain ⟨l, el, bl⟩ := field_bound hl hy
    obtain ⟨r, er, br⟩ := field_bound hr hy
    have bound := (scalar_bounds bl br).2.2
    unfold fits at bound
    simp [product, operands, el, er, bound]
  rw [first_publication _ _ _ (fun y => (operands left right y).toList)
    ps x (· ∈ rows) posting ok]
  have visit (z : Option Int) : z.toList.findSome? (admit s) = z.bind (admit s) := by
    cases z with
    | none => rfl
    | some i => cases h : admit s i <;> simp [List.findSome?, h]
  simp only [visit]

namespace Controls

def writeLater (s : Nat) (i : Nat) : Nat × Except String (List Nat) :=
  if i = 0 then (s, .ok [i]) else (s+1, .ok [i])

def live (s i : Nat) : Option Nat := if s = i then some i else none

example : column (fun x => x) [some 1, some 1, some (-2147483648)] = true := by decide
example : column (fun x => x) [some 1, none] = false := by decide
example : column (fun x => x) [some 1, some 2147483648] = false := by decide

/-- A successful first computation can lose its claim later. -/
theorem intervening_write :
    batch writeLater live 0 [0] = (0, .ok (some 0)) ∧
    batch writeLater live 0 [0,1] = (1, .ok (some 1)) := by
  constructor <;> rfl

theorem late_fault :
    batch (product id id) (fun (_ : Nat) i => some i) 0 [some 2, none] =
      (0, .error "missing") := by rfl

end Controls

end Mettapedia.Machines.Cursor.FirstPublication
