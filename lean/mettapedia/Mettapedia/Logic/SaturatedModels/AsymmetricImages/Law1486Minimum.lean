module

public import Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Sizes

/-!
# The exact size of the smallest countermodel for 78 implications

Laws 1486 and 2126 are `x = (y ⋆ x) ⋆ (x ⋆ (z ⋆ z))` and its mirror image. `goals1486` and `goals2126` list 39
equations for each of them that do not follow in finite models; the numbers are those of the Equational Theories
Project. If the cases of `eighteen_le_card` and `eleven_le_card` are unsatisfiable, the smallest finite
model in which such an equation fails has exactly

* 18 elements for the ten equations of the form `x ⋆ z = (y ⋆ (x ⋆ z)) ⋆ z` and their mirror images;
* 11 elements for the other 68.

The upper bounds need no assumption: `table18` and `table11` are checked by evaluation in the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486

/-! ## Equations -/

inductive Term where
  | var (i : Fin 4)
  | mul (s t : Term)
  deriving DecidableEq

namespace Term

local infixl:70 " ⋆ " => Term.mul

def eval {M : Type} (m : M → M → M) (ρ : Fin 4 → M) : Term → M
  | var i => ρ i
  | s ⋆ t => m (s.eval m ρ) (t.eval m ρ)

def mirror : Term → Term
  | var i => var i
  | s ⋆ t => t.mirror ⋆ s.mirror

theorem eval_mirror {M : Type} (m : M → M → M) (ρ : Fin 4 → M) :
    ∀ t : Term, t.mirror.eval m ρ = t.eval (opMul m) ρ
  | var _ => rfl
  | s ⋆ t => by simp only [mirror, eval, opMul, eval_mirror m ρ s, eval_mirror m ρ t]

/-! ### Central groupoids

If every element is a square, Law 1486 is the central groupoid law `(y ⋆ x) ⋆ (x ⋆ z) = x`. The three rules
below follow from it, and applying them bottom-up proves all listed equations. -/

/-- `(x ⋆ y) ⋆ (y ⋆ z) = y` -/
def rule₁ : Term → Term → Option Term
  | _ ⋆ y, y' ⋆ _ => if y = y' then some y else none
  | _, _ => none

/-- `x ⋆ ((x ⋆ y) ⋆ z) = x ⋆ y` -/
def rule₂ : Term → Term → Option Term
  | l, (x ⋆ y) ⋆ _ => if x = l then some (x ⋆ y) else none
  | _, _ => none

/-- `(x ⋆ (y ⋆ z)) ⋆ z = y ⋆ z` -/
def rule₃ : Term → Term → Option Term
  | _ ⋆ (y ⋆ z), r => if z = r then some (y ⋆ z) else none
  | _, _ => none

def root (l r : Term) : Term := (rule₁ l r <|> rule₂ l r <|> rule₃ l r).getD (l ⋆ r)

def nf : Term → Term
  | var i => var i
  | s ⋆ t => root s.nf t.nf

theorem eval_root {M : Type} {m : M → M → M} (h : IsCentralGroupoid m) (ρ : Fin 4 → M) (l r : Term) :
    (root l r).eval m ρ = m (l.eval m ρ) (r.eval m ρ) := by
  have h₂ : ∀ x y z : M, m x (m (m x y) z) = m x y := fun x y z => by
    have := h (m x y) (m x x) z
    rwa [h x x y] at this
  have h₃ : ∀ x y z : M, m (m x (m y z)) z = m y z := fun x y z => by
    have := h (m y z) x (m z z)
    rwa [h z y z] at this
  have e₁ : ∀ t, rule₁ l r = some t → t.eval m ρ = m (l.eval m ρ) (r.eval m ρ) := by
    intro t ht
    unfold rule₁ at ht
    split at ht
    · split at ht
      · cases ht
        subst_vars
        exact (h _ _ _).symm
      · cases ht
    · cases ht
  have e₂ : ∀ t, rule₂ l r = some t → t.eval m ρ = m (l.eval m ρ) (r.eval m ρ) := by
    intro t ht
    unfold rule₂ at ht
    split at ht
    · split at ht
      · cases ht
        subst_vars
        exact (h₂ _ _ _).symm
      · cases ht
    · cases ht
  have e₃ : ∀ t, rule₃ l r = some t → t.eval m ρ = m (l.eval m ρ) (r.eval m ρ) := by
    intro t ht
    unfold rule₃ at ht
    split at ht
    · split at ht
      · cases ht
        subst_vars
        exact (h₃ _ _ _).symm
      · cases ht
    · cases ht
  unfold root
  cases r₁ : rule₁ l r with
  | some t => exact e₁ t r₁
  | none =>
    cases r₂ : rule₂ l r with
    | some t => exact e₂ t r₂
    | none =>
      cases r₃ : rule₃ l r with
      | some t => exact e₃ t r₃
      | none => rfl

theorem eval_nf {M : Type} {m : M → M → M} (h : IsCentralGroupoid m) (ρ : Fin 4 → M) :
    ∀ t : Term, t.nf.eval m ρ = t.eval m ρ
  | var _ => rfl
  | s ⋆ t => by rw [nf, eval_root h, eval_nf h ρ s, eval_nf h ρ t, eval]

end Term

/-- An equation with its number. -/
abbrev Goal := ℕ × Term × Term

/-- The equation has a counterexample in `m`. -/
def Fails {M : Type} (m : M → M → M) (g : Term × Term) : Prop :=
  ∃ ρ : Fin 4 → M, g.1.eval m ρ ≠ g.2.eval m ρ

section Data

local infixl:70 " ⋆ " => Term.mul
local notation "a" => Term.var 0
local notation "b" => Term.var 1
local notation "c" => Term.var 2
local notation "d" => Term.var 3

def goals1486 : List Goal :=
  [(1427, a, (a ⋆ a) ⋆ (a ⋆ (a ⋆ b))),
   (1428, a, (a ⋆ a) ⋆ (a ⋆ (b ⋆ a))),
   (1430, a, (a ⋆ a) ⋆ (a ⋆ (b ⋆ c))),
   (1479, a, (b ⋆ a) ⋆ (a ⋆ (a ⋆ b))),
   (1480, a, (b ⋆ a) ⋆ (a ⋆ (a ⋆ c))),
   (1481, a, (b ⋆ a) ⋆ (a ⋆ (b ⋆ a))),
   (1483, a, (b ⋆ a) ⋆ (a ⋆ (b ⋆ c))),
   (1484, a, (b ⋆ a) ⋆ (a ⋆ (c ⋆ a))),
   (1485, a, (b ⋆ a) ⋆ (a ⋆ (c ⋆ b))),
   (1487, a, (b ⋆ a) ⋆ (a ⋆ (c ⋆ d))),
   (151, a, (a ⋆ a) ⋆ (a ⋆ a)),
   (152, a, (a ⋆ a) ⋆ (a ⋆ b)),
   (166, a, (b ⋆ a) ⋆ (a ⋆ a)),
   (167, a, (b ⋆ a) ⋆ (a ⋆ b)),
   (168, a, (b ⋆ a) ⋆ (a ⋆ c)),
   (2035, a, ((a ⋆ a) ⋆ a) ⋆ (a ⋆ a)),
   (2036, a, ((a ⋆ a) ⋆ a) ⋆ (a ⋆ b)),
   (2050, a, ((a ⋆ b) ⋆ a) ⋆ (a ⋆ a)),
   (2051, a, ((a ⋆ b) ⋆ a) ⋆ (a ⋆ b)),
   (2052, a, ((a ⋆ b) ⋆ a) ⋆ (a ⋆ c)),
   (2087, a, ((b ⋆ a) ⋆ a) ⋆ (a ⋆ a)),
   (2088, a, ((b ⋆ a) ⋆ a) ⋆ (a ⋆ b)),
   (2089, a, ((b ⋆ a) ⋆ a) ⋆ (a ⋆ c)),
   (2124, a, ((b ⋆ b) ⋆ a) ⋆ (a ⋆ a)),
   (2125, a, ((b ⋆ b) ⋆ a) ⋆ (a ⋆ b)),
   (2126, a, ((b ⋆ b) ⋆ a) ⋆ (a ⋆ c)),
   (2161, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ a)),
   (2162, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ b)),
   (2163, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ c)),
   (2164, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ d)),
   (3457, a ⋆ a, a ⋆ ((a ⋆ a) ⋆ b)),
   (3511, a ⋆ b, a ⋆ ((a ⋆ b) ⋆ a)),
   (3512, a ⋆ b, a ⋆ ((a ⋆ b) ⋆ b)),
   (3513, a ⋆ b, a ⋆ ((a ⋆ b) ⋆ c)),
   (3862, a ⋆ a, (a ⋆ (a ⋆ a)) ⋆ a),
   (3877, a ⋆ a, (b ⋆ (a ⋆ a)) ⋆ a),
   (3918, a ⋆ b, (a ⋆ (a ⋆ b)) ⋆ b),
   (3955, a ⋆ b, (b ⋆ (a ⋆ b)) ⋆ b),
   (3993, a ⋆ b, (c ⋆ (a ⋆ b)) ⋆ b)]

def goals2126 : List Goal :=
  [(1426, a, (a ⋆ a) ⋆ (a ⋆ (a ⋆ a))),
   (1427, a, (a ⋆ a) ⋆ (a ⋆ (a ⋆ b))),
   (1428, a, (a ⋆ a) ⋆ (a ⋆ (b ⋆ a))),
   (1429, a, (a ⋆ a) ⋆ (a ⋆ (b ⋆ b))),
   (1430, a, (a ⋆ a) ⋆ (a ⋆ (b ⋆ c))),
   (1478, a, (b ⋆ a) ⋆ (a ⋆ (a ⋆ a))),
   (1479, a, (b ⋆ a) ⋆ (a ⋆ (a ⋆ b))),
   (1480, a, (b ⋆ a) ⋆ (a ⋆ (a ⋆ c))),
   (1481, a, (b ⋆ a) ⋆ (a ⋆ (b ⋆ a))),
   (1482, a, (b ⋆ a) ⋆ (a ⋆ (b ⋆ b))),
   (1483, a, (b ⋆ a) ⋆ (a ⋆ (b ⋆ c))),
   (1484, a, (b ⋆ a) ⋆ (a ⋆ (c ⋆ a))),
   (1485, a, (b ⋆ a) ⋆ (a ⋆ (c ⋆ b))),
   (1486, a, (b ⋆ a) ⋆ (a ⋆ (c ⋆ c))),
   (1487, a, (b ⋆ a) ⋆ (a ⋆ (c ⋆ d))),
   (151, a, (a ⋆ a) ⋆ (a ⋆ a)),
   (152, a, (a ⋆ a) ⋆ (a ⋆ b)),
   (166, a, (b ⋆ a) ⋆ (a ⋆ a)),
   (167, a, (b ⋆ a) ⋆ (a ⋆ b)),
   (168, a, (b ⋆ a) ⋆ (a ⋆ c)),
   (2050, a, ((a ⋆ b) ⋆ a) ⋆ (a ⋆ a)),
   (2051, a, ((a ⋆ b) ⋆ a) ⋆ (a ⋆ b)),
   (2052, a, ((a ⋆ b) ⋆ a) ⋆ (a ⋆ c)),
   (2087, a, ((b ⋆ a) ⋆ a) ⋆ (a ⋆ a)),
   (2088, a, ((b ⋆ a) ⋆ a) ⋆ (a ⋆ b)),
   (2089, a, ((b ⋆ a) ⋆ a) ⋆ (a ⋆ c)),
   (2161, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ a)),
   (2162, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ b)),
   (2163, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ c)),
   (2164, a, ((b ⋆ c) ⋆ a) ⋆ (a ⋆ d)),
   (3456, a ⋆ a, a ⋆ ((a ⋆ a) ⋆ a)),
   (3457, a ⋆ a, a ⋆ ((a ⋆ a) ⋆ b)),
   (3511, a ⋆ b, a ⋆ ((a ⋆ b) ⋆ a)),
   (3512, a ⋆ b, a ⋆ ((a ⋆ b) ⋆ b)),
   (3513, a ⋆ b, a ⋆ ((a ⋆ b) ⋆ c)),
   (3877, a ⋆ a, (b ⋆ (a ⋆ a)) ⋆ a),
   (3918, a ⋆ b, (a ⋆ (a ⋆ b)) ⋆ b),
   (3955, a ⋆ b, (b ⋆ (a ⋆ b)) ⋆ b),
   (3993, a ⋆ b, (c ⋆ (a ⋆ b)) ⋆ b)]

end Data

/-- Assignments of `a, b, c, d` under which these equations fail in the tables below. -/
def witnesses1486 : List (List ℕ) :=
  [[1, 9, 0, 0], [1, 4, 0, 0], [0, 1, 2, 0], [1, 9, 0, 0], [1, 0, 9, 0], [1, 4, 0, 0],
   [0, 1, 2, 0], [1, 0, 4, 0], [0, 1, 2, 0], [0, 0, 1, 2], [7, 0, 0, 0], [0, 7, 0, 0],
   [7, 0, 0, 0], [0, 7, 0, 0], [0, 0, 7, 0], [7, 0, 0, 0], [0, 7, 0, 0], [7, 0, 0, 0],
   [0, 7, 0, 0], [0, 0, 7, 0], [7, 0, 0, 0], [0, 7, 0, 0], [0, 0, 7, 0], [7, 0, 0, 0],
   [0, 7, 0, 0], [0, 0, 7, 0], [7, 0, 0, 0], [0, 7, 0, 0], [0, 0, 7, 0], [0, 0, 0, 7],
   [0, 7, 0, 0], [0, 7, 0, 0], [0, 7, 0, 0], [0, 0, 7, 0], [17, 0, 0, 0], [17, 0, 0, 0],
   [17, 17, 0, 0], [17, 17, 0, 0], [17, 17, 0, 0]]

def witnesses2126 : List (List ℕ) :=
  [[7, 0, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0], [0, 7, 0, 0],
   [0, 7, 0, 0], [0, 7, 0, 0], [0, 7, 0, 0], [0, 7, 0, 0], [0, 7, 0, 0], [0, 7, 0, 0],
   [0, 7, 0, 0], [0, 7, 0, 0], [0, 7, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0], [0, 7, 0, 0],
   [0, 7, 0, 0], [0, 7, 0, 0], [1, 4, 0, 0], [1, 4, 0, 0], [1, 4, 0, 0], [1, 9, 0, 0],
   [1, 9, 0, 0], [1, 9, 0, 0], [0, 1, 2, 0], [0, 1, 2, 0], [0, 1, 2, 0], [0, 1, 2, 0],
   [17, 0, 0, 0], [17, 0, 0, 0], [17, 17, 0, 0], [17, 17, 0, 0], [17, 17, 0, 0], [0, 7, 0, 0],
   [7, 0, 0, 0], [0, 7, 0, 0], [0, 0, 7, 0]]

def table18 : List (List ℕ) :=
  [[0, 11, 0, 2, 2, 2, 10, 10, 11, 10, 0, 0, 1, 1, 11, 3, 11, 7],
   [12, 1, 12, 14, 14, 14, 13, 13, 5, 6, 12, 12, 1, 1, 1, 13, 13, 7],
   [4, 4, 4, 4, 5, 5, 3, 3, 5, 17, 17, 0, 1, 1, 17, 3, 3, 7],
   [16, 15, 16, 7, 7, 7, 6, 6, 15, 6, 16, 0, 15, 1, 15, 16, 3, 7],
   [0, 1, 0, 2, 2, 2, 3, 3, 5, 6, 0, 0, 1, 1, 1, 3, 3, 7],
   [4, 4, 4, 4, 5, 5, 8, 8, 5, 8, 0, 0, 1, 1, 1, 3, 3, 7],
   [9, 9, 9, 7, 7, 7, 6, 6, 5, 6, 0, 0, 1, 9, 1, 3, 3, 7],
   [4, 4, 4, 4, 5, 5, 3, 3, 5, 17, 17, 0, 1, 1, 17, 3, 3, 7],
   [9, 9, 9, 7, 7, 7, 6, 6, 5, 6, 0, 0, 1, 9, 1, 3, 3, 7],
   [0, 1, 0, 2, 2, 2, 13, 13, 5, 6, 0, 0, 1, 1, 1, 13, 13, 7],
   [9, 9, 9, 7, 7, 7, 6, 6, 5, 6, 0, 0, 1, 9, 1, 3, 3, 7],
   [16, 1, 16, 14, 14, 14, 8, 8, 5, 8, 16, 0, 1, 1, 1, 16, 3, 7],
   [0, 11, 0, 2, 2, 2, 10, 10, 11, 10, 0, 0, 1, 1, 11, 3, 11, 7],
   [16, 15, 16, 7, 7, 7, 6, 6, 15, 6, 16, 0, 15, 1, 15, 16, 3, 7],
   [4, 4, 4, 4, 5, 5, 3, 3, 5, 6, 0, 0, 1, 1, 1, 3, 3, 7],
   [12, 1, 12, 14, 14, 14, 8, 8, 5, 8, 12, 12, 1, 1, 1, 3, 3, 7],
   [0, 15, 0, 2, 2, 2, 10, 10, 15, 10, 0, 0, 15, 1, 15, 3, 3, 7],
   [9, 9, 9, 14, 14, 14, 10, 10, 5, 10, 0, 0, 1, 9, 1, 3, 3, 2]]

def table11 : List (List ℕ) :=
  [[0, 5, 5, 5, 0, 0, 4, 1, 2, 4, 4],
   [3, 1, 7, 1, 3, 3, 7, 1, 7, 10, 4],
   [6, 8, 2, 8, 6, 6, 2, 9, 2, 10, 8],
   [0, 5, 5, 5, 0, 0, 4, 9, 7, 4, 4],
   [6, 9, 10, 9, 6, 6, 10, 9, 2, 10, 4],
   [3, 1, 2, 1, 3, 3, 2, 1, 2, 10, 4],
   [0, 5, 5, 5, 0, 0, 4, 9, 7, 4, 4],
   [6, 8, 2, 8, 6, 6, 2, 1, 2, 10, 8],
   [3, 1, 10, 1, 3, 3, 10, 1, 2, 10, 4],
   [3, 1, 7, 1, 3, 3, 7, 1, 7, 4, 8],
   [6, 9, 2, 9, 6, 6, 2, 9, 2, 4, 4]]

/-! ## Countermodels -/

/-- Read a table as an operation. -/
def ofTable (n : ℕ) [NeZero n] (t : List (List ℕ)) : Fin n → Fin n → Fin n :=
  fun i j => Fin.ofNat n ((t.getD i []).getD j 0)

def assign (n : ℕ) [NeZero n] (w : List ℕ) : Fin 4 → Fin n := fun i => Fin.ofNat n (w.getD i 0)

def refuted (n : ℕ) [NeZero n] (m : Fin n → Fin n → Fin n) (g : Term × Term) (w : List ℕ) : Bool :=
  g.1.eval m (assign n w) != g.2.eval m (assign n w)

theorem fails_of_refuted {n : ℕ} [NeZero n] {m : Fin n → Fin n → Fin n} {g : Term × Term} {w : List ℕ}
    (h : refuted n m g w = true) : Fails m g := ⟨_, bne_iff_ne.mp h⟩

theorem table18_law : SatisfiesLaw1486 (ofTable 18 table18) := by
  unfold SatisfiesLaw1486
  decide +kernel

theorem table11_law : SatisfiesLaw1486 (ofTable 11 table11) := by
  unfold SatisfiesLaw1486
  decide +kernel

/-! ## Which equations need a source -/

local infixl:70 " ⋆ " => Term.mul

/-- The form `x ⋆ z = (y ⋆ (x ⋆ z)) ⋆ z`. -/
def needsSource : Term × Term → Bool
  | (x ⋆ z, (_ ⋆ p) ⋆ z') => decide (p = x ⋆ z) && decide (z = z')
  | _ => false

def bound (g : Term × Term) : ℕ := if needsSource g then 18 else 11

def mirrored (g : Term × Term) : Term × Term := (g.1.mirror, g.2.mirror)

/-- For each listed equation the claimed bound is attained by the table given for it. -/
def attained (g : Term × Term) (w : List ℕ) : Bool :=
  if needsSource g then refuted 18 (ofTable 18 table18) g w else refuted 11 (ofTable 11 table11) g w

theorem attained1486 : (goals1486.zip witnesses1486).all (fun p => attained p.1.2 p.2) = true := by
  decide +kernel

theorem attained2126 :
    (goals2126.zip witnesses2126).all (fun p => attained (mirrored p.1.2) p.2) = true := by
  decide +kernel

theorem normal1486 : goals1486.all (fun g => g.2.1.nf = g.2.2.nf) = true := by decide +kernel

theorem normal2126 : goals2126.all (fun g => (mirrored g.2).1.nf = (mirrored g.2).2.nf) = true := by
  decide +kernel

theorem numbers :
    goals1486.length = 39 ∧ goals2126.length = 39 ∧
    witnesses1486.length = 39 ∧ witnesses2126.length = 39 ∧
    (goals1486.filter fun g => needsSource g.2).map Prod.fst = [3862, 3877, 3918, 3955, 3993] ∧
    (goals2126.filter fun g => needsSource (mirrored g.2)).map Prod.fst =
      [3456, 3457, 3511, 3512, 3513] := by decide +kernel

theorem source_of_fails {M : Type} {m : M → M → M} (hm : SatisfiesLaw1486 m) {g : Term × Term}
    (hg : needsSource g = true) (h : Fails m g) : ∃ a, ¬ Entered m a := by
  obtain ⟨ρ, h⟩ := h
  unfold needsSource at hg
  split at hg
  · rename_i x z y p z'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨_, source_of_failure hm h⟩
  · cases hg

theorem nonsquare_of_fails {M : Type} {m : M → M → M} (hm : SatisfiesLaw1486 m) {g : Term × Term}
    (hg : g.1.nf = g.2.nf) (h : Fails m g) : ∃ a, a ∉ Squares m := by
  obtain ⟨ρ, h⟩ := h
  by_contra hs
  push Not at hs
  have hc := central_groupoid_of_all_squares hm hs
  exact h (by rw [← Term.eval_nf hc ρ g.1, hg, Term.eval_nf hc])

/-! ## The exact minimum -/

/-- The sizes of finite models of a law in which an equation fails. -/
def sizes (law : ∀ {M : Type}, (M → M → M) → Prop) (g : Term × Term) : Set ℕ :=
  {n | ∃ m : Fin n → Fin n → Fin n, law m ∧ Fails m g}

section

variable (cover : ∀ n ≤ 16, ∀ bs ∈ coverCases n, (coverCnf n bs).Unsat)
  (plain : ∀ n ≤ 10, ∀ k, 0 < k → k < n → (plainCnf n k).Unsat)

include cover plain

theorem bound_le {M : Type} [Fintype M] {m : M → M → M} (hm : SatisfiesLaw1486 m) {g : Term × Term}
    (hg : g.1.nf = g.2.nf) (h : Fails m g) : bound g ≤ Fintype.card M := by
  unfold bound
  split
  · rename_i hs
    obtain ⟨a, ha⟩ := source_of_fails hm hs h
    exact eighteen_le_card cover hm ha
  · obtain ⟨a, ha⟩ := nonsquare_of_fails hm hg h
    exact eleven_le_card cover plain hm ha

theorem isLeast_bound {g : Term × Term} {w : List ℕ} (hg : g.1.nf = g.2.nf) (hw : attained g w = true) :
    IsLeast (sizes SatisfiesLaw1486 g) (bound g) := by
  refine ⟨?_, fun n ⟨m, hm, h⟩ => ?_⟩
  · unfold attained at hw
    unfold bound
    split at hw
    · rename_i hs
      rw [ite_eq_left hs]
      exact ⟨_, table18_law, fails_of_refuted hw⟩
    · rename_i hs
      rw [ite_eq_right hs]
      exact ⟨_, table11_law, fails_of_refuted hw⟩
  · have := bound_le cover plain hm hg h
    rwa [Fintype.card_fin] at this

/-- **Law 1486.** For each of the 39 equations the smallest countermodel has 18 or 11 elements, as given by
`bound`. -/
theorem minimum1486 : ∀ g ∈ goals1486, IsLeast (sizes SatisfiesLaw1486 g.2) (bound g.2) := by
  intro g hg
  obtain ⟨w, hw⟩ : ∃ w, (g, w) ∈ goals1486.zip witnesses1486 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hl : i < witnesses1486.length := by rw [numbers.2.2.1, ← numbers.1]; exact hi
    exact ⟨witnesses1486[i], List.mem_iff_getElem.mpr
      ⟨i, by rw [List.length_zip]; omega, List.getElem_zip⟩⟩
  exact isLeast_bound cover plain (of_decide_eq_true (List.all_eq_true.mp normal1486 g hg))
    (List.all_eq_true.mp attained1486 _ hw)

/-- **Law 2126.** The same for the mirror image. -/
theorem minimum2126 : ∀ g ∈ goals2126,
    IsLeast (sizes SatisfiesLaw2126 g.2) (bound (mirrored g.2)) := by
  intro g hg
  obtain ⟨w, hw⟩ : ∃ w, (g, w) ∈ goals2126.zip witnesses2126 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hl : i < witnesses2126.length := by rw [numbers.2.2.2.1, ← numbers.2.1]; exact hi
    exact ⟨witnesses2126[i], List.mem_iff_getElem.mpr
      ⟨i, by rw [List.length_zip]; omega, List.getElem_zip⟩⟩
  have key := isLeast_bound cover plain
    (of_decide_eq_true (List.all_eq_true.mp normal2126 g hg)) (List.all_eq_true.mp attained2126 _ hw)
  have e : sizes SatisfiesLaw2126 g.2 = sizes SatisfiesLaw1486 (mirrored g.2) := by
    ext n
    constructor
    · rintro ⟨m, hm, ρ, h⟩
      refine ⟨opMul m, (law2126_iff_law1486_op m).mp hm, ρ, ?_⟩
      rwa [mirrored, Term.eval_mirror, Term.eval_mirror]
    · rintro ⟨m, hm, ρ, h⟩
      refine ⟨opMul m, (law2126_iff_law1486_op _).mpr hm, ρ, ?_⟩
      rwa [mirrored, Term.eval_mirror, Term.eval_mirror] at h
  rw [e]
  exact key

end

/-- An accepted proof for every case: what a complete run of the case program shows. -/
def AllRefuted : Prop :=
  (∀ n ≤ 16, ∀ bs ∈ coverCases n, ∃ proof, refutes n (expand 0 bs) bs.length proof = true) ∧
    ∀ n ≤ 10, ∀ k, 0 < k → k < n → ∃ proof, refutes n (List.replicate k 0) 0 proof = true

/-- **All 78 equations.** Given the accepted proofs, the smallest countermodels have 18 elements for the ten
hard equations and 11 for the others. -/
theorem minimum_of_proofs (h : AllRefuted) :
    (∀ g ∈ goals1486, IsLeast (sizes SatisfiesLaw1486 g.2) (bound g.2)) ∧
      ∀ g ∈ goals2126, IsLeast (sizes SatisfiesLaw2126 g.2) (bound (mirrored g.2)) := by
  have cover : ∀ n ≤ 16, ∀ bs ∈ coverCases n, (coverCnf n bs).Unsat := fun n hn bs hb =>
    let ⟨_, hp⟩ := h.1 n hn bs hb
    unsat_of_refutes hp
  have plain : ∀ n ≤ 10, ∀ k, 0 < k → k < n → (plainCnf n k).Unsat := fun n hn k h0 hk =>
    let ⟨_, hp⟩ := h.2 n hn k h0 hk
    unsat_of_refutes hp
  exact ⟨minimum1486 cover plain, minimum2126 cover plain⟩

#print axioms table18_law
#print axioms minimum1486
#print axioms minimum2126
#print axioms minimum_of_proofs

end Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486
