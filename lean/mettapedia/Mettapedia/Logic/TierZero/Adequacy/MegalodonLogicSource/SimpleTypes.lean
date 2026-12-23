module

public import Mettapedia.Languages.Megalodon.MathdataTypeFormation
public import Mettapedia.Logic.HOL.Syntax.Type

/-!
# Megalodon's types at simple types

Megalodon has type variables and types that quantify over them. The page has simple types only. So a type of the
kernel is read at simple types for its type variables, and a quantified type also at a type argument for each
quantifier. `TypeAt σ S τ a` says that `τ` is then the simple type `a`. The reading is unique (`TypeAt.unique`),
and every plain type has one (`TypeAt.exists_of_plain`). It goes along with shifts, with the removal of an unused
type variable, and with putting a type for a variable, in both directions (`TypeAt.instantiate`,
`TypeAt.of_instantiate`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon.MathdataKernel
open Mettapedia.Logic.HOL (Ty)
open scoped Mettapedia.Logic.HOL

/-- The simple types over `d` type variables and Megalodon's base types. -/
abbrev Simple (d : Nat) := Ty (Fin d ⊕ Nat)

variable {d : Nat}

/-- The kernel's type for a simple type. -/
def reify : Simple d → Tp
  | .prop => .prop
  | .base (.inl i) => .var i
  | .base (.inr n) => .base n
  | .arr a b => .arr (reify a) (reify b)

/-- The type variables themselves, as the types put for them. -/
def generic (d : Nat) : List (Simple d) := List.ofFn fun i => .base (.inl i)

/-! ## What a term is applied to -/

/-- The arguments of a term, the first one in front: simple types, and `none` for each argument that is a term.
Term arguments behind the last type argument are left out. -/
abbrev Stack (d : Nat) := List (Option (Simple d))

/-- One more argument that is a term, in front of the others. -/
def push : Stack d → Stack d
  | [] => []
  | x :: S => none :: x :: S

theorem push_injective {S S' : Stack d} (h : push S = push S') : S = S' := by
  cases S <;> cases S' <;> simp_all [push]

theorem push_eq_nil {S : Stack d} (h : push S = []) : S = [] := push_injective h

theorem push_ne_some {S S' : Stack d} {a : Simple d} (h : push S = some a :: S') : False := by
  cases S <;> simp [push] at h

theorem push_eq_types {S : Stack d} {ts : List (Simple d)} (h : push S = ts.map some) : S = [] := by
  cases S with
  | nil => rfl
  | cons x S => cases ts <;> simp [push] at h

/-! ## Types -/

/-- `TypeAt σ S τ a`: with the simple types `σ` for its type variables and the type arguments of `S`, the type `τ` is
the simple type `a`. An argument of `S` that is a term passes the domain of a function type, which `a` keeps. -/
inductive TypeAt : List (Simple d) → Stack d → Tp → Simple d → Prop
  | var {σ : List (Simple d)} {i : Nat} {a : Simple d} : σ[i]? = some a → TypeAt σ [] (.var i) a
  | prop {σ : List (Simple d)} : TypeAt σ [] .prop .prop
  | base {σ : List (Simple d)} {n : Nat} : TypeAt σ [] (.base n) (.base (.inr n))
  | arr {σ : List (Simple d)} {S : Stack d} {x y : Tp} {a b : Simple d} :
      TypeAt σ [] x a → TypeAt σ S y b → TypeAt σ (push S) (.arr x y) (a ⇒ b)
  | all {σ : List (Simple d)} {S : Stack d} {y : Tp} {a b : Simple d} :
      TypeAt (a :: σ) S y b → TypeAt σ (some a :: S) (.all y) b

namespace TypeAt

variable {σ σ' : List (Simple d)} {S S' : Stack d} {τ x y : Tp} {a b c : Simple d}

theorem var_inv {i : Nat} (h : TypeAt σ S (.var i) a) : S = [] ∧ σ[i]? = some a := by
  cases h with
  | var found => exact ⟨rfl, found⟩

theorem prop_inv (h : TypeAt σ S .prop a) : S = [] ∧ a = .prop := by
  cases h; exact ⟨rfl, rfl⟩

theorem base_inv {n : Nat} (h : TypeAt σ S (.base n) a) : S = [] ∧ a = .base (.inr n) := by
  cases h; exact ⟨rfl, rfl⟩

theorem arr_inv (h : TypeAt σ S (.arr x y) c) :
    ∃ S' a b, S = push S' ∧ c = (a ⇒ b) ∧ TypeAt σ [] x a ∧ TypeAt σ S' y b := by
  cases h with
  | arr hx hy => exact ⟨_, _, _, rfl, rfl, hx, hy⟩

theorem all_inv (h : TypeAt σ S (.all y) b) : ∃ a S', S = some a :: S' ∧ TypeAt (a :: σ) S' y b := by
  cases h with
  | all h => exact ⟨_, _, rfl, h⟩

theorem unique (one : TypeAt σ S τ a) (two : TypeAt σ S τ b) : a = b := by
  induction one generalizing b with
  | var found => exact Option.some.inj (found.symm.trans two.var_inv.2)
  | prop => exact two.prop_inv.2.symm
  | base => exact two.base_inv.2.symm
  | arr _ _ ihx ihy =>
      obtain ⟨S', a', b', e, rfl, hx, hy⟩ := two.arr_inv
      obtain rfl := push_injective e
      rw [ihx hx, ihy hy]
  | all _ ih =>
      obtain ⟨_, _, e, h⟩ := two.all_inv
      cases e
      exact ih h

/-- A type that is read without type arguments takes none. -/
theorem no_arguments (one : TypeAt σ S τ a) (none : S = []) (two : TypeAt σ' S' τ b) : S' = [] := by
  induction one generalizing S' b with
  | var => exact two.var_inv.1
  | prop => exact two.prop_inv.1
  | base => exact two.base_inv.1
  | arr _ _ _ ihy =>
      obtain ⟨S'', _, _, rfl, -, -, hy⟩ := two.arr_inv
      rw [ihy (push_eq_nil none) hy]; rfl
  | all => cases none

theorem plain (one : TypeAt σ S τ a) (none : S = []) : τ.plainWellFormed σ.length = true := by
  induction one with
  | var found => simp [Tp.plainWellFormed, (List.getElem?_eq_some_iff.mp found).1]
  | prop | base => rfl
  | arr _ _ ihx ihy => simp [Tp.plainWellFormed, ihx rfl, ihy (push_eq_nil none)]
  | all => cases none

/-- A plain type of the scope has a reading at any types for the variables. -/
theorem exists_of_plain : ∀ {τ : Tp}, τ.plainWellFormed σ.length = true → ∃ a, TypeAt σ [] τ a
  | .var i, h => ⟨_, .var (List.getElem?_eq_getElem (by simpa [Tp.plainWellFormed] using h))⟩
  | .prop, _ => ⟨_, .prop⟩
  | .base _, _ => ⟨_, .base⟩
  | .arr x y, h => by
      simp only [Tp.plainWellFormed, Bool.and_eq_true] at h
      obtain ⟨a, ha⟩ := exists_of_plain h.1
      obtain ⟨b, hb⟩ := exists_of_plain h.2
      exact ⟨_, .arr (S := []) ha hb⟩
  | .all _, h => by cases h

/-- More types for variables that do not occur. -/
theorem extend (one : TypeAt σ S τ a) (more : List (Simple d)) : TypeAt (σ ++ more) S τ a := by
  induction one with
  | var found => exact .var (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found)
  | prop => exact .prop
  | base => exact .base
  | arr _ _ ihx ihy => exact .arr ihx ihy
  | all _ ih => exact .all ih

end TypeAt

/-! ### Shifts -/

/-- `σ'` is `σ` with `k` more types at the place `c`. -/
def Inserts (c k : Nat) (σ σ' : List (Simple d)) : Prop :=
  ∀ i a, σ[i]? = some a → σ'[if i < c then i else i + k]? = some a

theorem Inserts.under {c k : Nat} {σ σ' : List (Simple d)} (h : Inserts c k σ σ') (a : Simple d) :
    Inserts (c + 1) k (a :: σ) (a :: σ') := by
  intro i b found
  cases i with
  | zero => simpa using found
  | succ i =>
      have moved := h i b (by simpa using found)
      by_cases lt : i < c
      · simpa [lt] using moved
      · simpa [lt, Nat.succ_add] using moved

theorem inserts_head (σ : List (Simple d)) (a : Simple d) : Inserts 0 1 σ (a :: σ) := fun i b found => by
  simpa using found

theorem TypeAt.shift {σ σ' : List (Simple d)} {S : Stack d} {τ : Tp} {a : Simple d} (one : TypeAt σ S τ a)
    {c k : Nat} (inserts : Inserts c k σ σ') : TypeAt σ' S (Tp.shift c k τ) a := by
  induction one generalizing c σ' with
  | var found =>
      have moved := inserts _ _ found
      simp only [Tp.shift]
      split <;> rename_i lt <;> simp only [lt, ite_true, ite_false] at moved <;> exact .var moved
  | prop => exact .prop
  | base => exact .base
  | arr _ _ ihx ihy => exact .arr (ihx inserts) (ihy inserts)
  | all _ ih => exact .all (ih (inserts.under _))

/-- `σ` is `σ'` without the type at the place `c`. -/
def Drops (c : Nat) (σ' σ : List (Simple d)) : Prop :=
  ∀ i a, i ≠ c → σ'[i]? = some a → σ[if i < c then i else i - 1]? = some a

theorem Drops.under {c : Nat} {σ' σ : List (Simple d)} (h : Drops c σ' σ) (a : Simple d) :
    Drops (c + 1) (a :: σ') (a :: σ) := by
  intro i b other found
  cases i with
  | zero => simpa using found
  | succ i =>
      have moved := h i b (fun e => other (congrArg (· + 1) e)) (by simpa using found)
      by_cases lt : i < c
      · simpa [lt] using moved
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simpa [lt] using moved

theorem drops_head (σ : List (Simple d)) (a : Simple d) : Drops 0 (a :: σ) σ := by
  intro i b other found
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simpa using found

theorem TypeAt.drop {σ σ' : List (Simple d)} {S : Stack d} {τ τ' : Tp} {a : Simple d} (one : TypeAt σ' S τ a)
    {c : Nat} (drops : Drops c σ' σ) (e : Tp.dropAt? c τ = some τ') : TypeAt σ S τ' a := by
  induction one generalizing c σ τ' with
  | @var _ i _ found =>
      simp only [Tp.dropAt?] at e
      by_cases lt : i < c
      · simp only [lt, ite_true, Option.some.injEq] at e
        subst e
        exact .var (by simpa [lt] using drops _ _ (by omega) found)
      · by_cases same : i = c
        · simp [same] at e
        · simp only [lt, same, ite_false, Option.some.injEq] at e
          subst e
          exact .var (by simpa [lt] using drops _ _ same found)
  | prop => cases e; exact .prop
  | base => cases e; exact .base
  | arr _ _ ihx ihy =>
      simp [Tp.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, ex, _, ey, rfl⟩ := e
      exact .arr (ihx drops ex) (ihy drops ey)
  | all _ ih =>
      simp [Tp.dropAt?, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .all (ih (drops.under _) e)

/-! ### A type for a variable -/

/-- The types `σ'` for the variables of a type before `r` is put for the variable `n`, when afterwards they are `σ`. -/
def Puts (n : Nat) (r : Tp) (σ' σ : List (Simple d)) : Prop :=
  ∀ i a, σ'[i]? = some a → TypeAt σ [] (Tp.instantiateAt n r (.var i)) a

private theorem shift_twice (a : Tp) (c k m : Nat) : Tp.shift c m (Tp.shift c k a) = Tp.shift c (k + m) a := by
  induction a generalizing c with
  | var i =>
      by_cases below : i < c
      · simp [Tp.shift, below]
      · simp [Tp.shift, below, show ¬ i + k < c by omega, Nat.add_assoc]
  | prop | base => rfl
  | arr _ _ one two => simp only [Tp.shift, one, two]
  | all _ ih => simp only [Tp.shift, ih]

private theorem instantiateAt_var_succ (n i : Nat) (r : Tp) :
    Tp.instantiateAt (n + 1) r (.var (i + 1)) = Tp.shift 0 1 (Tp.instantiateAt n r (.var i)) := by
  rcases Nat.lt_trichotomy i n with below | rfl | above
  · simp [Tp.instantiateAt, Tp.shift, below]
  · simp [Tp.instantiateAt, shift_twice]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [Tp.instantiateAt, Tp.shift, show ¬ j + 1 < n by omega, show ¬ j + 1 = n by omega]

theorem Puts.under {n : Nat} {r : Tp} {σ' σ : List (Simple d)} (h : Puts n r σ' σ) (a : Simple d) :
    Puts (n + 1) r (a :: σ') (a :: σ) := by
  intro i b found
  cases i with
  | zero =>
      obtain rfl : a = b := by simpa using found
      simpa [Tp.instantiateAt] using TypeAt.var (σ := a :: σ) (i := 0) rfl
  | succ i =>
      rw [instantiateAt_var_succ]
      exact (h i b (by simpa using found)).shift (inserts_head σ a)

theorem puts_head {σ : List (Simple d)} {r : Tp} {a : Simple d} (h : TypeAt σ [] r a) : Puts 0 r (a :: σ) σ := by
  intro i b found
  cases i with
  | zero =>
      obtain rfl : a = b := by simpa using found
      simpa [Tp.instantiateAt, Tp.shift_zero] using h
  | succ i => simpa [Tp.instantiateAt] using TypeAt.var (σ := σ) (by simpa using found)

theorem TypeAt.instantiate {σ σ' : List (Simple d)} {S : Stack d} {τ : Tp} {a : Simple d} (one : TypeAt σ' S τ a)
    {n : Nat} {r : Tp} (puts : Puts n r σ' σ) : TypeAt σ S (Tp.instantiateAt n r τ) a := by
  induction one generalizing n σ with
  | var found => exact puts _ _ found
  | prop => exact .prop
  | base => exact .base
  | arr _ _ ihx ihy => exact .arr (ihx puts) (ihy puts)
  | all _ ih => exact .all (ih (puts.under _))

/-- The types that the kernel infers: a plain type, or a function type or a quantified type that ends in one. -/
def Scheme : Nat → Tp → Prop
  | n, .var i => i < n
  | _, .prop | _, .base _ => True
  | n, .arr x y => x.plainWellFormed n = true ∧ Scheme n y
  | n, .all y => Scheme (n + 1) y

theorem Scheme.of_plain {n : Nat} : ∀ {τ : Tp}, τ.plainWellFormed n = true → Scheme n τ
  | .var i, h => show i < _ by simpa [Tp.plainWellFormed] using h
  | .prop, _ | .base _, _ => trivial
  | .arr _ _, h => by
      simp only [Tp.plainWellFormed, Bool.and_eq_true] at h
      exact ⟨h.1, .of_plain h.2⟩
  | .all _, h => by cases h

theorem Scheme.of_poly {τ : Tp} {m n : Nat} (h : τ.polyWellFormed m = true) (le : m ≤ n) : Scheme n τ := by
  induction τ generalizing m n with
  | all y ih => exact ih (m := m + 1) h (Nat.succ_le_succ le)
  | var | prop | base | arr => exact .of_plain (Tp.plainWellFormed_mono h le)

/-- Where a type was put for a variable, the reading comes from one before. -/
theorem TypeAt.of_instantiate {τ : Tp} {σ σ' : List (Simple d)} {S : Stack d} {a : Simple d} {n : Nat} {r : Tp}
    (puts : Puts n r σ' σ) (scheme : Scheme σ'.length τ) (one : TypeAt σ S (Tp.instantiateAt n r τ) a) :
    TypeAt σ' S τ a := by
  induction τ generalizing n σ σ' S a with
  | var i =>
      have found := List.getElem?_eq_getElem (l := σ') scheme
      have before := puts _ _ found
      obtain rfl := before.no_arguments rfl one
      obtain rfl := before.unique one
      exact .var found
  | prop =>
      obtain ⟨rfl, rfl⟩ := one.prop_inv
      exact .prop
  | base =>
      obtain ⟨rfl, rfl⟩ := one.base_inv
      exact .base
  | arr x y ihx ihy =>
      obtain ⟨S', b, c, rfl, rfl, hx, hy⟩ := one.arr_inv
      exact .arr (ihx puts (.of_plain scheme.1) hx) (ihy puts scheme.2 hy)
  | all y ih =>
      obtain ⟨_, _, rfl, h⟩ := one.all_inv
      exact .all (ih (puts.under _) scheme h)

theorem Scheme.instantiate {τ r : Tp} {n k : Nat} (scheme : Scheme (n + 1) τ) (plain : r.plainWellFormed (n - k) = true)
    (le : k ≤ n) : Scheme n (Tp.instantiateAt k r τ) := by
  induction τ generalizing n k with
  | var => exact .of_plain (Tp.plainWellFormed_instantiateAt (decide_eq_true scheme) plain le)
  | prop | base => trivial
  | arr x y _ ihy => exact ⟨Tp.plainWellFormed_instantiateAt scheme.1 plain le, ihy scheme.2 plain le⟩
  | all y ih => exact ih (n := n + 1) (k := k + 1) scheme (by rwa [Nat.add_sub_add_right]) (Nat.succ_le_succ le)

/-! ## Simple types as types of the kernel -/

theorem generic_get (i : Fin d) : (generic d)[i.val]? = some (.base (.inl i)) := by
  simp [generic]

@[simp] theorem generic_length : (generic d).length = d := by simp [generic]

theorem reify_at : (a : Simple d) → TypeAt (generic d) [] (reify a) a
  | .prop => .prop
  | .base (.inl i) => .var (generic_get i)
  | .base (.inr _) => .base
  | .arr a b => .arr (S := []) (reify_at a) (reify_at b)

/-- With the type variables themselves for the type variables, the type is that of its reading. -/
theorem TypeAt.eq_reify {S : Stack d} {τ : Tp} {a : Simple d} (one : TypeAt (generic d) S τ a) (none : S = []) :
    τ = reify a := by
  induction τ generalizing S a with
  | var i =>
      obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp one.var_inv.2
      subst same
      simp [generic, reify]
  | prop => rw [one.prop_inv.2]; rfl
  | base => rw [one.base_inv.2]; rfl
  | arr x y ihx ihy =>
      obtain ⟨S', b, c, rfl, rfl, hx, hy⟩ := one.arr_inv
      rw [reify, ← ihx hx rfl, ← ihy hy (push_eq_nil none)]
  | all =>
      obtain ⟨_, _, rfl, -⟩ := one.all_inv
      cases none

theorem reify_plain (a : Simple d) : (reify a).plainWellFormed d = true := by
  simpa using (reify_at a).plain rfl

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
