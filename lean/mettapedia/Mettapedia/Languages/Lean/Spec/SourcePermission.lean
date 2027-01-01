module

public import Mettapedia.Languages.Lean.Spec.SourceExpressions
public import Mettapedia.Languages.Lean.Spec.Infer

/-!
# Access to constants mentioned by a source expression

Ordinary, partial and unsafe constants require increasing permissions.
A missing name is beyond all three. Taking the maximum over the names
of a term preserves exactly the answers to all three permission queries.

The question concerns occurrences of constants in the supplied syntax.
A projection label is a name but it does not occupy a constant position.
A binder annotation and even the value of an unused let are still syntax
submitted for checking. Literal expansion has separate requirements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Permission

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

def rank : DefinitionSafety → Nat
  | .safe => 0
  | .partial => 1
  | .unsafe => 2

def requirement (ci : ConstInfo) : Nat :=
  if ci.isUnsafe then 2 else if ci.isPartial then 1 else 0

def lookup (E : Env) (n : Name) : Nat :=
  match E.lookup n with
  | none => 3
  | some ci => requirement ci

theorem required (s : DefinitionSafety) (ci : ConstInfo) :
    requirement ci ≤ rank s ↔ constAllowed s ci := by
  cases s <;> cases u : ci.isUnsafe <;> cases p : ci.isPartial <;>
    simp [requirement, rank, constAllowed, u, p]

theorem greatest (ci : ConstInfo) : constAllowed .unsafe ci :=
  ⟨fun _ => rfl, fun _ h => nomatch h⟩

theorem below (s : DefinitionSafety) : rank s < 3 := by cases s <;> decide

theorem lookup_iff {E : Env} {n : Name} {s : DefinitionSafety} :
    lookup E n ≤ rank s ↔ ∃ ci, E.lookup n = some ci ∧ constAllowed s ci := by
  cases a : E.lookup n with
  | none => simp [lookup, a, Nat.not_le.mpr (below s)]
  | some ci => simp [lookup, a, required]

/-- Every explicit occurrence, including repetitions. -/
def names : Expr → List Name
  | .const n _ => [n]
  | .app f a | .lam f a | .forallE f a => names f ++ names a
  | .letE A v b => names A ++ names v ++ names b
  | .proj _ _ x => names x
  | .lit _ | .bvar _ | .sort _ => []

/-- Direct scan before the source reader erases binder names, levels
and metadata. A bound variable is addressed by its index. -/
def raw (E : Env) : _root_.Lean.Expr → Nat
  | .const n _ => lookup E n
  | .app f a | .lam _ f a _ | .forallE _ f a _ => max (raw E f) (raw E a)
  | .letE _ A v b _ => max (max (raw E A) (raw E v)) (raw E b)
  | .proj _ _ x | .mdata _ x => raw E x
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => 0

def bound (E : Env) : List Name → Nat
  | [] => 0
  | n :: ns => max (lookup E n) (bound E ns)

theorem bound_append (E : Env) (xs ys : List Name) :
    bound E (xs ++ ys) = max (bound E xs) (bound E ys) := by
  induction xs with
  | nil => simp [bound]
  | cons n xs ih => simp [bound, ih, Nat.max_assoc]

theorem bound_iff {E : Env} {xs : List Name} {k : Nat} :
    bound E xs ≤ k ↔ ∀ n ∈ xs, lookup E n ≤ k := by
  induction xs with
  | nil => simp [bound]
  | cons n xs ih => simp [bound, Nat.max_le, ih]

variable {E : Env} {us : List Name} {k : Nat} {e : _root_.Lean.Expr} {t : Expr}

theorem read_bound (h : read us k e = some t) : raw E e = bound E (names t) := by
  induction e generalizing k t <;> simp [read, bind] at h
  case bvar => obtain ⟨_,rfl⟩ := h; rfl
  case sort | const => obtain ⟨_,_,rfl⟩ := h; simp [raw, names, bound]
  case lit => cases h; rfl
  case mdata ih => exact ih h
  case proj ih => obtain ⟨_,a,rfl⟩ := h; simpa only [raw, names] using ih a
  case letE ihA ihv ihb =>
    obtain ⟨_,a,_,v,_,b,rfl⟩ := h
    simp only [raw, names, bound_append, ihA a, ihv v, ihb b]
  all_goals
    rename_i ha hb
    obtain ⟨_,a,_,b,rfl⟩ := h
    simp only [raw, names, bound_append, ha a, hb b]

theorem direct_access (h : read us k e = some t) (s : DefinitionSafety) :
    raw E e ≤ rank s ↔ ∀ n ∈ names t, ∃ ci, E.lookup n = some ci ∧ constAllowed s ci := by
  rw [read_bound h, bound_iff]
  simp only [lookup_iff]

/-- The permission answer depends on the set of occurrences, independently
of the order or number of visits to a shared expression. -/
theorem same_names {xs ys : List Name} (same : ∀ n, n ∈ xs ↔ n ∈ ys) :
    bound E xs = bound E ys := by
  apply Nat.le_antisymm <;> rw [bound_iff]
  · exact fun n hn => bound_iff.mp (Nat.le_refl _) n ((same n).mp hn)
  · exact fun n hn => bound_iff.mp (Nat.le_refl _) n ((same n).mpr hn)

end Mettapedia.Languages.Lean.Spec.Source.Permission
