module

public import Mettapedia.Machines.GuardWindows
public import Mettapedia.Machines.IntegerGuardPartition

/-!
# Finite guards over typed atoms

Only values whose equality class has a complete discriminator are
grouped. Other terms stay on the original relation. This relation need
not be reflexive. Disjunction here refers to rejection by a pure test,
not to the number or order of successes of a rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardBitmap

abbrev Scalar := {x : Int // Immediate x}

inductive Key (Tag : Type) where
  | number (wrapper : Option Tag) (scalar : Scalar)
  | nullary (tag : Tag)
  deriving DecidableEq

variable {V Tag : Type} [DecidableEq Tag]

def lane (w : Option Tag) : Key Tag → Option Scalar
  | .number actual x => if w = actual then some x else none
  | _ => none

def constant : Key Tag → Option Tag
  | .nullary t => some t
  | _ => none

structure Index (Tag : Type) where
  numbers : Option Tag → Table
  tags : Finset Tag

def contents (keys : List (Key Tag)) (w : Option Tag) : Finset Int :=
  ((keys.filterMap (lane w)).map Subtype.val).toFinset

theorem member (keys : List (Key Tag)) (w : Option Tag) (x : Int) :
    x ∈ contents keys w ↔ ∃ s : Scalar, s.val = x ∧ Key.number w s ∈ keys := by
  simp only [contents,List.mem_toFinset,List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨s,⟨k,used,eq⟩,rfl⟩
    cases k with
    | nullary => contradiction
    | number t z =>
      simp only [lane,ite_eq_iff,Option.some.injEq,reduceCtorEq,and_false,or_false] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_,rfl,used⟩
  · rintro ⟨s,rfl,yes⟩
    exact ⟨s,⟨_,yes,by simp [lane]⟩,rfl⟩

def index (keys : List (Key Tag)) : Index Tag where
  numbers w := compile 256 (by decide) (contents keys w)
  tags := (keys.filterMap constant).toFinset

def Index.hit (idx : Index Tag) : Option (Key Tag) → Bool
  | none => false
  | some (.number w x) => contains (idx.numbers w) x.val
  | some (.nullary t) => decide (t ∈ idx.tags)

theorem index_exact (keys : List (Key Tag)) (k : Key Tag) :
    (index keys).hit (some k) ↔ k ∈ keys := by
  cases k with
  | number w x =>
    have range : ∀ i ∈ contents keys w, Immediate i := by
      intro i used
      obtain ⟨v,rfl,_⟩ := (member ..).mp used
      exact v.property
    simp only [Index.hit,index,exact_table (span := 256) (by decide) (by decide) range x.property,member]
    constructor
    · rintro ⟨s,eq,found⟩
      exact (Subtype.ext eq : s = x) ▸ found
    · exact fun used => ⟨x,rfl,used⟩
  | nullary t =>
    simp only [Index.hit,index,decide_eq_true_eq,List.mem_toFinset,List.mem_filterMap]
    constructor
    · rintro ⟨k,used,eq⟩
      cases k <;> simp only [constant,Option.some.injEq,reduceCtorEq] at eq
      subst eq
      exact used
    · exact fun used => ⟨_,used,rfl⟩

structure Group (V Tag : Type) where
  rigid : Index Tag
  residual : List V

variable (view : V → Option (Key Tag)) (equal : V → V → Bool)

/-- An operation can be opaque as a test subject. A proposed constant
is eligible only when its whole equality class is visible. -/
def Recognizes : Prop :=
  ∀ x y k, view y = some k → (equal x y = true ↔ view x = some k)

def group (tests : List V) : Group V Tag :=
  ⟨index (tests.filterMap view),tests.filter (fun v => (view v).isNone)⟩

def rejects (g : Group V Tag) (x : V) :=
  g.rigid.hit (view x) || g.residual.any (equal x)

theorem disjunction (xs : List V) (x : V) :
    rejects view equal (group view xs) x ↔
      (∃ y ∈ xs, ∃ k, view y = some k ∧ view x = some k) ∨
      ∃ y ∈ xs, view y = none ∧ equal x y = true := by
  simp only [rejects,group,Bool.or_eq_true,List.any_eq_true,List.mem_filter,
    Option.isNone_iff_eq_none]
  cases hx : view x with
  | none => simp [Index.hit,and_assoc]
  | some k =>
    rw [index_exact,List.mem_filterMap]
    simp [and_assoc]

theorem exact_group (ok : Recognizes view equal) (xs : List V) (x : V) :
    rejects view equal (group view xs) x = xs.any (equal x) := by
  rw [Bool.eq_iff_iff,disjunction,List.any_eq_true]
  constructor
  · rintro (⟨y,h,k,e,yes⟩|⟨y,h,_,yes⟩)
    · exact ⟨y,h,(ok x y k e).mpr yes⟩
    · exact ⟨y,h,yes⟩
  · rintro ⟨y,h,yes⟩
    cases e : view y with
    | none => exact Or.inr ⟨y,h,e,yes⟩
    | some k => exact Or.inl ⟨y,h,k,e,(ok x y k e).mp yes⟩

/-- Singletons give the converse, so the criterion is sharp even if
the actual grouping policy waits for two or more identical keys. -/
theorem admissible :
    (∀ xs : List V, ∀ x, rejects view equal (group view xs) x = xs.any (equal x)) ↔
      Recognizes view equal := by
  refine ⟨?_,fun h => exact_group view equal h⟩
  intro all x y k eq
  have one := (disjunction view equal [y] x)
  rw [all] at one
  simpa [eq] using one

/-- Branch bodies can make any number of changes, return duplicate
answers, or make no progress. The test itself is total and pure. -/
theorem branch {W A : Type} (ok : Recognizes view equal) (xs : List V)
    (x : V) (world : W) (k : W → List (A × W)) :
    (IntegerGuardPartition.guard (!(rejects view equal (group view xs) x)) world).flatMap k =
      (IntegerGuardPartition.guard (!(xs.any (equal x))) world).flatMap k := by
  rw [exact_group _ _ ok]

end Mettapedia.Machines.GuardBitmap
