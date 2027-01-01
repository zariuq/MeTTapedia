module

public import Mettapedia.Languages.Lean.Spec.Versions.DependentSpine
public import Mettapedia.Machines.ProbeRebuild

/-!
# Looking up applications modulo proof arguments

Both rows describe arguments of a dependent call in a single theory
and context. The mask can ignore an argument only after checking the
two inhabitants at convertible propositions. Kept arguments must agree
in the projected key. Positions are counted along the application,
including across conversions of the intermediate function type.

Rebuilding the index requires the same projection at insertion and
lookup. Membership suffices for soundness even when equivalent calls
have several representatives. A unique representative additionally
gives stable addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.ProofArguments

open _root_.Lean (DefinitionSafety)
open Mettapedia.Machines.ValueRewind.Probing

def key (omitAt : Nat → Bool) : Nat → List Expr → List (Option Expr)
  | _, [] => []
  | i, a :: xs => (if omitAt i then none else some a) :: key omitAt (i + 1) xs

variable {m q : Nat → Bool} {i : Nat} {xs ys : List Expr} {A B f g x y T : Expr}
  {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}

theorem cons :
    key m i (x :: xs) = key m i (y :: ys) ↔
      (m i = true ∨ x = y) ∧ key m (i+1) xs = key m (i+1) ys := by
  cases h : m i <;> simp [key,h]

theorem length (m : Nat → Bool) (i : Nat) (xs : List Expr) :
    (key m i xs).length = xs.length := by
  induction xs generalizing i <;> simp [key, *]

/-- Ordering masks by inclusion is exactly ordering the equivalences
they induce on all argument rows, including one-element suffixes. -/
theorem coarser_iff :
    (∀ i, m i = true → q i = true) ↔
    ∀ i xs ys, key m i xs = key m i ys → key q i xs = key q i ys := by
  constructor
  · intro step i xs ys
    induction xs generalizing i ys with
    | nil => cases ys <;> simp [key]
    | cons x xs ih =>
      cases ys with
      | nil => simp [key]
      | cons y ys =>
        rw [cons,cons]
        exact fun h => ⟨h.1.imp_left (step i),ih _ _ h.2⟩
  · intro preserve i erased
    have same := preserve i [.bvar 0] [.bvar 1] (by simp [key,erased])
    exact (cons.mp same).1.resolve_right (by simp)

/-- Typing duties for a hit. A retained coordinate is supplied by the
left row itself once keys agree. An ignored coordinate has to be
justified independently, even when the proof term will never be read. -/
inductive Duties (R : Expr → Expr → Expr → Prop) (m : Nat → Bool) :
    Nat → Expr → List Expr → List Expr → Expr → Prop where
  | done {i : Nat} {T : Expr} : Duties R m i T [] [] T
  | arg {i : Nat} {x y : Expr} {xs ys : List Expr} {A B T : Expr} :
      R x x A →
      (m i = true → ∃ Q, R A Q (.sort .zero) ∧ R y y Q) →
      Duties R m (i+1) (B.inst x) xs ys T →
      Duties R m i (.forallE A B) (x :: xs) (y :: ys) T
  | convert {i : Nat} {xs ys : List Expr} {A B T : Expr} {u : Lean4Lean.VLevel} :
      R A B (.sort u) → Duties R m i B xs ys T → Duties R m i A xs ys T

local notation "J" => Derives t U s Γ

theorem Duties.spine (ok : Duties J m i A xs ys T)
    (same : key m i xs = key m i ys) : ApplicationSpine J A xs ys T := by
  induction ok with
  | done => exact .nil
  | convert change _ ih => exact .convert change (ih same)
  | arg left right _ ih =>
    obtain ⟨agree,rest⟩ := cons.mp same
    refine .arg ?_ (ih rest)
    rcases agree with skip | rfl
    · obtain ⟨Q,eq,typed⟩ := right skip
      exact .proofIrrel (eq.trans eq.symm) left (.defeqDF eq.symm typed)
    · exact left

theorem equivalent (fn : J f g A) (ok : Duties J m i A xs ys T)
    (same : key m i xs = key m i ys) : J (f.appN xs) (g.appN ys) T :=
  fn.spine (ok.spine same)

abbrev Keys := List (Option Expr)

def entries (m : Nat → Bool) (i : Nat) (rows : List (List Expr)) :=
  rows.map fun args => (key m i args,args)

section Table

variable {Slot : Type} [DecidableEq Slot] [DecidableEq Keys]
  {walk : Keys → List Slot} {rows : List (List Expr)} {index : Table Slot Keys (List Expr)}

/-- This covers arbitrary insertion order and all collisions, including
a single common probe order for every key. -/
theorem hit (built : Built walk (entries m i rows) index)
    (selected : lookup index (key m i xs) (walk (key m i xs)) = some ys)
    (fn : J f g A) (ok : Duties J m i A xs ys T) :
    ys ∈ rows ∧ J (f.appN xs) (g.appN ys) T := by
  obtain ⟨zs,mem,eq⟩ := List.mem_map.mp (built.sound selected)
  obtain ⟨same,rfl⟩ := Prod.mk.inj eq
  exact ⟨mem,equivalent fn ok same.symm⟩

/-- If the call was present before rehashing, some representative
is found. Rechecking an ignored proof at lookup is unnecessary. -/
theorem after_growth (built : Built walk (entries m i rows) index)
    (present : ys ∈ rows) (same : key m i xs = key m i ys) :
    ∃ zs ∈ rows, lookup index (key m i xs) (walk (key m i xs)) = some zs ∧
      key m i xs = key m i zs := by
  have item : (key m i xs,ys) ∈ entries m i rows :=
    List.mem_map.mpr ⟨ys,present,Prod.ext same.symm rfl⟩
  obtain ⟨zs,selected⟩ := built.found item
  obtain ⟨ws,mem,eq⟩ := List.mem_map.mp (built.sound selected)
  obtain ⟨agree,rfl⟩ := Prod.mk.inj eq
  exact ⟨_,mem,selected,agree.symm⟩

end Table

end Mettapedia.Languages.Lean.Spec.Revision.ProofArguments
