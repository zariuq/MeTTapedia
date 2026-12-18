module

public import Mettapedia.Machines.Specialization.ScopedCandidateChoice
public import Mettapedia.OSLF.Syntax.ScopedBindingSortedSignature

/-! # Refining an open posting by rigid paths

An earlier conjunct has supplied a partial substitution. Read a constructor
at any path exposed by that substitution, including inside binders. A
variable on either side keeps the row. The scanner can choose a different
finite set of paths per occurrence, or stop inspecting a row at any budget.
The full matcher still owns every alias and contextual constraint.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Machines.Specialization.ScopedRigidPaths

open Mettapedia.OSLF.Binding
open ScopedEncoding (argumentsAt)
open Mettapedia.Util.StableCandidatePostings
open ScopedCandidateChoice (Coordinate)

variable {S : Signature} {Γ Δ Θ : Ctx S} {s : S.Srt} {n m : Nat} {α β : Type}

theorem argument_bind (σ : Sub S Γ Δ) :
    ∀ {ds : List (MetaArity S)} (xs : Args S ds Γ) (i : Fin ds.length),
    argumentsAt (bindArgs σ xs) i =
      bind (liftSub σ (ds.get i).1) (argumentsAt xs i)
  | _, .nil, i => Fin.elim0 i
  | _, .cons _ xs, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact argument_bind σ xs i

variable (tag : ∀ s, S.Op s → Fin n)

/-- An unavailable position makes no negative claim. -/
def key : List Nat → {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Option (Fin n)
  | _, _, _, .var _ => none
  | [], _, _, .op op _ => some (tag _ op)
  | i :: is, _, _, .op op xs =>
    if h : i < (S.arity op).length then key is (argumentsAt xs ⟨i,h⟩) else none

theorem rigid_bind (path : List Nat) (σ : Sub S Γ Δ) (term : Term S Γ s)
    (k : Fin n) (known : key tag path term = some k) :
    key tag path (bind σ term) = some k := by
  induction path generalizing Γ Δ s with
  | nil =>
    cases term with
    | var => cases known
    | op => exact known
  | cons i is ih =>
    cases term with
    | var => cases known
    | op op xs =>
      change key tag (i :: is) (.op op (bindArgs σ xs)) = some k
      by_cases good : i < (S.arity op).length
      · simp only [key, good, ↓reduceDIte, argument_bind] at known ⊢
        exact ih _ _ known
      · simp [key, good] at known

theorem common_path (path : List Nat) (x : Term S Γ s) (y : Term S Δ s)
    (left : Sub S Γ Θ) (right : Sub S Δ Θ) (same : bind left x = bind right y) :
    keep (key tag path x) (key tag path y) = true := by
  cases a : key tag path x with
  | none => rfl
  | some i =>
    cases b : key tag path y with
    | none => rfl
    | some j =>
      have h := rigid_bind tag path left x i a
      rw [same, rigid_bind tag path right y j b] at h
      cases h
      simp [keep]

variable (c : Coordinate α S m)
    (inspect : α → List (List Nat))

/-- The empty inspection schedule retains the original posting. -/
def compatible (x : α) : Bool :=
  (inspect x).all fun p =>
    keep (key tag p (c.row x)) (key tag p (bind c.known c.pattern))

theorem available_kept {x : α} (yes : c.available x) :
    compatible tag c inspect x = true := by
  obtain ⟨Θ, left, later, same⟩ := yes
  rw [← bind_comp c.known later] at same
  apply List.all_eq_true.mpr
  exact fun p _ => common_path tag p _ _ left later same

/-- Only the inspected rows change. Ordered answers, repeated occurrences
and a decline at any retained row are preserved. In particular the schedule
can inspect just the unkeyed entries of a large mixed posting. -/
theorem refine_exact (rank : α → Nat) (rows : List α)
    (ordered : rows.Pairwise (fun a b => rank a < rank b)) (one : α → Option (List β))
    (miss : ∀ a ∈ rows, ¬ c.available a → one a = some []) :
    (((c.candidates rank rows).filter (compatible tag c inspect)).mapM one).map
      List.flatten = (rows.mapM one).map List.flatten := by
  refine Eq.trans (traverse_exact one _ _ ?_) (c.traversal rank rows ordered one miss)
  intro x mem bad
  unfold Coordinate.candidates at mem
  rw [probe_exact _ _ _ ordered] at mem
  apply miss x (List.mem_filter.mp mem).1
  intro yes
  exact Bool.false_ne_true (bad.symm.trans (available_kept tag c inspect yes))

namespace Controls

inductive Op where
  | red | blue | pair | abs

def syntaxS : Signature where
  Srt := Bool
  Op _ := Op
  arity op := match op with
    | .red | .blue => []
    | .pair => [([],false), ([],false)]
    | .abs => [([false],false)]

def symbol : ∀ s, syntaxS.Op s → Fin 4
  | _, .red => 0
  | _, .blue => 1
  | _, .pair => 2
  | _, .abs => 3

def colors : Term syntaxS [] false :=
  .op .pair (.cons (.op .red .nil) (.cons (.op .blue .nil) .nil))

def repeated : Term syntaxS [false] false :=
  .op .pair (.cons (.var .zero) (.cons (.var .zero) .nil))

/-- The two unknown fields pass the rigid probe. They still cannot
be filled with two different colors by the same variable. -/
theorem alias_control :
    keep (key symbol [0] repeated) (key symbol [0] colors) = true ∧
    keep (key symbol [1] repeated) (key symbol [1] colors) = true ∧
    ¬ ∃ (Δ : Ctx syntaxS) (ρ : Sub syntaxS [false] Δ) (τ : Sub syntaxS [] Δ),
      bind ρ repeated = bind τ colors := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨Δ, ρ, τ, same⟩
  have a := congrArg (key symbol [0]) same
  have b := congrArg (key symbol [1]) same
  change key symbol [] (ρ false .zero) = some 0 at a
  change key symbol [] (ρ false .zero) = some 1 at b
  exact (by decide : (0 : Fin 4) ≠ 1) (Option.some.inj (a.symm.trans b))

/-- The outer substitution exposes a constructor without touching
the formal bound inside the selected argument. -/
theorem binder_control :
    let t : Term syntaxS [false] false :=
      .op .abs (.cons (.op .pair (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))) .nil)
    let σ : Sub syntaxS [false] [] := fun _ _ => .op .red .nil
    key symbol [0,0] (bind σ t) = none ∧ key symbol [0,1] t = none ∧
    key symbol [0,1] (bind σ t) = some 0 ∧
    keep (key symbol [0,1] (bind σ t)) (key symbol [1] colors) = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Controls

end Mettapedia.Machines.Specialization.ScopedRigidPaths
