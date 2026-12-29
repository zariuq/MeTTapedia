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

/-! A repeated variable supplies another separation test. At both
occurrences the same relative path through its eventual value has the
same head, even if the occurrences lie under different binders. -/

theorem argument_rename (ρ : Ren S Γ Δ) :
    ∀ {ds : List (MetaArity S)} (xs : Args S ds Γ) (i : Fin ds.length),
    argumentsAt (renameArgs ρ xs) i =
      rename (liftRen ρ (ds.get i).1) (argumentsAt xs i)
  | _, .nil, i => Fin.elim0 i
  | _, .cons _ xs, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact argument_rename ρ xs i

theorem key_rename (path : List Nat) (ρ : Ren S Γ Δ) (t : Term S Γ s) :
    key tag path (rename ρ t) = key tag path t := by
  induction path generalizing Γ Δ s with
  | nil => cases t <;> simp [key, rename]
  | cons i path ih =>
    cases t with
    | var => simp [key, rename]
    | op op xs =>
      by_cases good : i < (S.arity op).length
      · simp only [key, rename, good, ↓reduceDIte, argument_rename]
        exact ih _ _
      · simp [key, rename, good]

/-- Follow a variable of the original context through a sequence of
arguments. A local bound variable cannot stand for an outer occurrence. -/
inductive FreeAt (S : Signature) :
    {Γ : Ctx S} → {u s : S.Srt} → Var Γ u → Term S Γ s → List Nat → Prop where
  | here {Γ : Ctx S} {u : S.Srt} {x : Var Γ u} : FreeAt S x (.var x) []
  | arg {Γ : Ctx S} {u s : S.Srt} {x : Var Γ u} {op : S.Op s}
      {xs : Args S (S.arity op) Γ} (i : Fin (S.arity op).length) {path : List Nat}
      (occurs : FreeAt S (weakenVar (S := S) ((S.arity op).get i).1 x)
        (argumentsAt xs i) path) : FreeAt S x (.op op xs) (i.val :: path)

theorem free_path_bind {u : S.Srt} {x : Var Γ u} {t : Term S Γ s} {path : List Nat}
    (atPath : FreeAt S x t path) (suffix : List Nat) (σ : Sub S Γ Θ) :
    key tag (path ++ suffix) (bind σ t) = key tag suffix (σ u x) := by
  induction atPath generalizing Θ with
  | here => rfl
  | @arg _ _ _ _ op xs i path _ ih =>
    change key tag (i.val :: (path ++ suffix)) (.op op (bindArgs σ xs)) = _
    simp only [key, i.isLt, ↓reduceDIte, argument_bind]
    rw [ih, liftSub_weakenVar, key_rename]

/-- Any disagreement of the two known keys rules out a common instance.
The tag need not be injective. The same test applies with the two sides
interchanged. -/
theorem alias_keys {u : S.Srt} {x : Var Γ u} {t : Term S Γ s} {a b : List Nat}
    (first : FreeAt S x t a) (second : FreeAt S x t b)
    (suffix : List Nat) (other : Term S Δ s) (left : Sub S Γ Θ) (right : Sub S Δ Θ)
    (same : bind left t = bind right other) :
    keep (key tag (a ++ suffix) other) (key tag (b ++ suffix) other) = true := by
  cases p : key tag (a ++ suffix) other with
  | none => rfl
  | some i =>
    cases q : key tag (b ++ suffix) other with
    | none => rfl
    | some j =>
      have h := rigid_bind tag _ right other _ p
      have k := rigid_bind tag _ right other _ q
      rw [← same, free_path_bind tag first] at h
      rw [← same, free_path_bind tag second] at k
      have : i = j := Option.some.inj (h.symm.trans k)
      simp [keep, this]

/-- Paths through distinct occurrences of one free variable constrain
the same relative part of its image. -/
def Alias (t : Term S Γ s) (p q : List Nat) : Prop :=
  ∃ (u : S.Srt) (x : Var Γ u) (a b suffix : List Nat),
    FreeAt S x t a ∧ FreeAt S x t b ∧ p = a ++ suffix ∧ q = b ++ suffix

theorem Alias.agree {t : Term S Γ s} {p q : List Nat} (a : Alias t p q)
    (σ : Sub S Γ Θ) : key tag p (bind σ t) = key tag q (bind σ t) := by
  obtain ⟨_, _, _, _, _, first, second, rfl, rfl⟩ := a
  rw [free_path_bind tag first, free_path_bind tag second]

/-- Constraints can alternate between the two independent contexts.
Only a path of equalities is needed, so a partial exploration suffices. -/
theorem connected_agree (x : Term S Γ s) (y : Term S Δ s)
    (left : Sub S Γ Θ) (right : Sub S Δ Θ) (same : bind left x = bind right y)
    {p q : List Nat} (chain : Relation.EqvGen (fun i j => Alias x i j ∨ Alias y i j) p q) :
    key tag p (bind left x) = key tag q (bind left x) := by
  induction chain with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second
  | rel i j edge =>
    rcases edge with ex | ey
    · exact Alias.agree tag ex left
    · rw [same]
      exact Alias.agree tag ey right

/-- Rigid evidence at either endpoint can exclude a common instance.
This tests only observable constructor agreement, without constructing
any substitution. -/
theorem connected_rigid_keys (x : Term S Γ s) (y : Term S Δ s)
    (left : Sub S Γ Θ) (right : Sub S Δ Θ) (same : bind left x = bind right y)
    {p q : List Nat} (chain : Relation.EqvGen (fun i j => Alias x i j ∨ Alias y i j) p q)
    {u v : Fin n} (first : key tag p x = some u ∨ key tag p y = some u)
    (last : key tag q x = some v ∨ key tag q y = some v) : u = v := by
  have seen : ∀ (i : List Nat) (k : Fin n), key tag i x = some k ∨ key tag i y = some k →
      key tag i (bind left x) = some k := by
    rintro i k (a | b)
    · exact rigid_bind tag i left x k a
    · rw [same]
      exact rigid_bind tag i right y k b
  have h := connected_agree tag x y left right same chain
  rw [seen _ _ first, seen _ _ last] at h
  exact Option.some.inj h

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
  have a : FreeAt syntaxS (.zero (s := false)) repeated [0] := .arg ⟨0, by decide⟩ .here
  have b : FreeAt syntaxS (.zero (s := false)) repeated [1] := .arg ⟨1, by decide⟩ .here
  have impossible := alias_keys symbol a b [] colors ρ τ same
  exact Bool.false_ne_true impossible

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

/-- The first occurrence is free below a binder. Its image must have
the same first child's color as the second occurrence's image. -/
theorem alias_under_binder :
    let t : Term syntaxS [false] false :=
      .op .pair (.cons (.op .abs (.cons (.var (.succ .zero)) .nil))
        (.cons (.var .zero) .nil))
    let row : Term syntaxS [] false :=
      .op .pair (.cons (.op .abs (.cons (weaken colors) .nil))
        (.cons (.op .pair (.cons (.op .blue .nil) (.cons (.op .blue .nil) .nil))) .nil))
    ¬ ∃ (Δ : Ctx syntaxS) (ρ : Sub syntaxS [false] Δ) (τ : Sub syntaxS [] Δ),
      bind ρ t = bind τ row := by
  intro t row
  rintro ⟨Δ, ρ, τ, same⟩
  have a : FreeAt syntaxS (.zero (s := false)) t [0,0] := by
    refine .arg ⟨0, by decide⟩ ?_
    exact .arg ⟨0, by decide⟩ .here
  have b : FreeAt syntaxS (.zero (s := false)) t [1] := .arg ⟨1, by decide⟩ .here
  exact Bool.false_ne_true (alias_keys symbol a b [0] row ρ τ same)

end Controls

end Mettapedia.Machines.Specialization.ScopedRigidPaths
