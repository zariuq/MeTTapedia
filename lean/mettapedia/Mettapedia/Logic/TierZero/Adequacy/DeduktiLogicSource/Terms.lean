module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Inferences
public import Mettapedia.GSLT.Dedukti.TypingSubstitution

/-!
# Expressions of the page as terms of the λΠ-calculus

An expression of the page is read as a term of the λΠ-calculus (`read`), given terms for its variables. The
operations of the frame are the constants, each with its name. Reading respects binders: below a binder the
new variable stands for itself and the other terms are lifted (`Env.push`), a weakened expression is read as
the lifted term (`read_weaken`), and an instance is read as a substitution (`read_inst`).

The page has a sort of its own for universes. An expression of this sort is read as `Type` or `Kind`
(`read_univ`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (lift_zero lift_lift lift_lift_same lift_subst subst_lift_cancel)
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} (nm : B.Names → String) {Γ Δ : List (Ty H V)}

/-! ## Reading -/

/-- Terms for the variables of a context. -/
abbrev Env (Γ : List (Ty H V)) := ∀ s, Var Γ s → LF.Term

/-- Below binders the new variables stand for themselves. -/
def Env.push : (bs : List (Ty H V)) → Env Γ → Env (bs ++ Γ)
  | [], ν => ν
  | _ :: bs, ν => fun
    | _, .zero => .var 0
    | _, .succ x => lift 1 0 (Env.push bs ν _ x)

/-- The six operations of the page, applied to as many terms as each of them takes. -/
def former : Fin 6 → List LF.Term → LF.Term
  | 0, _ => .srt .type
  | 1, _ => .srt .kind
  | 2, [s] => s
  | 3, [A, B] => .pi A B
  | 4, [A, t] => .lam A t
  | 5, [f, a] => .app f a
  | _, _ => .srt .type

mutual
/-- The term that an expression stands for. Operations of the framework, on which no inference depends, are
read as `Type`. -/
def read : {Γ : List (Ty H V)} → {s : Ty H V} → Env Γ → T B Γ s → LF.Term
  | _, _, ν, .var x => ν _ x
  | _, _, _, .op (.inr (.mk i)) _ => .con (nm i)
  | _, _, ν, .op (.inl ⟨.declared ⟨.inl i, _⟩, _⟩) xs => former i (readArgs ν xs)
  | _, _, _, .op (.inl _) _ => .srt .type

def readArgs : {places : List (List (Ty H V) × Ty H V)} → {Γ : List (Ty H V)} → Env Γ →
    Args (ParametricSource.ParameterTerms Terms B) places Γ → List LF.Term
  | _, _, _, .nil => []
  | _, _, ν, .cons (bs := bs) x xs => read (ν.push bs) x :: readArgs ν xs
end

/-! ### Renaming -/

theorem Env.push_ren (r : Ren (ParametricSource.ParameterTerms Terms B) Γ Δ) (ν : Env Δ) :
    ∀ bs : List (Ty H V),
      (fun s x => Env.push bs ν s (liftRen r bs s x)) = Env.push bs fun s x => ν s (r s x)
  | [] => rfl
  | b :: bs => by
    funext s x
    cases x with
    | zero => rfl
    | succ x => exact congrArg (lift 1 0) (congrFun (congrFun (Env.push_ren r ν bs) s) x)

mutual
theorem read_rename {Γ Δ : List (Ty H V)} {s : Ty H V}
    (r : Ren (ParametricSource.ParameterTerms Terms B) Γ Δ) (ν : Env Δ) :
    (t : T B Γ s) → read nm ν (rename r t) = read nm (fun s x => ν s (r s x)) t
  | .var _ => rfl
  | .op (.inr (.mk _)) _ => rfl
  | .op (.inl ⟨.declared ⟨.inl i, _⟩, _⟩) xs => congrArg (former i) (readArgs_rename r ν xs)
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => rfl
  | .op (.inl ⟨.lambda _ _, _⟩) _ => rfl
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => rfl
  | .op (.inl ⟨.substitute _ _, _⟩) _ => rfl
  | .op (.inl ⟨.collection _ _ _, _⟩) _ => rfl

theorem readArgs_rename {places : List (List (Ty H V) × Ty H V)} {Γ Δ : List (Ty H V)}
    (r : Ren (ParametricSource.ParameterTerms Terms B) Γ Δ) (ν : Env Δ) :
    (xs : Args (ParametricSource.ParameterTerms Terms B) places Γ) →
      readArgs nm ν (renameArgs r xs) = readArgs nm (fun s x => ν s (r s x)) xs
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ List.cons
      ((read_rename (liftRen r bs) (ν.push bs) x).trans (congrArg (read nm · x) (Env.push_ren r ν bs)))
      (readArgs_rename r ν xs)
end

/-! ### Operations on terms that respect binders -/

/-- A family of operations on terms, one for each number of binders, that keeps bound variables and goes
through every term former. -/
structure Uniform (φ : Nat → LF.Term → LF.Term) : Prop where
  srt : ∀ n s, φ n (.srt s) = .srt s
  con : ∀ n c, φ n (.con c) = .con c
  pi : ∀ n A B, φ n (.pi A B) = .pi (φ n A) (φ (n + 1) B)
  lam : ∀ n A t, φ n (.lam A t) = .lam (φ n A) (φ (n + 1) t)
  app : ∀ n f a, φ n (.app f a) = .app (φ n f) (φ n a)
  bound : ∀ n, φ (n + 1) (.var 0) = .var 0
  lift : ∀ n t, φ (n + 1) (lift 1 0 t) = lift 1 0 (φ n t)

theorem uniform_lift (d : Nat) : Uniform (lift d) where
  srt _ _ := rfl
  con _ _ := rfl
  pi _ _ _ := rfl
  lam _ _ _ := rfl
  app _ _ _ := rfl
  bound _ := by simp [lift]
  lift n t := (lift_lift t 1 d 0 n (Nat.zero_le n)).symm

theorem uniform_subst (u : LF.Term) : Uniform fun n => subst n (lift n 0 u) where
  srt _ _ := rfl
  con _ _ := rfl
  pi n A B := by simp only [subst, lift_lift_same, Nat.add_comm 1 n]
  lam n A t := by simp only [subst, lift_lift_same, Nat.add_comm 1 n]
  app _ _ _ := rfl
  bound _ := by simp [subst]
  lift n t := by
    rw [lift_subst t 1 0 n (lift n 0 u) (Nat.zero_le n), lift_lift_same, Nat.add_comm 1 n]

section
variable {φ : Nat → LF.Term → LF.Term}

theorem push_uniform (uniform : Uniform φ) (n : Nat) (ν : Env Γ) :
    ∀ bs : List (Ty H V),
      Env.push bs (fun s x => φ n (ν s x)) = fun s x => φ (n + bs.length) (Env.push bs ν s x)
  | [] => rfl
  | b :: bs => by
    funext s x
    cases x with
    | zero => exact (uniform.bound _).symm
    | succ x =>
      exact (congrArg (lift 1 0) (congrFun (congrFun (push_uniform uniform n ν bs) s) x)).trans
        (uniform.lift _ _).symm

/-- The arguments of an operation, each acted on below the binders of its place. -/
def atPlaces (φ : Nat → LF.Term → LF.Term) (n : Nat) :
    List (List (Ty H V) × Ty H V) → List LF.Term → List LF.Term
  | (bs, _) :: places, v :: vs => φ (n + bs.length) v :: atPlaces φ n places vs
  | _, vs => vs

theorem readArgs_length : ∀ {places : List (List (Ty H V) × Ty H V)} (ν : Env Γ)
    (xs : Args (ParametricSource.ParameterTerms Terms B) places Γ),
    (readArgs nm ν xs).length = places.length
  | _, _, .nil => rfl
  | _, ν, .cons _ xs => congrArg (· + 1) (readArgs_length ν xs)

theorem former_uniform (uniform : Uniform φ) (n : Nat) :
    (i : Fin 6) → (τ : Parameter (constructors.get i).names → Ty H V) → (vs : List LF.Term) →
      vs.length = (Occurrence.arity Constructor.fields (ds := Terms) ⟨.inl i, τ⟩).length →
        former i (atPlaces φ n (Occurrence.arity Constructor.fields (ds := Terms) ⟨.inl i, τ⟩) vs) =
          φ n (former i vs)
  | 0, _, _, _ => (uniform.srt _ _).symm
  | 1, _, _, _ => (uniform.srt _ _).symm
  | 2, _, vs, h => by
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp (show vs.length = 1 from kernel! h)
    kernel_rfl
  | 3, _, vs, h => by
    obtain ⟨A, B, rfl⟩ := List.length_eq_two.mp (show vs.length = 2 from kernel! h)
    exact kernel! (uniform.pi n A B).symm
  | 4, _, vs, h => by
    obtain ⟨A, t, rfl⟩ := List.length_eq_two.mp (show vs.length = 2 from kernel! h)
    exact kernel! (uniform.lam n A t).symm
  | 5, _, vs, h => by
    obtain ⟨f, a, rfl⟩ := List.length_eq_two.mp (show vs.length = 2 from kernel! h)
    exact kernel! (uniform.app n f a).symm

mutual
/-- **Acting on the terms of the variables is acting on what was read.** -/
theorem read_uniform (uniform : Uniform φ) (n : Nat) {Γ : List (Ty H V)} {s : Ty H V} (ν : Env Γ) :
    (t : T B Γ s) → read nm (fun s x => φ n (ν s x)) t = φ n (read nm ν t)
  | .var _ => rfl
  | .op (.inr (.mk _)) _ => (uniform.con _ _).symm
  | .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) xs =>
      (congrArg (former i) (readArgs_uniform uniform n ν xs)).trans
        (former_uniform uniform n i τ _ (readArgs_length nm ν xs))
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => (uniform.srt _ _).symm
  | .op (.inl ⟨.lambda _ _, _⟩) _ => (uniform.srt _ _).symm
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => (uniform.srt _ _).symm
  | .op (.inl ⟨.substitute _ _, _⟩) _ => (uniform.srt _ _).symm
  | .op (.inl ⟨.collection _ _ _, _⟩) _ => (uniform.srt _ _).symm

theorem readArgs_uniform (uniform : Uniform φ) (n : Nat) {places : List (List (Ty H V) × Ty H V)}
    {Γ : List (Ty H V)} (ν : Env Γ) :
    (xs : Args (ParametricSource.ParameterTerms Terms B) places Γ) →
      readArgs nm (fun s x => φ n (ν s x)) xs = atPlaces φ n places (readArgs nm ν xs)
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ List.cons
      ((congrArg (read nm · x) (push_uniform uniform n ν bs)).trans
        (read_uniform uniform (n + bs.length) (ν.push bs) x))
      (readArgs_uniform uniform n ν xs)
end

end

/-- What was read under one more variable that does not occur. -/
theorem read_weaken (ν : Env Γ) (c : Ty H V) {s : Ty H V} (t : T B Γ s) :
    read nm (ν.push [c]) (weaken (S := ParametricSource.ParameterTerms Terms B) t) = lift 1 0 (read nm ν t) :=
  (read_rename nm _ _ t).trans (read_uniform nm (uniform_lift 1) 0 ν t)

/-! ### Substitution -/

theorem push_sub (σ : Sub (ParametricSource.ParameterTerms Terms B) Γ Δ) (ν : Env Δ) :
    ∀ bs : List (Ty H V),
      (fun s x => read nm (Env.push bs ν) (liftSub σ bs s x)) = Env.push bs fun s x => read nm ν (σ s x)
  | [] => rfl
  | b :: bs => by
    funext s x
    cases x with
    | zero => rfl
    | succ x =>
      exact (read_rename nm (fun _ v => .succ v) (Env.push (b :: bs) ν) (liftSub σ bs s x)).trans
        ((read_uniform nm (uniform_lift 1) 0 (Env.push bs ν) (liftSub σ bs s x)).trans
          (congrArg (lift 1 0) (congrFun (congrFun (push_sub σ ν bs) s) x)))

mutual
theorem read_bind {Γ Δ : List (Ty H V)} {s : Ty H V} (σ : Sub (ParametricSource.ParameterTerms Terms B) Γ Δ)
    (ν : Env Δ) : (t : T B Γ s) → read nm ν (bind σ t) = read nm (fun s x => read nm ν (σ s x)) t
  | .var _ => rfl
  | .op (.inr (.mk _)) _ => rfl
  | .op (.inl ⟨.declared ⟨.inl i, _⟩, _⟩) xs => congrArg (former i) (readArgs_bind σ ν xs)
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => rfl
  | .op (.inl ⟨.lambda _ _, _⟩) _ => rfl
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => rfl
  | .op (.inl ⟨.substitute _ _, _⟩) _ => rfl
  | .op (.inl ⟨.collection _ _ _, _⟩) _ => rfl

theorem readArgs_bind {places : List (List (Ty H V) × Ty H V)} {Γ Δ : List (Ty H V)}
    (σ : Sub (ParametricSource.ParameterTerms Terms B) Γ Δ) (ν : Env Δ) :
    (xs : Args (ParametricSource.ParameterTerms Terms B) places Γ) →
      readArgs nm ν (bindArgs σ xs) = readArgs nm (fun s x => read nm ν (σ s x)) xs
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ List.cons
      ((read_bind (liftSub σ bs) (ν.push bs) x).trans (congrArg (read nm · x) (push_sub nm σ ν bs)))
      (readArgs_bind σ ν xs)
end

/-- **An instance on the page is read as a substitution.** -/
theorem read_inst (ν : Env Γ) {c s : Ty H V} (t : T B (c :: Γ) s) (a : T B Γ c) :
    read nm ν (inst (S := ParametricSource.ParameterTerms Terms B) t a) =
      subst0 (read nm ν a) (read nm (ν.push [c]) t) := by
  have env : (fun s x => read nm ν (extend (S := ParametricSource.ParameterTerms Terms B) a s x)) =
      fun s x => subst 0 (lift 0 0 (read nm ν a)) (ν.push [c] s x) := by
    funext s x
    cases x with
    | zero => exact (lift_zero (read nm ν a) 0).symm
    | succ x => exact (subst_lift_cancel (ν s x) 0 _).symm
  refine (read_bind nm _ ν t).trans ((congrArg (read nm · t) env).trans ?_)
  exact (read_uniform nm (uniform_subst (read nm ν a)) 0 (ν.push [c]) t).trans
    (congrArg (subst 0 · (read nm (ν.push [c]) t)) (lift_zero (read nm ν a) 0))

/-! ### Universes are read as sorts -/

theorem expr_ne_univ : (expr : Ty H V) ≠ univ := fun same =>
  absurd (SortExpr.con.inj (congrArg (·.expr) same)).1 (by decide)

/-- The variables that stand for universes have sorts as their terms. -/
def Sorted (ν : Env Γ) : Prop := ∀ x : Var Γ univ, ∃ u, ν univ x = .srt u

theorem Sorted.push {ν : Env Γ} (sorted : Sorted ν) : Sorted (ν.push [expr]) := by
  intro x
  generalize same : (univ : Ty H V) = s at x
  cases x with
  | zero => exact absurd same.symm expr_ne_univ
  | succ x =>
    subst same
    obtain ⟨u, eq⟩ := sorted x
    exact ⟨u, congrArg (lift 1 0) eq⟩

theorem former_sort : (i : Fin 6) → (τ : Parameter (constructors.get i).names → Ty H V) →
    (vs : List LF.Term) → Constructor.resultAt (cs := Terms) ⟨.inl i, τ⟩ = univ → ∃ u, former i vs = .srt u
  | 0, _, _, _ => ⟨_, rfl⟩
  | 1, _, _, _ => ⟨_, rfl⟩
  | 2, _, _, same => absurd (show (expr : Ty H V) = univ from kernel! same) expr_ne_univ
  | 3, _, _, same => absurd (show (expr : Ty H V) = univ from kernel! same) expr_ne_univ
  | 4, _, _, same => absurd (show (expr : Ty H V) = univ from kernel! same) expr_ne_univ
  | 5, _, _, same => absurd (show (expr : Ty H V) = univ from kernel! same) expr_ne_univ

theorem read_sort_of (exprs : ∀ i, (B.arity i).2 = expr) {ν : Env Γ} (sorted : Sorted ν) :
    {s : Ty H V} → (t : T B Γ s) → s = univ → ∃ u, read nm ν t = .srt u
  | _, .var x, same => by subst same; exact sorted x
  | _, .op (.inr (.mk i)) _, same => absurd ((exprs i).symm.trans same) expr_ne_univ
  | _, .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) _, same => former_sort i τ _ same
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _, _ => ⟨_, rfl⟩
  | _, .op (.inl ⟨.lambda _ _, _⟩) _, _ => ⟨_, rfl⟩
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _, _ => ⟨_, rfl⟩
  | _, .op (.inl ⟨.substitute _ _, _⟩) _, _ => ⟨_, rfl⟩
  | _, .op (.inl ⟨.collection _ _ _, _⟩) _, _ => ⟨_, rfl⟩

/-- **A universe of the page is read as `Type` or `Kind`**, when its variables are. -/
theorem read_univ (exprs : ∀ i, (B.arity i).2 = expr) {ν : Env Γ} (sorted : Sorted ν) (s : T B Γ univ) :
    ∃ u, read nm ν s = .srt u :=
  read_sort_of nm exprs sorted s rfl

/-! ### The formers -/

section
variable (ν : Env Γ)

@[simp] theorem read_type : read nm ν (type (F := B)) = .srt .type := by kernel_rfl
@[simp] theorem read_kind : read nm ν (kind (F := B)) = .srt .kind := by kernel_rfl
@[simp] theorem read_sort (s : T B Γ univ) : read nm ν (sort s) = read nm ν s := by kernel_rfl
@[simp] theorem read_Pi (A : T B Γ expr) (P : T B (expr :: Γ) expr) :
    read nm ν (Pi A P) = .pi (read nm ν A) (read nm (ν.push [expr]) P) := by kernel_rfl
@[simp] theorem read_Lam (A : T B Γ expr) (t : T B (expr :: Γ) expr) :
    read nm ν (Lam A t) = .lam (read nm ν A) (read nm (ν.push [expr]) t) := by kernel_rfl
@[simp] theorem read_App (f a : T B Γ expr) :
    read nm ν (App f a) = .app (read nm ν f) (read nm ν a) := by kernel_rfl
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
