module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.FamilyVectorComputations
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.Relation

/-!
# Realizing higher-order programs over constructor-indexed vectors

Use the scoped terms and the contextual reduction of the declared vector
eliminator. The independent denotation uses natural numbers, products,
function spaces and length-checked lists. The logical relation requires
computed arguments to reach constructor spines, not to start as spines.

Types in this region have fixed natural-number indices, and a vector fold
may have an index-dependent result. This does not cover quantification
over universes or motives depending on the entire scrutinee.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

open FamilyVectors FamilyVectorsEliminator FamilyVectorsEliminatorExamples

abbrev Term := Tm Tower.Head
abbrev Run {n : ℕ} (a b : Term n) := Reduces rulesElim a b

inductive Ty where
  | num
  | arr (domain result : Ty)
  | prod (left right : Ty)
  | vec (item : Ty) (size : ℕ)
  deriving DecidableEq, Repr

def Val : Ty → Type
  | .num => ℕ
  | .arr A B => Val A → Val B
  | .prod A B => Val A × Val B
  | .vec A k => {xs : List (Val A) // xs.length = k}

variable {n m : ℕ}

def lit : ℕ → Term n
  | 0 => .const zero
  | k+1 => .app (.const succ) (lit k)

def vector (A k : Term n) : Term n := .app (.app (.const vec) A) k

def ty : Ty → Term 0
  | .num => .const num
  | .arr A B => .pi (ty A) (liftClosed (ty B))
  | .prod A B => .sigma (ty A) (liftClosed (ty B))
  | .vec A k => vector (ty A) (lit k)

def nilC (A : Ty) : Term n := .app (.const vnil) (liftClosed (ty A))

def consC (A : Ty) (k : ℕ) (x xs : Term n) : Term n :=
  .app (.app (.app (.app (.const vcons) (liftClosed (ty A))) (lit k)) x) xs

def spine (A : Ty) : List (Term n) → Term n
  | [] => nilC A
  | x :: xs => consC A xs.length x (spine A xs)

/-- Semantic function arguments are tested at arbitrary realizing
programs. A pair and vector must also expose their outer constructors. -/
def Realizes : (A : Ty) → Term 0 → Val A → Prop
  | .num, t, k => Run t (lit k)
  | .arr A B, f, g =>
    (∃ body, Run f (.lam body)) ∧ ∀ x a, Realizes A x a → Realizes B (.app f x) (g a)
  | .prod A B, t, p =>
    ∃ x y, Run t (.pair x y) ∧ Realizes A x p.1 ∧ Realizes B y p.2
  | .vec A _, t, v =>
    ∃ xs, Run t (spine A xs) ∧ List.Forall₂ (Realizes A) xs v.val

theorem app_left {f g : Term n} (h : Run f g) (x : Term n) : Run (.app f x) (.app g x) :=
  Reduces.congr (f := fun t => .app t x) (fun s => .congAppFun s) h

theorem app_right {x y : Term n} (h : Run x y) (f : Term n) : Run (.app f x) (.app f y) :=
  Reduces.congr (f := fun t => .app f t) (fun s => .congAppArg s) h

theorem Realizes.expand (A : Ty) {s t : Term 0} (e : Run s t) {v : Val A}
    (h : Realizes A t v) : Realizes A s v := by
  induction A generalizing s t with
  | num => exact e.trans h
  | prod A B =>
    obtain ⟨x,y,p,a,b⟩ := h
    exact ⟨x,y,e.trans p,a,b⟩
  | vec A k =>
    obtain ⟨xs,p,h⟩ := h
    exact ⟨xs,e.trans p,h⟩
  | arr A B _ result =>
    obtain ⟨⟨body,p⟩,apply⟩ := h
    exact ⟨⟨body,e.trans p⟩,fun x a arg => result (app_left e x) (apply x a arg)⟩

variable {A B : Ty} {k : ℕ}

theorem Realizes.apply {f t : Term 0} {g : Val (.arr A B)} {x : Val A}
    (fn : Realizes (.arr A B) f g) (arg : Realizes A t x) :
    Realizes B (.app f t) (g x) := fn.2 t x arg

theorem Realizes.first {t : Term 0} {p : Val (.prod A B)} (h : Realizes (.prod A B) t p) :
    Realizes A (.fst t) p.1 := by
  obtain ⟨x,y,pair,a,_⟩ := h
  exact Realizes.expand A
    (.tail (Reduces.congr (f := Tm.fst) (fun s => .congFst s) pair) (.betaSigmaFst x y)) a

theorem Realizes.second {t : Term 0} {p : Val (.prod A B)} (h : Realizes (.prod A B) t p) :
    Realizes B (.snd t) p.2 := by
  obtain ⟨x,y,pair,_,b⟩ := h
  exact Realizes.expand B
    (.tail (Reduces.congr (f := Tm.snd) (fun s => .congSnd s) pair) (.betaSigmaSnd x y)) b

def prepend (x : Val A) (v : Val (.vec A k)) : Val (.vec A (k+1)) :=
  ⟨x :: v.val,congrArg Nat.succ v.property⟩

theorem Realizes.cons {t ts : Term 0} {x : Val A} {v : Val (.vec A k)}
    (a : Realizes A t x) (tail : Realizes (.vec A k) ts v) :
    Realizes (.vec A (k+1)) (consC A k t ts) (prepend x v) := by
  obtain ⟨ys,reduced,rel⟩ := tail
  refine ⟨t::ys,?_,List.Forall₂.cons a rel⟩
  rw [spine,rel.length_eq,v.property]
  exact app_right reduced _

@[simp] theorem subst_lit (σ : Sub Tower.Head n m) (k : ℕ) :
    subst σ (lit k) = lit k := by
  induction k <;> simp_all [lit,subst]

@[simp] theorem subst_consC (σ : Sub Tower.Head n m) (A : Ty) (k : ℕ) (x xs : Term n) :
    subst σ (consC A k x xs) = consC A k (subst σ x) (subst σ xs) := by
  simp [consC,subst]

/-- Types which can vary with the fold's length index. In particular
a method may return another vector of the same length or a function
between such families. -/
inductive Family where
  | fixed (A : Ty)
  | atLength (A : Ty)
  | arr (A B : Family)
  | prod (A B : Family)

def Family.fibre : Family → ℕ → Ty
  | .fixed T, _ => T
  | .atLength T, n => .vec T n
  | .arr A B, n => .arr (A.fibre n) (B.fibre n)
  | .prod A B, n => .prod (A.fibre n) (B.fibre n)

def Family.body : Family → {n : ℕ} → Term n → Term n
  | .fixed A, _, _ => liftClosed (ty A)
  | .atLength A, _, size => vector (liftClosed (ty A)) size
  | .arr A B, _, size => .pi (A.body size) (B.body (rename wk size))
  | .prod A B, _, size => .sigma (A.body size) (B.body (rename wk size))

def Family.motive (F : Family) : Term 0 := .lam (.lam (F.body (.var 1)))

def foldC (A : Ty) (F : Family) (nilMethod : Term n) (branch : Term (n+1))
    (k : ℕ) (xs : Term n) : Term n :=
  VectorComputations.call (liftClosed (ty A)) (liftClosed F.motive) nilMethod
    (.lam branch) (lit k) xs

def branchTy (A : Ty) (F : Family) (k : ℕ) :=
  Ty.arr A (.arr (.vec A k) (.arr (F.fibre k) (F.fibre (k+1))))

def foldList (A : Ty) (F : Family) (z : Val (F.fibre 0))
    (step : ∀ i, Val (branchTy A F i)) :
    (xs : List (Val A)) → Val (F.fibre xs.length)
  | [] => z
  | x :: xs => step xs.length x ⟨xs,rfl⟩ (foldList A F z step xs)

def foldV (A : Ty) (F : Family) (z : Val (F.fibre 0))
    (step : ∀ i, Val (branchTy A F i)) {k : ℕ} (v : Val (.vec A k)) :
    Val (F.fibre k) :=
  v.property ▸ foldList A F z step v.val

theorem fold_run (F : Family) (z : Val (F.fibre 0))
    (step : ∀ i, Val (branchTy A F i))
    {base : Term 0} {branch : Term 1} (zeroCase : Realizes (F.fibre 0) base z)
    (consCase : ∀ i, Realizes (branchTy A F i) (inst0 (lit i) branch) (step i))
    {xs : List (Term 0)} {ys : List (Val A)} (items : List.Forall₂ (Realizes A) xs ys) :
    Realizes (F.fibre ys.length) (foldC A F base branch ys.length (spine A xs))
      (foldList A F z step ys) := by
  induction items with
  | nil =>
    apply Realizes.expand _ _ zeroCase
    exact .single (.root (VecIota.vnil _ _ _ _ _ _))
  | @cons x y xs ys head tail ih =>
    rw [spine,tail.length_eq,foldList]
    have vecResult : Realizes (.vec A ys.length) (spine A xs) ⟨ys,rfl⟩ :=
      ⟨xs,.refl,tail⟩
    have result := (((consCase ys.length).apply head).apply vecResult).apply ih
    refine Realizes.expand _ ?_ result
    let size : Term 0 := lit ys.length
    let arg := foldC A F base branch ys.length (spine A xs)
    have beta : Run (.app (.lam branch) size) (inst0 size branch) :=
      .single (.betaPi _ _)
    have s := app_left (app_left (app_left beta x) (spine A xs)) arg
    exact .head (.root (VecIota.vcons _ _ _ _ _ _ _ _ _)) s

theorem Realizes.fold (F : Family) (z : Val (F.fibre 0)) (step : ∀ i, Val (branchTy A F i))
    {base : Term 0} {branch : Term 1} {v : Val (.vec A k)} {input : Term 0}
    (zeroCase : Realizes (F.fibre 0) base z)
    (consCase : ∀ i, Realizes (branchTy A F i) (inst0 (lit i) branch) (step i))
    (major : Realizes (.vec A k) input v) :
    Realizes (F.fibre k) (foldC A F base branch k input) (foldV A F z step v) := by
  obtain ⟨ys,rfl⟩ := v
  obtain ⟨xs,reduced,rel⟩ := major
  change List.Forall₂ (Realizes A) xs ys at rel
  exact Realizes.expand _ (app_right reduced _)
    (fold_run F z step zeroCase consCase rel)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
