module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorConfluence

/-!
# Mapping a computed vector by an open function

The branch mentions its length variable rather than a numeral. Derive
its program judgment for every predecessor by opening that binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

open FamilyVectors

variable {n m : ℕ} {Γ : Vars n} {A B C : Ty} {k : ℕ}

def up3 (t : Term n) : Term (n+1+1+1) := rename wk (rename wk (rename wk t))

def mapBody (B : Ty) (f : Term n) : Term (n+1) :=
  .lam (.lam (.lam
    (.app (.app (.app (.app (.const vcons) (liftClosed (ty B))) (.var 3))
      (.app (up3 (rename wk f)) (.var 2))) (.var 0))))

def mapC (A B : Ty) (k : ℕ) (f xs : Term n) :=
  foldC A (.atLength B) (nilC B) (mapBody B f) k xs

@[simp] theorem rename_lit (ρ : Ren n m) (k : ℕ) :
    rename ρ (lit k : Term n) = lit k := by
  induction k <;> simp_all [lit,rename]

theorem mapBody_open (f : Term n) (B : Ty) (k : ℕ) :
    inst0 (lit k) (mapBody B f) =
      .lam (.lam (.lam (consC B k (.app (up3 f) (.var 2)) (.var 0)))) := by
  simp only [mapBody,up3,consC,inst0,subst,subst_liftClosed,subst_liftSub_wk]
  have slot : liftSub (liftSub (liftSub (subst0 (lit k : Term n)))) 3 = lit k := by
    change up3 (lit k : Term n) = _
    simp only [up3,rename_lit]
  rw [slot]
  have prior : subst (subst0 (lit k : Term n)) (rename wk f) = f := inst0_rename_wk _ _
  rw [prior]
  rfl

def mapCase (A B : Ty) (f : Val (.arr A B)) (j : ℕ) :
    Val (branchTy A (.atLength B) j) :=
  fun x _ tail => prepend (f x) tail

abbrev mapValue (A B : Ty) (f : Val (.arr A B)) (xs : Val (.vec A k)) :=
  foldV A (.atLength B) ⟨[],rfl⟩ (mapCase A B f) xs

theorem map_case {f : Term n} {g : Env Γ → Val (.arr A B)}
    (func : Program Γ (.arr A B) f g) (j : ℕ) :
    Program Γ (branchTy A (.atLength B) j) (inst0 (lit j) (mapBody B f))
      (fun e => mapCase A B (g e) j) := by
  rw [mapBody_open]
  let Δ := push (.vec B j) (push (.vec A j) (push A Γ))
  have lift := (((func.wk A).wk (.vec A j)).wk (.vec B j))
  have elem : Program Δ A (.var 2) (fun env => env 2) := .var 2
  have ih : Program Δ (.vec B j) (.var 0) (fun env => env 0) := .var 0
  exact Program.lam (.lam (.lam (.cons (.app lift elem) ih)))

theorem Program.map {f xs : Term n} {g : Env Γ → Val (.arr A B)}
    {v : Env Γ → Val (.vec A k)} (func : Program Γ (.arr A B) f g)
    (input : Program Γ (.vec A k) xs v) :
    Program Γ (.vec B k) (mapC A B k f xs) (fun env => mapValue A B (g env) (v env)) :=
  .fold (body := mapBody B f) (step := fun i env => mapCase A B (g env) i)
    (.atLength B) (.none B) (map_case func) input

theorem map_list (A B : Ty) (g : Val (.arr A B)) (xs : List (Val A)) :
    (foldList A (.atLength B) ⟨[],rfl⟩ (mapCase A B g) xs).val = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (g x :: ·) ih

theorem map_value (A B : Ty) (g : Val (.arr A B)) (xs : Val (.vec A k)) :
    (mapValue A B g xs).val = xs.val.map g := by
  obtain ⟨xs,rfl⟩ := xs
  exact map_list _ _ _ _

theorem Program.compose {f g : Term n} {x : Env Γ → Val (.arr A B)}
    {y : Env Γ → Val (.arr B C)} (first : Program Γ (.arr A B) f x)
    (second : Program Γ (.arr B C) g y) :
    Program Γ (.arr A C)
      (.lam (.app (rename Presentation.wk g) (.app (rename Presentation.wk f) (.var 0))))
      (fun env a => y env (x env a)) :=
  .lam (.app (second.wk A) (.app (first.wk A) (.var 0)))

theorem Program.spine (xs : List ℕ) :
    Program Γ (.vec .num xs.length) (VectorRealization.spine .num (xs.map lit))
      (fun _ => ⟨xs,rfl⟩) := by
  induction xs with
  | nil => exact .none _
  | cons x xs ih =>
    rw [List.map_cons,VectorRealization.spine,List.length_map]
    exact .cons (.literal x) ih

def composed (f g : Term 0) : Term 0 := .lam (.app (rename wk g) (.app (rename wk f) (.var 0)))

/-- Intermediate elements may themselves be higher-order. This
transformation preserves the final constructor observation, not the
number of folds, the source text or a trace of intermediate results. -/
theorem fusion {f g input : Term 0} {x : Env vacant → Val (.arr A B)}
    {y : Env vacant → Val (.arr B .num)} {v : Env vacant → Val (.vec A k)}
    (first : Program vacant (.arr A B) f x) (second : Program vacant (.arr B .num) g y)
    (source : Program vacant (.vec A k) input v) :
    let twice := mapC B .num k g (mapC A B k f input)
    let fused := mapC A .num k (composed f g) input
    let target := spine .num (((v empty).val.map (fun a => y empty (x empty a))).map lit)
    (∀ t, Run twice t → Run t target) ∧ (∀ t, Run fused t → Run t target) := by
  intro twice fused target
  constructor
  · intro t h
    have reduce := (second.map (first.map source)).vector_join h
    have outputs : (mapValue B .num (y empty) (mapValue A B (x empty) (v empty))).val =
        (v empty).val.map (fun a => y empty (x empty a)) := by
      exact (map_value ..).trans ((congrArg (List.map (y empty)) (map_value A B (x empty) (v empty))).trans
        (List.map_map ..))
    exact (congrArg (fun vs : List ℕ => Run t (spine .num (vs.map lit))) outputs).mp reduce
  · intro t h
    have outputs := map_value A .num (fun a => y empty (x empty a)) (v empty)
    exact (congrArg (fun vs : List ℕ => Run t (spine .num (vs.map lit))) outputs).mp
      (((first.compose second).map source).vector_join h)

namespace Example

abbrev arrow := Ty.arr .num .num
abbrev close : Term 0 := .lam (.lam (.app (.const succ) (.var 1)))
abbrev invoke : Term 0 := .lam (.app (.var 0) (.const zero))

theorem close_ok :
    Program vacant (.arr .num arrow) close (fun _ x _ => Nat.succ x) :=
  Program.lam (A := .num) (B := arrow) (Γ := vacant) (
    Program.lam (A := .num) (B := .num)
      (Program.successor (Program.var (Γ := push .num (push .num vacant)) 1)))

theorem invoke_ok :
    Program vacant (.arr arrow .num) invoke (fun _ f => f (0:ℕ)) :=
  Program.lam (A := arrow) (B := .num) (Γ := vacant) (
    Program.app (A := .num) (B := .num) (Program.var (Γ := push arrow vacant) 0)
      (.literal 0))

abbrev input (xs : List ℕ) : Term 0 := spine .num (xs.map lit)

def before (xs : List ℕ) :=
  mapC arrow .num xs.length invoke (mapC .num arrow xs.length close (input xs))

def after (xs : List ℕ) :=
  mapC .num .num xs.length (composed close invoke) (input xs)

theorem higher_order (xs : List ℕ) :
    (∀ t, Run (before xs) t → Run t (input (xs.map Nat.succ))) ∧
    (∀ t, Run (after xs) t → Run t (input (xs.map Nat.succ))) :=
  fusion close_ok invoke_ok (Program.spine xs)

theorem cannot_skip :
    ¬ Run (after [0]) (input [0]) := by
  intro wrong
  have other := (higher_order [0]).2 _ wrong
  have eq := ConstructorSystem.Normal.stepStar (rules := FamilyVectorsEliminatorExamples.rulesElim)
    (Equations.vector_normal [0]) other
  change input [1] = input [0] at eq
  cases eq

end Example

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
