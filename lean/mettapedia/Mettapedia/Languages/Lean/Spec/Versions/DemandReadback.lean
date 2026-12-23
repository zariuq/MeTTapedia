module

public import Mettapedia.Languages.Lean.Spec.Versions.HeadMachine

/-!
# Reading only referenced closure slots

An environment is accessed by a finite function. The reader calls the
function only in the variable case. An entry can itself refer to earlier
closures. This avoids traversing unused entries and admits shared readback
when the referenced slots agree. A missed variable is an outer variable
and loses the number of substituted binders.

The two interfaces use opposite orders. Stored closures have the newest
argument first. Application spines have the first argument first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Demand

open Expr Mettapedia.Machines.Delayed

variable {n : Nat}

/-- Slot zero represents the newest binder. Only the slots encountered
at this depth are forced. Substitution does not evaluate their contents. -/
def fill (ρ : Fin n → Expr) : Expr → Nat → Expr
  | .bvar i,j =>
    if i < j then .bvar i
    else if h : i-j < n then
      let x := ρ ⟨i-j,h⟩
      if j = 0 then x else x.liftN j
    else .bvar (i-n)
  | .app f a,j => .app (fill ρ f j) (fill ρ a j)
  | .lam A b,j => .lam (fill ρ A j) (fill ρ b (j+1))
  | .forallE A b,j => .forallE (fill ρ A j) (fill ρ b (j+1))
  | .letE A v b,j => .letE (fill ρ A j) (fill ρ v j) (fill ρ b (j+1))
  | .proj c i s,j => .proj c i (fill ρ s j)
  | e,_ => e

theorem fill_eq {ρ : Fin n → Expr} {σ : List Expr}
    (size : σ.length = n) (slot : ∀ i : Fin n, σ[i.val]? = some (ρ i))
    (e : Expr) (j : Nat) : fill ρ e j = e.substAll σ 0 j := by
  induction e generalizing j with
  | bvar i =>
    rw [fill,substAll]
    split
    · rfl
    · split
      · rename_i h
        rw [slot ⟨i-j,h⟩]
      · rw [List.getElem?_eq_none (by omega : σ.length ≤ i-j),size]
        rfl
  | app _ _ ihf iha => simp only [fill,substAll,ihf,iha]
  | lam _ _ ihA ihb | forallE _ _ ihA ihb => simp only [fill,substAll,ihA,ihb]
  | letE _ _ _ ihA ihv ihb => simp only [fill,substAll,ihA,ihv,ihb]
  | proj _ _ _ ih => simp only [fill,substAll,ih]
  | _ => rfl

theorem closed {e : Expr} {j : Nat} (h : e.ClosedN j) (ρ : Fin n → Expr) :
    fill ρ e j = e := by
  induction e generalizing j with
  | bvar i => rw [fill,ite_eq_left (show i < j from h)]
  | app _ _ ihf iha => rw [fill,ihf h.1,iha h.2]
  | lam _ _ iht ihb | forallE _ _ iht ihb => rw [fill,iht h.1,ihb h.2]
  | letE _ _ _ iht ihv ihb => rw [fill,iht h.1,ihv h.2.1,ihb h.2.2]
  | proj _ _ _ ih => rw [fill,ih h]
  | _ => rfl

/-- Precisely the loose variables bound by this environment must have
unchanged images. A change of environment length may also move outer
variables, even when no local image is read. -/
theorem congr {ρ τ : Fin n → Expr} {e : Expr} {j : Nat}
    (agree : ∀ i : Fin n, e.hasLooseBVar (j+i.val) → ρ i = τ i) :
    fill ρ e j = fill τ e j := by
  induction e generalizing j with
  | bvar i =>
    rw [fill,fill]
    by_cases h : i < j
    · simp [h]
    by_cases l : i-j < n
    · have eq := agree ⟨i-j,l⟩ (by simp [hasLooseBVar,show j+(i-j) = i by omega])
      simp [h,l,eq]
    · simp [h,l]
  | app _ _ ihf iha =>
    rw [fill,fill,ihf (fun i used => agree i (by simp [hasLooseBVar,used])),
      iha (fun i used => agree i (by simp [hasLooseBVar,used]))]
  | lam _ _ ihA ihb | forallE _ _ ihA ihb =>
    rw [fill,fill,ihA (fun i used => agree i (by simp [hasLooseBVar,used])),
      ihb (fun i used => agree i (by simp [hasLooseBVar,show j+i.val+1 = j+1+i.val by omega,used]))]
  | letE _ _ _ ihA ihv ihb =>
    rw [fill,fill,ihA (fun i used => agree i (by simp [hasLooseBVar,used])),
      ihv (fun i used => agree i (by simp [hasLooseBVar,used])),
      ihb (fun i used => agree i (by simp [hasLooseBVar,show j+i.val+1 = j+1+i.val by omega,used]))]
  | proj _ _ _ ih => rw [fill,fill,ih agree]
  | _ => rfl

/-- Read an individual closure without obtaining values for its
entire environment up front. -/
def read : Closure Expr → Expr
  | .save e env => fill (fun i : Fin env.length => read env[i.val]) e 0
termination_by c => sizeOf c
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem (l := env) i.isLt)
  rw [Closure.save.sizeOf_spec]
  omega

private theorem values_size (env : List (Closure Expr)) :
    (language.values env).length = env.length := by
  induction env with
  | nil => rfl
  | cons _ _ ih => simp only [Language.values,List.length_cons,ih]

theorem read_eq (c : Closure Expr) : read c = language.read c := by
  cases c with
  | save e env =>
    rw [read,Language.read]
    apply fill_eq (σ := language.values env) (values_size env)
    intro i
    rw [Language.get_value,List.getElem?_eq_getElem i.isLt,Option.map_some,read_eq env[i.val]]
termination_by sizeOf c
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem (l := env) i.isLt)
  rw [Closure.save.sizeOf_spec]
  omega

def answer (s : State Expr) := (read s.focus).appN (s.stack.map read)

theorem answer_eq (s : State Expr) : answer s = language.readback s := by
  have agree (env : List (Closure Expr)) : env.map read = language.values env := by
    induction env with
    | nil => rfl
    | cons x _ ih => simp only [List.map_cons,Language.values,read_eq,ih]
  rw [answer,Language.readback,spine_eq,read_eq,agree]

theorem exact_answer (x y : Expr) :
    (∃ n t, run inspect n (load x) = some t ∧ answer t = y) ↔
      Relation.ReflTransGen (fun t u => contract t = some u) x y ∧ contract y = none := by
  simp only [answer_eq,run_exact]

/-- Application arguments are indexed in the order they were supplied.
A variable with slot `i` selects position `size - 1 - i` in the array. -/
def instantiate (e : Expr) (args : Array Expr) :=
  fill (fun i : Fin args.size => args[i.rev.val]) e 0

theorem instantiate_eq (e : Expr) (args : Array Expr) :
    instantiate e args = e.substAll args.toList.reverse 0 := by
  apply fill_eq (σ := args.toList.reverse) (by simp)
  intro i
  rw [List.getElem?_reverse (by simp)]
  simp [Fin.val_rev,Nat.sub_sub, Nat.add_comm]

theorem sequential (e : Expr) (args : Array Expr) :
    instantiate e args = substArgs e args.toList := by
  rw [instantiate_eq,substAll_eq_substArgs,liftN_zero]

theorem residual_eq (b : Expr) (args : Array Expr) :
    answer (residual b args.toList) = instantiate b args := by
  rw [answer_eq,Language.residual_read,instantiate_eq]
  rfl

end Mettapedia.Languages.Lean.Spec.HeadMachine.Demand
