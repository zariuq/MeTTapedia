module

public import Mettapedia.Languages.Lean.Spec.Versions.PendingProducts

/-!
# Replay of several dependent applications in one evidence node

The premises supply the function, its exposed type and the arguments
with their types. Replay checks the syntactic prefix of the original
telescope, compares each argument's type to its instantiated domain and
reads the final codomain once. If instantiation exposes another product
below the prefix, its application belongs to a subsequent node.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Products

open Expr Check Demand
open _root_.Lean (DefinitionSafety)

abbrev Inputs := List (Expr × Expr)

/-- Sequential application with exact argument types, no conversion search. -/
inductive Applies : Expr → Inputs → Expr → Prop
  | nil {T} : Applies T [] T
  | step {A B a rest R} : Applies (B.inst a) rest R →
      Applies (.forallE A B) ((a,A) :: rest) R

/-- Count products before substituting. -/
def width : Expr → Nat
  | .forallE _ B => 1 + width B
  | _ => 0

def replay : Expr → Array Expr → Inputs → Option Expr
  | T,σ,[] => some (instantiate T σ)
  | .forallE A B,σ,(a,A') :: more =>
    if A'.eqB (instantiate A σ) then replay B (σ.push a) more else none
  | _,_,_ => none

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {f g x T R A B a : Expr} {rec : Task → Res Expr}
    {xs : Inputs} {σ : Array Expr} {limit : Nat}

theorem applied_iff {A' : Expr} :
    Applies (.forallE A B) ((a,A')::xs) R ↔ A' = A ∧ Applies (B.inst a) xs R := by
  constructor
  · intro h
    cases h with
    | step tail => exact ⟨rfl,tail⟩
  · rintro ⟨rfl,h⟩
    exact .step h

theorem product (A B : Expr) (σ : Array Expr) :
    instantiate (.forallE A B) σ =
      .forallE (instantiate A σ) (B.substAll σ.toList.reverse 0 1) := by
  simp only [instantiate_eq,substAll]

theorem push (B a : Expr) (σ : Array Expr) :
    instantiate B (σ.push a) = (B.substAll σ.toList.reverse 0 1).inst a := by
  simp only [instantiate_eq,Array.toList_push,List.reverse_append,List.reverse_singleton,
    List.singleton_append,substAll_cons]

/-- Replay is complete for sequential application whenever the
original function type exhibits enough products. -/
theorem replay_iff : replay T σ xs = some R ↔
    xs.length ≤ width T ∧ Applies (instantiate T σ) xs R := by
  induction xs generalizing T σ with
  | nil =>
    simp only [replay,Option.some.injEq,List.length_nil,Nat.zero_le,true_and]
    generalize instantiate T σ = S
    exact ⟨fun h => h ▸ Applies.nil,fun h => by cases h; rfl⟩
  | cons p xs ih =>
    obtain ⟨a,A'⟩ := p
    cases T with
    | forallE A B =>
      rw [replay,product,applied_iff,width,List.length_cons,Nat.add_comm 1,Nat.succ_le_succ_iff]
      by_cases same : A' = instantiate A σ
      · rw [ite_eq_left (Expr.eqB_iff.mpr same),ih,push]
        simp [same]
      · simp only [show A'.eqB (instantiate A σ) ≠ true from mt Expr.eqB_iff.mp same,
          ite_false,reduceCtorEq,same,false_and,and_false]
    | _ => simp [replay,width]

local notation "J" => TypedDefEq ext pg E eqs U safety Γ

theorem Applies.typed (h : Applies T xs R) (fn : J f g T)
    (args : ∀ p ∈ xs, J p.1 p.1 p.2) : J (f.appN (xs.map Prod.fst)) (g.appN (xs.map Prod.fst)) R := by
  induction h generalizing f g with
  | nil => exact fn
  | @step A B a rest R _ ih =>
    exact ih (.appDF fn (args (a,A) List.mem_cons_self))
      (fun p m => args p (List.mem_cons_of_mem _ m))

def issue (limit : Nat) (f T : Expr) (xs : Inputs) (x R : Expr) : Bool :=
  0 < xs.length && xs.length ≤ limit && x.eqB (f.appN (xs.map Prod.fst)) &&
    (replay T #[] xs).any fun result => result.eqB R

theorem issue_iff : issue limit f T xs x R = true ↔
    0 < xs.length ∧ xs.length ≤ limit ∧ x = f.appN (xs.map Prod.fst) ∧
    xs.length ≤ width T ∧ Applies T xs R := by
  simp only [issue,Bool.and_eq_true,decide_eq_true_eq,Expr.eqB_iff,Option.any_eq_true,
    exists_eq_right]
  simp [replay_iff,instantiate_eq,substAll_nil,liftN_zero,and_assoc]

theorem issue_sound (fn : J f f T) (args : ∀ p ∈ xs, J p.1 p.1 p.2)
    (accepted : issue limit f T xs x R = true) : J x x R := by
  obtain ⟨_,_,rfl,_,applies⟩ := issue_iff.mp accepted
  exact applies.typed fn args

theorem split_inputs {ys : Inputs} :
    Applies T (xs ++ ys) R ↔ ∃ B, Applies T xs B ∧ Applies B ys R := by
  induction xs generalizing T with
  | nil =>
    constructor
    · exact fun h => ⟨_,.nil,h⟩
    · rintro ⟨_,p,h⟩
      cases p
      exact h
  | cons p xs ih =>
    obtain ⟨a,A⟩ := p
    constructor
    · intro h
      cases h with
      | step next =>
        obtain ⟨B,first,last⟩ := ih.mp next
        exact ⟨B,.step first,last⟩
    · rintro ⟨_,p,h⟩
      cases p with
      | step first => exact .step (ih.mpr ⟨_,first,h⟩)

/-- Restart at each dynamic product and at each evidence-width
boundary. A zero width cannot represent a nonempty application. -/
def grouped (limit : Nat) (T : Expr) (xs : Inputs) : Option Expr :=
  if _empty : xs.isEmpty then some T else
    let n := min limit (width T)
    if _enough : n > 0 then do
      let S ← replay T #[] (xs.take n)
      grouped limit S (xs.drop n)
    else none
termination_by xs.length
decreasing_by
  have pos : 0 < xs.length := List.length_pos_iff.mpr (by simpa using _empty)
  rw [List.length_drop]
  omega

theorem grouped_iff (available : 0 < limit) :
    grouped limit T xs = some R ↔ Applies T xs R := by
  induction len : xs.length using Nat.strongRecOn generalizing T xs with
  | ind len ih =>
    subst len
    rw [grouped]
    split
    · rename_i empty
      obtain rfl := List.isEmpty_iff.mp empty
      exact ⟨fun h => by cases h; exact .nil,fun h => by cases h; rfl⟩
    · rename_i nonempty
      have positive : 0 < xs.length := List.length_pos_iff.mpr (by simpa using nonempty)
      dsimp only
      generalize hn : min limit (width T) = n
      split
      · rename_i pos
        have shorter : (xs.drop n).length < xs.length := by rw [List.length_drop]; omega
        have fits : (xs.take n).length ≤ width T :=
          Nat.le_trans (List.length_take_le _ _) (by omega)
        have view : Applies T xs R ↔ ∃ B, Applies T (xs.take n) B ∧ Applies B (xs.drop n) R := by
          rw [← split_inputs,List.take_append_drop]
        have empty : instantiate T #[] = T := by simp [instantiate_eq,substAll_nil,liftN_zero]
        rw [view]
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,replay_iff,empty,fits,true_and,
          ih (xs.drop n).length shorter (xs := xs.drop n) rfl]
      · rename_i zero
        constructor
        · intro h
          contradiction
        · intro h
          cases h with
          | nil => contradiction
          | step =>
            rw [width] at hn
            omega

theorem grouped_typed (available : 0 < limit) (fn : J f g T) (args : ∀ p ∈ xs, J p.1 p.1 p.2)
    (accepted : grouped limit T xs = some R) :
    J (f.appN (xs.map Prod.fst)) (g.appN (xs.map Prod.fst)) R :=
  (grouped_iff available |>.mp accepted).typed fn args

end Mettapedia.Languages.Lean.Spec.HeadMachine.Products
