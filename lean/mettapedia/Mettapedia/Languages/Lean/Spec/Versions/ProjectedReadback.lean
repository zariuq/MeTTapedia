module

public import Mettapedia.Machines.ProjectedReadback
public import Mettapedia.Languages.Lean.Spec.Versions.LooseSupport

/-!
# Reusing a simultaneous opening across a change of arguments

The cyclic support word can select extra arguments. A reused row must
agree on every selected argument. The width remains part of the index
because it determines the displacement of variables above the telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.ProjectedReadback

open _root_.Lean (DefinitionSafety)
open Mettapedia.Machines.Projected Mettapedia.Machines.SupportWord
open Mettapedia.Machines.Delayed Expr

variable {n : Nat}

/-- The depth is the number of binders crossed inside the body. -/
def opening (lane : Lane Nat) (n : Nat) (body : Expr) (depth : Nat) :
    Observation Expr Expr n where
  use i := (FreeSupport.needed lane body depth).getLsbD (lane i.val).val
  read ρ := Demand.fill ρ body depth
  agrees _ _ h := Demand.congr (fun i used =>
    h i (FreeSupport.covers_read lane body depth i.val used))

variable {lane : Lane Nat} {row : Option (Row Expr Expr)}

def apply (lane : Lane Nat) (row : Option (Row Expr Expr)) (body : Expr) (args : Array Expr) :=
  (opening lane args.size body 0).readWith row (fun i => args[i.rev.val])

theorem exact_result {body : Expr} {args : Array Expr}
    (stored : (opening lane args.size body 0).Origin row) :
    apply lane row body args = Demand.instantiate body args :=
  (opening lane args.size body 0).readWith_eq stored _

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ As Δ : List Expr} {args : Array Expr}
    {k : Nat} {b T : Expr}

theorem typed (closed : EnvClosed E eqs) (fits : k ≤ Γ.length)
    (domains : Domains ext pg E eqs U safety (Γ.drop k) As Δ)
    (body : TypedDefEq ext pg E eqs U safety (Δ.map .cdecl) b b T)
    (arguments : Arguments ext pg E eqs U safety Γ k [] As args.toList)
    (stored : (opening lane args.size (b.liftN k args.toList.length) 0).Origin row) :
    TypedDefEq ext pg E eqs U safety (Γ.map .cdecl)
      (((lamTel As b).liftN k).appN args.toList)
      (apply lane row (b.liftN k args.toList.length) args) (T.substAll args.toList.reverse k) := by
  rw [exact_result stored, ← Demand.residual_eq, Demand.answer_eq, HeadMachine.residual_read]
  exact TypedDefEq.betas closed fits domains body arguments

namespace Controls

def cyclic (i : Nat) : Fin 64 := ⟨i % 32, by omega⟩
def x : Expr := .sort .zero
def y : Expr := .sort (.succ .zero)
def outer (u v : Expr) : Fin 2 → Expr := fun i => if i.val = 0 then v else u
def dependent : Expr := .forallE x (.app (.bvar 2) (.bvar 0))
def op := opening cyclic 2 dependent 0
def cache := some (op.save (outer x y))

theorem actual_hit :
    pack op.use (outer x y) = pack op.use (outer x x) ∧
    op.readWith cache (outer x x) = .forallE x (.app x (.bvar 0)) ∧
    pack op.use (outer x y) ≠ pack op.use (outer y y) ∧
    op.readWith cache (outer y y) = .forallE x (.app y (.bvar 0)) := by
  decide +kernel

theorem under_binder :
    op.readWith cache (outer (.bvar 0) y) = .forallE x (.app (.bvar 1) (.bvar 0)) := by
  decide +kernel

theorem width_matters :
    let t := Expr.bvar 2
    let a := opening cyclic 1 t 0
    let b := opening cyclic 2 t 0
    pack a.use (fun _ => x) = pack b.use (fun _ => x) ∧
    a.read (fun _ => x) ≠ b.read (fun _ => x) := by
  decide +kernel

theorem alias_only_misses :
    let read := opening cyclic 2 (.bvar 32) 0
    pack read.use (outer x y) ≠ pack read.use (outer x x) ∧
    read.read (outer x y) = read.read (outer x x) := by
  decide +kernel

end Controls

end Mettapedia.Languages.Lean.Spec.HeadMachine.ProjectedReadback
