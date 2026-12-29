module

public import Mettapedia.Languages.Lean.Spec.ProjectionFree

/-!
# Where a projection can depend on an earlier field

The projection rule opens the constructor one binder at a time.
An earlier field is tested only if it occurs in the body remaining
at that position. Substituting for more distant binders, including
the parameters, cannot change this test. Consequently the binding
syntax of the original constructor determines every tested position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)

namespace ProjectionDependence

def depends : Nat → Expr → Bool
  | 0,.forallE _ B => B.hasLooseBVar 0
  | k+1,.forallE _ B => depends k B
  | _,_ => false

inductive Binders : Nat → Expr → Prop
  | stop (e : Expr) : Binders 0 e
  | bind {n A B} : Binders n B → Binders (n+1) (.forallE A B)

variable {A B e : Expr} {n k start : Nat}

theorem telescope {ds : List Expr} (enough : k ≤ ds.length) :
    Binders k (Expr.forallTel ds B) := by
  induction k generalizing ds with
  | zero => exact .stop _
  | succ k ih =>
    cases ds with
    | nil => cases enough
    | cons d ds => exact .bind (ih (Nat.le_of_succ_le_succ enough))

theorem Binders.substitute (shape : Binders n e) (x : Expr) (j : Nat) :
    Binders n (e.inst x j) := by
  induction shape generalizing j with
  | stop => exact .stop _
  | bind _ ih => exact .bind (ih (j+1))

theorem Binders.levels (shape : Binders n e) (ls : List VLevel) :
    Binders n (e.instL ls) := by
  induction shape with
  | stop => exact .stop _
  | bind _ ih => exact .bind ih

theorem substitute (shape : Binders (k+1) e) (x : Expr) (j : Nat) :
    depends k (e.inst x j) = depends k e := by
  induction k generalizing e j with
  | zero =>
    cases shape
    exact Expr.hasLooseBVar_inst_lt _ _ (Nat.succ_pos j)
  | succ k ih =>
    cases shape with
    | bind more => exact ih more (j+1)

theorem levels (k : Nat) (e : Expr) (ls : List VLevel) :
    depends k (e.instL ls) = depends k e := by
  induction k generalizing e with
  | zero =>
    cases e with
    | forallE => exact Expr.hasLooseBVar_instL _ _ _
    | _ => rfl
  | succ k ih =>
    cases e with
    | forallE _ body => exact ih body
    | _ => rfl

variable {types domains bodies : List Expr} {arguments : Nat → Expr}
    (heads : ∀ i : Fin n,
      types[i.val]? = some (.forallE (domains.getD i.val (.sort .zero)) (bodies.getD i.val (.sort .zero))))
    (next : ∀ i : Fin n,
      types[i.val+1]? = some ((bodies.getD i.val (.sort .zero)).inst (arguments i.val)))
include heads next

theorem walk (bound : start + k < n) (initial : types[start]? = some e)
    (shape : Binders (k+1) e) :
    (bodies.getD (start+k) (.sort .zero)).hasLooseBVar 0 = depends k e := by
  induction k generalizing start e with
  | zero =>
    obtain rfl := Option.some.inj (initial.symm.trans (heads ⟨start,bound⟩))
    rfl
  | succ k ih =>
    have within : start < n := by omega
    obtain rfl := Option.some.inj (initial.symm.trans (heads ⟨start,within⟩))
    cases shape with
    | bind more =>
      have step := ih (start := start+1) (by omega) (next ⟨start,within⟩)
        (more.substitute (arguments start) 0)
      rw [substitute more] at step
      simpa only [depends,Nat.add_right_comm start 1 k,Nat.add_assoc] using step

theorem original {ds : List Expr} {ls : List VLevel} (bound : k < n)
    (enough : n ≤ ds.length) (initial : types[0]? = some ((Expr.forallTel ds B).instL ls)) :
    (bodies.getD k (.sort .zero)).hasLooseBVar 0 = depends k (Expr.forallTel ds B) := by
  have shape := (telescope (B := B) (Nat.le_trans bound enough)).levels ls
  have test := walk heads next (start := 0) (k := k) (by simpa) initial shape
  rwa [Nat.zero_add,levels] at test

end ProjectionDependence
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
