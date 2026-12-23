module

public import Mettapedia.Languages.Lean.Spec.Check
public import Mettapedia.Languages.Lean.Spec.Metatheory
public import Mettapedia.Languages.Lean.Spec.OuterContext

/-! # Reuse of typed comparisons

There are three independent changes at a call site. A budget increase
leaves a settled answer unchanged. An outer extension leaves indices
unchanged. An insertion nearer the occurrence shifts the type as well as
both endpoints. These facts apply before choosing an encoding of calls
or a representation for contexts. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Check
open NatLitArith (NatOp)
variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : Nat}
    {s : Lean.DefinitionSafety} {eqs : Equation → Prop}
    {Γ Δ : List LocalDecl} {x y f g A B : Expr}

namespace Check
variable {laws : List Equation} {ops : List NatOp} {n m : Nat} {q : Task} {r t : Res Expr}
local notation "search" => run ext pg E laws ops U s

theorem reuse (yes : search n q = r) (settled : r ≠ .out) (more : n ≤ m) : search m q = r :=
  (run_mono more (fun stop => settled (yes.symm.trans stop))).trans yes

theorem unique_result (first : search n q = r) (second : search m q = t)
    (a : r ≠ .out) (b : t ≠ .out) : r = t :=
  (reuse first a (Nat.le_max_left n m)).symm.trans (reuse second b (Nat.le_max_right n m))

/-- A comparison can cite any of the three operations, at independent
depths, without inventing a reflexive edge at an arbitrary type. -/
inductive Compared (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (laws : List Equation) (ops : List NatOp) (U : Nat) (s : Lean.DefinitionSafety)
    (Γ : List LocalDecl) : Expr → Expr → Expr → Prop where
  | synth {n : Nat} {x y A : Expr} :
      run ext pg E laws ops U s n (.synth Γ x y) = .ok A → Compared ext pg E laws ops U s Γ x y A
  | check {n : Nat} {x y A : Expr} :
      checkRes ext pg E laws ops U s n Γ x y A = .ok () → Compared ext pg E laws ops U s Γ x y A
  | head {n : Nat} {δ ν : Bool} {x y A : Expr} :
      stepJ ext pg E laws ops U s (run ext pg E laws ops U s n) Γ δ ν x = .ok (y,A) →
      Compared ext pg E laws ops U s Γ x y A
  | symm {x y A : Expr} :
      Compared ext pg E laws ops U s Γ x y A → Compared ext pg E laws ops U s Γ y x A
  | trans {x y z A : Expr} :
      Compared ext pg E laws ops U s Γ x y A → Compared ext pg E laws ops U s Γ y z A →
      Compared ext pg E laws ops U s Γ x z A
  | convert {x y A B : Expr} {u : Lean4Lean.VLevel} :
      Compared ext pg E laws ops U s Γ A B (.sort u) → Compared ext pg E laws ops U s Γ x y A →
      Compared ext pg E laws ops U s Γ x y B

theorem Compared.sound (allowed : ∀ df ∈ laws, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (e : Compared ext pg E laws ops U s Γ x y A) :
    TypedDefEq ext pg E eqs U s Γ x y A := by
  induction e with
  | @synth n x y A ok => exact run_sound allowed arith n (.synth Γ x y) A ok
  | @check n x y A ok =>
    apply check_sound allowed arith (fuel := n)
    unfold Check.check
    rw [ok]
    rfl
  | @head n _ _ _ _ _ ok => exact stepJ_sound (run_sound allowed arith n) allowed arith ok
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | convert _ _ cast term => exact .defeqDF cast term

end Check

namespace TypedDefEq
local notation "J" => TypedDefEq ext pg E eqs U s

/-- Prefix evidence preserves let values as well as declaration types. -/
theorem along_prefix (checked : J Γ x y A) (initial : Γ <+: Δ) : J Δ x y A := by
  obtain ⟨suffix, rfl⟩ := initial
  exact checked.append suffix

theorem apply_closed (fn : J [] f g (.forallE A B)) (arg : J Γ x y A) :
    J Γ (.app f x) (.app g y) (B.inst x) :=
  .appDF (fn.inContext Γ) arg

theorem abstract_closed {A' : Expr} {u : Lean4Lean.VLevel}
    (domain : J [] A A' (.sort u)) (body : J (.cdecl A :: Γ) x y B) :
    J Γ (.lam A x) (.lam A' y) (.forallE A B) :=
  .lamDF (domain.inContext Γ) body

theorem shadow (closed : EnvClosed E eqs) :
    J [.cdecl (.sort (.succ .zero)), .cdecl (.sort .zero)] (.bvar 1) (.bvar 1) (.sort .zero) ∧
    ¬ J [] (.bvar 0) (.bvar 0) (.sort .zero) := by
  have here : J [.cdecl (.sort .zero)] (.bvar 0) (.bvar 0) (.sort .zero) :=
    .bvar (.zeroC (ty := .sort .zero))
  refine ⟨TypedDefEq.weak closed (.cdecl (.sort (.succ .zero))) here, ?_⟩
  intro erased
  exact Nat.lt_irrefl 0 (TypedDefEq.closedN closed erased trivial).1

end TypedDefEq
end Mettapedia.Languages.Lean.Spec
