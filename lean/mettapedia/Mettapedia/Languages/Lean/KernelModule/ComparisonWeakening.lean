module

public import Mettapedia.Languages.Lean.KernelModule.CheckedCallRules
public import Mettapedia.Languages.Lean.Spec.Metatheory
public import Mettapedia.Languages.Lean.Spec.OuterContext

/-!
# Using an earlier typed comparison under binders

A comparison has a context, two expressions and a type. Inserting declarations
transports all four. Appending declarations at the outer end leaves every
index intact. In particular a comparison checked at the empty telescope
can be used under any number of binders.

The conclusion throughout is a typed equality. Replaying a particular bounded
search in the larger context is a separate question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule.ComparisonWeakening

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open CheckedCalls (ObservedComparison)

variable {h : Host} {facts : CheckedCalls.SourceFacts} {K : Setting}
variable {Γ Δ : List LocalDecl} {x y A B : Expr} {eqs : Equation → Prop}

section
variable (host : HostOK (hostRelations h) facts) (rules : ∀ df ∈ K.eqL, eqs df)
variable (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety)
variable (closed : EnvClosed K.E eqs)

include host rules ops closed

/-- An insertion at depth `k` shifts every occurrence beyond that depth,
including occurrences in the type of the comparison. -/
theorem insert {n k : ℕ} (source : ObservedComparison facts h K Γ x y A)
    (through : LiftCtx n k Γ Δ) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Δ
      (x.liftN n k) (y.liftN n k) (A.liftN n k) :=
  TypedDefEq.weakN closed (source.sound host rules ops) through

/-- The same insertion works starting from a checked answer to a synthesis
task. The answer must be a value, with the original context in the task. -/
theorem insert_synthesis {k f g t w : KVal} {F G n i : ℕ}
    (source : CheckedCalls.Observed facts "settled" [k,f,g,t] w)
    (hk : Read.kx h k = some K) (hf : Read.num f = some F) (hg : Read.num g = some G)
    (task : Read.task h t = some (.synth Γ x y)) (value : Read.res (Read.expr h) w = some (.ok A))
    (through : LiftCtx n i Γ Δ) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Δ
      (x.liftN n i) (y.liftN n i) (A.liftN n i) := by
  have observed := (CheckedCalls.settled_answer host source hk hf hg task).2.2
  have answer : Conv.runK K G (.synth Γ x y) = .ok A := Option.some.inj (observed.symm.trans value)
  exact TypedDefEq.weakN closed (run_sound rules ops G (.synth Γ x y) A answer) through

omit closed

/-- Adding a context beyond every binder already present leaves both the
compared terms and their type unchanged. -/
theorem append (source : ObservedComparison facts h K Γ x y A) (outer : List LocalDecl) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety (Γ ++ outer) x y A :=
  (source.sound host rules ops).append outer

/-- An empty-context comparison can supply the same endpoints and type
under any telescope. -/
theorem under (source : ObservedComparison facts h K [] x y A) (target : List LocalDecl) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety target x y A :=
  append host rules ops source target

/-- A function checked once in the empty context may be applied to a local
argument. The dependent codomain is instantiated at that argument. -/
theorem application {f g : Expr}
    (fn : ObservedComparison facts h K [] f g (.forallE A B))
    (arg : ObservedComparison facts h K Γ x y A) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ (.app f x) (.app g y) (B.inst x) :=
  .appDF (under host rules ops fn Γ) (arg.sound host rules ops)

/-- Only the domain comparison is shared. The body still needs its proof
under the actual local declaration. -/
theorem abstraction {A' : Expr} {u : Lean4Lean.VLevel}
    (domain : ObservedComparison facts h K [] A A' (.sort u))
    (body : ObservedComparison facts h K (.cdecl A :: Γ) x y B) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ (.lam A x) (.lam A' y) (.forallE A B) :=
  .lamDF (under host rules ops domain Γ) (body.sound host rules ops)

end

/-- The rule in the interpretation used for checking source inferences.
Only an empty-context comparison can supply this premise. -/
theorem outer_rule {k g a b t p w : KVal}
    (checked : CheckedCalls.comparison h [k,.atom "lds.nil",a,b,t,p] w) :
    CheckedCalls.comparison h [k,g,a,b,t,p] w := by
  refine ⟨checked.1, ?_⟩
  intro K Γ x y A setting _ left right ty formed eqs rules ops
  exact (checked.2 K [] x y A setting rfl left right ty formed eqs rules ops).inContext Γ

/-- Inserting a nearer binder moves the old variable to index one.
Removing its sole binder would leave an untypable term. -/
theorem shadow (closed : EnvClosed K.E eqs) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety
      [.cdecl (.sort (.succ .zero)), .cdecl (.sort .zero)] (.bvar 1) (.bvar 1) (.sort .zero) ∧
    ¬ TypedDefEq K.ext K.pg K.E eqs K.U K.safety [] (.bvar 0) (.bvar 0) (.sort .zero) := by
  have here : TypedDefEq K.ext K.pg K.E eqs K.U K.safety
      [.cdecl (.sort .zero)] (.bvar 0) (.bvar 0) (.sort .zero) :=
    .bvar (.zeroC (ty := .sort .zero))
  refine ⟨TypedDefEq.weak closed (.cdecl (.sort (.succ .zero))) here, ?_⟩
  intro erased
  exact Nat.lt_irrefl 0 (TypedDefEq.closedN closed erased trivial).1

#print axioms insert
#print axioms insert_synthesis
#print axioms append
#print axioms outer_rule
#print axioms under
#print axioms application
#print axioms abstraction
#print axioms shadow

end Mettapedia.Languages.Lean.KernelModule.ComparisonWeakening
