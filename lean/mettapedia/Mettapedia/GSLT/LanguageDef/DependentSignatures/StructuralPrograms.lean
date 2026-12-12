module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.InferredRootPrograms

/-! # Structural Transform programs for algebraic dependent root rules

Schematic variables match complete encoded terms. The left side checks
the displayed instance of the declaration's source type as part of the
row. The right side keeps that displayed type, including when its own
principal type converts to it. Typing the captured arguments in their
dependent telescope is a separate judgment.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPrograms

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (appTerm symTerm labelCode encode)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (toTerm inst inst_toTerm)
open RuleSyntax.ComputedConditions

abbrev RowPattern := RuleSyntax.Presentation.Schematic.Tm

variable {H : Type} {k n : Nat}
variable (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)

def constructorRow (name : String) (args : List RowPattern) : RowPattern :=
  appTerm (symTerm 2) (appTerm (symTerm (labelCode name)) (args.foldr appTerm (symTerm 0)))

/-- Encode the dependent term constructors once. Each policy assigns a Transform
unknown to a schematic slot used under the given number of local binders. -/
def lowerTemplate (key : Nat → Nat → Nat) : {k : Nat} → Nat → Tm H k → RowPattern
  | _, depth, .var i => if i.val < depth then
      toTerm (encode (.apply "prime-tm-var" [scalars.natural.encode i.val])) else .var (key (i.val-depth) depth)
  | _, _, .const x => toTerm (encode (.apply "prime-tm-const" [scalars.declaration.encode x]))
  | _, _, .head x => toTerm (encode (.apply "prime-tm-head" [codec.encode x]))
  | _, depth, .pi x y => constructorRow "prime-tm-pi" [lowerTemplate key depth x, lowerTemplate key (depth+1) y]
  | _, depth, .sigma x y => constructorRow "prime-tm-sigma" [lowerTemplate key depth x, lowerTemplate key (depth+1) y]
  | _, depth, .id x y z => constructorRow "prime-tm-id" [lowerTemplate key depth x, lowerTemplate key depth y, lowerTemplate key depth z]
  | _, depth, .lam x => constructorRow "prime-tm-lam" [lowerTemplate key (depth+1) x]
  | _, depth, .app x y => constructorRow "prime-tm-app" [lowerTemplate key depth x, lowerTemplate key depth y]
  | _, depth, .pair x y => constructorRow "prime-tm-pair" [lowerTemplate key depth x, lowerTemplate key depth y]
  | _, depth, .fst x => constructorRow "prime-tm-fst" [lowerTemplate key depth x]
  | _, depth, .snd x => constructorRow "prime-tm-snd" [lowerTemplate key depth x]
  | _, depth, .refl x => constructorRow "prime-tm-refl" [lowerTemplate key depth x]

/-- Schematic version of the application constructor in the existing term codec. -/
def application (f a : RowPattern) : RowPattern :=
  constructorRow "prime-tm-app" [f,a]

/-- Lower a variable, constant, head, or application template. A slot may
later hold any term encodable in the ambient context. -/
def lower : Tm H k → Option RowPattern
  | .var i => some (.var i.val)
  | .const c => some (toTerm ((Hosting.termEncoding codec 0 scalars).store (.const c)))
  | .head h => some (toTerm ((Hosting.termEncoding codec 0 scalars).store (.head h)))
  | .app f a => return application (← lower f) (← lower a)
  | _ => none

/-- Extending the finite schema assignment to all Transform unknowns.
Every unknown in a lowered template is a schema variable. -/
def assignment (σ : Sub H k n) (j : Nat) : Expr :=
  if h : j < k then (Hosting.termEncoding codec n scalars).store (σ ⟨j,h⟩) else .sym 0

theorem inst_lower (t : Tm H k) (σ : Sub H k n) (p : RowPattern) (ok : lower codec scalars t = some p) :
    inst (assignment codec scalars σ) p = (Hosting.termEncoding codec n scalars).store (subst σ t) := by
  induction t generalizing p with
  | var i =>
    cases ok
    change assignment codec scalars σ i.val = _
    simp [assignment, i.isLt, subst]
  | const c | head c =>
    cases ok
    exact inst_toTerm _ _
  | app f a ihf iha =>
    obtain ⟨l,hl,r,hr,rfl⟩ : ∃ l, lower codec scalars f = some l ∧
        ∃ r, lower codec scalars a = some r ∧ application l r = p := by
      simpa [lower, Option.bind_eq_some_iff] using ok
    change Expr.app _ (.app _ (.app (inst _ l) (.app (inst _ r) _))) = _
    rw [ihf _ _ hl, iha _ _ hr]
    rfl
  | _ => simp [lower] at ok

/-- In an accepted rule every result unknown is bound on its input. -/
def emit (s : Schema H) : Option Executable.Schema := do
  let ty ← lower codec scalars s.leftType
  let src ← lower codec scalars s.left
  let dst ← lower codec scalars s.right
  let lhs := appTerm ty src
  let rhs := appTerm ty dst
  if Executable.BoundBy [lhs] rhs then some ⟨lhs,[],rhs⟩ else none

theorem plain_successors (B : Executable.Builtins) (l r : RowPattern)
    (bound : Executable.BoundBy [l] r) (θ : Nat → Expr) :
    (Executable.Schema.mk l [] r).successors B (inst θ l) = [inst θ r] := by
  have valid : Executable.Satisfies [(l,inst θ l)] θ := by
    intro pair member
    obtain rfl := List.mem_singleton.mp member
    rfl
  obtain ⟨found,ok⟩ := Executable.findAssignment_complete valid
  have same := Executable.inst_eq_of_bound (Executable.findAssignment_sound ok) valid (by simpa using bound)
  simp [Executable.Schema.successors,Executable.returns,ok,same]

/-- One source-independent rule executes every substitution instance,
with exactly one answer for that row and no relation-provider calls. -/
theorem executes (s : Schema H) (r : Executable.Schema) (emitted : emit codec scalars s = some r)
    (B : Executable.Builtins) (σ : Sub H s.arity n) :
    let encode := InferredRootPrograms.typedEncoding (Hosting.termEncoding codec n scalars)
    let type := subst σ s.leftType
    r.successors B (encode.store (type, subst σ s.left)) = [encode.store (type, subst σ s.right)] := by
  dsimp only
  unfold emit at emitted
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at emitted
  obtain ⟨ty,ht,src,hl,dst,hr,accepted⟩ := emitted
  split at accepted
  next bound =>
    cases accepted
    have raw := plain_successors B _ _ bound (assignment codec scalars σ)
    simpa only [InferredRootPrograms.typedEncoding, Compilation.RootRewritesOnTheStep.inst_appTerm,
      inst_lower codec scalars _ σ _ ht, inst_lower codec scalars _ σ _ hl, inst_lower codec scalars _ σ _ hr] using raw
  next => cases accepted

/-- The telescope certification upgrades raw execution to an instance on
the declared fibre. A ground pattern match alone cannot supply it. -/
theorem typed_instance {R : Rules H} {Γ : Ctx H n} (s : Schema H) (σ : Sub H s.arity n)
    (typed : FormationSensitive.CtxMor R s.telescope Γ σ)
    (r : Executable.Schema) (emitted : emit codec scalars s = some r) (B : Executable.Builtins) :
    let encode := InferredRootPrograms.typedEncoding (Hosting.termEncoding codec n scalars)
    let type := subst σ s.leftType
    InstanceAt R {s} Γ type (subst σ s.left) (subst σ s.right) ∧
      r.successors B (encode.store (type, subst σ s.left)) = [encode.store (type, subst σ s.right)] :=
  ⟨⟨s,rfl,σ,typed,rfl,rfl,.refl _⟩,executes codec scalars s r emitted B σ⟩

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPrograms
