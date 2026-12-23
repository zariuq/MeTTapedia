module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Core
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Examples
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Refusals
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.StructuresSource

/-!
# Lean's page with `let`, literals and projections is Lean's typed equality

`LeanLogic.module` presents the logic of Lean's kernel. Its theory `Extended()` is the core with its eleven inferences,
and with `let`, literals, the projections of structures and three more inferences. It is read from the page, and the
kernel checks its contents (`source_read`).

`derivable_iff` is the main theorem. In every context `Γ`, the page derives `e ≡ e' : A` with the inferences that an
environment adds (`Added`) exactly when `TypedDefEq true pg E eqs U safety Γ e e' A` holds, the typed equality of the
specification with all of Lean's extensions. `transform_iff` says the same of the translated program that searches for
derivations, and `judgment_iff` treats the other judgments of the page.

The only hypothesis is that the types, values and equations of the environment are closed terms. The core theorem has
it, too: an inference of the environment must stay the same when a variable is added to the context. It is needed only
to derive a typed equality on the page; what the page derives is typed equality in every environment
(`typedDefEq_of_derives`). Every environment that Lean's admission of declarations builds satisfies it
(`admitted_iff`).

The page itself fixes no constant, no literal and no structure. What their declarations mean for the judgments is
stated in `Added`, and `StructureDecl.declaredIn_block` says that an admitted declaration of a structure has this
effect. `Examples` writes it out for `And` and for a dependent pair and derives on the page that a projection of a pair
reduces and that a pair is the constructor of its projections. `LeanStructures.module` is a page with four of these
inferences for `And` and `Sigma`, and `StructuresSource` shows that they hold in every environment that declares the
two (`page_holds`). `Refusals` shows what has no type: a witness projected out of a proof, an abstraction whose body
needs the value that a `let` gives it, and a literal without a declaration of its type.

What the eleven inferences of the core say (`SaysCore`) is stated for every kind of terms. `Core` derives the theorem
about lean4lean's terms from it, too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean (DefinitionSafety)
open Mettapedia.Languages.Lean.Spec

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : ℕ} {safety : DefinitionSafety}

/-- **Lean's page is Lean's typed equality**, with `let`, literals and projections: in every context, the page derives
`e ≡ e' : A` in an environment exactly when the specification has it. -/
theorem derivable_iff (closed : EnvClosed E eqs) (Γ : List LocalDecl) (e e' A : Expr) :
    derives pg E eqs U safety source ⟨Γ.length, hyps Γ, e ≡ e' : A⟩ ↔ TypedDefEq true pg E eqs U safety Γ e e' A :=
  derives_source.trans (derivable_iff_typedDefEq closed Γ e e' A)

/-- **In every environment that admitted declarations build** no hypothesis remains. -/
theorem admitted_iff {ext : Bool} {policy : AxiomPolicy}
    (built : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) (Γ : List LocalDecl) (e e' A : Expr) :
    derives pg E eqs U safety source ⟨Γ.length, hyps Γ, e ≡ e' : A⟩ ↔ TypedDefEq true pg E eqs U safety Γ e e' A :=
  derivable_iff built.envClosed_of_empty Γ e e' A

/-- **The translated program answers exactly Lean's typed equality.** -/
theorem transform_iff (closed : EnvClosed E eqs) (Γ : List LocalDecl) (e e' A : Expr) :
    answers pg E eqs U safety source ⟨Γ.length, hyps Γ, e ≡ e' : A⟩ ↔ TypedDefEq true pg E eqs U safety Γ e e' A :=
  (answers_iff _ _).trans (derivable_iff closed Γ e e' A)

/-- **Every judgment of the page** is derivable in a context exactly when it holds there, by the specification. -/
theorem judgment_iff (closed : EnvClosed E eqs) (Γ : List LocalDecl) (j : J) :
    derives pg E eqs U safety source ⟨Γ.length, hyps Γ, j⟩ ↔ Means pg E eqs U safety Γ j :=
  derives_source.trans (derivable_iff_means closed Γ j)

/-- What the page derives is typed equality in every environment. -/
theorem typedDefEq_of_derives {Γ : List LocalDecl} {e e' A : Expr}
    (h : derives pg E eqs U safety source ⟨Γ.length, hyps Γ, e ≡ e' : A⟩) :
    TypedDefEq true pg E eqs U safety Γ e e' A := means_of_derivable (derives_source.mp h)

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
