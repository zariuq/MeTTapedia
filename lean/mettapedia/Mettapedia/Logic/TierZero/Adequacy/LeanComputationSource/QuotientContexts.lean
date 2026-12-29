module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientReduction
public import Mettapedia.Languages.Lean.Spec.UniverseScope
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Why a quotient application needs scoped evidence

Level recovery holds with the usual local scope condition. An
unrestricted converse on raw revision judgments already fails at
one local definition, independently of the global library.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace QuotientContexts

open Mettapedia.Languages.Lean.Spec
open QuotientReduction (specLiftPartial specLiftDomain LiftSpineInversion)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)
open Spec.Expr (LevelWF)

variable {t : Revision.Theory} {s : DefinitionSafety} {U : Nat} {Γ : List LocalDecl}
    {u v : VLevel} {A R B f p : Spec.Expr}

theorem levels (closed : t.revision = .v438 → EnvClosed t.visible t.equations)
    (scopedLocals : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (h : Revision.Derives t U s Γ (specLiftPartial u v A R B f p) (specLiftPartial u v A R B f p)
      (specLiftDomain u A R B)) :
    u.WF U ∧ v.WF U ∧ A.LevelWF U ∧ R.LevelWF U ∧ B.LevelWF U ∧ f.LevelWF U ∧ p.LevelWF U := by
  have term := ((Revision.Derives.forget closed h).levelScope scopedLocals).1
  simp only [specLiftPartial,LevelWF,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true] at term
  obtain ⟨⟨⟨⟨⟨⟨hu,hv⟩,hA⟩,hR⟩,hB⟩,hf⟩,hp⟩ := term
  exact ⟨hu,hv,hA,hR,hB,hf,hp⟩

abbrev z := Spec.Expr.sort .zero

/-- A raw local definition can assert a value at any type. Its body
here mentions a universe parameter outside the scope of the judgment. -/
def bad (U : Nat) : LocalDecl :=
  .ldecl (specLiftDomain (.param U) z z z) (specLiftPartial (.param U) .zero z z z z z)

theorem unscoped (U : Nat) : ¬ (bad U).LevelWF U := by
  intro good
  have wf : ∀ l ∈ [VLevel.param U], l.WF U := good.1.1.1.1
  exact Nat.lt_irrefl U (wf _ List.mem_cons_self)

theorem assumed_value (t : Revision.Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    let x := specLiftPartial (.param U) .zero z z z z z
    let ty := specLiftDomain (.param U) z z z
    Revision.Derives t U s (bad U::Γ) x x ty := by
  intro x ty
  have value : Revision.Derives t U s (bad U::Γ) (.bvar 0) x ty :=
    .bvarZeta (LocalValLookup.zero (ty := ty) (val := x))
  exact .trans value.symm value

/-- No condition on the global theory alone can justify inversion
over arbitrary raw local contexts. -/
theorem arbitrary_context (t : Revision.Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    ¬ LiftSpineInversion t U s (bad U::Γ) (.param U) .zero z z z z z := by
  intro inversion
  exact Nat.lt_irrefl U (inversion (assumed_value t U s Γ)).1

end QuotientContexts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
