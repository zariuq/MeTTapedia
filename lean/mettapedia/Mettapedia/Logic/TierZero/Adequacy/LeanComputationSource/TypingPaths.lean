module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFormation

/-!
# Changes of type at possibly different universes

Each edge is an actual reference comparison at a sort. A composite
need not carry one common level. Conversion along the whole path
follows by successive uses of the ordinary change-of-type rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives ContextAction)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

namespace TypeGeneration

inductive Path (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (A : Expr) :
    Expr → Prop where
  | same : Path t U s Γ A A
  | next {B C : Expr} {l : VLevel} : Path t U s Γ A B → Derives t U s Γ B C (.sort l) →
      Path t U s Γ A C

variable {t u : Theory} {U V : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {A B C T x y v : Expr} {l : VLevel} {ls : List VLevel}

theorem Path.one (eq : Derives t U s Γ A B (.sort l)) : Path t U s Γ A B := .next .same eq

theorem Path.trans (first : Path t U s Γ A B) (second : Path t U s Γ B C) : Path t U s Γ A C := by
  induction second with
  | same => exact first
  | next _ step ih => exact .next ih step

theorem Path.symm (p : Path t U s Γ A B) : Path t U s Γ B A := by
  induction p with
  | same => exact .same
  | next _ step ih => exact (Path.one step.symm).trans ih

theorem Path.cast (p : Path t U s Γ A B) (terms : Derives t U s Γ x y A) : Derives t U s Γ x y B := by
  induction p with
  | same => exact terms
  | next _ step ih => exact .defeqDF step ih

theorem Path.map (p : Path t U s Γ A B) {r : DefinitionSafety} (f : Expr → Expr)
    (step : ∀ ⦃X Y : Expr⦄ ⦃w : VLevel⦄, Derives t U s Γ X Y (.sort w) →
      ∃ l, Derives u V r Δ (f X) (f Y) (.sort l)) : Path u V r Δ (f A) (f B) := by
  induction p with
  | same => exact .same
  | next _ h ih =>
    obtain ⟨_,edge⟩ := step h
    exact .next ih edge

theorem Path.product (dom : Derives t U s Γ T T (.sort l))
    (p : Path t U s (.cdecl T :: Γ) A B) : Path t U s Γ (.forallE T A) (.forallE T B) :=
  p.map (.forallE T) fun ⦃_ _ _⦄ h => ⟨_,.forallEDF dom h⟩

theorem Path.grow (p : Path t U s Γ A B) (more : Revision.Grows t u) : Path u U s Γ A B :=
  p.map (fun x => x) fun ⦃_ _ _⦄ h => ⟨_,h.weakenTheory more⟩

theorem Path.under (p : Path t U s Γ A B) (closed : EnvClosed t.visible t.equations)
    (d : LocalDecl) : Path t U s (d :: Γ) A.lift B.lift :=
  p.map Expr.lift fun ⦃_ _ w⦄ h => ⟨w,h.weak closed d⟩

theorem Path.fill (p : Path t U s (d :: Γ) A B) (closed : EnvClosed t.visible t.equations)
    (fits : Revision.Supplies t U s Γ v d) : Path t U s Γ (A.inst v) (B.inst v) :=
  p.map (·.inst v) fun ⦃_ _ w⦄ h => ⟨w,h.supply closed fits .zero⟩

theorem Path.levels (p : Path t U s [] A B) (keep : LevelRenaming.Permitted t U ls)
    (wf : ∀ u ∈ ls, u.WF V) : Path t V s [] (A.instL ls) (B.instL ls) :=
  p.map (·.instL ls) fun ⦃_ _ w⦄ h => ⟨w.inst ls,LevelRenaming.specialize keep wf h⟩

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
