module

public import Mettapedia.Languages.Lean.Spec.OrdinaryHistory
public import Mettapedia.Languages.Lean.Spec.LevelRenaming

/-!
# Level substitution before a projection is available

A block with a possibly dependent projection needs a separate stability
argument. In its absence, changing universes preserves every conversion
in the current theory, including local definitions, structure eta,
the two-variable test and the revision's own equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionFree

open Lean4Lean Expr
open Revision (Theory Derives)
open _root_.Lean (Name DefinitionSafety)

/-- Each candidate for a projection is either missing its single
constructor header or denied the permission to project. -/
def Inactive (t : Theory) :=
  ∀ ⦃tn iu ty np ni nn all ctor recFlag reflFlag risk⦄,
    t.visible.lookup tn = some (.inductInfo tn iu ty np ni nn all [ctor] recFlag reflFlag risk) →
    ¬ t.allow Features.projections tn = true

variable {t : Theory} {U V : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y T : Expr} {us : List VLevel}

theorem specialize (quiet : Inactive t) (good : ∀ l ∈ us, l.WF V)
    (h : Derives t U s Γ x y T) :
    Derives t V s (Γ.map (LocalDecl.instL us)) (x.instL us) (y.instL us) (T.instL us) :=
  LevelRenaming.specialize
    (fun ⦃_ _ _ _ _ _ _ _ _ _ _⦄ seen yes => (quiet seen yes).elim) good h

def shown : Revision → ConstInfo → ConstInfo
  | .v436,ci => ci
  | .v438,ci => ci.hideProof

theorem same_name (v : Revision) (ci : ConstInfo) : (shown v ci).name = ci.name := by
  cases v <;> cases ci <;> rfl

theorem next_view (t : Theory) (ci : ConstInfo) :
    (t.append [ci]).visible = t.visible.extend (shown t.revision ci) := by
  change t.revision.visible (t.env.extend ci) = _
  unfold Theory.visible
  cases t.revision with
  | v436 => rfl
  | v438 =>
    simp only [Revision.visible, Env.hideProofs, Env.extend, Env.mk.injEq, same_name]
    refine ⟨?_,True.intro⟩
    funext c
    split <;> rfl

variable {policy : AxiomPolicy} {ci : ConstInfo}

theorem Inactive.next (h : Inactive t) (checked : Revision.Single policy t ci) :
    Inactive (t.append [ci]) := by
  intro n iu ty np ni nn all ctor recFlag reflFlag risk found
  rw [next_view] at found
  rcases Env.lookup_extend_cases found with eq | prior
  · generalize t.revision = v at eq
    cases v <;> cases checked <;> cases eq
  · exact h prior

theorem Inactive.sequence (h : Inactive t) {xs : List ConstInfo}
    (steps : OrdinaryHistory.Sequence policy t xs) : Inactive (t.append xs) := by
  induction steps with
  | empty => exact h
  | next _ _ check _ ih => exact ih (h.next check)

theorem initial : Inactive .empty := by
  intro _ _ _ _ _ _ _ _ _ _ _ found
  cases found

theorem earlier (pg : ProjGuardPolicy) : Inactive (.legacy pg .empty (fun _ => False)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ found
  cases found

end Mettapedia.Languages.Lean.Spec.ProjectionFree
