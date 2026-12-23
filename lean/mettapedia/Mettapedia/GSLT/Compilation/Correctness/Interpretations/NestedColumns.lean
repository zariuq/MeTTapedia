module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ColumnPaths

/-!
# Interpreting a position under additional binders

The image of a column may put the moving argument below several
receiving constructors and binders. Apply the proof about open holes
to the expanded source substitution, then restore the displays of
the original question.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

variable {A B : Program} {n : Nat} {a : ActionOf A B} {c : Column} {active : Bool}

def hole (a : ActionOf A B) (c : Column) : Hole c.head.before.arity :=
  ⟨c.slot,expand a.val.symbols c.sort,c.width⟩

theorem hole_argument (a : ActionOf A B) (c : Column) (σ : Assignment c.head.before.arity n) :
    (hole a c).endpoint (a.val.arguments σ) = a.val.endpoint ⟨subst σ c.sort,σ c.slot⟩ := by
  simp only [hole,Hole.endpoint,OpenAction.endpoint,OpenAction.arguments,ConstantExpansion.expand_subst]
  rfl

theorem nested (h : Reopening.Admissible B)
    (yes : Hole.encloses B active (hole a c) (body a c)) : Carries a active c := by
  intro X x Y y inside types
  cases inside with
  | @atSlot n m Γ hs v w Δ ks p q V W u z σ τ left right off inner =>
    have eq := (Program.sameFibre_iff (P := A) (x := ⟨_,V⟩) (y := ⟨_,W⟩) rfl rfl).mp types
    have r := formed a V left
    have s := formed a W right
    have common : SameFibre (P := B) ⟨_,r⟩ ⟨_,s⟩ :=
      (Program.sameFibre_iff (P := B) (x := ⟨_,r⟩) (y := ⟨_,s⟩) rfl rfl).mpr
        (ConstantExpansion.conv_expand (source := Tower.rules.computation) a.val.symbols
          (fun bad => bad.elim) eq)
    have agree : (hole a c).SameElsewhere (a.val.arguments σ) (a.val.arguments τ) :=
      fun j ne => congrArg (expand a.val.symbols) (agree_off off j ne)
    have link : View (hole a c).width (expandCtx a.val.symbols Γ) (hs.map a.val.call)
        ((hole a c).endpoint (a.val.arguments σ)) ((hole a c).endpoint (a.val.arguments τ))
        (a.state ⟨_,u⟩) (a.state ⟨_,z⟩) := by
      rw [hole_argument,hole_argument]
      exact ⟨_,under_image a.val c.width inner,rfl⟩
    have moved := Hole.encloses_sound h yes r s agree link rfl rfl common
    exact moved.display h.toRegion (displays a left).symm (displays a right).symm

def uses (a : ActionOf A B) (active : Bool) (c : Column) :=
  direct a active c || (Reopening.exposed B && Reopening.projections B &&
    Hole.encloses B active (hole a c) (body a c))

theorem uses_carries (h : Region B) (source : A.root.Formed) (here : Visible A c)
    (yes : uses a active c) : Carries a active c := by
  rcases Bool.or_eq_true_iff.mp yes with first | second
  · exact direct_carries h source here first
  simp only [Bool.and_eq_true] at second
  exact nested ⟨h,second.1.1,second.1.2⟩ second.2

#print axioms uses_carries

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column
