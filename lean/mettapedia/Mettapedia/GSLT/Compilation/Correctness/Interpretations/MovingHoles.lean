module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.NestedOpenings

/-!
# Following a formal argument below an interpretation

A hole records its type and the width of the field at the source.
Its ambient context may change on the way to that field. Under a new
binder, lift the two substitutions, the type and the original slot
together. The new variable never becomes the moving argument.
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

variable {P : Program} {active : Bool} {n k m w : Nat}

structure Hole (k : Nat) where
  slot : Fin k
  type : Term k
  width : Nat

namespace Hole

variable (i : Hole k) {σ τ : Assignment k n} {v t : Term k}

def lift (i : Hole k) : Hole (k+1) := ⟨wk i.slot,rename wk i.type,i.width⟩

def endpoint (i : Hole k) (σ : Assignment k n) : Endpoint n :=
  ⟨subst σ i.type,σ i.slot⟩

def SameElsewhere (i : Hole k) (σ τ : Assignment k n) :=
  ∀ j, j ≠ i.slot → σ j = τ j

theorem SameElsewhere.deeper {i : Hole k} (outside : i.SameElsewhere σ τ) :
    i.lift.SameElsewhere (liftSub σ) (liftSub τ) := by
  intro j ne
  cases j using Fin.cases with
  | zero => rfl
  | succ x =>
    have eq := outside x fun hit => ne (congrArg Fin.succ hit)
    simp only [liftSub_succ,eq]

theorem endpoint_lift (σ : Assignment k n) :
    i.lift.endpoint (liftSub σ) = (i.endpoint σ).atSub (renSub wk) := by
  simp only [lift,endpoint,Endpoint.atSub,subst_renSub,subst_liftSub_wk]
  rfl

/-- The receiving field can bind a different number of arguments.
Both the incoming and the outgoing opening are determined by syntax. -/
def Transmits (P : Program) (active : Bool) (i : Hole k) (w : Nat) (t v : Term k) :=
  ∀ {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {σ τ : Assignment k n} {x y : P.State},
    i.SameElsewhere σ τ →
    View i.width Γ hs (i.endpoint σ) (i.endpoint τ) x y →
    subst σ t = subst τ t →
    AtPoint P.root ⟨_,Γ,hs,⟨subst σ t,subst σ v⟩⟩ →
    AtPoint P.root ⟨_,Γ,hs,⟨subst τ t,subst τ v⟩⟩ →
    ∃ X Y, View w Γ hs ⟨subst σ t,subst σ v⟩ ⟨subst τ t,subst τ v⟩ X Y ∧
      Passage active x y X Y

theorem here (P : Program) (active : Bool) (i : Hole k) :
    Transmits P active i i.width i.type (.var i.slot) :=
  fun {_ _ _ _ _ x y} _ used _ _ _ => ⟨x,y,used,Passage.same _ _⟩

theorem bind (h : Reopening.Admissible P) {i : Hole k} {a : Term k} {b u : Term (k+1)}
    (pass : Transmits P active i.lift w b u) :
    Transmits P active i (w+1) (.pi a b) (.lam u) := by
  intro n Γ hs σ τ x y off link same typed typed'
  obtain ⟨domain,codomain⟩ := Tm.pi.inj same
  have left := abstraction (P := P) (a := subst σ a) (b := subst (liftSub σ) b)
    (t := subst (liftSub σ) u) typed
  have right := abstraction (P := P) (a := subst τ a) (b := subst (liftSub τ) b)
    (t := subst (liftSub τ) u) typed'
  rw [← domain] at right
  have valid := (formed_iff.mp left).2.2.context
  obtain ⟨p,q,inside,moved⟩ := link.deeper (active := active) h valid
  rw [← endpoint_lift,← endpoint_lift] at inside
  obtain ⟨X,Y,⟨r,opened,read⟩,lifted⟩ := pass off.deeper inside codomain left right
  refine ⟨X,Y,⟨r,under_succ.mpr ?_,read⟩,moved.compose lifted⟩
  refine ⟨subst σ a,subst (liftSub σ) b,subst (liftSub τ) b,
    subst (liftSub σ) u,subst (liftSub τ) u,rfl,?_,?_⟩
  · rw [domain]; rfl
  · rw [Reopening.call_weaken]
    exact opened

theorem unaffected (i : Hole k) (off : i.SameElsewhere σ τ)
    (free : i.slot ∉ v.support) : subst σ v = subst τ v := by
  have absent : i.slot ∉ v.freeVariables := by simpa using free
  exact (subst_eq_iff_agree_freeVariables _ _ _).mpr fun j mem =>
    off j (by rintro rfl; exact absent mem)

end Hole

#print axioms Hole.bind

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column
