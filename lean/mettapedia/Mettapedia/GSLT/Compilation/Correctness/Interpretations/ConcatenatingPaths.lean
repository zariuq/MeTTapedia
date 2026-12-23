module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StationaryPaths

/-!
# Concatenation of paths between arbitrary displays

The proper steps in a path may have different input and output types.
A segment with no proper action can be absorbed on either side of
a proper step. Two such segments compose as equations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open Motion (observe Endpoint AtPoint)
open Motion.Display (Related)
open FamilyReading.Receiving (scalarFields scalar_heads)

variable {P : Program} {s t x y X Y : P.State} {q r : P.Claim}
variable {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a b c d : Endpoint n}

open Relation (TransGen ReflTransGen)

theorem Stationary.before (sorts : P.Retypes) (zero : Stationary x y) (step : P.LocalEdge y t) :
    P.LocalEdge x t := by
  have same := zero.symm sorts
  obtain ⟨n,Γ,hs,a,b,hx,hy,types,_⟩ := zero
  have ha : AtPoint P.root ⟨_,Γ,hs,a⟩ := hx ▸ x.property
  have hb : AtPoint P.root ⟨_,Γ,hs,b⟩ := hy ▸ y.property
  have alt := Alternatives.exchange sorts types ha hb
  obtain ⟨_,_,_,_,d,mid,last⟩ := step_written step
  cases hy.symm.trans mid
  have hd : AtPoint P.root ⟨_,Γ,hs,d⟩ := last ▸ t.property
  have ex : x = ⟨_,ha⟩ := Subtype.ext hx
  subst x
  have ey : y = ⟨_,hb⟩ := Subtype.ext hy
  subst y
  have ed : t = ⟨_,hd⟩ := Subtype.ext last
  subst t
  obtain ⟨_,eq⟩ := (Stationary.at_ends (x := ⟨_,hb⟩) (y := ⟨_,ha⟩) rfl rfl).mp same
  obtain ⟨_,_,law⟩ := Motion.Established.equation.mp eq
  exact Alternatives.action (a := ⟨b.type,a.value⟩) (ha := alt) (fun _ => Iff.rfl)
    ⟨.symm types,.same _⟩ (.refl d) (step.framed sorts (.symm _ _ law) (.refl _))

theorem Stationary.after (sorts : P.Retypes) (zero : Stationary x y) (step : P.LocalEdge s x) :
    P.LocalEdge s y := by
  obtain ⟨n,Γ,hs,a,b,hx,hy,types,proof⟩ := zero
  have ha : AtPoint P.root ⟨_,Γ,hs,a⟩ := hx ▸ x.property
  have hb : AtPoint P.root ⟨_,Γ,hs,b⟩ := hy ▸ y.property
  obtain ⟨_,_,_,c,_,start,mid⟩ := step_written step
  cases hx.symm.trans mid
  have hc : AtPoint P.root ⟨_,Γ,hs,c⟩ := start ▸ s.property
  have ex : x = ⟨_,ha⟩ := Subtype.ext hx
  subst x
  have ey : y = ⟨_,hb⟩ := Subtype.ext hy
  subst y
  have ec : s = ⟨_,hc⟩ := Subtype.ext start
  subst s
  obtain ⟨_,alt,law⟩ := Motion.Established.equation.mp proof
  exact Alternatives.action (b := ⟨a.type,b.value⟩) (hb := alt) (fun _ => Iff.rfl)
    (.refl c) ⟨types,.same _⟩ (step.framed sorts (.refl _) law)

/-- A silent path or at least one action. No side condition on the
number of intermediate changes of sort is made here. -/
def Travel (x y : P.State) := Stationary x y ∨ TransGen P.LocalEdge x y

namespace Travel

theorem of_steps (steps : ReflTransGen P.LocalEdge x y) : Travel x y := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp steps with rfl | moves
  · exact .inl (.refl _)
  · exact .inr moves

theorem start (sorts : P.Retypes) (zero : Stationary s x) (go : TransGen P.LocalEdge x y) :
    TransGen P.LocalEdge s y := by
  induction go with
  | single step => exact .single (zero.before sorts step)
  | tail _ step ih => exact ih.tail step

theorem finish (sorts : P.Retypes) (go : TransGen P.LocalEdge s x) (zero : Stationary x t) :
    TransGen P.LocalEdge s t := by
  cases go with
  | single step => exact .single (zero.after sorts step)
  | tail earlier step => exact earlier.tail (zero.after sorts step)

theorem trans (sorts : P.Retypes) (one : Travel s x) (two : Travel x t) : Travel s t := by
  rcases one with quiet | some
  · rcases two with z | go
    · exact .inl (quiet.trans sorts z)
    · exact .inr (start sorts quiet go)
  · rcases two with z | go
    · exact .inr (finish sorts some z)
    · exact .inr (some.trans go)

theorem answer (go : Travel x y) (asked : observe q.val = .path x.val y.val) : P.closed q := by
  rcases go with quiet | steps
  · exact quiet.answer asked
  · exact (P.found_iff _).mp (P.path_of_steps q asked steps.to_reflTransGen)

#print axioms trans
#print axioms answer

end Travel
end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
