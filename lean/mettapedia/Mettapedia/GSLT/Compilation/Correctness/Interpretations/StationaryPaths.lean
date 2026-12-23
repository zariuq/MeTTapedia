module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ActionFrames

/-!
# Paths with no proper action

An interpretation can discard a position. Its two images can then
be equal after computation even when their sorts have different
displays. Use the first endpoint's sort for a common equation. This
choice composes and cannot turn the equation into a proper step.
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

/-- Both endpoints have their own formation evidence. The equation
uses a single sort, even when the last endpoint is written differently. -/
def Stationary (x y : P.State) :=
  ∃ (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n)) (a b : Endpoint n),
    x.val = ⟨n,Γ,hs,a⟩ ∧ y.val = ⟨n,Γ,hs,b⟩ ∧ Related P.root a.type b.type ∧
      Motion.Established P ⟨n,Γ,hs,.equation a.type a.value b.value⟩

namespace Stationary

variable {ha : AtPoint P.root ⟨n,Γ,hs,a⟩} {hb : AtPoint P.root ⟨n,Γ,hs,b⟩}
    {hc : AtPoint P.root ⟨n,Γ,ks,c⟩} {hd : AtPoint P.root ⟨n,Γ,ks,d⟩}

theorem at_ends (hx : x.val = ⟨n,Γ,hs,a⟩) (hy : y.val = ⟨n,Γ,hs,b⟩) :
    Stationary x y ↔ Related P.root a.type b.type ∧
      Motion.Established P ⟨n,Γ,hs,.equation a.type a.value b.value⟩ := by
  constructor
  · rintro ⟨_,_,_,_,_,h,k,result⟩
    cases hx.symm.trans h
    cases hy.symm.trans k
    exact result
  · exact fun h => ⟨_,_,_,_,_,hx,hy,h⟩

theorem of_equation (h : P.sourceGraph.Equiv x y) : Stationary x y := by
  obtain ⟨w,seen⟩ := Level.of_conversion h
  obtain ⟨y,typed⟩ := y
  obtain rfl : y = _ := seen
  exact (at_ends (x := x) (y := ⟨_,typed⟩) rfl rfl).mpr
    ⟨.same _,Motion.Established.equation.mpr ⟨_,_,h⟩⟩

theorem refl (x : P.State) : Stationary x x := of_equation (.refl _)

theorem display (sorts : P.Retypes) (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (left : Alternatives P a c) (right : Alternatives P b d)
    (zero : Stationary (P := P) ⟨_,ha⟩ ⟨_,hb⟩) :
    Stationary (P := P) ⟨_,hc⟩ ⟨_,hd⟩ := by
  obtain ⟨types,law⟩ := (at_ends (x := ⟨_,ha⟩) (y := ⟨_,hb⟩) rfl rfl).mp zero
  have same := Related.trans (.symm left.type) (.trans types right.type)
  have last := Alternatives.exchange sorts (.symm same) hd hc
  obtain ⟨l,r,eq⟩ := Motion.Established.equation.mp law
  refine (at_ends (x := ⟨_,hc⟩) (y := ⟨_,hd⟩) rfl rfl).mpr
    ⟨same,Motion.Established.equation.mpr ⟨hc,last,?_⟩⟩
  exact Alternatives.equation (b := ⟨a.type,b.value⟩) (d := ⟨c.type,d.value⟩) facts left
    ⟨left.type,right.value⟩ rfl rfl eq

theorem of_related (sorts : P.Retypes) (same : Alternatives P a b) :
    Stationary (P := P) ⟨_,ha⟩ ⟨_,hb⟩ :=
  display sorts (fun _ => Iff.rfl) (.refl _) same (refl ⟨_,ha⟩)

theorem equation (zero : Stationary x y) (level : Level x y) : P.sourceGraph.Equiv x y := by
  obtain ⟨w,seen⟩ := level
  obtain ⟨_,eq⟩ := (at_ends rfl seen).mp zero
  obtain ⟨y,typed⟩ := y
  obtain rfl : y = _ := seen
  exact (Motion.Established.equation.mp eq).choose_spec.choose_spec

theorem compatible (plain : Motion.Display.plainTerms P.root) (empty : scalarFields P.root)
    (zero : Stationary x y) : SameFibre x y := by
  obtain ⟨n,Γ,hs,a,b,h,k,types,_⟩ := zero
  obtain ⟨_,visible⟩ := Motion.Display.related_iff.mp types
  have l : AtPoint P.root ⟨n,Γ,hs,a⟩ := h ▸ x.property
  have r : AtPoint P.root ⟨n,Γ,hs,b⟩ := k ▸ y.property
  exact (sameFibre_iff h k).mpr (converted_sorts plain (scalar_heads empty) l r visible)

theorem symm (sorts : P.Retypes) (zero : Stationary x y) : Stationary y x := by
  obtain ⟨n,Γ,hs,a,b,l,r,types,law⟩ := zero
  have s : AtPoint P.root ⟨n,Γ,hs,a⟩ := l ▸ x.property
  have t : AtPoint P.root ⟨n,Γ,hs,b⟩ := r ▸ y.property
  obtain ⟨u,v,eq⟩ := Motion.Established.equation.mp law
  have s' := Alternatives.exchange sorts types s t
  refine (at_ends r l).mpr ⟨.symm types,Motion.Established.equation.mpr ⟨t,s',?_⟩⟩
  exact .symm _ _ (Alternatives.equation (a := a) (b := ⟨a.type,b.value⟩)
    (c := ⟨b.type,a.value⟩) (d := b) (fun _ => Iff.rfl)
    ⟨types,.same _⟩ ⟨types,.same _⟩ rfl rfl eq)

theorem trans (sorts : P.Retypes) (one : Stationary x y) (two : Stationary y t) :
    Stationary x t := by
  obtain ⟨n,Γ,hs,a,b,first,mid,types,law⟩ := one
  obtain ⟨_,_,_,_,d,mid',last,types',law'⟩ := two
  cases mid.symm.trans mid'
  have all := types.trans types'
  have l : AtPoint P.root ⟨n,Γ,hs,a⟩ := first ▸ x.property
  have r : AtPoint P.root ⟨n,Γ,hs,d⟩ := last ▸ t.property
  obtain ⟨_,v,eq⟩ := Motion.Established.equation.mp law
  obtain ⟨_,_,eq'⟩ := Motion.Established.equation.mp law'
  have r' := Alternatives.exchange sorts (.symm all) r l
  refine (at_ends first last).mpr ⟨all,Motion.Established.equation.mpr ⟨l,r',.trans _ _ _ eq ?_⟩⟩
  exact Alternatives.equation (a := b) (b := ⟨b.type,d.value⟩) (c := ⟨a.type,b.value⟩)
    (d := ⟨a.type,d.value⟩) (fun _ => Iff.rfl)
    ⟨.symm types,.same _⟩ ⟨.symm types,.same _⟩ rfl rfl eq'

theorem answer (zero : Stationary x y)
    (asked : observe q.val = .path x.val y.val) : P.closed q := by
  obtain ⟨n,Γ,hs,a,b,source,target,types,law⟩ := zero
  obtain ⟨l,r,eq⟩ := Motion.Established.equation.mp law
  have ready := (Motion.path_points (T := P.root) (q := ⟨n,Γ,hs,.path a ⟨a.type,b.value⟩⟩) rfl).mpr ⟨l,r⟩
  let base : P.Claim := ⟨_,ready⟩
  have proof := (P.found_iff _).mp (P.path_of_equation base rfl eq)
  obtain ⟨⟨_,_,_,g⟩,ok⟩ := q
  rw [source,target] at asked
  cases g with
  | path u v =>
    obtain ⟨p,h⟩ := PathPremises.Shape.path.inj asked
    cases p; cases h
    apply closed_of_shows _ proof
    apply Motion.Display.agrees_complete (ps := [(a.type,a.type),(a.value,a.value),
      (a.type,b.type),(b.value,b.value)]) _ (fun _ => Iff.rfl) rfl
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.same _,.same _,types,.same _⟩
  | _ => contradiction

#print axioms trans
#print axioms answer

end Stationary

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
