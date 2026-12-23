module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.MovingColumns

/-!
# Applying field interpretations to derived permissions

A field equation consumes an equation. A position rule may also
consume a movement. We recover the slot from the source declaration
and pass precisely that observation to the receiving context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

variable {A B : Program} {n m : Nat} {a : ActionOf A B}

/-- Permissions are indexed by the original declarations. Position
numbers in an imported presentation need not agree with field indices. -/
structure Columns (a : ActionOf A B) : Prop where
  atField : ∀ c ∈ Column.columns A.root, Column.Carries a false c
  atSite : ∀ i c, atPosition A i = some c → Column.Carries a true c

def checkColumns (A : Program) (accept : Bool → Column → Bool) :=
  (Column.columns A.root).all (accept false) &&
    (List.range A.source.sites.length).all fun i => (atPosition A i).all (accept true)

theorem columns_of_check {test : Bool → Column → Bool} (yes : checkColumns A test)
    (read : ∀ {active c}, Column.Visible A c → test active c → Column.Carries a active c) :
    Columns a := by
  obtain ⟨fields,sites⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨fun c mem => read (Column.visible_field mem) (List.all_eq_true.mp fields c mem),?_⟩
  intro i c here
  obtain ⟨_,_,sel,_⟩ := Column.located here
  have found := List.all_eq_true.mp sites i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp sel).choose)
  rw [here,Option.all_some] at found
  intro X x Y y
  exact read (Column.visible_position here) found

namespace Columns

theorem movement (e : Columns a) (source : A.root.Formed) (fixed : fixedResults A)
    {i : Nat} {X x Y y : A.State} (seen : Parts i X x Y y) :
    Passage true (a.state x) (a.state y) (a.state X) (a.state Y) := by
  obtain ⟨c,site,o⟩ := Column.of_parts seen
  exact e.atSite i c site o (one_sort source fixed seen)

private theorem law {x y X Y : A.State} {q r : A.Claim}
    (whole : observe q.val = .equation X.val Y.val)
    (part : observe r.val = .equation x.val y.val)
    (lift : Stationary (a.state x) (a.state y) → Stationary (a.state X) (a.state Y))
    (given : B.closed (a.claim r)) : B.closed (a.claim q) := by
  have inner : observe (a.claim r).val = .equation (a.state x).val (a.state y).val := by
    rw [ActionOf.shape,part]; rfl
  have outer : observe (a.claim q).val = .equation (a.state X).val (a.state Y).val := by
    rw [ActionOf.shape,whole]; rfl
  have step := lift (Stationary.of_equation ((B.law_iff _ inner).mpr given))
  apply (B.law_iff _ outer).mp
  have level : Level X Y := by
    obtain ⟨⟨_,_,_,g⟩,_⟩ := q
    cases g <;> try contradiction
    obtain ⟨h,k⟩ := PathPremises.Shape.equation.inj whole
    exact (Program.level_iff h.symm k.symm).mpr rfl
  obtain ⟨w,h⟩ := level
  exact step.equation ⟨expand a.val.symbols w,by
    change a.val.point Y.val = _
    rw [h]; rfl⟩

theorem of_congruent (clear : Column.distinct B.root)
    (moves : ∀ c ∈ Column.columns A.root, Column.Congruent a c) {q r : Query A.root}
    (hq : Motion.Typed A.root q) (hr : Motion.Typed A.root r) (used : Column.Inside A.root q r)
    (proof : B.closed (a.claim ⟨r,hr⟩)) : B.closed (a.claim ⟨q,hq⟩) := by
  cases used with
  | @binder n Γ hs t b x y =>
    have inner := Column.binder_image a Γ hs t b x y
    obtain ⟨j,width,g⟩ := Column.permission clear inner
    refine Program.closed_by_use (B.congruence_iff .modulo (a.claim ⟨_,hq⟩)
        (a.claim ⟨_,hr⟩) j |>.mpr ⟨rfl,width,g⟩) fun p mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact proof
  | @field n Γ hs t x y c mem σ τ l r off m Δ ks b u v opened =>
    obtain ⟨V,W⟩ := Motion.equation_points A.root (x := ⟨_,Γ,hs,⟨t,x⟩⟩) (y := ⟨_,Γ,hs,⟨t,y⟩⟩) rfl hq
    obtain ⟨p,q⟩ := Motion.equation_points A.root (x := ⟨_,Δ,ks,⟨b,u⟩⟩) (y := ⟨_,Δ,ks,⟨b,v⟩⟩) rfl hr
    have o : Column.Opening c (P := A) ⟨_,V⟩ ⟨_,p⟩ ⟨_,W⟩ ⟨_,q⟩ := .atSlot σ τ l r off opened
    have pass := moves c mem o ⟨y,rfl⟩
    exact law (q := ⟨_,hq⟩) (r := ⟨_,hr⟩) rfl rfl pass proof

theorem field (e : Columns a) (h : Region B) {q r : Query A.root}
    (hq : Motion.Typed A.root q) (hr : Motion.Typed A.root r) (used : Column.Inside A.root q r)
    (proof : B.closed (a.claim ⟨r,hr⟩)) : B.closed (a.claim ⟨q,hq⟩) :=
  of_congruent h.distinct
    (fun c mem _ _ _ _ o same => (e.atField c mem o same.compatible).quiet) hq hr used proof

theorem position (e : Columns a) (source : A.root.Formed) (fixed : fixedResults A)
    {i : Nat} (q r : A.Claim) (used : A.child (.inl i) q.val = some r.val) (ready : Carried a r) :
    Program.Produced B (a.claim q) := by
  obtain ⟨site,p,here,active,_,_,child⟩ := A.at_position used
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := q
  obtain ⟨⟨m,Δ,ks,g'⟩,typed⟩ := r
  cases g with
  | step a₀ b =>
    obtain ⟨_,_,_,_,_,_,_,_,inner⟩ := Port.child_step.mp child
    obtain ⟨_,_,goal⟩ := under_step _ inner
    cases g' with
    | step u v =>
      obtain ⟨V,W⟩ := (Motion.step_points A.root (x := ⟨n,Γ,hs,a₀⟩) (y := ⟨n,Γ,hs,b⟩) rfl).mp ok
      obtain ⟨U,Z⟩ := (Motion.step_points A.root (x := ⟨m,Δ,ks,u⟩) (y := ⟨m,Δ,ks,v⟩) rfl).mp typed
      have part : Parts i (P := A) ⟨_,V⟩ ⟨_,U⟩ ⟨_,W⟩ ⟨_,Z⟩ := ⟨_,_,rfl,rfl,used⟩
      have travel := (ready.2 rfl).steps (x := a.state ⟨_,U⟩) (y := a.state ⟨_,Z⟩) rfl
      exact .sequence (x := a.state ⟨_,V⟩) (y := a.state ⟨_,W⟩) rfl
        ((e.movement source fixed part).move rfl travel)
    | _ => contradiction
  | equation t x y =>
    obtain ⟨_,_,_,⟨b,u⟩,⟨d,v⟩,inside,equal,eq⟩ := Port.child_equation.mp child
    cases eq
    cases equal
    obtain ⟨V,W⟩ := Motion.equation_points A.root (x := ⟨_,Γ,hs,⟨t,x⟩⟩) (y := ⟨_,Γ,hs,⟨t,y⟩⟩) rfl ok
    obtain ⟨U,Z⟩ := Motion.equation_points A.root (x := ⟨_,Δ,ks,⟨b,u⟩⟩) (y := ⟨_,Δ,ks,⟨b,v⟩⟩) rfl typed
    have part : Parts i (P := A) ⟨_,V⟩ ⟨_,U⟩ ⟨_,W⟩ ⟨_,Z⟩ := by
      refine ⟨⟨n,Γ,hs,.step ⟨t,x⟩ ⟨t,y⟩⟩,⟨m,Δ,ks,.step ⟨b,u⟩ ⟨b,v⟩⟩,rfl,rfl,?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨site,here,Option.bind_eq_some_iff.mpr ⟨p,active,inside⟩⟩
    exact .direct (law (q := ⟨_,ok⟩) (r := ⟨_,typed⟩) rfl rfl (e.movement source fixed part).quiet
      ((ready.2 rfl).answer fun _ _ h => by contradiction))
  | _ => simp [Port.child] at child

end Columns

#print axioms Columns.position
#print axioms Columns.field

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
