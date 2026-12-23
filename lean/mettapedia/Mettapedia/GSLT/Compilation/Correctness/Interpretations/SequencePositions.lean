module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PositionSorts
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequencePlans
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OrdinaryServices

/-!
# Supplying a step at the required observation scale

A context can be filled at every intermediate term of the receiving
path. A projected service may ask for one proper step. The difference
of the endpoint sorts excludes every longer image at that service.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

namespace IndCompiler.Contextual.Program

open DependentJudgments
open FamilyReading.Receiving (positive one_sort fixedResults separating service_step scalarFields scalar_heads)
open Motion (AtPoint Endpoint)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (observe)
open PathPremises (Shape)

variable {P : Program} {x y : P.Claim} {i : Nat}

theorem close_child {k : Key} (inside : P.child k x.val = some y.val) (proof : P.closed y) :
    P.closed x := by
  refine closed_by_use (use := .inl (k,x,[],y,[])) ?_ ?_
  · simp [grants,allows,permits,inside]
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact proof

theorem Stationary.in_position {i : Nat} {X x Y y : P.State}
    (sorts : P.Retypes) (part : Parts i X x Y y) (common : SameFibre X Y)
    (quiet : Stationary x y) : Stationary X Y := by
  have law := quiet.equation part.level
  obtain ⟨s,p,n,Γ,hs,a,b,m,Δ,ks,u,v,here,port,hx,hy,h₁,h₂,inside⟩ := part.written
  have left : AtPoint P.root ⟨n,Γ,hs,a⟩ := hx ▸ X.property
  have right : AtPoint P.root ⟨n,Γ,hs,b⟩ := hy ▸ Y.property
  have types := (sameFibre_iff hx hy).mp common
  let c : Endpoint n := ⟨a.type,b.value⟩
  have fresh : AtPoint P.root ⟨n,Γ,hs,c⟩ :=
    Alternatives.exchange sorts (.computation (.symm _ _ types)) right left
  let Z : P.State := ⟨_,fresh⟩
  have view : Parts i X x Z y := by
    refine ⟨⟨n,Γ,hs,.step a c⟩,⟨m,Δ,ks,.step u v⟩,by rw [hx];rfl,
      by rw [h₁,h₂];rfl,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨s,here,Option.bind_eq_some_iff.mpr ⟨p,port,?_⟩⟩
    exact inside
  have level : Level X Z := (level_iff (b := c) hx rfl).mpr rfl
  have change : Stationary Z Y := by
    have same : Y = ⟨_,right⟩ := Subtype.ext hy
    rw [same]
    exact .of_related sorts ⟨.computation types,.same _⟩
  exact (Stationary.of_equation (view.convert level law)).trans sorts change

theorem Segment.in_position {i : Nat} {X x Y y : P.State}
    (sorts : P.Retypes) (change : P.Replaces i)
    (bound : ∀ {X x Y y : P.State}, Parts i X x Y y → SameFibre X Y)
    (part : Parts i X x Y y) (travel : Segment x y) : Segment X Y := by
  rcases travel with run | silent
  · exact .inl (run.in_position change bound part).localSteps
  · exact .inr (silent.in_position sorts part (bound part))

theorem service_result (ok : separating P) (plain : Motion.Display.plainTerms P.root)
    (empty : scalarFields P.root) (inside : P.child (.inr i) x.val = some y.val)
    (ready : positive P y → Produced P y) : Produced P x := by
  obtain ⟨s,t,seen,diff⟩ := service_step ok inside y.property
  have pos := FamilyReading.Receiving.positive_observed (q := y) (by rw [seen]; nofun)
  have proof := edge_closed seen (((ready pos).steps seen).single plain empty diff)
  exact .direct (close_child inside proof)

theorem position_result (formed : P.root.Formed) (sorts : fixedResults P) (retypes : P.Retypes)
    (fits : P.Replaces i)
    (inside : P.child (.inl i) x.val = some y.val)
    (ready : positive P y → Produced P y) : Produced P x := by
  obtain ⟨site,p,_,_,_,_,child⟩ := P.at_position inside
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := x
  obtain ⟨⟨m,Δ,ks,g'⟩,typed⟩ := y
  cases g with
  | step a b =>
    obtain ⟨_,_,_,_,_,_,_,_,inner⟩ := Port.child_step.mp child
    obtain ⟨_,_,goal⟩ := under_step _ inner
    cases g' with
    | step u v =>
      obtain ⟨hx,hy⟩ := (Motion.step_points P.root (x := ⟨n,Γ,hs,a⟩) (y := ⟨n,Γ,hs,b⟩) rfl).mp ok
      obtain ⟨hu,hv⟩ := (Motion.step_points P.root (x := ⟨m,Δ,ks,u⟩) (y := ⟨m,Δ,ks,v⟩) rfl).mp typed
      have travel := (ready rfl).steps (x := ⟨_,hu⟩) (y := ⟨_,hv⟩) rfl
      exact .sequence (x := ⟨_,hx⟩) (y := ⟨_,hy⟩) rfl
        (travel.in_position retypes fits (fun parts => one_sort formed sorts parts) ⟨_,_,rfl,rfl,inside⟩)
    | _ => contradiction
  | equation =>
    obtain ⟨_,_,_,_,_,_,_,eq⟩ := Port.child_equation.mp child
    cases eq
    exact .direct (close_child inside ((ready rfl).answer fun _ _ h => by contradiction))
  | _ => simp [Port.child] at child

end IndCompiler.Contextual.Program

#print axioms IndCompiler.Contextual.Program.position_result

end Mettapedia.GSLT.Compilation.Correctness
