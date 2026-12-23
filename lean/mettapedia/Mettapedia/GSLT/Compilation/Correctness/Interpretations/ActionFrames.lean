module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ChangesOfDisplay

/-!
# A local step admits conversions on either side

A proper step originates in a rule or in a context. The only other
way to obtain a step is to change its display. Both the context and
a compatible change of display preserve the ability to add equations.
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

open Relation (EqvGen)
open Motion (Established Query)

theorem local_equations {u v : Motion.Point P.root.judgments}
    (chain : EqvGen (PathConversion.equation observe (Established P)) u v) :
    (AtPoint P.root u ↔ AtPoint P.root v) ∧ ∀ (l : AtPoint P.root u) (r : AtPoint P.root v), P.sourceGraph.Equiv ⟨_,l⟩ ⟨_,r⟩ := by
  induction chain with
  | rel _ _ law =>
    obtain ⟨q,seen,ok,proof⟩ := law
    obtain ⟨l,r⟩ := Motion.equation_points P.root seen ok
    exact ⟨iff_of_true l r,fun _ _ => (P.law_iff ⟨q,ok⟩ seen).mpr proof⟩
  | refl => exact ⟨Iff.rfl,fun _ _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun l r => .symm _ _ (ih.2 r l)⟩
  | trans _ _ _ _ _ one two =>
    exact ⟨one.1.trans two.1,fun l r =>
      .trans _ _ _ (one.2 l (one.1.mp l)) (two.2 (one.1.mp l) r)⟩

private def Compatible (q : P.Claim) :=
  ∀ x y : P.State, observe q.val = .step x.val y.val → Framed x y

private theorem from_display (sorts : P.Retypes) (prior : Compatible r)
    (visible : Shows r q) : Compatible q := by
  obtain ⟨k,shown⟩ := visible
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := r
  obtain ⟨v,formed⟩ := q
  obtain ⟨h,ks,ps,rfl,facts,fields,all⟩ := Motion.Display.agrees_sound P.root shown
  intro x y seen
  cases h with
  | step c d =>
    cases g with
    | step a b =>
      cases fields
      obtain ⟨l,r⟩ := PathPremises.Shape.step.inj seen
      obtain ⟨one,two⟩ := (Motion.step_points P.root (q := ⟨_,Γ,hs,.step a b⟩) rfl).mp ok
      obtain ⟨u,v⟩ := (Motion.step_points P.root (q := ⟨_,Γ,ks,.step c d⟩) rfl).mp formed
      have ex : x = ⟨_,u⟩ := Subtype.ext l.symm
      have ey : y = ⟨_,v⟩ := Subtype.ext r.symm
      subst x y
      simp only [List.forall_mem_cons] at all
      exact Alternatives.around sorts facts ⟨all.1,all.2.1⟩ ⟨all.2.2.1,all.2.2.2.1⟩
        (prior ⟨_,one⟩ ⟨_,two⟩ rfl)
    | _ => contradiction
  | _ => contradiction

theorem LocalEdge.framed (sorts : P.Retypes) (step : P.LocalEdge x y) : Framed x y := by
  obtain ⟨q,seen,done⟩ := step
  suffices all : Compatible q from all x y ((P.view_step ..).mp seen)
  clear seen
  refine closed_induction (M := Compatible) ?_ ?_ done
  · intro p go x y shape
    have raw := Motion.advance_mono P.root
      (E := Established P) (fun _ ⟨ok,proof,_⟩ => ⟨ok,proof⟩) go
    rw [Motion.Advance,shape] at raw
    obtain ⟨u,v,left,⟨base,edge,inst⟩,right⟩ := raw
    have arrow := Motion.observed_step.mp edge
    have ok := (Motion.opened_children P.root _ inst).1
    obtain ⟨l,r⟩ := (Motion.step_points P.root arrow).mp ok
    have core := Framed.of_declared (P := P) (x := ⟨u,l⟩) (y := ⟨v,r⟩)
      (q := ⟨base,ok⟩) arrow inst
    exact core.compatible ((local_equations left).2 x.property l)
      ((local_equations right).2 r y.property)
  · intro p use granted prior x y shape
    rcases use with ⟨key,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · obtain ⟨child,ends⟩ := Bool.and_eq_true_iff.mp granted
      have here := (prior inner (List.mem_append_right _ List.mem_cons_self)).1
      dsimp only at ends
      split at ends
      · obtain rfl := of_decide_eq_true ends
        exact Framed.of_child shape (of_decide_eq_true child) here
      · have chain {zs : List P.Claim} (part : zs ⊆ before ++ inner :: after)
            {u v : Motion.Point P.root.judgments}
            (linked : PathPremises.follows (PathConversion.directed observe) u v
              (zs.map fun z => (z.val,false))) :
            EqvGen (PathConversion.equation observe (Established P)) u v := by
          refine (PathConversion.conversion_iff observe _ u v).mp ⟨_,linked,fun z mem => ?_⟩
          obtain ⟨z,found,rfl⟩ := List.mem_map.mp mem
          exact ⟨z.property,(prior z (part found)).1⟩
        unfold PathConversion.aligned at ends
        split at ends
        · rename_i _ _ a b outer middle
          obtain ⟨rfl,rfl⟩ := PathPremises.Shape.step.inj (shape.symm.trans (Motion.observed_step.mp outer))
          have original := Motion.observed_step.mp middle
          obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ends
          obtain ⟨l,r⟩ := (Motion.step_points P.root original).mp center.property
          have core := Framed.of_child (P := P) (q := center) (x := ⟨a,l⟩) (y := ⟨b,r⟩)
            original (of_decide_eq_true child) here
          exact core.compatible
            ((local_equations (chain (List.subset_append_left _ _) first)).2 x.property l)
            ((local_equations (chain (fun _ h => List.mem_append_right _
              (List.mem_cons_of_mem _ h)) last)).2 r y.property)
        · contradiction
    · obtain ⟨_,_,_,wrong,_⟩ := (P.conversion_iff .modulo p law).mp granted
      rw [shape] at wrong
      contradiction
    · obtain ⟨s,_,bad⟩ := (P.provider_iff .modulo p i j ps).mp granted
      obtain ⟨⟨_,_,_,g⟩,_⟩ := p
      cases g <;> first | contradiction | simp [Service.supports,Service.picks] at bad
    · exact from_display sorts (prior r List.mem_cons_self).2
        ⟨fuel,display_iff.mp granted⟩ x y shape
    · obtain ⟨_,_,bad⟩ := (P.congruence_iff .modulo p r i).mp granted
      obtain ⟨⟨_,_,_,g⟩,_⟩ := p
      cases g <;> contradiction

#print axioms LocalEdge.framed

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
