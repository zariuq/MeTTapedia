module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PositiveImages

/-!
# Transport of local permissions

A position names a child computation in its actual telescope. A
transition provider may require a proper step of that child, whereas
a congruence position can carry a whole path when intermediate terms
fit in the position. A table row only requests conversions of its
arguments. These different rules for using an image must survive even
if the arrow identifies two constructors.

Convertibility before and after a use, equations viewed as paths, and
changing the display of a path are consequences of these local checks.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open DependentJudgments IndCompiler.Contextual
open Relation (EqvGen)
open Motion (observe Query)
open Program (Reads Shows)

namespace IndCompiler.Contextual

/-- All premises of a service row are equations. A membership test
consumes no premise. -/
theorem Service.premise_equation {s : Service} {T : Motion.Theory} {i : Nat}
    {q : Query T} {ps : List (Query T)} (served : s.supports T q i ps)
    {p : Query T} (inside : p ∈ ps) :
    ∃ x y, observe p = .equation x y := by
  unfold Service.supports at served
  split at served
  · obtain ⟨_,accepted⟩ := Bool.and_eq_true_iff.mp served
    obtain ⟨_,_,ok⟩ := (Option.any_eq_true _ _).mp accepted
    obtain ⟨_,rfl⟩ := of_decide_eq_true ok
    obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp inside
    exact ⟨_,_,rfl⟩
  · have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp served).1
    cases empty
    contradiction

end IndCompiler.Contextual

namespace FamilyReading.Receiving

variable {A B : Program} {a : ActionOf A B}

/-- At a projected port the receiver can demand an actual local answer.
At a congruence position the receiving permission can instead be used
at successive intermediate terms. An erased step needs an equation
between the wholes at the same result sort. -/
inductive Placement (B : Program) (x y : B.Claim) : Prop where
  | direct (k : Program.Key) (inside : B.child k x.val = some y.val) (proof : B.closed y)
  | along (j : Nat) (inside : B.child (.inl j) x.val = some y.val)
      (room : B.Replaces j) (proof : Reads (.steady B) y)
  | converted {s t : B.State} (seen : observe x.val = .step s.val t.val)
      (same : B.sourceGraph.Equiv s t)

theorem Placement.reads {x y : B.Claim} (h : Placement B x y) : Reads (.any B) x := by
  cases h with
  | direct k inside proof =>
    refine .proved (Program.closed_by_use (use := .inl (k,x,[],y,[])) ?_ ?_)
    · simp [Program.grants,Program.allows,Program.permits,inside]
    · intro p mem
      obtain rfl : p = y := List.mem_singleton.mp mem
      exact proof
  | along j inside room proof =>
    have lifted : Reads (.steady B) x :=
      proof.at_position room inside fun parts one => parts.step one
    cases lifted with
    | proved done => exact .proved done
    | path seen go => exact .path seen go
    | step seen go => exact .step seen ((Program.Reading.steady B).path go)
  | converted seen same => exact .step seen (.of_conversion same)

/-- An image of a table may drop, reorder or repeat individual fields.
Each target conversion must come from an actual source conversion. -/
structure Services (a : ActionOf A B) : Prop where
  row : ∀ (x : A.Claim) i j ps, A.grants x (.inr (.inl (.inr (i,j,ps)))) →
    ∃ l m qs, B.grants (a.claim x) (.inr (.inl (.inr (l,m,qs)))) ∧
      ∀ z ∈ qs, ∃ y ∈ ps, z = a.claim y
  display : ∀ x y, Shows y x → Shows (a.claim y) (a.claim x)
  field : ∀ (x y : A.Claim) i, A.grants x (.inr (.inr (.inr i,y))) →
    ∃ j, B.grants (a.claim x) (.inr (.inr (.inr j,a.claim y)))

structure Permissions (a : ActionOf A B) : Prop extends Services a where
  place : ∀ k (x y : A.Claim), A.child k x.val = some y.val →
    Supplied a (.any B) y → Placement B (a.claim x) (a.claim y)

namespace Permissions

theorem equation {q : A.Claim} {s t} (seen : observe q.val = .equation s t)
    (ready : Supplied a (.any B) q) : B.closed (a.claim q) := by
  have shape := (a.shape q).trans (congrArg (fun o => o.map a.val.point) seen)
  exact (Reads.other_iff (by intro x y; rw [shape]; nofun) (by intro x y; rw [shape]; nofun)).mp
    (ready.2 (positive_observed (by rw [seen]; nofun)))

/-- A display relates claims of one kind, so also two inequalities. -/
theorem shown {x y : A.Claim} (h : Shows y x) (pos : positive A x) : positive A y := by
  obtain ⟨fuel,ok⟩ := h
  obtain ⟨⟨n,Γ,hs,g⟩,formed⟩ := y
  obtain ⟨q,good⟩ := x
  obtain ⟨k,_,_,rfl,_,written,_⟩ := Motion.Display.agrees_sound A.root ok
  cases g <;> first
    | rfl
    | (cases k <;> first
        | exact absurd pos Bool.false_ne_true
        | simp [Motion.fields] at written)

variable (laws : Permissions a)

include laws in
theorem grant (q : A.Claim) (use : A.Use) (granted : A.grants q use)
    (available : ∀ y ∈ A.premises use, Supplied a (.any B) y)
    (pos : positive A q) : Reads (.any B) (a.claim q) := by
  rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · obtain ⟨child,ends⟩ := Bool.and_eq_true_iff.mp granted
    have core := (laws.place k center inner (of_decide_eq_true child)
      (available inner (List.mem_append_right _ List.mem_cons_self))).reads
    dsimp only at ends
    split at ends
    · obtain rfl := of_decide_eq_true ends
      exact core
    · have chain {zs : List A.Claim} (part : zs ⊆ before ++ inner :: after)
          {u v : Motion.Point A.root.judgments}
          (linked : PathPremises.follows (PathConversion.directed observe) u v
            (zs.map fun z => (z.val,false))) :
          EqvGen (PathConversion.equation observe (Known a (.any B))) u v := by
        refine (PathConversion.conversion_iff observe _ u v).mp ⟨_,linked,fun z mem => ?_⟩
        obtain ⟨y,found,rfl⟩ := List.mem_map.mp mem
        exact ⟨y.property,available y (part found)⟩
      unfold PathConversion.aligned at ends
      split at ends
      · rename_i x y u v outer middle
        have outer := Motion.observed_step.mp outer
        have middle := Motion.observed_step.mp middle
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
        obtain ⟨hx,hy⟩ := (Motion.step_points A.root outer).mp q.property
        obtain ⟨hu,hv⟩ := (Motion.step_points A.root middle).mp center.property
        refine .step (x := a.state ⟨x,hx⟩) (y := a.state ⟨y,hy⟩)
          (by rw [ActionOf.shape,outer]; rfl) ((Program.Reading.any B).around
            ((PositiveImages.equations (chain (List.subset_append_left _ _) left)).2 hx hu)
            ((Reads.step_iff ?_).mp core)
            ((PositiveImages.equations (chain (fun _ mem =>
              List.mem_append_right _ (List.mem_cons_of_mem _ mem)) right)).2 hv hy))
        rw [ActionOf.shape,middle]
        rfl
      · contradiction
  · obtain ⟨_,x,y,path,equal⟩ := (A.conversion_iff .modulo q law).mp granted
    obtain ⟨left,right⟩ := (Motion.path_points path).mp q.property
    refine .path (x := a.state ⟨x,left⟩) (y := a.state ⟨y,right⟩)
      (by rw [ActionOf.shape,path]; rfl) (.of_conversion ((B.law_iff (a.claim law) ?_).mpr
        (equation equal (available law List.mem_cons_self))))
    rw [ActionOf.shape,equal]
    rfl
  · obtain ⟨s,_,served⟩ := (A.provider_iff .modulo q i j ps).mp granted
    obtain ⟨_,_,_,now,parents⟩ := laws.row q i j ps granted
    refine .proved (Program.closed_by_use now fun z mem => ?_)
    obtain ⟨p,hp,rfl⟩ := parents z mem
    obtain ⟨_,_,seen⟩ := Service.premise_equation served (List.mem_map_of_mem hp)
    exact equation seen (available p hp)
  · have h : Shows r q := ⟨fuel,Program.display_iff.mp granted⟩
    exact (available r List.mem_cons_self).2 (shown h pos) |>.displayed_any (laws.display q r h)
  · obtain ⟨_,now⟩ := laws.field q r i granted
    obtain ⟨_,_,child⟩ := (A.congruence_iff .modulo q r i).mp granted
    obtain ⟨_,_,seen⟩ := equationContext_equation child
    refine .proved (Program.closed_by_use now fun z mem => ?_)
    obtain rfl := List.mem_singleton.mp mem
    exact equation seen (available r List.mem_cons_self)

end Permissions
end FamilyReading.Receiving

end Mettapedia.GSLT.Compilation.Correctness
