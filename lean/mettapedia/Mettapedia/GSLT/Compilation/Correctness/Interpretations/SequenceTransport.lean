module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.SequenceServices
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictChecks

/-!
# Transport of derivations containing path premises

Induct over the source derivation. A step is replaced by a segment,
possibly stationary, and a path premise by a single proof of the whole
path. This distinction matters when a path supplies an inference. Every
intermediate display is checked in the receiving presentation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Motion (observe Query InstanceAt Advance)
open Program (Reads Produced LocalEdge Sequence)
open Relation (EqvGen ReflTransGen)

variable {A B : Program} {a : ActionOf A B} {h : Hop} {k : Nat}

private theorem equations {x y : Motion.Point A.root.judgments}
    (chain : EqvGen (PathConversion.equation observe (Earlier a)) x y) (hx hy) :
    B.sourceGraph.Equiv (a.state ⟨x,hx⟩) (a.state ⟨y,hy⟩) := by
  have move : PositiveImages.Receives a (.any B) (Earlier a) :=
    fun _ ⟨ok,_,give⟩ => ⟨ok,fun yes => (give yes).read⟩
  exact (PositiveImages.equations_of move chain).2 hx hy

private theorem path (sorts : B.Retypes) {x y : Motion.Point A.root.judgments}
    (go : ReflTransGen (PathPremises.Edge observe (Earlier a)) x y) (hx hy) :
    Program.Travel (a.state ⟨x,hx⟩) (a.state ⟨y,hy⟩) := by
  induction go with
  | refl => exact .inl (.refl _)
  | tail _ edge ih =>
    obtain ⟨q,seen,ok,_,ready⟩ := edge
    have arrow := Motion.observed_step.mp seen
    obtain ⟨left,_⟩ := (Motion.step_points A.root arrow).mp ok
    have positiveHere : positive A ⟨q,ok⟩ :=
      positive_observed (by change observe q ≠ _; rw [arrow]; nofun)
    refine (ih left).trans sorts ((ready positiveHere).steps ?_).travel
    rw [ActionOf.shape]
    change (observe q).map _ = _
    rw [arrow]
    rfl

/-- A rule can expand to several steps while another rule consumes a
path under a binder. Inspect both possibilities at each occurrence,
using the same table of written choices throughout. -/
def sequenceRoots (a : ActionOf A B) (h : Hop) (k : Nat) : Bool :=
  (rewritePairs A h).toOption.any fun rows =>
    (List.finRange A.root.source.sites.length).all fun i =>
      checkAt a rows k i && retains a rows i || directAt a rows k i

theorem at_caller {q : A.Claim} (formed : B.root.Formed) (read : action h A B = some a.val)
    (checked : sequenceRoots a h k) (root : InstanceAt A.root (Earlier a) q.val) :
    Motion.Result B (a.claim q) := by
  obtain ⟨rows,_,every⟩ := written_rows checked
  obtain ⟨q,typed⟩ := q
  obtain ⟨i,n,Γ,hs,σ,rfl,ready⟩ := root
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp every i (List.mem_finRange _)) with run | one
  · obtain ⟨valid,active⟩ := Bool.and_eq_true_iff.mp run
    exact at_request formed valid active Γ hs σ ready typed
  · obtain ⟨image,_⟩ := direct_earlier read one
    exact direct_result image Γ hs σ ready typed

namespace SequenceData

variable (d : SequenceData a) (formed : B.root.Formed)

include d formed in
theorem permission (q : A.Claim) (use : A.Use) (granted : A.grants q use)
    (available : ∀ y ∈ A.premises use, Carried a y) :
    Produced B (a.claim q) := by
  rcases use with ⟨key,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
  · obtain ⟨child,ends⟩ := Bool.and_eq_true_iff.mp granted
    have core := d.place formed key center inner (of_decide_eq_true child)
      (available inner (List.mem_append_right _ List.mem_cons_self))
    dsimp only at ends
    split at ends
    · obtain rfl := of_decide_eq_true ends
      exact core
    · have chain {zs : List A.Claim} (part : zs ⊆ before ++ inner :: after)
          {u v : Motion.Point A.root.judgments}
          (linked : PathPremises.follows (PathConversion.directed observe) u v
            (zs.map fun z => (z.val,false))) :
          EqvGen (PathConversion.equation observe (Earlier a)) u v := by
        refine (PathConversion.conversion_iff observe _ u v).mp ⟨_,linked,fun z mem => ?_⟩
        obtain ⟨y,found,rfl⟩ := List.mem_map.mp mem
        exact ⟨y.property,available y (part found)⟩
      unfold PathConversion.aligned at ends
      split at ends
      · rename_i x y u v first second
        have outer := Motion.observed_step.mp first
        have middle := Motion.observed_step.mp second
        obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
        obtain ⟨hx,hy⟩ := (Motion.step_points A.root outer).mp q.property
        obtain ⟨hu,hv⟩ := (Motion.step_points A.root middle).mp center.property
        have run := core.steps (x := a.state ⟨u,hu⟩) (y := a.state ⟨v,hv⟩)
          (by rw [ActionOf.shape,middle]; rfl)
        exact .sequence (x := a.state ⟨x,hx⟩) (y := a.state ⟨y,hy⟩)
          (by rw [ActionOf.shape,outer]; rfl)
          (run.surround (Program.retypes_of_plain d.terms (scalar_heads d.scalar))
            (equations (chain (List.subset_append_left _ _) left) hx hu)
            (equations (chain (fun _ mem =>
              List.mem_append_right _ (List.mem_cons_of_mem _ mem)) right) hv hy))
      · contradiction
  · obtain ⟨_,x,y,path,equal⟩ := (A.conversion_iff .modulo q law).mp granted
    have applied := (B.conversion_iff .modulo (a.claim q) (a.claim law)).mpr
      ⟨rfl,a.val.point x,a.val.point y,by rw [ActionOf.shape,path];rfl,
        by rw [ActionOf.shape,equal];rfl⟩
    refine .direct (Program.closed_by_use applied ?_)
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact Relative.equation equal (available law List.mem_cons_self)
  · obtain ⟨s,here,served⟩ := (A.provider_iff .modulo q i j ps).mp granted
    obtain ⟨ts,l,r,source⟩ := projected_only d.projection (List.mem_of_getElem? here)
    simp [Service.supports,Service.picks,source] at served
  · have showSource : Program.Shows r q := ⟨fuel,Program.display_iff.mp granted⟩
    have answer := (available r List.mem_cons_self).2 (Permissions.shown showSource)
    exact answer.display d.terms d.scalar (d.display q r showSource)
  · obtain ⟨_,_,child⟩ := (A.congruence_iff .modulo q r i).mp granted
    obtain ⟨_,_,seen⟩ := equationContext_equation child
    exact .direct (d.field formed q r i granted
      (Relative.equation seen (available r List.mem_cons_self)))

variable (read : action h A B = some a.val) (checked : sequenceRoots a h k)

include d formed read checked in
theorem advance (q : A.Claim) (go : Advance A.root (Earlier a) q.val)
    (pos : positive A q) : Produced B (a.claim q) := by
  have straight (direct : Motion.Direct A.root (Earlier a) q.val) : Produced B (a.claim q) := by
    rcases q with ⟨v,ok⟩
    cases direct with
    | source inst => exact (at_caller (q := ⟨v,ok⟩) formed read checked inst).produced
    | assumption Γ hs x mem _ =>
      exact .direct (Program.closed_by_rule (.assumption _ _ _
        (List.mem_map_of_mem mem) (a.property.sequent ok)))
    | structural _ different _ =>
      rcases v with ⟨n,Γ,hs,g⟩
      cases g <;> first | cases different | cases pos
    | conversion Γ hs ty x y _ equal =>
      obtain ⟨left,right⟩ := Motion.equation_points A.root
        (q := ⟨_,Γ,hs,.equation ty x y⟩) rfl ok
      exact .direct ((B.law_iff _ rfl).mp (equations equal left right))
  cases seen : observe q.val with
  | ordinary | equation =>
    unfold Advance at go
    rw [seen] at go
    exact straight go
  | path x y =>
    unfold Advance at go
    rw [seen] at go
    obtain ⟨left,right⟩ := (Motion.path_points seen).mp q.property
    have run := path (Program.retypes_of_plain d.terms (scalar_heads d.scalar)) go left right
    exact .direct (run.answer (by rw [ActionOf.shape,seen]; rfl))
  | step x y =>
    unfold Advance at go
    rw [seen] at go
    obtain ⟨left,right⟩ := (Motion.step_points A.root seen).mp q.property
    obtain ⟨u,v,before,⟨t,edge,inst⟩,after⟩ := go
    have arrow := Motion.observed_step.mp edge
    have ok := (Motion.opened_children A.root _ inst).1
    obtain ⟨start,finish⟩ := (Motion.step_points A.root arrow).mp ok
    have hit := at_caller (q := ⟨t,ok⟩) formed read checked inst
    have action := hit.surround (x := a.state ⟨u,start⟩) (y := a.state ⟨v,finish⟩) (by
      rw [ActionOf.shape]; change (observe t).map _ = _; rw [arrow]; rfl)
    exact .sequence (x := a.state ⟨x,left⟩) (y := a.state ⟨y,right⟩)
      (by rw [ActionOf.shape,seen]; rfl)
      (.inl (action.surround (equations before left start) (equations after finish right)))

include d formed read checked

theorem supports : Supports a :=
  Relative.supports (result := Produced B) (fun _ proof => .direct proof)
    (fun _ plain result => result.answer plain.2)
    (d.advance formed read checked) (fun q u gr ps _ => d.permission formed q u gr ps)

theorem transport {q : A.Claim} (proof : A.closed q) (pos : positive A q) :
    Produced B (a.claim q) :=
  (Relative.derive [] ((A.derives_iff _ _).mpr proof) (by simp)
    (d.advance formed read checked) (fun p u gr ps _ => d.permission formed p u gr ps)).2 pos

theorem images : PositiveImages a (.any B) where
  site i _ Γ hs σ ready ok := by
    have lift (z) (known : Known a (.any B) z) : Earlier a z := by
      obtain ⟨typed,proof,_⟩ := known
      exact ⟨typed,fun _ => proof,fun pos => d.transport formed read checked proof pos⟩
    have instanceAt := Motion.instance_mono A.root lift
      (q := (Motion.applyAt (A.root.atIndex i) Γ hs σ).result)
      ⟨i,_,Γ,hs,σ,rfl,ready⟩
    exact (at_caller (q := ⟨_,ok⟩) formed read checked instanceAt).produced.read
  extra q use granted ready pos :=
    (d.transport formed read checked
      (Program.closed_by_use granted fun p mem => (ready p mem).1) pos).read

#print axioms at_caller
#print axioms supports
#print axioms transport
#print axioms images

end SequenceData
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
