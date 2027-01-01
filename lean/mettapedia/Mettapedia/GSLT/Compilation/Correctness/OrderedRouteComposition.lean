module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedRoutePrograms

/-!
# Exact composition of the emitted blocks

The common intermediate program is fixed. With an admitted first
interpretation, each next block exists precisely when the composite
works and the intermediate terms line up at every call. Under these
conditions the two computations agree as paths of complete proof
occurrences, including their intermediate states.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Route

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Engine (RelationEnv)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

variable {v : View} {E F G : RelationEnv} {L K M : LanguageDef.Source}
    {a : Call} {r s : Route}

theorem factor (first : Sends v r E L F K a) :
    (∀ c ∈ r.steps a, Sends v s F K G M c) ↔
      Sends v (r.comp s) E L G M a ∧ ∀ c ∈ r.steps a, Aligned v s F K c := by
  constructor
  · intro next
    exact ⟨first.compose next,fun c h => (sends_iff.mp (next c h)).1⟩
  · rintro ⟨whole,fit⟩ c mem
    refine sends_iff.mpr ⟨fit c mem,?_⟩
    obtain ⟨f,part,rfl⟩ := List.mem_map.mp mem
    intro g inS
    apply (first.phase part).factor.mp
    exact whole.phase (List.mem_flatMap.mpr ⟨f,part,List.mem_map_of_mem inS⟩)

def display {A : Stage} {x y : State A} (p : Trace A x y) :=
  (p.sites _).map (fun e => (e : Firing A).val)

theorem display_injective {A : Stage} {x y : State A} (p q : Trace A x y)
    (same : display p = display q) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons => contradiction
  | @cons x y z e h t ih =>
    cases q with
    | nil => contradiction
    | @cons _ w _ a k rest =>
      obtain ⟨first,tail⟩ := List.cons.inj same
      have eq : e = a := Subtype.ext first
      subst a
      have bound : y = w := congrArg Prod.snd (h.down.symm.trans k.down)
      subst w
      rw [ih rest tail]
      cases h
      cases k
      rfl

theorem display_append {A : Stage} {x y z : State A} (p : Trace A x y) (q : Trace A y z) :
    display (p.append _ q) = display p ++ display q := by
  unfold display
  erw [EventPath.sites_append,List.map_append]

variable {A B C : Stage} {x y : State A} {cs : List Call}

theorem expand (connected : follow x cs = some y)
    (ok : ∀ c ∈ cs, c.valid A.provider A.definition)
    (sent : ∀ c ∈ cs, Related v r A B c) :
    ∃ p, Action.walk (action v r A B) (gather A cs connected ok) = some p ∧
      display p = (cs.flatMap r.steps).map Call.event := by
  induction cs generalizing x with
  | nil =>
    cases Option.some.inj connected
    exact ⟨_,rfl,rfl⟩
  | cons c cs ih =>
    have head := sent c List.mem_cons_self
    have tail := cons_boundary connected
    obtain ⟨next,walk,seen⟩ := ih tail.2
      (fun d hd => ok d (List.mem_cons_of_mem _ hd))
      (fun d hd => sent d (List.mem_cons_of_mem _ hd))
    obtain ⟨d,start,w,finish⟩ := c
    have input : start = x := tail.1
    subst x
    have atZero : Related v r A B ⟨0,start,w,finish⟩ := by
      cases head with
      | node original images fit children =>
        refine .node original images ?_ children
        have same (fs : List Image) (z : Pattern) :
            follow z (fs.map (fun f => f.plan.send ⟨0,start,w,finish⟩)) =
              follow z (fs.map (fun f => f.plan.send ⟨d,start,w,finish⟩)) := by
          induction fs generalizing z with
          | nil => rfl
          | cons f fs rest =>
            simp only [List.map_cons,follow,Plan.send]
            split
            · exact rest _
            · rfl
        exact ⟨fun h => fit.1 (List.map_eq_nil_iff.mpr (List.map_eq_nil_iff.mp h)),
          (same _ _).trans fit.2⟩
    refine ⟨(block atZero).val.append _ next,?_,?_⟩
    · erw [gather,Action.walk.eq_2]
      simp only [action,Call.event,root,↓reduceIte,emit]
      erw [dite_eq_left (accepts_iff.mpr atZero),Option.bind_some,walk,Option.map_some]
    · erw [display_append,seen,List.flatMap_cons,List.map_append]
      have h : display (block atZero).val = (r.steps ⟨0,start,w,finish⟩).map Call.event :=
        (events atZero).1
      erw [h]
      simp only [steps,List.map_map]
      rfl

/-- Substitution of histories agrees literally with the composite
rule interpreter. The comparison sees the full ordered list of events. -/
theorem routed {x y : Pattern} {w : Witness}
    (first : Related v r A B ⟨0,x,w,y⟩)
    (next : ∀ c ∈ r.steps ⟨0,x,w,y⟩, Related v s B C c)
    (ok : Event.program A (root x w y)) :
    Action.walk (Action.compose (action v r A B) (action v s B C)) ((Call.mk 0 x w y).block A ok).val =
      Action.walk (action v (r.comp s) A C) ((Call.mk 0 x w y).block A ok).val := by
  have all : Related v (r.comp s) A C ⟨0,x,w,y⟩ := first.compose next
  obtain ⟨p,h,same⟩ := expand first.fits.2 first.sound next
  erw [Action.walk_comp,step first ok,Option.bind_some,step all ok]
  have result : p = (block all).val := by
    apply display_injective
    rw [same,← steps_comp]
    exact (events all).1.symm
  exact h.trans (congrArg some result)

#print axioms factor
#print axioms display_injective
#print axioms routed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Route
