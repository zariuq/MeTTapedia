module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScheduleComposition

/-!
# The synchronous fragment

Selecting every premise at every phase recovers the original route
exactly. In particular no restriction is added to native proofs by
the premise boundary checks, even for nested quantified evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Route

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source} {a : Call}
    {r : Route} {s : Schedule} {i : Nat} {xs : List (List Mark)}

def schedule (r : Route) : Schedule := ⟨r.term,r.natural,r.phases.map Layout.full⟩

theorem slot (r : Route) (i n : Nat) : r.schedule.slot i n = r.schedule := by
  simp [schedule,Schedule.slot,List.filter_map,Function.comp_def,Layout.full]

theorem scheduled_steps (r : Route) (a : Call) : r.schedule.steps a = r.steps a := by
  simp [Schedule.steps,schedule,Route.steps,List.map_map,Function.comp_def,Layout.full_send]

theorem fits_iff : r.schedule.Fits a ↔ r.Fits a := by
  rw [Schedule.Fits,scheduled_steps];rfl

mutual
theorem width_image (p : Plan) : ∀ w, width (p.proof w) = width w
  | .forAll .. => by rw [Plan.proof,width,width,group_image p]
  | .base .. => rfl
  | .rule .. => rfl
  | .premiseStep .. => rfl

theorem group_image (p : Plan) : ∀ ws, groupWidth (p.proofs ws) = groupWidth ws
  | [] => rfl
  | w :: ws => by rw [Plan.proofs,groupWidth,groupWidth,width_image p,group_image p]
end

theorem cuts_image (f : Image) (ws : List Witness) (ms : List Mark) :
    cuts (f.plan.proofs ws) (ms.map f.mark) = (cuts ws ms).map (List.map f.mark) := by
  induction ws generalizing ms with
  | nil => rfl
  | cons w ws ih =>
    rw [Plan.proofs,cuts,cuts,width_image,←List.map_take,←List.map_drop,ih,List.map_cons]

theorem panels_image (f : Image) (seen : panels v E L a = some (i,xs))
    (sent : read v F K (f.plan.send a) = some (xs.flatten.map f.mark)) :
    panels v F K (f.plan.send a) = some (f.plan.site i,xs.map (List.map f.mark)) := by
  have observed := read_flatten seen
  have eq := seen
  rw [panels,observed,Option.map_some,Option.some.injEq] at eq
  rw [panels,sent,Option.map_some]
  obtain ⟨d,x,w,y⟩ := a
  cases w <;> try contradiction
  case rule j bs ws =>
    change (j,cuts ws xs.flatten) = (i,xs) at eq
    rw [Prod.mk.injEq] at eq
    obtain ⟨rfl,cuts_eq⟩ := eq
    change some (f.plan.site j,cuts (f.plan.proofs ws) (xs.flatten.map f.mark)) = _
    rw [cuts_image,cuts_eq]

theorem Sends.scheduled (h : Sends v r E L F K a) :
    Schedule.Sends v E L F K r.schedule a := by
  induction h with
  | @node c ms seen moved fit _ ih =>
    obtain ⟨i,xs,parts⟩ : ∃ i xs, panels v E L c = some (i,xs) := by
      rw [panels,seen,Option.map_some]
      exact ⟨_,_,rfl⟩
    obtain rfl := Option.some.inj (seen.symm.trans (read_flatten parts))
    refine .node parts ?_ (fits_iff.mpr fit) ?_ ?_
    · intro d part
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp part
      rw [Layout.full_send,Layout.full_deliver]
      exact panels_image f parts (moved f hf)
    · intro _ _ _
      obtain ⟨a,hit⟩ := List.exists_mem_of_ne_nil _ fit.1
      obtain ⟨f,hf,_⟩ := List.mem_map.mp hit
      exact ⟨Layout.full f,List.mem_map_of_mem hf,rfl⟩
    · intro n ts atN d mem
      rw [slot]
      exact ih d (panel_mem.mpr ⟨_,_,atN,mem⟩)

theorem scheduled_sends (h : Schedule.Sends v E L F K s a)
    (eq : s = r.schedule) : Sends v r E L F K a := by
  induction h with
  | @node s c i xs seen sent fit _ _ ih =>
    subst s
    refine .node (read_flatten seen) ?_ (fits_iff.mp fit) ?_
    · intro f part
      have out := read_flatten (sent (Layout.full f) (List.mem_map_of_mem part))
      rw [Layout.full_send,Layout.full_deliver,←List.map_flatten] at out
      exact out
    · intro d mem
      obtain ⟨n,ts,atN,hit⟩ := panel_mem.mp mem
      exact ih n ts atN d hit (slot r i n)

theorem schedule_iff :
    Schedule.Sends v E L F K r.schedule a ↔ Sends v r E L F K a :=
  ⟨fun h => scheduled_sends h rfl,Sends.scheduled⟩

theorem schedule_accepts :
    Schedule.accepts v r.schedule E L F K a = accepts v r E L F K a := by
  rw [Bool.eq_iff_iff,Schedule.accepts_iff,schedule_iff,accepts_iff]

#print axioms schedule_iff
#print axioms schedule_accepts

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Route
