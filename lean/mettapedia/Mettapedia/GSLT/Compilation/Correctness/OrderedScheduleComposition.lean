module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSchedules

/-!
# Composition of schedules

The second stage addresses the selected ordinal after the first
stage. Thus different first-stage commitments can request different
second-stage subsequences for the same source premise. Induction
allows a family of such continuations sharing the exterior action,
then specializes it to ordinary composition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

def continuation (s : Schedule) (k : Layout → List Layout) (d : Layout) : Schedule :=
  {s with phases := k d}

def extend (r s : Schedule) (k : Layout → List Layout) : Schedule :=
  ⟨s.term ∘ r.term,r.natural.comp s.natural,
    r.phases.flatMap fun d => (k d).map d.comp⟩

def comp (r s : Schedule) := extend r s (fun _ => s.phases)

def descend (k : Layout → List Layout) (i n : Nat) (d : Layout) :=
  (k d).filter fun e => e.keep (d.image.plan.site i) (Layout.rank (d.keep i) n)

variable (r s : Schedule) (k : Layout → List Layout) (c : Call)

theorem extend_slot (i n : Nat) :
    (r.extend s k).slot i n = (r.slot i n).extend s (descend k i n) := by
  simp only [slot,extend]
  congr 1
  induction r.phases with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_map,List.filter_cons]
    by_cases h : d.keep i n <;>
      simp [h,Layout.comp,Layout.both,Function.comp_def,descend]

theorem steps_extend :
    (r.extend s k).steps c =
      r.phases.flatMap fun d => (s.continuation k d).steps (d.send c) := by
  simp only [steps,extend,List.map_flatMap]
  apply List.flatMap_congr
  intro d _
  rw [List.map_map]
  exact List.map_congr_left fun e _ => Layout.send_comp d e c

theorem steps_comp : (r.comp s).steps c = (r.steps c).flatMap s.steps := by
  rw [comp,steps_extend,steps,List.flatMap_map]
  rfl

theorem expanded (ds : List Layout) (x y : Pattern)
    (connected : follow x (ds.map fun d => d.send c) = some y)
    (each : ∀ d ∈ ds, (s.continuation k d).Fits (d.send c)) :
    follow (s.term x) (ds.flatMap fun d => (s.continuation k d).steps (d.send c)) =
      some (s.term y) := by
  induction ds generalizing x with
  | nil =>
    cases Option.some.inj connected
    rfl
  | cons d ds ih =>
    obtain ⟨rfl,tail⟩ := cons_boundary connected
    rw [List.flatMap_cons,follow_append]
    have first := (each d List.mem_cons_self).2
    change follow (s.term _) _ = some (s.term _) at first
    rw [first,Option.bind_some]
    exact ih _ tail (fun e he => each _ (List.mem_cons_of_mem _ he))

variable {r s k c} {v : View} {E F G : RelationEnv} {L K M : LanguageDef.Source}

theorem Fits.extend (h : r.Fits c)
    (next : ∀ d ∈ r.phases, (s.continuation k d).Fits (d.send c)) :
    (r.extend s k).Fits c := by
  unfold Fits
  rw [steps_extend]
  constructor
  · obtain ⟨a,hit⟩ := List.exists_mem_of_ne_nil _ h.1
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hit
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (next d hd).1
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨d,hd,hb⟩)
  · exact expanded s k c _ _ _ h.2 next

theorem Sends.extend (h : Sends v E L F K r c)
    (next : ∀ d ∈ r.phases, Sends v F K G M (s.continuation k d) (d.send c)) :
    Sends v E L G M (r.extend s k) c := by
  induction h generalizing k with
  | @node r c i xs seen sent fit total _ ih =>
    refine .node seen ?_ (fit.extend (fun d hd => (next d hd).fits)) ?_ ?_
    · intro u part
      obtain ⟨d,hd,part⟩ := List.mem_flatMap.mp part
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp part
      rw [Layout.send_comp,Layout.deliver_comp]
      exact (next d hd).issued (sent _ hd) he
    · intro n ms atN
      obtain ⟨d,hd,yes⟩ := total _ _ atN
      obtain ⟨e,he,keep⟩ := (next d hd).covered (sent d hd)
        (Layout.index _ _ atN yes)
      exact ⟨d.comp e,List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem he⟩,
        by simp [Layout.comp,Layout.both,yes,keep]⟩
    · intro n ms atN a mem
      rw [extend_slot]
      refine ih n ms atN a mem ?_
      intro d part
      obtain ⟨hd,yes⟩ := mem_slot.mp part
      have call : d.send a ∈ calls (ms.map d.mark) := by
        rw [Layout.calls_map]
        exact List.mem_map_of_mem mem
      exact (next d hd).child (sent d hd) (Layout.index _ _ atN yes) call

theorem Sends.compose (h : Sends v E L F K r c)
    (next : ∀ a ∈ r.steps c, Sends v F K G M s a) :
    Sends v E L G M (r.comp s) c :=
  h.extend (k := fun _ => s.phases) (fun _ hd => next _ (List.mem_map_of_mem hd))

#print axioms extend_slot
#print axioms steps_comp
#print axioms Sends.extend
#print axioms Sends.compose

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule
