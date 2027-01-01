module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyCoverage

/-!
# What composes when one premise has several copies

The complete receiving evidence, source coverage, nested ancestry
and the top-level path always compose. A stronger reading merges all
later phases that use any of the copies into one path for the original
child. It exists precisely when those merged paths connect, recursively.
The factorization theorem separates the intermediate alignment check
from comparison of the proof trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

def Phase.identity : Phase := ⟨Image.identity,fun _ => Order.once⟩

theorem Phase.comp_id (d : Phase) : d.comp .identity = d := by
  have eq : (fun i => Order.comp (d.copies i) Order.once) = d.copies :=
    funext fun _ => Order.comp_once _
  exact congrArg (Phase.mk d.image) eq

theorem Phase.id_comp (d : Phase) : identity.comp d = d := by
  have eq : (fun i => Order.comp Order.once (d.copies i)) = d.copies :=
    funext fun _ => Order.once_comp _
  exact congrArg (Phase.mk d.image) eq

theorem Phase.assoc (d e f : Phase) : (d.comp e).comp f = d.comp (e.comp f) := by
  refine congrArg (Phase.mk ((d.comp e).comp f).image) ?_
  funext i
  exact Order.comp_assoc (d.copies i) (e.copies (d.image.plan.site i))
    (f.copies (e.image.plan.site (d.image.plan.site i)))

namespace Interpretation

def identity : Interpretation := ⟨id,.identity,[.identity]⟩

def comp (r s : Interpretation) : Interpretation :=
  ⟨s.term ∘ r.term,r.natural.comp s.natural,
    r.phases.flatMap fun d => s.phases.map d.comp⟩

theorem comp_id (r : Interpretation) : r.comp identity = r := by
  have eq : (r.phases.flatMap fun d => identity.phases.map d.comp) = r.phases := by
    induction r.phases <;> simp [identity,Phase.comp_id, *]
  exact congrArg (Interpretation.mk r.term r.natural) eq

theorem id_comp (r : Interpretation) : identity.comp r = r := by
  have eq : (identity.phases.flatMap fun d => r.phases.map d.comp) = r.phases := by
    have same : Phase.identity.comp = id := funext Phase.id_comp
    simp [identity,same]
  exact congrArg (Interpretation.mk r.term r.natural) eq

theorem assoc (r s t : Interpretation) : (r.comp s).comp t = r.comp (s.comp t) := by
  refine congrArg (Interpretation.mk _ ((r.comp s).comp t).natural) ?_
  simp only [comp,List.flatMap_assoc,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro d _
  apply List.flatMap_congr
  intro e _
  rw [List.map_map]
  exact List.map_congr_left fun f _ => Phase.assoc d e f

theorem steps_comp (r s : Interpretation) (c : Call) :
    (r.comp s).steps c = (r.steps c).flatMap s.steps := by
  simp only [steps,comp,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro d _
  rw [List.map_map]
  exact List.map_congr_left fun e _ => Phase.send_comp d e c

theorem expand (s : Interpretation) (cs : List Call) (x y : Pattern)
    (connected : follow x cs = some y) (each : ∀ c ∈ cs, s.Fits c) :
    follow (s.term x) (cs.flatMap s.steps) = some (s.term y) := by
  induction cs generalizing x with
  | nil =>
    cases Option.some.inj connected
    rfl
  | cons c cs ih =>
    obtain ⟨rfl,tail⟩ := cons_boundary connected
    rw [List.flatMap_cons,follow_append,(each c List.mem_cons_self).2,Option.bind_some]
    exact ih _ tail (fun _ m => each _ (List.mem_cons_of_mem _ m))

variable {r s : Interpretation} {v : View} {E F G : RelationEnv} {L K M : LanguageDef.Source} {a : Call}

theorem Fits.comp (left : r.Fits a) (next : ∀ c ∈ r.steps a, s.Fits c) :
    (r.comp s).Fits a := by
  unfold Fits
  rw [steps_comp]
  constructor
  · obtain ⟨c,hit⟩ := List.exists_mem_of_ne_nil _ left.1
    obtain ⟨d,mem⟩ := List.exists_mem_of_ne_nil _ (next c hit).1
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨c,hit,mem⟩)
  · exact expand s _ _ _ left.2 next

theorem factor (first : Sends v r E L F K a) :
    (∀ c ∈ r.steps a, Sends v s F K G M c) ↔
      (∀ d ∈ (r.comp s).phases, Maps v d E L G M a) ∧
      ∀ c ∈ r.steps a, Aligned v F K s c := by
  constructor
  · intro next
    refine ⟨?_,fun c h => (next c h).1⟩
    intro phase part
    obtain ⟨d,hd,hit⟩ := List.mem_flatMap.mp part
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
    exact (first.2 d hd).compose ((next _ (List.mem_map_of_mem hd)).2 e he)
  · rintro ⟨images,aligned⟩ c mem
    refine ⟨aligned c mem,?_⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    intro e he
    exact (first.2 _ hd).factor.mpr
      (images _ (List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem he⟩))

theorem preserves (first : Sends v r E L F K a)
    (next : ∀ c ∈ r.steps a, Sends v s F K G M c) :
    Covers v (r.comp s) E L a := by
  intro p occ
  obtain ⟨d,hd,q,track,atQ⟩ := first.survives occ
  obtain ⟨e,he,used⟩ := (next _ (List.mem_map_of_mem hd)).1.covers q atQ
  exact ⟨_,List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem he⟩,track.compose_use used⟩

theorem compose_iff (first : Sends v r E L F K a)
    (next : ∀ c ∈ r.steps a, Sends v s F K G M c) :
    Sends v (r.comp s) E L G M a ↔ Connected v E L (r.comp s) a :=
  ⟨fun h => h.1.connected,fun path =>
    ⟨aligned_iff.mpr ⟨path,preserves first next⟩,((factor first).mp next).1⟩⟩

theorem path (first : Sends v r E L F K a)
    (next : ∀ c ∈ r.steps a, Sends v s F K G M c) :
    (r.comp s).Fits a ∧ ∀ c ∈ (r.comp s).steps a, c.valid G M := by
  refine ⟨first.fits.comp (fun _ hit => (next _ hit).fits),?_⟩
  intro c mem
  obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
  exact (((factor first).mp next).1 d part).sound first.1.source

#print axioms assoc
#print axioms factor
#print axioms preserves
#print axioms compose_iff
#print axioms path

end Interpretation
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
