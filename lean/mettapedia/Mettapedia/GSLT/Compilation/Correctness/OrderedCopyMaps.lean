module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyPhases

/-!
# Composition and exact factorization of copied evidence

One phase checks the selected local observations and recursively
checks every consumed child. If a premise is used several times,
the same child derivation is supplied at each occurrence, with a
separate test of each target position. Transport of this evidence
composes and factors before any comparison of path boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

inductive Maps (v : View) (d : Phase) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) : Call → Prop
  | node {c : Call} {i : Nat} {xs : List (List Mark)} :
      panels v E L c = some (i,xs) →
      panels v F K (d.send c) = some (d.image.plan.site i,d.deliver i xs) →
      (∀ (n : Nat) ms, xs[n]? = some ms → 0 < d.copies i n →
        ∀ a ∈ calls ms, Maps v d E L F K a) → Maps v d E L F K c

namespace Maps

variable {v : View} {d e : Phase} {E F G : RelationEnv} {L K M : LanguageDef.Source}
    {a c : Call} {i n m : Nat} {xs : List (List Mark)} {ms : List Mark}

theorem received (h : Maps v d E L F K c) (seen : panels v E L c = some (i,xs)) :
    panels v F K (d.send c) = some (d.image.plan.site i,d.deliver i xs) := by
  cases h with
  | node hit moved _ =>
    cases Option.some.inj (hit.symm.trans seen)
    exact moved

theorem child (h : Maps v d E L F K c) (seen : panels v E L c = some (i,xs))
    (atN : xs[n]? = some ms) (used : 0 < d.copies i n) (mem : a ∈ calls ms) :
    Maps v d E L F K a := by
  cases h with
  | node hit _ more =>
    cases Option.some.inj (hit.symm.trans seen)
    exact more _ _ atN used _ mem

theorem occurrence (h : Maps v d E L F K c) (seen : panels v E L c = some (i,xs))
    (atN : xs[n]? = some ms) (origin : Order.Origin (d.copies i) n m) :
    (panels v F K (d.send c)).bind (fun panel => panel.2[m]?) = some (ms.map d.mark) := by
  rw [h.received seen,Option.bind_some]
  exact Order.index _ _ atN origin

theorem preimage (h : Maps v d E L F K c) (seen : panels v E L c = some (i,xs))
    (atM : (panels v F K (d.send c)).bind (fun panel => panel.2[m]?) = some ms) :
    ∃! n, Order.Origin (d.copies i) n m ∧ ∃ ts, xs[n]? = some ts ∧ ts.map d.mark = ms := by
  rw [h.received seen,Option.bind_some] at atM
  obtain ⟨j,ts,atJ,prior,out⟩ := Order.origin _ _ atM
  exact ⟨j,⟨prior,ts,atJ,out⟩,fun _ other => other.1.unique prior⟩

theorem sound (h : Maps v d E L F K c) (ok : c.valid E L) : (d.send c).valid F K := by
  induction h with
  | @node c i xs seen sent _ ih =>
    obtain ⟨ms,hit,valid⟩ := (read_iff v E L c).mpr ok
    obtain rfl := Option.some.inj (hit.symm.trans (read_flatten seen))
    refine (read_iff v F K _).mp ⟨_,read_flatten sent,?_⟩
    intro b mem
    obtain ⟨n,ts,atN,yes,a,hit,rfl⟩ := d.call_in.mp mem
    exact ih _ _ atN yes a hit (valid a (panel_mem.mpr ⟨n,ts,atN,hit⟩))

theorem compose (left : Maps v d E L F K c) (right : Maps v e F K G M (d.send c)) :
    Maps v (d.comp e) E L G M c := by
  induction left with
  | @node c i xs seen sent _ ih =>
    refine .node seen ?_ ?_
    · rw [Phase.send_comp,Phase.deliver_comp]
      exact right.received sent
    · intro n ms atN yes a mem
      obtain ⟨m,origin,used⟩ := Order.used_iff.mp yes
      refine ih n ms atN origin.used a mem ?_
      apply right.child sent (Order.index _ _ atN origin) used
      rw [Phase.calls_map]
      exact List.mem_map_of_mem mem

theorem factor (left : Maps v d E L F K c) :
    Maps v e F K G M (d.send c) ↔ Maps v (d.comp e) E L G M c := by
  refine ⟨left.compose,?_⟩
  intro whole
  induction left with
  | @node c i xs seen sent _ ih =>
    have out := whole.received seen
    rw [Phase.send_comp,Phase.deliver_comp] at out
    refine .node sent out ?_
    intro m ms atM used b mem
    obtain ⟨n,ts,atN,origin,rfl⟩ := Order.origin _ _ atM
    rw [Phase.calls_map] at mem
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp mem
    exact ih n ts atN origin.used a prior
      (whole.child seen atN (Order.used_iff.mpr ⟨m,origin,used⟩) prior)

#print axioms preimage
#print axioms sound
#print axioms compose
#print axioms factor

end Maps
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
