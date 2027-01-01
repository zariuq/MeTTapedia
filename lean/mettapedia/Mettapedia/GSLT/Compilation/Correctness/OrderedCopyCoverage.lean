module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyAddresses

/-!
# Provenance and coverage of the entire recursive application

Reading a receiving position backwards recovers a unique source
address. In the other direction, every source address must reach
some receiving phase. That requirement is independent of whether
the sequence of intermediate terms forms a connected path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source} {a c : Call}
    {d : Phase} {p q : Address}

theorem Maps.backward (h : Maps v d E L F K c) (occ : Occurs v F K (d.send c) q) :
    ∃ p, Occurs v E L c p ∧ Track d p q := by
  induction h generalizing q with
  | @node c i xs seen sent _ ih =>
    cases occ with
    | here hit atM =>
      cases Option.some.inj (hit.symm.trans sent)
      obtain ⟨_,_,atN,origin,_⟩ := Order.origin _ _ atM
      exact ⟨_,.here seen atN,.here origin⟩
    | nested hit atM atJ more =>
      cases Option.some.inj (hit.symm.trans sent)
      obtain ⟨n,ts,atN,origin,rfl⟩ := Order.origin _ _ atM
      rw [List.getElem?_map] at atJ
      obtain ⟨m,before,eq⟩ := Option.map_eq_some_iff.mp atJ
      cases m <;> try contradiction
      case step a =>
        cases Mark.step.inj eq
        obtain ⟨_,here,prior⟩ := ih _ _ atN origin.used _ (step_in before) more
        exact ⟨_,.nested seen atN before here,.nested origin prior⟩

theorem Maps.ancestor (h : Maps v d E L F K c) (occ : Occurs v F K (d.send c) q) :
    ∃! p, Occurs v E L c p ∧ Track d p q := by
  obtain ⟨p,atP,track⟩ := h.backward occ
  exact ⟨p,⟨atP,track⟩,fun _ other => h.unique other.1 atP other.2 track⟩

namespace Interpretation

def Covers (v : View) (r : Interpretation) (E : RelationEnv) (L : LanguageDef.Source) (c : Call) :=
  ∀ p, Occurs v E L c p → ∃ d ∈ r.phases, d.uses p

inductive Connected (v : View) (E : RelationEnv) (L : LanguageDef.Source) : Interpretation → Call → Prop
  | node {r : Interpretation} {c : Call} {i : Nat} {xs : List (List Mark)} :
      panels v E L c = some (i,xs) → r.Fits c →
      (∀ (n : Nat) ms, xs[n]? = some ms → ∀ a ∈ calls ms,
        Connected v E L (r.slot i n) a) → Connected v E L r c

variable {r : Interpretation}

theorem Aligned.connected (h : Aligned v E L r c) : Connected v E L r c := by
  induction h with | node seen fits _ _ ih => exact .node seen fits ih

theorem Aligned.covers (h : Aligned v E L r c) : Covers v r E L c := by
  induction h with
  | @node r c i xs seen _ all _ ih =>
    intro p occ
    cases occ with
    | here hit atN =>
      cases Option.some.inj (hit.symm.trans seen)
      exact all _ _ atN
    | nested hit atN atJ more =>
      cases Option.some.inj (hit.symm.trans seen)
      obtain ⟨d,part,used⟩ := ih _ _ atN _ (step_in atJ) _ more
      obtain ⟨here,active⟩ := mem_slot.mp part
      exact ⟨d,here,active,used⟩

theorem aligned_iff : Aligned v E L r c ↔ Connected v E L r c ∧ Covers v r E L c := by
  refine ⟨fun h => ⟨h.connected,h.covers⟩,?_⟩
  rintro ⟨path,all⟩
  induction path with
  | node seen fit _ ih =>
    refine .node seen fit (fun _ _ h => all _ (.here seen h)) ?_
    intro n ms atN a mem
    obtain ⟨j,atJ⟩ := step_index mem
    apply ih n ms atN _ mem
    intro p occ
    obtain ⟨d,part,used⟩ := all _ (.nested seen atN atJ occ)
    rw [Phase.uses] at used
    exact ⟨d,mem_slot.mpr ⟨part,used.1⟩,used.2⟩

theorem Sends.survives (h : Sends v r E L F K c) (occ : Occurs v E L c p) :
    ∃ d ∈ r.phases, ∃ q, Track d p q ∧ Occurs v F K (d.send c) q := by
  obtain ⟨d,part,used⟩ := h.1.covers _ occ
  exact ⟨d,part,(h.2 _ part).move occ used⟩

#print axioms Maps.ancestor
#print axioms aligned_iff
#print axioms Sends.survives

end Interpretation
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
