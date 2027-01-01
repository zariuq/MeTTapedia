module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyPaths

/-!
# The origin of a nested premise occurrence

An address includes the rule and premise ordinals. Descending through
a quantified premise additionally records the mark index of the actual
child, so repeated members with equal requests remain distinct. A
target address has a unique ancestor in one phase. A composite address
factors through exactly one intermediate address.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

inductive Address where
  | here (rule premise : Nat)
  | nested (rule premise position : Nat) (tail : Address)
  deriving DecidableEq

def Phase.uses (d : Phase) : Address → Prop
  | .here i n => 0 < d.copies i n
  | .nested i n _ rest => 0 < d.copies i n ∧ d.uses rest

inductive Track (d : Phase) : Address → Address → Prop
  | here {i n m : Nat} :
      Order.Origin (d.copies i) n m → Track d (.here i n) (.here (d.image.plan.site i) m)
  | nested {i n m j : Nat} {left right : Address} :
      Order.Origin (d.copies i) n m → Track d left right →
      Track d (.nested i n j left) (.nested (d.image.plan.site i) m j right)

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source} {a c : Call}
    {d e : Phase} {p q r : Address}

namespace Track

theorem used (h : Track d p q) : d.uses p := by
  induction h with
  | here origin => exact origin.used
  | nested origin _ ih => exact ⟨origin.used,ih⟩

/-- A fixed source route may have many receiving occurrences. Once the
intermediate route is fixed, the ancestor chosen by a target ordinal
is unique within the given source rule. -/
theorem through (first : Track d p q) (next : Track e q r) : Track (d.comp e) p r := by
  induction first generalizing r with
  | here source =>
    cases next with
    | here dest => exact .here (Order.ancestry.mpr ⟨_,source,dest⟩)
  | nested source _ ih =>
    cases next with
    | nested dest tail => exact .nested (Order.ancestry.mpr ⟨_,source,dest⟩) (ih tail)

theorem comparison (h : Track (d.comp e) p r) :
    ∃! q, Track d p q ∧ Track e q r := by
  induction h with
  | here origin =>
    obtain ⟨j,left,right⟩ := Order.ancestry.mp origin
    refine ⟨_,⟨.here left,.here right⟩,?_⟩
    rintro q ⟨a,b⟩
    cases a
    cases b with
    | here last => rw [last.unique right]
  | nested origin _ ih =>
    obtain ⟨j,left,right⟩ := Order.ancestry.mp origin
    obtain ⟨q,⟨early,late⟩,unique⟩ := ih
    refine ⟨_,⟨.nested left early,.nested right late⟩,?_⟩
    rintro y ⟨a,b⟩
    cases a with
    | nested _ one =>
      cases b with
      | nested last two => rw [last.unique right,unique _ ⟨one,two⟩]

theorem compose_use (h : Track d p q) (second : e.uses q) : (d.comp e).uses p := by
  induction h with
  | here origin => exact Order.used_iff.mpr ⟨_,origin,second⟩
  | nested origin _ ih =>
    rw [Phase.uses] at second
    exact ⟨Order.used_iff.mpr ⟨_,origin,second.1⟩,ih second.2⟩

end Track

inductive Occurs (v : View) (E : RelationEnv) (L : LanguageDef.Source) : Call → Address → Prop
  | here {c : Call} {i n : Nat} {xs : List (List Mark)} {ms : List Mark} :
      panels v E L c = some (i,xs) → xs[n]? = some ms → Occurs v E L c (.here i n)
  | nested {c a : Call} {i n j : Nat} {xs : List (List Mark)} {ms : List Mark} {p : Address} :
      panels v E L c = some (i,xs) → xs[n]? = some ms → ms[j]? = some (.step a) →
      Occurs v E L a p → Occurs v E L c (.nested i n j p)

theorem step_in {ms : List Mark} {j : Nat} (h : ms[j]? = some (.step a)) :
    a ∈ calls ms := List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? h,rfl⟩

theorem step_index {ms : List Mark} (h : a ∈ calls ms) :
    ∃ j : Nat, ms[j]? = some (.step a) := by
  obtain ⟨m,hit,eq⟩ := List.mem_filterMap.mp h
  cases m <;> try contradiction
  cases eq
  exact List.mem_iff_getElem?.mp hit

theorem Maps.move (h : Maps v d E L F K c) (occ : Occurs v E L c p) (active : d.uses p) :
    ∃ q, Track d p q ∧ Occurs v F K (d.send c) q := by
  induction occ with
  | here seen atN =>
    rw [Phase.uses] at active
    exact ⟨_,.here (Order.first active),
      .here (h.received seen) (Order.index _ _ atN (Order.first active))⟩
  | nested seen atN atJ _ ih =>
    rw [Phase.uses] at active
    obtain ⟨_,track,atQ⟩ := ih (h.child seen atN active.1 (step_in atJ)) active.2
    exact ⟨_,.nested (Order.first active.1) track,
      .nested (h.received seen) (Order.index _ _ atN (Order.first active.1))
        (by rw [List.getElem?_map,atJ];rfl) atQ⟩

theorem Maps.unique (h : Maps v d E L F K c) (one : Occurs v E L c p) (two : Occurs v E L c q)
    (left : Track d p r) (right : Track d q r) : p = q := by
  induction one generalizing q r with
  | here seen atN =>
    cases left with
    | here prior =>
      cases two with
      | nested => cases right
      | here hit atM =>
        cases Option.some.inj (hit.symm.trans seen)
        cases right with
        | here other => rw [prior.unique other]
  | nested seen atN atJ _ ih =>
    cases left with
    | nested prior first =>
      cases two with
      | here => cases right
      | nested hit atM atK occur =>
        cases Option.some.inj (hit.symm.trans seen)
        cases right with
        | nested other last =>
          cases prior.unique other
          cases Option.some.inj (atN.symm.trans atM)
          cases Mark.step.inj (Option.some.inj (atJ.symm.trans atK))
          rw [ih (h.child seen atN prior.used (step_in atJ)) occur first last]

#print axioms Track.comparison
#print axioms Maps.move
#print axioms Maps.unique

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
