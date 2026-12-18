module

public import Mettapedia.Logic.HOL.Embedding.ZFSetLiftedTraceProducts

/-!
# Descent of set-valued operations along a universe lift

Visible answers at lifted arguments need not determine a small trace.
On a declared small domain, membership in the lifted result fibers is
enough. On the whole lower universe the nonempty answers must also have
a common small support. The distinction concerns graphs, not arbitrary
programs for computing their entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.HOL.Embedding.ZFSetTraceDescent

open ZFSetUniverseLift ZFSetDependentProducts ZFSetTraceProducts
open ZFSetLiftedTraceProducts

universe u

noncomputable section

/-- The upper operation can be arbitrary away from the declared inputs.
Inside the domain it need not have been written as a lift. -/
theorem dependent_iff (A : ZFSet.{u}) (B : ZFSet.{u} → ZFSet.{u})
    (F : ZFSet.{u+1} → ZFSet.{u+1}) :
    (∃! t : Elements (tracePiSet A B),
      ∀ x ∈ A, lift (traceApp t.val x) = F (lift x)) ↔
    ∀ x ∈ A, F (lift x) ∈ lift (B x) := by
  constructor
  · rintro ⟨t,uses,_⟩ x hx
    rw [← uses _ hx]
    exact lift_mem_lift.mpr (traceApp_mem t ⟨x,hx⟩)
  · intro small
    have low (x : Elements A) :
        lift (lowerValue (F (lift x.val))) = F (lift x.val) := by
      obtain ⟨v,_,eq⟩ := mem_lift.mp (small _ x.property)
      exact lift_lowerValue (mem_carrierCode.mpr ⟨v,eq⟩)
    let f : (x : Elements A) → Elements (B x.val) := fun x =>
      ⟨lowerValue (F (lift x.val)), lift_mem_lift.mp (by rw [low x]; exact small _ x.property)⟩
    refine ⟨traceEncode f,?_,?_⟩
    · intro x hx
      change lift (traceValue (traceEncode f) ⟨x,hx⟩).val = _
      rw [trace_beta]
      exact low ⟨x,hx⟩
    · intro t h
      rw [← trace_eta t]
      apply congrArg traceEncode
      funext x
      exact Subtype.ext (lift_injective ((h _ x.property).trans (low x).symm))

end

/-- A trace is visible through its answers at the lower arguments. -/
def Represented (F : ZFSet.{u+1} → ZFSet.{u+1}) : Prop :=
  ∃ t : ZFSet.{u}, ∀ x : ZFSet.{u}, lift (traceApp t x) = F (lift x)

theorem no_pair {t x : ZFSet.{u}} (absent : x ∉ coordinates t) :
    traceApp t x = ∅ := by
  apply ZFSet.ext
  intro z
  exact ⟨fun h => False.elim (absent (pair_coordinates (mem_traceApp.mp h)).1), by simp⟩

/-- Separate smallness of values from smallness of support. -/
theorem represented_iff (F : ZFSet.{u+1} → ZFSet.{u+1}) :
    Represented.{u} F ↔ (∀ x : ZFSet.{u}, F (lift x) ∈ carrierCode.{u}) ∧
      ∃ bound : ZFSet.{u}, ∀ x ∉ bound, F (lift x) = ∅ := by
  constructor
  · rintro ⟨t,uses⟩
    refine ⟨fun x => mem_carrierCode.mpr ⟨_, uses x⟩,coordinates t,?_⟩
    intro x hx
    rw [← uses x,no_pair hx,lift_empty]
  · rintro ⟨small,bound,hb⟩
    let f := fun x : ZFSet.{u} => lowerValue (F (lift x))
    refine ⟨traceLam (graph bound f),?_⟩
    intro x
    by_cases h : x ∈ bound
    · rw [traceApp_graph_beta f h]
      exact lift_lowerValue (small x)
    · rw [traceApp_graph_outside f h,lift_empty,hb _ h]

/-- No one small support can exhaust the lower inputs. -/
theorem outside_both (a b : ZFSet.{u}) : ∃ x, x ∉ a ∧ x ∉ b := by
  refine ⟨a ∪ b,?_,?_⟩
  · intro h
    exact ZFSet.mem_irrefl _ (ZFSet.mem_union.mpr (.inl h))
  · intro h
    exact ZFSet.mem_irrefl _ (ZFSet.mem_union.mpr (.inr h))

/-- A compositionality criterion for sparse total lookup. In the
absence of a recorded output, lookup returns the empty set. -/
theorem compose_iff {F G : ZFSet.{u+1} → ZFSet.{u+1}}
    (first : Represented.{u} F) (second : Represented.{u} G) :
    Represented.{u} (G ∘ F) ↔ G ∅ = ∅ := by
  obtain ⟨sf,a,ha⟩ := (represented_iff _).mp first
  constructor
  · intro h
    obtain ⟨_,b,hb⟩ := (represented_iff _).mp h
    obtain ⟨x,xa,xb⟩ := outside_both a b
    simpa only [Function.comp_apply,ha _ xa] using hb x xb
  · intro z
    refine (represented_iff _).mpr ⟨?_,a,?_⟩
    · intro x
      obtain ⟨y,hy⟩ := mem_carrierCode.mp (sf x)
      rw [Function.comp_apply, ← hy]
      exact ((represented_iff _).mp second).1 y
    · intro x hx
      rw [Function.comp_apply,ha _ hx,z]

/-- Explicitly distinguish an observed empty result from a missing
row by retaining the declared domain. -/
structure Table where
  domain : ZFSet.{u}
  entries : ZFSet.{u}
  fallback : ZFSet.{u}

noncomputable def Table.lookup (t : Table.{u}) (x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if x ∈ t.domain then traceApp t.entries x else t.fallback

def Realizes (t : Table.{u}) (F : ZFSet.{u+1} → ZFSet.{u+1}) : Prop :=
  ∀ x : ZFSet.{u}, lift (t.lookup x) = F (lift x)

noncomputable def Table.ofFunction (domain fallback : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) :
    Table.{u} := ⟨domain,traceLam (graph domain f),fallback⟩

theorem Table.on_domain (a d : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) {x} (hx : x ∈ a) :
    (ofFunction a d f).lookup x = f x := by
  simp [ofFunction,lookup,hx,traceApp_graph_beta f hx]

theorem Table.outside {t : Table.{u}} {x} (hx : x ∉ t.domain) :
    t.lookup x = t.fallback := by
  simp [lookup,hx]

/-- The fallback is determined by the observed function, even though
one may record redundant rows. -/
theorem fallback_unique {t s : Table.{u}} {F : ZFSet.{u+1} → ZFSet.{u+1}}
    (ht : Realizes t F) (hs : Realizes s F) : t.fallback = s.fallback := by
  obtain ⟨x,xt,xs⟩ := outside_both t.domain s.domain
  rw [← Table.outside xt,← Table.outside xs]
  exact lift_injective ((ht x).trans (hs x).symm)

theorem table_iff (F : ZFSet.{u+1} → ZFSet.{u+1}) (d : ZFSet.{u}) :
    (∃ t : Table.{u}, t.fallback = d ∧ Realizes t F) ↔
    (∀ x : ZFSet.{u}, F (lift x) ∈ carrierCode.{u}) ∧
      ∃ bound : ZFSet.{u}, ∀ x ∉ bound, F (lift x) = lift d := by
  constructor
  · rintro ⟨t,rfl,h⟩
    exact ⟨fun x => mem_carrierCode.mpr ⟨_,h x⟩,t.domain,fun x hx => by
      rw [← h x,Table.outside hx]⟩
  · rintro ⟨small,a,support⟩
    let f := fun x : ZFSet.{u} => lowerValue (F (lift x))
    refine ⟨Table.ofFunction a d f,rfl,?_⟩
    intro x
    by_cases h : x ∈ a
    · rw [Table.on_domain a d f h]
      exact lift_lowerValue (small x)
    · rw [Table.outside (t := Table.ofFunction a d f) h,support x h]
      rfl

theorem Table.represented {t : Table.{u}} {F : ZFSet.{u+1} → ZFSet.{u+1}}
    (h : Realizes t F) : Represented.{u} F ↔ t.fallback = ∅ := by
  rw [represented_iff]
  constructor
  · intro sparse
    obtain ⟨p,hp,real⟩ := (table_iff F ∅).mpr (by simpa only [lift_empty] using sparse)
    exact (fallback_unique h real).trans hp
  · intro zero
    simpa only [lift_empty] using (table_iff F ∅).mp ⟨t,zero,h⟩

/-- Retain the first domain, including explicit empty results.
No enumeration of the larger universe is needed. -/
noncomputable def Table.thenDo (s t : Table.{u}) : Table.{u} :=
  ofFunction s.domain (t.lookup s.fallback) (t.lookup ∘ s.lookup)

theorem Table.comp_apply (s t : Table.{u}) (x : ZFSet.{u}) :
    (s.thenDo t).lookup x = t.lookup (s.lookup x) := by
  by_cases hx : x ∈ s.domain
  · exact Table.on_domain _ _ _ hx
  · rw [Table.outside (t := s.thenDo t) hx,Table.outside hx]
    rfl

theorem Table.compose {s t : Table.{u}} {F G : ZFSet.{u+1} → ZFSet.{u+1}}
    (hs : Realizes s F) (ht : Realizes t G) :
    Realizes (s.thenDo t) (G ∘ F) := by
  intro x
  rw [comp_apply,ht,hs,Function.comp_apply]

/-- Even the identity cannot be tabulated with one default over
the entire lower universe. On every small domain it has a trace. -/
theorem identity_boundary :
    (∀ a : ZFSet.{u}, ∃ t : ZFSet.{u}, ∀ x ∈ a, lift (traceApp t x) = lift x) ∧
    ¬ ∃ t : Table.{u}, Realizes t id := by
  constructor
  · intro a
    exact ⟨traceLam (graph a id),fun _ h => congrArg lift (traceApp_graph_beta id h)⟩
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx,ne⟩ := outside_both t.domain {t.fallback}
    have eq : t.lookup x = x := lift_injective (ht x)
    exact ne (ZFSet.mem_singleton.mpr (eq.symm.trans (Table.outside hx)))

/-- A fixed empty answer is small. A second table need only answer
at that one key for the composed default to be nonempty everywhere. -/
noncomputable def exceptional : ZFSet.{u+1} → ZFSet.{u+1} := by
  classical
  exact fun x => if x = ∅ then {∅} else ∅

theorem exceptional_case :
    Represented.{u} (fun _ => ∅) ∧ Represented.{u} exceptional.{u} ∧
    ¬ Represented.{u} (exceptional.{u} ∘ (fun _ => ∅)) := by
  have zero : Represented.{u} (fun _ => ∅) := by
    refine ⟨∅,fun x => ?_⟩
    rw [traceApp_empty,lift_empty]
  have next : Represented.{u} exceptional.{u} := by
    apply (represented_iff _).mpr
    constructor
    · intro x
      apply mem_carrierCode.mpr
      unfold exceptional
      split
      · exact ⟨{∅},by rw [lift_singleton,lift_empty]⟩
      · exact ⟨∅,lift_empty⟩
    · refine ⟨{∅},fun x h => ?_⟩
      have ne : lift x ≠ ∅ :=
        fun e => h (ZFSet.mem_singleton.mpr (lift_injective (e.trans lift_empty.symm)))
      simp [exceptional,ne]
  refine ⟨zero,next,fun h => ?_⟩
  have bad := (compose_iff zero next).mp h
  have member : (∅ : ZFSet.{u+1}) ∈ exceptional.{u} ∅ := by simp [exceptional]
  rw [bad] at member
  simp at member

end Mettapedia.Logic.HOL.Embedding.ZFSetTraceDescent
