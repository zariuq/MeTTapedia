module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenApplications

/-!
# The local test and the exact recursive assumptions

The test returns the ordered panels of the source proof. It computes
the receiving witnesses, checks their local reads, ensures coverage
and tests the path boundaries. It never calls a child. The remaining
obligations are indexed by the premise ordinal and by the ordinal of
the recursive call inside that premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

open EngineCoded.Schematic.Uniform
open Conversion (Claim Label rules dataOf)

variable {v : View} {r : Schedule} {E F : RelationEnv} {L K : LanguageDef.Source}
    {a c : Call} {i : Nat} {xs : List (List Mark)}

def header (v : View) (r : Schedule) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (a : Call) : Option (Nat × List (List Mark)) := do
  let (i,xs) ← panels v E L a
  guard (r.Fits a)
  guard (r.phases.all fun d => decide (panels v F K (d.send a) =
    some (d.image.plan.site i,d.deliver i xs)))
  guard (xs.zipIdx.all fun p => r.phases.any fun d => d.keep i p.2)
  return (i,xs)

theorem header_iff :
    header v r E L F K a = some (i,xs) ↔
      panels v E L a = some (i,xs) ∧ r.Fits a ∧
      (∀ d ∈ r.phases, panels v F K (d.send a) =
        some (d.image.plan.site i,d.deliver i xs)) ∧
      (∀ (n : Nat) ms, xs[n]? = some ms → ∃ d ∈ r.phases, d.keep i n) := by
  simp only [header,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨⟨j,ys⟩,seen,_,fit,_,sent,_,total,eq⟩
    cases eq
    have observed := passed sent
    have covered := passed total
    simp only [List.all_eq_true,decide_eq_true_eq,List.any_eq_true] at observed covered
    exact ⟨seen,passed fit,observed,fun n ms atN =>
      covered (ms,n) (List.mk_mem_zipIdx_iff_getElem?.mpr atN)⟩
  · rintro ⟨seen,fit,sent,total⟩
    have covered : xs.zipIdx.all (fun p => r.phases.any fun d => d.keep i p.2) := by
      simp only [List.all_eq_true,List.any_eq_true]
      exact fun _ mem => total _ _ (List.mem_zipIdx_iff_getElem?.mp mem)
    refine ⟨(i,xs),seen,(),by simp [guard,fit],(),?_,(),by simp [guard,covered],rfl⟩
    simp [guard]
    exact sent

def Supplied (v : View) (r : Schedule) (E : RelationEnv) (L : LanguageDef.Source)
    (F : RelationEnv) (K : LanguageDef.Source) (i : Nat) (xs : List (List Mark)) : Prop :=
  ∀ (n : Nat) ms, xs[n]? = some ms → ∀ (j : Nat) c, (calls ms)[j]? = some c →
    Schedule.Sends v E L F K (r.slot i n) c

theorem join (ok : header v r E L F K a = some (i,xs)) (children : Supplied v r E L F K i xs) :
    Schedule.Sends v E L F K r a := by
  obtain ⟨seen,fit,sent,total⟩ := header_iff.mp ok
  refine .node seen sent fit total ?_
  intro n ms atN c mem
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
  exact children n ms atN j c atJ

theorem exact_domain :
    Schedule.accepts v r E L F K a ↔
      ∃ i xs, header v r E L F K a = some (i,xs) ∧ Supplied v r E L F K i xs := by
  rw [Schedule.accepts_iff]
  constructor
  · intro h
    cases h with
    | node seen sent fit total children =>
      exact ⟨_,_,header_iff.mpr ⟨seen,fit,sent,total⟩,fun n ms atN _ c atJ =>
        children n ms atN c (List.mem_of_getElem? atJ)⟩
  · rintro ⟨_,_,ok,supplied⟩
    exact join ok supplied

theorem Supplied.phase (h : Supplied v r E L F K i xs) {d : Layout} (part : d ∈ r.phases)
    (c : Call) (mem : c ∈ calls (d.deliver i xs).flatten) : c.valid F K := by
  obtain ⟨n,ms,atN,yes,q,member,rfl⟩ := d.call_in.mp mem
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp member
  exact (h n ms atN j q atJ).sound.2 _
    (List.mem_map_of_mem (Schedule.mem_slot.mpr ⟨part,yes⟩))

theorem Supplied.original (h : Supplied v r E L F K i xs)
    (c : Call) (mem : c ∈ calls xs.flatten) : c.valid E L := by
  obtain ⟨n,ms,atN,member⟩ := panel_mem.mp mem
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp member
  exact (h n ms atN j c atJ).sound.1

#print axioms exact_domain
#print axioms Supplied.phase

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
