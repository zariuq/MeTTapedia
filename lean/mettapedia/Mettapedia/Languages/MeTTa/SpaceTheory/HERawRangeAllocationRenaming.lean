module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryScanTransport
-- cbv/decide reduces Nat.repr in TypeReadSupply.freeSuffix
import all Init.Data.Repr

/-!
# One map for the two names of a generated range continuation

The return name is fresh relative to the already chosen result
name. Pairing them in that order preserves both pairings and the
incoming interface, even when the supplies use different counters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery (NameExtension)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry (Value)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReadCoordinates (extend_fresh_name)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry (Call)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation (rangeTemplate)

theorem allocate_related (p : Equiv.Perm String) (live : List String) (first second : Supply)
    (leftAvoid rightAvoid : List String)
    (left : live ⊆ leftAvoid ++ first.used) (right : live.map p ⊆ rightAvoid ++ second.used) :
    let a := allocate first leftAvoid
    let b := allocate second rightAvoid
    let exposed := a.names.returned :: a.names.result :: live
    ∃ next, NameExtension p live next exposed ∧
      next a.names.result = b.names.result ∧ next a.names.returned = b.names.returned ∧
      exposed ⊆ a.supply.used ∧ exposed.map next ⊆ b.supply.used := by
  let a := allocate first leftAvoid
  let b := allocate second rightAvoid
  let one := a.names.result :: live
  let two := a.names.returned :: one
  have leftFresh := allocate_avoids_and_remembers first leftAvoid
  have rightFresh := allocate_avoids_and_remembers second rightAvoid
  obtain ⟨mid,fixed,result⟩ := extend_fresh_name p live a.names.result b.names.result
    (fun present => leftFresh.1 (left present)) (fun present => rightFresh.1 (right present))
  have oneRight : one.map mid = b.names.result :: live.map p := by
    change mid a.names.result :: live.map mid = _
    rw [result, List.map_congr_left fixed]
  obtain ⟨next,kept,returned⟩ := extend_fresh_name mid one a.names.returned b.names.returned
    (fun present => leftFresh.2.1 ((List.mem_cons.mp present).elim (fun h => List.mem_cons.mpr (.inl h))
      (fun h => List.mem_cons_of_mem _ (left h))))
    (fun present => by
      rw [oneRight] at present
      apply rightFresh.2.1
      rcases List.mem_cons.mp present with atResult | earlier
      · exact List.mem_cons.mpr (.inl atResult)
      · exact List.mem_cons_of_mem _ (right earlier))
  have remains : next a.names.result = b.names.result := (kept _ List.mem_cons_self).trans result
  have stable : ∀ name ∈ live, next name = p name :=
    fun name seen => (kept name (List.mem_cons_of_mem _ seen)).trans (fixed name seen)
  refine ⟨next,⟨fun _ seen => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ seen),stable⟩,
    remains,returned,?_,?_⟩
  · rw [leftFresh.2.2.2]
    intro name seen
    rcases List.mem_cons.mp seen with rfl | earlier
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((List.mem_cons.mp earlier).elim
        (fun h => List.mem_cons.mpr (.inl h)) (fun h => List.mem_cons_of_mem _ (left h)))
  · have moved : two.map next = b.names.returned :: b.names.result :: live.map p := by
      change next a.names.returned :: next a.names.result :: live.map next = _
      rw [returned, remains, List.map_congr_left stable]
    rw [moved, rightFresh.2.2.2]
    intro name seen
    rcases List.mem_cons.mp seen with rfl | earlier
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((List.mem_cons.mp earlier).elim
        (fun h => List.mem_cons.mpr (.inl h)) (fun h => List.mem_cons_of_mem _ (right h)))

theorem template_renamed (p : Equiv.Perm String) (first second : Names) (call : Call)
    (space token : GroundedValue) (result : p first.result = second.result) (returned : p first.returned = second.returned) :
    template second (call.rename p) space token = (template first call space token).rename p := by
  simp only [template, rangeTemplate, Call.rename, Args.returnNativeInstruction, Args.nativeArguments, returnAtom,
    Value.rename_expression, List.map_cons, List.map_nil, Value.rename_symbol, Value.rename_grounded, Value.rename_ofAtom,
    Value.rename_var, result, returned]

theorem entrySyntax_renamed (p : Equiv.Perm String) (first second : Names) (call : Call)
    (space token : GroundedValue) (result : p first.result = second.result) (returned : p first.returned = second.returned) :
    entrySyntax second (call.rename p) space token = (entrySyntax first call space token).rename p := by
  simp only [entrySyntax, Value.rename_expression, List.map_cons, List.map_nil, Value.rename_symbol, Value.rename_var,
    ← template_renamed p first second call space token result returned, evalOperand, Call.rename, Value.rename_grounded, result]

namespace Controls

protected def first : Supply := ⟨["source","result#0"],0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.Controls (first)
protected def second : Supply := ⟨["source","ret#8"],7⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation.Controls (second)

theorem changed_counters_do_not_change_either_binders_meaning :
    let a := allocate first []
    let b := allocate second []
    (a.names.result == b.names.result) = false ∧ (a.names.returned == b.names.returned) = false ∧
      ∃ p : Equiv.Perm String, p "source" = "source" ∧
        p a.names.result = b.names.result ∧ p a.names.returned = b.names.returned := by
  refine ⟨by cbv,by cbv,?_⟩
  obtain ⟨p,scope,result,returned,_,_⟩ := allocate_related (Equiv.refl String) ["source"] first second [] []
    (by simp [first]) (by simp [second])
  exact ⟨p,scope.agrees "source" List.mem_cons_self,result,returned⟩

#print axioms changed_counters_do_not_change_either_binders_meaning

end Controls

#print axioms allocate_related
#print axioms entrySyntax_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation
