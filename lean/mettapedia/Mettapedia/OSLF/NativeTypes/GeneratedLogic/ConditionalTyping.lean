module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ConditionalPayloads

/-!
# Every public firing field is typed at its displayed telescope

The alignment usefully holds with arbitrary later visits still pending.
This gives a direct induction through the ordered list of premises and
the members of a quantified guard, without postulating an association
between a repeated witness and a site.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open TypedOccurrences (Formation Sites Typing Demand)
open AuthoredStages.RuleObservations (positions)

open TypedOccurrences.WithTyping
open TypedFirings (visits portVisits childVisits memberVisits)
open TypedConversion (source premise premises)

variable {L : LanguageDef.Source} {S : Sites L} {env : RelationEnv} {J : Typing}

theorem endpoints {Γ a b s t w}
    (tr : Trace env L S J Γ a b s w t) : J Γ s a ∧ J Γ t b := by
  cases tr with
  | rule _ left _ _ _ _ right => exact ⟨left,right⟩

theorem final_eq {Γ Ω f before p d w final}
    (r : Port env L S J Γ Ω f before p d w final) :
    after before w = final := by
  cases r <;> rfl

theorem later {Γ Ω f before p d w final}
    (r : Port env L S J Γ Ω f before p d w final) (rest : List S.Site) :
    (childVisits r ++ rest).drop (positions w).length = rest := by
  rw [← AuthoredStages.RuleObservations.child_order r,List.length_map,List.drop_left]

mutual
  theorem source_sorted {Γ a b s t w} (r : Trace env L S J Γ a b s w t) (rest : List S.Site) :
      Sorted J (fields (source env S) Γ (visits r ++ rest) w) :=
    match r with
    | .rule i _ _ initial children _ _ => by
      rw [visits,List.cons_append,fields]
      exact (locals_sorted initial .captured).append (sequence_sorted children rest)
  termination_by structural r

  theorem action_sorted {Γ Ω f before p d w final}
      (r : Port env L S J Γ Ω f before p d w final) (rest : List S.Site) :
      Sorted J (action (source env S) Γ Ω before (premise env L f p) d (childVisits r ++ rest) w) :=
    match r with
    | .fresh .. => nil_sorted
    | .relation _ typed => by
      obtain ⟨values,read,valid⟩ := typed
      simp only [action,premise,read,Option.getD_some]
      exact args_sorted valid _
    | .call ends shape _ sent child _ _ => by
      obtain ⟨left,right⟩ := endpoints child
      have inside := source_sorted child rest
      cases shape <;> simp only [stepEndpoints,Option.some.injEq,Prod.mk.injEq] at ends
      all_goals
        obtain ⟨rfl,rfl⟩ := ends
        simp only [childVisits,action,premise,TypedConversion.call,sent,Option.map_some,Option.toList_some]
        exact ((nil_sorted.cons (role := .sent) left).append inside).append
          (nil_sorted.cons (role := .reply) right)
    | .each lookup _ children => by
      simp only [childVisits,action,premise,lookup]
      exact members_sorted children rest
  termination_by structural r

  theorem members_sorted {Γ Ω Λ f before x a p d elems ws}
      (r : Members env L S J Γ Ω Λ f before x a p d elems ws) (rest : List S.Site) :
      Sorted J (members (source env S) Γ Ω Λ before x a (premise env L f p) d
        (memberVisits r ++ rest) elems ws) :=
    match r with
    | .nil => nil_sorted
    | .cons _ typed head tail => by
      rw [memberVisits,List.append_assoc,members,later head]
      exact ((action_sorted head _).append (members_sorted tail rest)).cons typed
  termination_by structural r

  theorem sequence_sorted {Γ f locals before ps ds ws final}
      (r : Ports env L S J Γ f locals before ps ds ws final) (rest : List S.Site) :
      Sorted J (sequence (source env S) Γ locals before (premises env L f ps) ds
        (portVisits r ++ rest) ws) :=
    match r with
    | .nil _ => nil_sorted
    | .cons _ head typed tail => by
      simp only [portVisits,List.append_assoc,premises,sequence,later head,final_eq head]
      exact (action_sorted head _).append ((locals_sorted typed .returned).append (sequence_sorted tail rest))
  termination_by structural r
end

theorem fields_sorted {Γ a b s t w} (r : Trace env L S J Γ a b s w t) :
    Sorted J (fields (source env S) Γ (visits r) w) := by
  simpa using source_sorted r []

theorem compiled_sorted {Γ a b s t w ids}
    (r : TypedFirings.Fires (TypedFirings.compile env S) J Γ a b s w t ids) :
    Sorted J (fields (TypedConversion.machine (TypedFirings.compile env S)) Γ ids w) := by
  obtain ⟨tr,rfl⟩ := TypedFirings.exact_trace.mp r
  rw [TypedConversion.operations_exact]
  exact fields_sorted tr

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional
