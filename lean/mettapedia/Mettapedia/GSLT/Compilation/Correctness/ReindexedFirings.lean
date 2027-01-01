module

public import Mettapedia.GSLT.Compilation.Correctness.TypedFirings
public import Mettapedia.GSLT.Compilation.Correctness.TypedReindexing

/-!
# Relabeling preserves the complete list of fired occurrences

A map of occurrence families can add or omit evidence of term
formation. The list of visits changes pointwise along the map.
If a map is a section of another, the projection preserves and
reflects runs at a fixed list of original occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.SiteMap

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open TypedFirings (visits portVisits memberVisits childVisits Fires compile typing)

variable {l : LanguageDef.Source} {env : RelationEnv} {free : FreeTypeContext}
  {A B : Sites l}

theorem visits_rule (j : B.Site) {i : Fin l.rewrites.length} {f : Formation} {r : RewriteRule}
    {Γ : List TypeExpr} {s t : Pattern} {initial final : Bindings} {proofs : List Witness}
    (position : B.index j = i) (formation : B.formation j = f) (body : B.rule j = r)
    (source : HasType l free Γ s f.input)
    (matched : initial ∈ Inputs.schematic.matchLeft r s)
    (initially : Assigned l free Γ f.locals initial)
    (children : Ports env l B free Γ (Inputs.schematic.start r) f.locals
      initial r.premises f.premises proofs final)
    (made : ruleReduct? r final .schematic = some t)
    (target : HasType l free Γ t f.output) :
    visits (rule j position formation body source matched initially children made target) =
      j :: portVisits children := by
  subst i f r
  rfl

variable (f : SiteMap A B)

mutual
theorem visits_trace {Γ a b s w t} (r : Trace env l A free Γ a b s w t) :
    visits (f.trace r) = (visits r).map f.send :=
  match r with
  | .rule i src matched entered ps result tgt => by
    rw [trace]
    exact (visits_rule (f.send i) (f.position i) (f.formation i) (f.body i) src matched entered
      (f.ports ps) result tgt).trans (congrArg (List.cons _) (visits_ports ps))
termination_by structural r

theorem visits_port {Γ Ω atSite before p d w after} (r : Port env l A free Γ Ω atSite before p d w after) :
    childVisits (f.port r) = (childVisits r).map f.send :=
  match r with
  | .fresh .. => rfl
  | .relation .. => rfl
  | .call _ _ _ _ child _ _ => visits_trace child
  | .each _ _ children => visits_members children
termination_by structural r

theorem visits_members {Γ Ω Λ atSite before x a p d xs ws}
    (r : Members env l A free Γ Ω Λ atSite before x a p d xs ws) :
    memberVisits (f.members r) = (memberVisits r).map f.send :=
  match r with
  | .nil => rfl
  | .cons _ _ head tail => by
    rw [members,memberVisits,memberVisits,List.map_append,visits_port head,visits_members tail]
termination_by structural r

theorem visits_ports {Γ atSite locals before ps ds ws after}
    (r : Ports env l A free Γ atSite locals before ps ds ws after) :
    portVisits (f.ports r) = (portVisits r).map f.send :=
  match r with
  | .nil _ => rfl
  | .cons _ head _ tail => by
    rw [ports,portVisits,portVisits,List.map_append,visits_port head,visits_ports tail]
termination_by structural r
end

variable {Γ : List TypeExpr} {a b : TypeExpr} {s t : Pattern} {w : Witness} {ids : List A.Site}

theorem firing (h : Fires (compile env A) (typing l free) Γ a b s w t ids) :
    Fires (compile env B) (typing l free) Γ a b s w t (ids.map f.send) := by
  obtain ⟨proof,rfl⟩ := TypedFirings.recover h
  rw [← f.visits_trace]
  exact TypedFirings.issue _

theorem projects (g : SiteMap B A) (ret : Function.LeftInverse g.send f.send) :
    (∃ js, js.map g.send = ids ∧ Fires (compile env B) (typing l free) Γ a b s w t js) ↔
      ∃ tr : Trace env l A free Γ a b s w t, visits tr = ids := by
  constructor
  · rintro ⟨js,rfl,h⟩
    exact TypedFirings.recover (g.firing h)
  · rintro ⟨tr,rfl⟩
    refine ⟨_,?_,f.firing (TypedFirings.issue tr)⟩
    simp [List.map_map,show g.send ∘ f.send = id from funext ret]

end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.SiteMap

#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.SiteMap.projects
