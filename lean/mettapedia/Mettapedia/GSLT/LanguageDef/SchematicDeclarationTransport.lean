module

public import Mettapedia.GSLT.LanguageDef.SchematicStepTransport
public import Mettapedia.OSLF.MeTTaIL.ConditionalEquations

/-!
# Admission of contextual applications respects symbol maps

The static reader checks declaration keys and binder scopes. The dynamic
reader also consults which names were available earlier. Both decisions
are unchanged when constructors are identified. In particular identification
cannot make a malformed binder address admissible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep RuleBinding EquationClosure
open ScopedMatchingMaps
open CaptureScope (CaptureAlike)

variable {s : LanguageDefSymbolMap} {a b : RewriteRule}

theorem admitted (m : RuleMaps s a b) (spec : RuleBindingSpec) :
    admittedFor b (mapRuleBindingSpec s spec) = admittedFor a spec := by
  have length : b.typeContext.length = a.typeContext.length := by
    simpa using congrArg List.length m.names
  have coverage :
      (b.typeContext.all fun v => spec.dependencies.any fun t => t.1 == v.1) =
      (a.typeContext.all fun v => spec.dependencies.any fun t => t.1 == v.1) := by
    simpa only [List.all_map,Function.comp_def] using
      congrArg (fun l => l.all (fun x => spec.dependencies.any fun t => t.1 == x)) m.names
  have each (o : MetavariableOccurrence) :
      (occurrenceDeclared b (mapMetavariableOccurrence s o) &&
        match dependencies? (mapRuleBindingSpec s spec) o.name,occurrenceDepthAtSite? b o.site o.path with
        | some ds,some depth =>
          (o.arguments.map (mapPattern s)).length == ds.length &&
            (o.arguments.map (mapPattern s)).all (fun t => t.isGroundAt depth)
        | _,_ => false) =
      (occurrenceDeclared a o &&
        match dependencies? spec o.name,occurrenceDepthAtSite? a o.site o.path with
        | some ds,some depth =>
          o.arguments.length == ds.length && o.arguments.all (fun t => t.isGroundAt depth)
        | _,_ => false) := by
    rw [occurrenceDeclared_map m,dependencies?_map,occurrenceDepthAtSite?_map m]
    cases dependencies? spec o.name <;> cases occurrenceDepthAtSite? a o.site o.path <;>
      simp [List.all_map,Function.comp_def,isGroundAt_mapPattern]
  simp only [admittedFor,m.names,length,mapRuleBindingSpec,List.length_map,List.map_map,List.all_map,
    List.any_map,Function.comp_def,coverage]
  congr 1
  apply congrArg (List.all spec.occurrences)
  funext o
  exact each o

theorem supplied_names (s : LanguageDefSymbolMap) (p : Premise) :
    supplied (mapPremise s p) = supplied p := by
  cases p <;> simp only [supplied,mapPremise,names,List.flatMap_map]

theorem locals (s : LanguageDefSymbolMap) (p : Premise) :
    Syntax.LanguageDef.Source.premiseForAllParams (mapPremise s p) =
      Syntax.LanguageDef.Source.premiseForAllParams p := by
  induction p <;> simp_all only [mapPremise,Syntax.LanguageDef.Source.premiseForAllParams]

theorem Image.earlierNames (m : Image s a b) (i j k : Nat) :
    earlier b i j k = earlier a i j k := by
  simp only [earlier,m.left,names,m.premises,← List.map_take,List.flatMap_map,supplied_names,
    List.getElem?_map]
  cases a.premises[i]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some,locals,quantifiedBody?_mapPremise]
    cases quantifiedBody? j p with
    | none => rfl
    | some q =>
      cases q <;> simp only [Option.map_some,mapPremise,← List.map_take,List.flatMap_map,names]

theorem Image.available (m : Image s a b) (o : MetavariableOccurrence) :
    RuleBinding.available b (mapMetavariableOccurrence s o) = RuleBinding.available a o := by
  have length : b.premises.length = a.premises.length := by rw [m.premises,List.length_map]
  simp only [RuleBinding.available,mapMetavariableOccurrence,occurrenceDepthAtSite?_map m.toRuleMaps,
    length,m.earlierNames,List.all_map,Function.comp_def,isGroundAt_mapPattern,
    isWellScopedAt_mapPattern,names]

theorem Image.explicit (m : Image s a b) (spec : RuleBindingSpec) :
    RuleMaps s (explicitPart a spec) (explicitPart b (mapRuleBindingSpec s spec)) where
  sites site := by
    have ok := m.sites site; cases site <;> exact ok
  binderDepths site := by
    have ok := m.binderDepths site; cases site <;> exact ok
  names := by
    let keeps : String → Bool := fun x => spec.dependencies.any (fun e => e.1 == x)
    have aux (l : List (String × TypeExpr)) :
        (l.filter (fun v => keeps v.1)).map Prod.fst = (l.map Prod.fst).filter keeps := by
      rw [List.filter_map]
      rfl
    simp only [explicitPart,mapRuleBindingSpec,List.any_map,Function.comp_def]
    exact (aux b.typeContext).trans
      ((congrArg (List.filter keeps) m.names).trans (aux a.typeContext).symm)

theorem Image.admittedCalls (m : Image s a b) (spec : RuleBindingSpec) :
    RuleBinding.admittedCalls b (mapRuleBindingSpec s spec) = RuleBinding.admittedCalls a spec := by
  let staticSites := spec.occurrences.filter (fun o => !(RuleBinding.available a o))
  have filtered :
      {mapRuleBindingSpec s spec with occurrences :=
        (mapRuleBindingSpec s spec).occurrences.filter (fun o => !(RuleBinding.available b o))} =
        mapRuleBindingSpec s {spec with occurrences := staticSites} := by
    simp only [mapRuleBindingSpec,List.filter_map,Function.comp_def,m.available,staticSites]
  have entries (o : MetavariableOccurrence) :
      (dependencies? (mapRuleBindingSpec s spec) o.name).any
          (fun ds => (o.arguments.map (mapPattern s)).length == ds.length) =
        (dependencies? spec o.name).any (fun ds => o.arguments.length == ds.length) := by
    rw [dependencies?_map]
    cases dependencies? spec o.name <;> simp
  unfold RuleBinding.admittedCalls
  dsimp only
  rw [m.names,filtered,admitted (m.explicit spec)]
  simp only [mapRuleBindingSpec,List.map_map,Function.comp_def,List.all_map,m.available,
    occurrenceDeclared_map m.toRuleMaps]
  congr 1
  apply congrArg (List.all spec.occurrences)
  funext o
  exact congrArg (fun p => !(RuleBinding.available a o) || occurrenceDeclared a o && p) (entries o)

theorem Image.needs (m : Image s a b) :
    needsAssignment .schematic b = needsAssignment .schematic a := by
  simp only [needsAssignment,m.bindings]
  cases a.bindings <;> simp only [Option.map_none,Option.map_some,Option.any_some,Option.any_none,
    admitted m.toRuleMaps,m.admittedCalls]

#print axioms admitted
#print axioms Image.needs

end Mettapedia.GSLT.LanguageDef.SchematicTransport
