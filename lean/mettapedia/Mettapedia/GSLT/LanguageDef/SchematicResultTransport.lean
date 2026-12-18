module

public import Mettapedia.GSLT.LanguageDef.SchematicApplicationTransport

/-!
# Transport of an instantiated result

A rule can use an implicit capture, an explicit application, or both.
The choice of how to instantiate its result depends on the argument
spines, not on the spelling of constructors. A constructor map cannot
turn a genuine object constructor into a bound variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep RuleBinding DeclaredInstantiation ScopedRuleMatching
open ScopedMatchingMaps
open StructuralRenamingSemantics (mapBindings find?_mapBindings)
open CaptureScope (CaptureAlike)
open SymbolMapPlaces (captureSitesOf_map_alike spineOccurrences_mapPattern)

variable (s : LanguageDefSymbolMap)

theorem isSpine (xs : Option (List Pattern)) (d e : Nat) :
    (xs.map (List.map (mapPattern s)) == some (CaptureBindingSpec.captureSpine d e)) =
      (xs == some (CaptureBindingSpec.captureSpine d e)) := by
  have reflect (ns : List Nat) (ps : List Pattern) :
      ps.map (mapPattern s) = ns.map (fun i => Pattern.bvar (e-d+i)) ↔
        ps = ns.map (fun i => Pattern.bvar (e-d+i)) := by
    induction ns generalizing ps with
    | nil => simp
    | cons h t ih =>
      cases ps with
      | nil => simp
      | cons p rest => cases p <;> simp [mapPattern,ih]
  cases xs with
  | none => rfl
  | some ps =>
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Option.map_some,Option.some.injEq,CaptureBindingSpec.captureSpine,reflect]

variable {s} {a b : RewriteRule} {u v : Pattern}

theorem Image.byCapture (m : Image s a b) : readsByCapture b = readsByCapture a := by
  have cap : CaptureAlike (captureSites b) (captureSites a) := by
    rw [captureSites,m.left,m.premises]
    exact captureSitesOf_map_alike s _ _
  have byName : captureOf b = captureOf a := funext fun x => by
    rw [captureOf,captureOf,cap]
  unfold readsByCapture
  rw [m.bindings,m.right]
  cases a.bindings with
  | none => simp only [Option.map_none,keepsCaptures,cap _,spineOccurrences_mapPattern]
  | some spec =>
    simp only [Option.map_some,byName,spineOccurrences_mapPattern,arguments?_map m.toRuleMaps,
      m.binding,cap _,isSpine]

theorem Image.computed (m : Image s a b) (spec : RuleBindingSpec) :
    computedResult b (mapRuleBindingSpec s spec) = computedResult a spec := by
  simp only [computedResult,m.byCapture,m.right,names,funext (m.implicit spec)]
  simp only [mapRuleBindingSpec,List.any_map,mapMetavariableOccurrence,Function.comp_def,names]

theorem mappedSupport (s : LanguageDefSymbolMap) (sites : CaptureAlike v u) (bs : Bindings) :
    support v (mapBindings s bs) = support u bs := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x,p⟩ := p
    simp only [support,mapBindings,List.map_cons,List.foldr_cons,sites _,loose] at ih ⊢
    rw [ih]

theorem Image.contextual (m : Image s a b) (sites : CaptureAlike v u) (spec d x t) :
    Supports (mapValue s) (contextualValue? a spec u d x t)
      (contextualValue? b (mapRuleBindingSpec s spec) v d x (mapPattern s t)) := by
  intro value h
  simp only [contextualValue?,sites _,loose,m.binding,dependencies?_map] at h ⊢
  split at h
  next ok =>
    rw [ite_eq_left ok]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨ds,read,args,given,w,chosen,eq⟩ := h
    cases eq
    simp only [read,given,Option.map_some,Option.bind_eq_bind,Option.bind_some,recoverValue?_map s chosen]
    rfl
  next => cases h

def Extends (s : LanguageDefSymbolMap) (A B : Assignment) :=
  ∀ x, Supports (mapValue s) (lookup A x) (lookup B x)

theorem Image.assignmentMore (m : Image s a b) (sites : CaptureAlike v u) (spec d bs) :
    Extends s (assignment a spec u d bs)
      (assignment b (mapRuleBindingSpec s spec) v d (mapBindings s bs)) := by
  intro x
  rw [lookup_assignment,lookup_assignment,find?_mapBindings]
  cases bs.find? (·.1 == x) with
  | none => exact fun _ h => by cases h
  | some p => exact m.contextual sites spec d x p.2

section Substitute

variable {A B : Assignment}

mutual

theorem substitute (m : Image s a b) (more : Extends s A B) (spec : RuleBindingSpec)
    (d : Nat) (site : RulePatternSite) (path : List Nat) (depth : Nat) : ∀ p,
    Supports (mapPattern s)
      (instantiateWith? Substitution.instantiateBVar a spec d site path depth A p)
      (instantiateWith? Substitution.instantiateBVar b (mapRuleBindingSpec s spec) d site path depth B
        (mapPattern s p))
  | .fvar x => by
    simp only [mapPattern,instantiateWith?,arguments?_map m.toRuleMaps]
    refine (more x).bind fun w => ?_
    cases arguments? a spec x site path with
    | none => exact fun _ h => by cases h
    | some args =>
      intro y h
      rw [Option.map_some,Option.bind_eq_bind,Option.bind_some,instantiateValue?_map]
      exact congrArg (Option.map (mapPattern s)) h
  | .bvar _ => Supports.pure rfl
  | .apply op args => by
    simp only [mapPattern,mapPatternList_eq_map,instantiateWith?]
    exact (substituteList m more spec d site path depth 0 args).bind fun xs => Supports.pure
      (by simp only [mapPattern,mapPatternList_eq_map])
  | .lambda _ t => (substitute m more spec d site (path ++ [0]) (depth+1) t).bind fun _ => Supports.pure rfl
  | .multiLambda k _ t => (substitute m more spec d site (path ++ [0]) (depth+k) t).bind fun _ => Supports.pure rfl
  | .subst t u => (substitute m more spec d site (path ++ [0]) (depth+1) t).bind fun body =>
      (substitute m more spec d site (path ++ [1]) depth u).bind fun arg =>
        Supports.pure (mapPattern_instantiateBVar s arg body)
  | .collection k xs rest => by
    simp only [mapPattern,instantiateWith?,mapPatternList_eq_map,List.length_map,arguments?_map m.toRuleMaps]
    refine (substituteList m more spec d site path depth 0 xs).bind fun ys => ?_
    cases rest with
    | none => exact Supports.pure (by simp only [mapPattern,mapPatternList_eq_map])
    | some x =>
      refine (more x).bind fun w => ?_
      cases arguments? a spec x site (path ++ [xs.length]) with
      | none => exact fun _ h => by cases h
      | some args =>
        simp only [Option.bind_eq_bind,Option.map_some,Option.bind_some,instantiateValue?_map]
        cases instantiateValue? w d depth args with
        | none => exact fun _ h => by cases h
        | some t =>
          cases t <;> try exact fun _ h => by cases h
          rename_i kind vals last
          cases last with
          | some => exact fun _ h => by cases h
          | none =>
            simp only [Option.map_some,Option.bind_some,mapPattern,mapPatternList_eq_map]
            split
            · exact Supports.pure (by simp only [mapPattern,mapPatternList_eq_map,List.map_append])
            · exact fun _ h => by cases h
termination_by structural p => p

theorem substituteList (m : Image s a b) (more : Extends s A B) (spec : RuleBindingSpec)
    (d : Nat) (site : RulePatternSite) (path : List Nat) (depth i : Nat) : ∀ ps,
    Supports (List.map (mapPattern s))
      (instantiateArgsWith? Substitution.instantiateBVar a spec d site path depth A i ps)
      (instantiateArgsWith? Substitution.instantiateBVar b (mapRuleBindingSpec s spec) d site path depth B
        i (ps.map (mapPattern s)))
  | [] => Supports.pure rfl
  | x :: xs => (substitute m more spec d site (path ++ [i]) depth x).cons (substituteList m more spec d site path depth (i+1) xs)
termination_by structural ps => ps
end

end Substitute

theorem Image.declaredResult (m : Image s a b) (spec : RuleBindingSpec) (bs : Bindings) :
    let l := Inputs.schematic.sites a
    let r := Inputs.schematic.sites b
    Supports (mapPattern s)
      (declaredReduct? a spec l (support l bs) bs)
      (declaredReduct? b (mapRuleBindingSpec s spec) r
        (support r (mapBindings s bs)) (mapBindings s bs)) := by
  dsimp only [declaredReduct?,reduct?,reductWith?]
  rw [mappedSupport s m.captures,m.right]
  exact substitute m (m.assignmentMore m.captures spec _ bs) spec _ .right [] 0 _

theorem Image.result (m : Image s a b) (role : Reserved s) (bs : Bindings) :
    Supports (mapPattern s) (ruleReduct? a bs .schematic)
      (ruleReduct? b (mapBindings s bs) .schematic) := by
  simp only [ruleReduct?,m.bindings]
  cases a.bindings with
  | none =>
    simp only [Option.map_none,m.right]
    exact applyMoved s m.captures _ _ _
  | some spec =>
    simp only [Option.map_some,m.computed]
    split
    · have frame : Frames s (outputFrame a spec) (outputFrame b (mapRuleBindingSpec s spec)) :=
        ⟨m.captures,.some m spec _ _ _ _,rfl⟩
      rw [m.right]
      exact frame.finish role bs [] 0 _
    · exact m.declaredResult spec bs

#print axioms Image.result

end Mettapedia.GSLT.LanguageDef.SchematicTransport
