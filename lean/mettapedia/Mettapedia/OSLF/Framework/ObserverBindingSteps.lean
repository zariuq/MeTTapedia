module

public import Mettapedia.OSLF.Framework.ObserverScopedExtension

/-!
# Issuing and inverting binder requests in the extended presentation

The projection packs the whole abstraction without opening it. Application
then matches the binder and eliminates one de Bruijn level, retaining all
outer levels. An arbitrary display name on the input lambda is accepted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Site

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {s : Site}
  {arguments : List Pattern} {nm : Option String} {body value : Pattern}

theorem projection_delivers (s : Site) (b : Bindings) :
    applyRuleBindings s.projection b =
      s.store (applyBindings b (projectionRule s.constructor s.arity s.index).right) := by
  rw [← applyRuleBindings_projectionRule]
  rfl

theorem projection_iff (clear : Isolated lang s.take s.projection)
    (bound : s.index < s.arity) (length : arguments.length = s.arity)
    (out : Pattern) :
    Step base lang (s.project arguments) out ↔
      out = s.store (arguments[s.index]'(length.symm ▸ bound)) := by
  refine (isolated_iff (base := base) clear rfl
    [.apply (argsLabel s.constructor) arguments] _).trans ?_
  constructor
  · rintro ⟨b,h,e⟩
    rw [← e, projection_delivers,
      projectionRule_delivers_of_match s.constructor bound length h]
  · rintro rfl
    obtain ⟨b,matchOk,read⟩ := projectionRule_exposes s.constructor bound length
    exact ⟨b,matchOk,(projection_delivers _ _).trans (congrArg s.store read)⟩

def argumentsFor (body value : Pattern) : Bindings := [("argument",value), ("body",body)]

theorem application_matches (s : Site) (nm : Option String) (body value : Pattern) :
    matchPattern s.application.left (s.invoke (s.store (.lambda nm body)) value) =
      [argumentsFor body value] := by
  simp only [application, invoke, store, matchPattern, matchArgs, beq_self_eq_true,
    Bool.and_self, List.length_cons, List.length_nil, ↓reduceIte]
  rfl

theorem application_result (s : Site) (body value : Pattern) :
    applyRuleBindings s.application (argumentsFor body value) =
      instantiateBVar value body := by
  change instantiateBVar (liftBVars 0 0 value) (liftBVars 0 0 body) = _
  rw [liftBVars_zero, liftBVars_zero]

theorem application_iff (clear : Isolated lang s.use s.application)
    (nm : Option String) (body value out : Pattern) :
    Step base lang (s.invoke (s.store (.lambda nm body)) value) out ↔
      out = instantiateBVar value body := by
  refine (isolated_iff (base := base) clear rfl [s.store (.lambda nm body),value] _).trans ?_
  have h : matchPattern s.application.left (.apply s.use [s.store (.lambda nm body),value]) =
      [argumentsFor body value] := application_matches _ _ _ _
  rw [h]
  simp only [List.mem_singleton, exists_eq_left, application_result, eq_comm]

/-- Every recognized site can be projected and invoked in the generated
extension. This direction imposes no conditions on competing rules. -/
theorem generated {cut : CollType} {opened bags : List String}
    (member : s ∈ sites lang opened) (length : arguments.length = s.arity)
    (arg : arguments[s.index]? = some (.lambda nm body)) (value : Pattern) :
    let extended := extend lang cut opened bags
    Step base extended (s.project arguments) (s.store (.lambda nm body)) ∧
      Step base extended (s.invoke (s.store (.lambda nm body)) value)
        (instantiateBVar value body) := by
  intro extended
  obtain ⟨pr,ap⟩ := binder_rules (cut := cut) (bags := bags) member
  constructor
  · have bound := (site_declared member).1
    obtain ⟨b,matched,read⟩ := projectionRule_exposes s.constructor bound length
    have step := step_of_premiseFree_match (base := base) pr rfl
      (source := s.project arguments) (bindings := b)
      (by rw [matchPatternForRule_eq_syntactic]; exact matched)
    have readAt : arguments[s.index]'(length.symm ▸ bound) = .lambda nm body :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans arg)
    rwa [applyBindingsForRule, applyBindingsForRuleUsing_empty, projection_delivers,
      read, readAt] at step
  · have step := step_of_premiseFree_match (base := base) ap rfl
      (source := s.invoke (s.store (.lambda nm body)) value)
      (bindings := argumentsFor body value)
      (by rw [matchPatternForRule_eq_syntactic,application_matches]; exact .head _)
    rwa [applyBindingsForRule, applyBindingsForRuleUsing_empty,application_result] at step

/-- Both administrative requests in one two-step observation. -/
def Observes (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (s : Site)
    (args : List Pattern) (value out : Pattern) : Prop :=
  ∃ stored, Step base lang (s.project args) stored ∧
    Step base lang (s.invoke stored value) out

theorem observes_iff (take : Isolated lang s.take s.projection)
    (use : Isolated lang s.use s.application)
    (bound : s.index < s.arity) (length : arguments.length = s.arity)
    (arg : arguments[s.index]? = some (.lambda nm body)) (value out : Pattern) :
    Observes base lang s arguments value out ↔ out = instantiateBVar value body := by
  have readAt : arguments[s.index]'(length.symm ▸ bound) = .lambda nm body :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans arg)
  unfold Observes
  simp only [projection_iff take bound length, readAt, exists_eq_left, application_iff use]

end Site

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

