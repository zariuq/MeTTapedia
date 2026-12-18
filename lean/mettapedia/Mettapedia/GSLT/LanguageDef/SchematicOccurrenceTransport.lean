module

public import Mettapedia.GSLT.LanguageDef.SchematicMatchTransport
public import Mettapedia.GSLT.LanguageDef.ScopedMatchingMaps

/-!
# Binding sites under changes of symbols

The declaration at an occurrence refers to a binder position and a
tuple of object terms. A symbol map acts on the terms and fixes the
binder positions. It cannot turn a missing occurrence into a selected
one or place an escaping variable in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep RuleBinding DeclaredInstantiation ScopedEquationExecution
open ScopedMatchingMaps
open StructuralRenamingSemantics (mapBindings captureDepth_mapPattern)

variable (s : LanguageDefSymbolMap)

theorem loose (p : Pattern) : (mapPattern s p).looseBVarRange = p.looseBVarRange := by
  have same (d : ℕ) : (mapPattern s p).looseBVarRange ≤ d ↔ p.looseBVarRange ≤ d := by
    rw [← Pattern.isWellScopedAt_iff_looseBVarRange_le,isWellScopedAt_mapPattern,
      Pattern.isWellScopedAt_iff_looseBVarRange_le]
  exact Nat.le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)

mutual
theorem names : ∀ p : Pattern, (mapPattern s p).freeFvarNames = p.freeFvarNames
  | .bvar _ | .fvar _ => rfl
  | .lambda _ p | .multiLambda _ _ p => names p
  | .subst p t => congrArg₂ List.append (names p) (names t)
  | .apply _ xs => namesList xs
  | .collection k xs rest => by
    simp only [mapPattern, Pattern.freeFvarNames,namesList]

theorem namesList : ∀ xs, Pattern.freeFvarNamesList (mapPatternList s xs) = Pattern.freeFvarNamesList xs
  | [] => rfl
  | p :: ps => congrArg₂ List.append (names p) (namesList ps)
end

theorem lower {cut shift x y} (h : Substitution.lowerBVars? cut shift x = some y) :
    Substitution.lowerBVars? cut shift (mapPattern s x) = some (mapPattern s y) := by
  rw [Substitution.lowerBVars?_eq_some_iff] at h ⊢
  exact (mapPattern_liftBVars s _ _ _).symm.trans (congrArg (mapPattern s) h)

theorem move {d e x y} (h : moveBVars d e x = some y) :
    moveBVars d e (mapPattern s x) = some (mapPattern s y) := by
  unfold moveBVars at h ⊢
  split
  next ok =>
    rw [ite_eq_left ok] at h
    obtain rfl := Option.some.inj h
    rw [mapPattern_liftBVars]
  next bad =>
    rw [ite_eq_right bad] at h
    exact lower s h

theorem spine (d e : Nat) :
    (CaptureBindingSpec.captureSpine d e).map (mapPattern s) =
      CaptureBindingSpec.captureSpine d e := by
  simp [CaptureBindingSpec.captureSpine,List.map_map,Function.comp_def,mapPattern]

mutual
theorem first (x : String) : ∀ p, firstOccurrence? x (mapPattern s p) = firstOccurrence? x p
  | .fvar _ | .bvar _ => rfl
  | .lambda _ p | .multiLambda _ _ p => by simp only [mapPattern,firstOccurrence?,first x p]
  | .apply _ ps => firstList x 0 ps
  | .subst p t => by simp only [mapPattern,firstOccurrence?,first x p,first x t]
  | .collection _ xs _ => by
    simp only [mapPattern,firstOccurrence?,firstList x 0 xs]
    rw [mapPatternList_eq_map,List.length_map]

theorem firstList (x : String) : ∀ n ps,
    firstOccurrenceList? x n (mapPatternList s ps) = firstOccurrenceList? x n ps
  | _, [] => rfl
  | n, p :: ps => by
    simp only [mapPatternList,firstOccurrenceList?,first x p,firstList x (n+1) ps]
end

/-- Declarations agree at every position including nested premises.
Equation and rewrite identifiers come from different namespaces. -/
structure Image (a b : RewriteRule) : Prop extends RuleMaps s a b where
  premises : b.premises = a.premises.map (mapPremise s)
  bindings : b.bindings = a.bindings.map (mapRuleBindingSpec s)

theorem oriented (e : Equation) (dir : Orientation) :
    Image s (orientedRule e dir) (orientedRule (mapEquation s e) dir) :=
  ⟨orientedRule_maps s e dir,orientedRule_premises_map s e dir,orientedRule_bindings_map s e dir⟩

theorem declared (a : RewriteRule) : Image s a (mapRewriteRule s a) := by
  let e : Equation := ⟨a.name,a.typeContext,a.premises,a.left,a.right,a.bindings⟩
  have known := orientedRule_maps s e .forward
  exact ⟨⟨known.sites,known.binderDepths,known.names⟩,rfl,rfl⟩

variable {s} {a b : RewriteRule}

theorem Image.implicit (m : Image s a b) (spec : RuleBindingSpec) (x : String) :
    implicitCapture b (mapRuleBindingSpec s spec) x = implicitCapture a spec x := by
  have v : b.typeContext.any (fun u => u.1 == x) = a.typeContext.any (fun u => u.1 == x) := by
    simpa [List.any_map,Function.comp_def] using
      congrArg (fun l : List String => l.any (· == x)) m.names
  simp [implicitCapture,mapRuleBindingSpec,mapMetavariableOccurrence,
    List.any_map,Function.comp_def,v]

theorem Image.binding (m : Image s a b) (spec : RuleBindingSpec) (d : Nat) (x : String) :
    bindingArguments? b (mapRuleBindingSpec s spec) d x =
      (bindingArguments? a spec d x).map (List.map (mapPattern s)) := by
  unfold bindingArguments?
  rw [m.left,first]
  cases firstOccurrence? x a.left with
  | none => exact (congrArg some (spine s d d)).symm
  | some path => exact arguments?_map m.toRuleMaps _ _ _ _

theorem Image.declared (m : Image s a b) (spec : RuleBindingSpec) :
    Reads s (declaredReading a spec) (declaredReading b (mapRuleBindingSpec s spec)) := by
  intro x path d v w
  simp only [declaredReading,Option.bind_eq_bind,Option.bind_eq_some_iff]
  rintro ⟨ds,hds,args,hargs,value,read,params,chosen,output⟩
  rw [m.left,captureDepth_mapPattern,loose,m.binding,arguments?_map m.toRuleMaps,
    dependencies?_map,hds,hargs,chosen]
  refine ⟨_,rfl,_,rfl,_,recoverValue?_map s read,_,rfl,?_⟩
  rw [instantiateValue?_map]
  exact congrArg (Option.map (mapPattern s)) output

theorem Image.matcher (m : Image s a b) :
    Reads s (Inputs.schematic.leftValue a) (Inputs.schematic.leftValue b) := by
  intro x path d v w
  unfold Inputs.leftValue ruleReading
  rw [m.bindings]
  cases a.bindings with
  | none =>
    simp only [Option.map_none,Inputs.atBinding,m.left,captureDepth_mapPattern]
    exact move s
  | some spec =>
    simp only [Option.map_some,m.implicit]
    split
    · simp only [Inputs.atBinding,m.left,captureDepth_mapPattern]
      exact move s
    · exact m.declared spec x path d v w

theorem Image.matchLeft (m : Image s a b) (x : Pattern) :
    Included s (Inputs.schematic.matchLeft a x) (Inputs.schematic.matchLeft b (mapPattern s x)) := by
  unfold Inputs.matchLeft
  rw [m.left]
  exact term (agrees s) m.matcher [] 0 _ _

#print axioms Image.matchLeft

end Mettapedia.GSLT.LanguageDef.SchematicTransport
