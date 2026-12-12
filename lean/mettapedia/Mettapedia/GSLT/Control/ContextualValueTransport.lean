module

public import Mettapedia.GSLT.Control.AuthoredBindingTransport
public import Mettapedia.GSLT.LanguageDef.StructuralRenamingSemantics

/-! # Transport of contextual rule values and their occurrence substitutions

A rule supplies a dependency spine at an addressed occurrence. Both supplying
that spine and substituting the resulting arguments commute with structural
symbol maps. Binder indices, ambient context lengths and the order of the
dependency spine are preserved.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredBindingTransport
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution
open Mettapedia.GSLT.LanguageDef Mettapedia.GSLT.LanguageDef.StructuralRenamingSemantics
variable (f : LanguageDefSymbolMap)

private theorem lift_map (n : Nat) (a : Assignment) :
    lift n (mapPattern f ∘ a) = mapPattern f ∘ lift n a := by
  funext i
  by_cases h : i < n <;> simp [lift,h,mapPattern,mapPattern_liftBVars]

theorem substitute_map (p : Pattern) (a : Assignment) :
    substitute (mapPattern f ∘ a) (mapPattern f p) = mapPattern f (substitute a p) := by
  induction p using Pattern.inductionOn generalizing a with
  | hbvar | hfvar => rfl
  | happly c args ih =>
    simp only [mapPattern,substitute,substituteList_eq_map,mapPatternList_eq_map,List.map_map]
    exact congrArg (Pattern.apply _) (List.map_congr_left fun arg mem => ih arg mem a)
  | hcollection k es rest ih =>
    simp only [mapPattern,substitute,substituteList_eq_map,mapPatternList_eq_map,List.map_map]
    exact congrArg (fun xs => Pattern.collection k xs rest) (List.map_congr_left fun arg mem => ih arg mem a)
  | hlambda _ _ ih => simp only [mapPattern,substitute,lift_map,ih]
  | hmultiLambda _ _ _ ih => simp only [mapPattern,substitute,lift_map,ih]
  | hsubst _ _ left right => simp only [mapPattern,substitute,lift_map,left,right]

def mapValue (v : ContextualValue) : ContextualValue :=
  ⟨v.dependencies.map (mapTypeExpr f),v.ambient,mapPattern f v.body⟩

private theorem assignment_map (a : List Pattern) (arity depth : Nat) :
    occurrenceAssignment arity depth (a.map (mapPattern f)) = mapPattern f ∘ occurrenceAssignment arity depth a := by
  funext i
  by_cases h : i < arity
  · simp only [occurrenceAssignment,h,↓reduceIte,Function.comp_apply,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases a[i]? <;> rfl
  · simp [occurrenceAssignment,h,mapPattern]

theorem instantiate_map (v : ContextualValue) (ambient depth : Nat) (args : List Pattern) :
    instantiateValue? (mapValue f v) ambient depth (args.map (mapPattern f)) =
      (instantiateValue? v ambient depth args).map (mapPattern f) := by
  have sameScope : (args.map (mapPattern f)).all (fun a => a.isWellScopedAt (depth+ambient)) =
      args.all (fun a => a.isWellScopedAt (depth+ambient)) := by
    simp [List.all_map,Function.comp_def,isWellScopedAt_mapPattern]
  simp only [instantiateValue?,mapValue,List.length_map,sameScope,isWellScopedAt_mapPattern,assignment_map,substitute_map]
  split_ifs <;> rfl

/-- Instantiation at an actual authored site, including declaration refusals,
ambient mismatches and invalid arguments. -/
theorem instantiate_occurrence_map (r : RewriteRule) (spec : RuleBindingSpec) (name : String)
    (site : RulePatternSite) (path : List Nat) (v : ContextualValue) (ambient : Nat) :
    (do
      let d ← occurrenceDepthAtSite? (mapRewriteRule f r) site path
      let args ← arguments? (mapRewriteRule f r) (mapRuleBindingSpec f spec) name site path
      instantiateValue? (mapValue f v) ambient d args) =
    (do
      let d ← occurrenceDepthAtSite? r site path
      let args ← arguments? r spec name site path
      instantiateValue? v ambient d args).map (mapPattern f) := by
  rw [local_depth_map,arguments_map]
  cases occurrenceDepthAtSite? r site path <;> cases arguments? r spec name site path <;>
    first | rfl | exact instantiate_map ..

private def localIndex (depth : Nat) : Pattern → Option Nat
  | .bvar i => if i < depth then some i else none
  | _ => none

theorem spine_map (args : List Pattern) (depth : Nat) :
    variableSpine? depth (args.map (mapPattern f)) = variableSpine? depth args := by
  have indices : (args.map (mapPattern f)).mapM (localIndex depth) = args.mapM (localIndex depth) := by
    induction args with
    | nil => rfl
    | cons p ps ih =>
      have same : localIndex depth (mapPattern f p) = localIndex depth p := by cases p <;> rfl
      simp only [List.map_cons,List.mapM_cons,same,ih]
  exact congrArg (fun result : Option (List Nat) => result.bind (fun is => if is.Nodup then some is else none)) indices

/-- On a vocabulary embedding the matching side recovers precisely the
transported contextual value, including exact rejection of escaping variables. -/
theorem recover_map (inj : Function.Injective f.constructor) (ds : List TypeExpr) (ambient depth : Nat)
    (args : List Pattern) (target : Pattern) :
    recoverValue? (ds.map (mapTypeExpr f)) ambient depth (args.map (mapPattern f)) (mapPattern f target) =
      (recoverValue? ds ambient depth args target).map (mapValue f) := by
  have reflect (v : Option Pattern) : (v.map (mapPattern f) == some (mapPattern f target)) = (v == some target) := by
    cases v with
    | none => rfl
    | some p =>
      by_cases h : p = target
      · simp [h]
      · have diff : mapPattern f p ≠ mapPattern f target := fun eq => h (mapPattern_injective f inj eq)
        simp [h,diff]
  unfold recoverValue?
  simp only [isWellScopedAt_mapPattern,spine_map,List.length_map]
  split <;> try rfl
  cases hs : variableSpine? depth args with
  | none => rfl
  | some indices =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split <;> try rfl
    let recov := recoveryAssignment depth ds.length ambient indices
    let v : ContextualValue := ⟨ds,ambient,substitute recov target⟩
    have unchanged : mapPattern f ∘ recov = recov := by
      funext i; simp only [recov,recoveryAssignment,Function.comp_apply]; split_ifs <;> rfl
    have translated : substitute recov (mapPattern f target) = mapPattern f (substitute recov target) := by
      simpa only [unchanged] using substitute_map f target recov
    change (if instantiateValue? ⟨_,ambient,substitute recov (mapPattern f target)⟩ ambient depth _ == some _ then _ else _) = _
    rw [translated]
    change (if instantiateValue? (mapValue f v) ambient depth _ == some _ then some (mapValue f v) else none) = _
    rw [instantiate_map,reflect]
    change _ = (if instantiateValue? v ambient depth args == some target then some v else none).map (mapValue f)
    split <;> rfl

namespace Controls
def sortN := TypeExpr.base "N"
def site : RulePatternSite := .premise 0 1 0
def testRule : RewriteRule :=
  ⟨"observe",[("X",sortN)],[.forAll "xs" "u" (.scopedStep ⟨[sortN],sortN,
    .lambda "v" (.fvar "X"),.fvar "u"⟩)],.apply "Start" [],.apply "Stop" [],none⟩
def declared (i : Nat) : RuleBindingSpec :=
  ⟨[("X",[sortN,sortN])],[⟨"X",site,[0],[.bvar i,.bvar 0]⟩]⟩
def value : ContextualValue := ⟨[sortN,sortN],0,.apply "Pair" [.bvar 0,.bvar 1]⟩

/-- One binder comes from the scoped premise and one from its source pattern.
The swapped arguments survive renaming the constructor and sort. -/
theorem nested_exchange (f : LanguageDefSymbolMap) :
    admittedFor (mapRewriteRule f testRule) (mapRuleBindingSpec f (declared 1)) = true ∧
    (do
      let args ← arguments? (mapRewriteRule f testRule) (mapRuleBindingSpec f (declared 1)) "X" site [0]
      instantiateValue? (mapValue f value) 0 2 args) =
      some (.apply (f.constructor "Pair") [.bvar 1,.bvar 0]) := by
  rw [admission_map,arguments_map]
  refine ⟨by decide,?_⟩
  have raw : arguments? testRule (declared 1) "X" site [0] = some [.bvar 1,.bvar 0] := by decide
  rw [raw]
  exact instantiate_map f value 0 2 [.bvar 1,.bvar 0]

theorem escapes_nested_scope (f : LanguageDefSymbolMap) :
    admittedFor (mapRewriteRule f testRule) (mapRuleBindingSpec f (declared 2)) = false := by
  rw [admission_map]
  decide

end Controls
end Mettapedia.GSLT.Control.AuthoredBindingTransport
