module

public import Mettapedia.GSLT.Compilation.EvaluationScopedSource

/-! # Rigidity, source addresses and local scope of extracted arguments -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSource
open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts RuleBinding OccurrenceZipperAddress
open GeneralTypedSites (contextAddress)

private theorem names_around (c : OneHoleContext) : ∃ before after : List String, ∀ p : Pattern,
    (c.fill p).freeFvarNames = before ++ p.freeFvarNames ++ after := by
  induction c with
  | hole => exact ⟨[],[],by simp [OneHoleContext.fill]⟩
  | apply h pre c post ih =>
    obtain ⟨a,b,body⟩ := ih
    exact ⟨pre.flatMap Pattern.freeFvarNames ++ a,b ++ post.flatMap Pattern.freeFvarNames,
      by simp [OneHoleContext.fill,Pattern.freeFvarNames,body,List.append_assoc]⟩
  | lambda _ c ih | multiLambda _ _ c ih => simpa [OneHoleContext.fill,Pattern.freeFvarNames] using ih
  | substBody c arg ih =>
    obtain ⟨a,b,body⟩ := ih
    exact ⟨a,b ++ arg.freeFvarNames,by simp [OneHoleContext.fill,Pattern.freeFvarNames,body,List.append_assoc]⟩
  | substReplacement arg c ih =>
    obtain ⟨a,b,body⟩ := ih
    exact ⟨arg.freeFvarNames ++ a,b,by simp [OneHoleContext.fill,Pattern.freeFvarNames,body,List.append_assoc]⟩
  | collection k pre c post rest ih =>
    obtain ⟨a,b,body⟩ := ih
    exact ⟨pre.flatMap Pattern.freeFvarNames ++ a,b ++ post.flatMap Pattern.freeFvarNames ++ rest.toList,
      by simp [OneHoleContext.fill,Pattern.freeFvarNames,body,List.append_assoc]⟩

/-- Substituting any payload in either rigid context contributes precisely
the metavariable occurrences of the payload itself, in their original order. -/
theorem Endpoint.rigid {x : String} {p : Pattern} {c : OneHoleContext} (ok : Endpoint x p c) (t : Pattern) :
    (c.fill t).freeFvarNames = t.freeFvarNames := by
  obtain ⟨a,b,law⟩ := names_around c
  have count := congrArg List.length (law (.fvar x))
  rw [ok.2.1,ok.1] at count
  simp only [Pattern.freeFvarNames,List.length_cons,List.length_nil,List.length_append] at count
  obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
  obtain rfl : b = [] := List.length_eq_zero_iff.mp (by omega)
  simpa using law t

theorem Endpoint.zipper {x : String} {p : Pattern} {c : OneHoleContext} (ok : Endpoint x p c) :
    termZipperAt? p (contextAddress c) = some (x,c) := ok.2.1 ▸ zipper_fill c x

/-- Addresses used by the source syntax have the exact binder depths of
their contexts. Both spines supply one argument per declared dependency. -/
theorem spine_scopes {l : LanguageDef.Source} {r : RewriteRule} {q : Shape} (ok : Describes l r q) :
    occurrenceDepthAtSite? r .left (contextAddress q.left) = some (binderCount q.left) ∧
    occurrenceDepthAtSite? r .right (contextAddress q.right) = some (binderCount q.right) ∧
    q.capture.length = q.dependencies.length ∧ q.arguments.length = q.dependencies.length ∧
    q.arguments.all (fun a => a.isWellScopedAt (binderCount q.right)) = true := by
  obtain ⟨_,_,d,_,good,_,deps,L,R,_,args,_,_,use⟩ := ok
  have left := termZipperAt?_depth L.zipper 0
  have right := termZipperAt?_depth R.zipper 0
  have leftDepth : occurrenceDepthAtSite? r .left (contextAddress q.left) = some (binderCount q.left) := by
    simpa [occurrenceDepthAtSite?_left] using left
  have rightDepth : occurrenceDepthAtSite? r .right (contextAddress q.right) = some (binderCount q.right) := by
    simpa [occurrenceDepthAtSite?_right] using right
  obtain ⟨_,depL,lenL⟩ := arguments?_length args
  obtain ⟨_,depR,lenR⟩ := arguments?_length use
  obtain rfl := Option.some.inj (depL.symm.trans deps)
  obtain rfl := Option.some.inj (depR.symm.trans deps)
  exact ⟨leftDepth,rightDepth,by simpa using lenL,lenR,arguments?_local good use rightDepth⟩

#print axioms spine_scopes
#print axioms Endpoint.rigid
end Mettapedia.GSLT.Compilation.EvaluationScopedSource
