module

public import Mettapedia.Languages.ProcessCalculi.CCS.RecursiveSteps
public import Mettapedia.OSLF.MeTTaIL.StructuredQueries
public import Mettapedia.OSLF.MeTTaIL.RigidSorts

/-!
# Recursive CCS in the presence of open replies

A body query repeats the constant and its arguments, then offers a sum of
guards. The name shared with a partner is a name variable, including when
the partner is itself a call and we are below a restriction. Its comparison
is exact. No such restriction is made on the binder displays in a returned
continuation or in the unconsumed alternative guards.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.CCS.Recursive

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open LinearCongruence StructuredQueries
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.Languages.ProcessCalculi.CCS.Blocks (ccsBlock)

namespace Scoped

def Process (s : Pattern) : Prop :=
  ∃ free bound, HasType ccsRecCalc free bound s (.base "Proc") ∧ isObjectPattern s

variable {definitions : List Definition} {s : Pattern} {i j : Inputs}

theorem member {xs : List Pattern} {tail : Option String} {c : Pattern}
    (inside : Process (.collection .hashBag xs tail)) (m : c ∈ xs) : Process c := by
  obtain ⟨free,bound,h,o⟩ := inside
  exact ⟨free,bound,members_of_bag (block := ccsBlock) h c m,bag_objects o c m⟩

/-- Only names are compared across different components. -/
theorem channel {guards : List Pattern} {label : String} {a p : Pattern}
    (admitted : admits definitions) (inside : Process s)
    (served : offers definitions s = some guards)
    (action : label = "CAct" ∨ label = "CCoAct")
    (hit : Pattern.apply label [a,p] ∈ guards) :
    ∀ v, a.AlphaEquiv v → a = v := by
  obtain ⟨_,_,h,o⟩ := inside
  have ty := (prefix_parts action (offers_guards_typed admitted h served _ hit)).1
  have obj := offers_guards_objects admitted o served _ hit
  have isName := name_variable ty (by simpa [isObjectPattern,isObjectPatternList] using
    (Bool.and_eq_true_iff.mp obj).1)
  rcases isName with ⟨n,rfl⟩ | ⟨x,rfl⟩ <;> intro v <;> cases v <;>
    simp [Pattern.AlphaEquiv,Pattern.eraseBinderMetadata]

private theorem atKey {x : String} {bs : Bindings} {v : Pattern} (held : bs.lookup x = some v) :
    applyBindings bs (.fvar x) = v := by
  obtain ⟨⟨y,a⟩,atKey,rfl⟩ := Option.map_eq_some_iff.mp held
  simp [applyBindings,atKey]

theorem bodyQuery {bs : Bindings} {k a op rest : String} {xs : List String} {name args : Pattern}
    (nameBound : bs.lookup k = some name) (argsBound : bs.lookup a = some args)
    (linear : (offering op xs rest).freeFvarNames.Nodup)
    (rigid : Rigid bs (offering op xs rest).freeFvarNames) :
    let ps := [Pattern.fvar k,.fvar a,offering op xs rest]
    ∀ ts ∈ builtinRelationTuples ccsRecCalc "Body" (ps.map (applyBindings bs)) ++
        (definitionsEnv definitions).tuples "Body" (ps.map (applyBindings bs)), Echoed bs ps ts := by
  intro ps ts m
  simp only [ps,builtin_body,List.nil_append,List.map_cons,List.map_nil,
    atKey nameBound,atKey argsBound,definitionsEnv_body] at m
  cases h : body definitions name args <;> simp only [h,List.not_mem_nil,List.mem_singleton] at m
  subst ts
  refine .input nameBound (.input argsBound (.result (offering_notVar op xs rest) ?_ linear rigid))
  simp [offering,binderFree,binderFreeList]
  clear ps rigid linear
  induction xs <;> simp [binderFreeList,binderFree, *]

theorem tau : LocalAgreement (definitionsEnv definitions) ccsRecCalc callTauRewrite s i j := by
  apply Replies.agreement (by decide +kernel) (by decide +kernel)
  intro bs hit
  obtain ⟨k,a,_,rfl⟩ := (call_match_iff "K" "A" (by decide) _ _).mp (matchPattern_sound hit)
  refine .query (bodyQuery (name := k) (args := a) rfl rfl (by decide +kernel) ?_) (fun _ _ => .nil)
  simp [Rigid,offering,Pattern.freeFvarNames,Pattern.freeFvarNamesList,Bindings.lookup]

theorem act (admitted : admits definitions) (inside : Process s) :
    LocalAgreement (definitionsEnv definitions) ccsRecCalc callActRewrite s i j := by
  apply Replies.agreement (by decide +kernel) (by decide +kernel)
  intro bs hit
  obtain ⟨xs,tail,u,hu,v,hv,k,a,guards,r,l,hl,ch,t,rfl,_,eq,taken,rfl⟩ :=
    (callAct_match_iff _ _).mp (matchPattern_sound hit)
  have component := member inside (List.mem_of_mem_eraseIdx (List.getElem_mem hv))
  rw [eq] at component
  have agree := channel admitted component (offers_sum _ _ _) (.inr rfl)
    (taken ▸ List.getElem_mem hl)
  refine .query (bodyQuery (name := k) (args := a) rfl rfl (by decide +kernel) ?_) (fun _ _ => .nil)
  simp [Rigid,offering,Pattern.freeFvarNames,Pattern.freeFvarNamesList,Bindings.lookup,callActBindings]
  exact fun u v eq => eq ▸ agree v

theorem coact (admitted : admits definitions) (inside : Process s) :
    LocalAgreement (definitionsEnv definitions) ccsRecCalc callCoActRewrite s i j := by
  apply Replies.agreement (by decide +kernel) (by decide +kernel)
  intro bs hit
  obtain ⟨xs,tail,u,hu,v,hv,guards,r,l,hl,ch,t,k,a,rfl,eq,taken,_,rfl⟩ :=
    (callCoAct_match_iff _ _).mp (matchPattern_sound hit)
  have component := member inside (List.getElem_mem hu)
  rw [eq] at component
  have agree := channel admitted component (offers_sum _ _ _) (.inl rfl)
    (taken ▸ List.getElem_mem hl)
  refine .query (bodyQuery (name := k) (args := a) rfl rfl (by decide +kernel) ?_) (fun _ _ => .nil)
  simp [Rigid,offering,Pattern.freeFvarNames,Pattern.freeFvarNamesList,Bindings.lookup,callCoActBindings]
  exact fun u v eq => eq ▸ agree v

theorem both (admitted : admits definitions) (inside : Process s) :
    LocalAgreement (definitionsEnv definitions) ccsRecCalc callCallRewrite s i j := by
  apply Replies.agreement (by decide +kernel) (by decide +kernel)
  intro bs hit
  obtain ⟨xs,tail,u,hu,v,hv,k,a,k',a',rfl,eq,_,rfl⟩ := (callCall_match_iff _ _).mp (matchPattern_sound hit)
  refine .query (bodyQuery (name := k) (args := a) rfl rfl (by decide +kernel) ?_) ?_
  · simp [Rigid,offering,Pattern.freeFvarNames,Pattern.freeFvarNamesList,Bindings.lookup,callCallBindings]
  · intro step answer
    obtain ⟨guards,l,hl,ch,t,found,taken,rfl⟩ := callCallFirst_premise.mp answer
    have component := member inside (List.getElem_mem hu)
    rw [eq] at component
    have agree := channel admitted component found (.inl rfl) (taken ▸ List.getElem_mem hl)
    refine .query (bodyQuery (name := k') (args := a') rfl rfl (by decide +kernel) ?_) (fun _ _ => .nil)
    simp [Rigid,offering,Pattern.freeFvarNames,Pattern.freeFvarNamesList,Bindings.lookup,
      callCallFirstBindings,callCallBindings]
    exact fun u v eq => eq ▸ agree v

private theorem child_at {r : RewriteRule} {bs : Bindings} {v t : Pattern}
    (h : bs.lookup "S" = some v) (child : known r "S" bs = some t) : v = t := by
  obtain ⟨⟨_,v⟩,atKey,rfl⟩ := Option.map_eq_some_iff.mp h
  cases cap : captureDepth "S" 0 (captureSites r) <;>
    simpa [known,applyBindingsMoved?,atKey,inPlaceDepth,cap,moveBVars,
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero] using child

/-- Parallel composition and restriction only step a process that
already has a typing derivation in the appropriate local context. -/
theorem par : SubtermClosed Process ccsParCongRewrite := by
  refine ⟨"S","T",rfl,by decide +kernel,by decide +kernel,?_⟩
  intro source inside bs hit t child
  rw [matchRule_eq_matchPattern (by decide +kernel)] at hit
  obtain ⟨xs,tail,k,hk,rfl,rfl⟩ := par_match_inv (matchPattern_sound hit)
  cases child_at (v := xs[k]) rfl child
  exact member inside (List.getElem_mem hk)

theorem restrict : SubtermClosed Process ccsResCongRewrite := by
  refine ⟨"S","T",rfl,by decide +kernel,by decide +kernel,?_⟩
  intro source inside bs hit t child
  rw [matchRule_eq_matchPattern (by decide +kernel)] at hit
  obtain ⟨binder,b,rfl,rfl⟩ := restriction_match_inv (matchPattern_sound hit)
  obtain ⟨free,bound,h,o⟩ := inside
  cases child_at (v := b) rfl child
  exact ⟨free,_,restriction_body (block := ccsBlock) h,by rwa [isObject_restriction] at o⟩

private theorem contraction {r : RewriteRule} (inside : Process s)
    (test : RigidArguments.checks (RigidArguments.positions ccsRecCalc ["Name"]) r.left)
    (plain : leftByCapture r) (empty : r.premises = []) (simple : leaf r) :
    LocalAgreement (definitionsEnv definitions) ccsRecCalc r s i j := by
  obtain ⟨_,_,h,o⟩ := inside
  have safe := (RigidArguments.typed (sorts := ["Name"]) (by decide +kernel) h o).1
  have same := (RigidArguments.match_list plain safe test).1
  apply leaf_agreement plain empty simple <;> rw [same]

theorem move (j : Inputs) (profile : ReferenceProfile ccsRecCalc) (admitted : admits definitions)
    {w : Witness} {t : Pattern} (inside : Process s)
    (valid : i.StepValid (definitionsEnv definitions) ccsRecCalc s w t) :
    j.StepValid (definitionsEnv definitions) ccsRecCalc s w t := by
  refine moveWithin j profile ?_ inside valid
  intro r m
  rw [ccsRecCalc_rewrites] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl fun _ h => contraction h (by decide +kernel) (by decide +kernel) rfl rfl
  · exact .inl fun _ h => contraction h (by decide +kernel) (by decide +kernel) rfl rfl
  · exact .inr par
  · exact .inr restrict
  · exact .inl fun _ _ => tau
  · exact .inl fun _ h => act admitted h
  · exact .inl fun _ h => coact admitted h
  · exact .inl fun _ h => both admitted h

/-- At every ambient name context, the occurrence reading and the
scoped reference have exactly the same witnesses for a typed process. -/
theorem witness_iff (profile : ReferenceProfile ccsRecCalc) (admitted : admits definitions)
    {w : Witness} {t : Pattern} (inside : Process s) :
    Fixed.StepValid (definitionsEnv definitions) ccsRecCalc s w t ↔
      StepValid (definitionsEnv definitions) ccsRecCalc s w t :=
  ⟨move .schematic profile admitted inside,move .literal profile admitted inside⟩

#print axioms witness_iff

namespace Examples

private def continuation (label : String) : Pattern :=
  .apply "CNu" [.lambda (some label) (.apply "CNil" [])]

private def program : List Definition :=
  [⟨0,[.apply "CTau" [continuation "x"]]⟩]

private def silent (label : String) : Witness :=
  let inputs : Bindings := [("A",arguments []),("K",constant 0)]
  .rule 4 inputs [.base (("p",continuation label) :: ("m",.collection .hashBag [] none) :: inputs)]

/-- A named binder in a returned continuation survives the call. A
different spelling cannot be substituted in the recorded assignment. -/
example : admits program ∧
    checkStep (definitionsEnv program) ccsRecCalc (call 0 []) (silent "x") = some (continuation "x") ∧
    checkStep (definitionsEnv program) ccsRecCalc (call 0 []) (silent "y") = none := by
  decide +kernel

/-- Without the hypothesis on channel types a repeated name could be
two differently labelled abstractions. The raw comparison then misses
a match, while the term is outside the process language. -/
private def badChannel : Pattern :=
  let z := Pattern.apply "CNil" []
  .collection .hashBag
    [sumOf [.apply "CAct" [.lambda (some "u") (.bvar 0), z]],
     sumOf [.apply "CCoAct" [.lambda (some "v") (.bvar 0), z]]] none

example :
    (Inputs.schematic.matchLeft ccsReactRewrite badChannel).length = 1 ∧
    matchRule ccsReactRewrite badChannel = [] ∧
    checkHasType ccsRecCalc noFreeNames [] badChannel (.base "Proc") = false := by
  decide +kernel

end Examples

end Scoped

end Mettapedia.Languages.ProcessCalculi.CCS.Recursive
