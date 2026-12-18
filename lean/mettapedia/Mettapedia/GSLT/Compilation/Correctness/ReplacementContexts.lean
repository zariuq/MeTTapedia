module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementScopes

/-!
# Capture in a sequence of premises

An unknown first mentioned in a request is supplied in the calling
context. A new answer variable belongs at the depth where its child
steps. Earlier records keep priority. All three facts survive a
permutation, including under local quantification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {u v : Pattern} (same : Guarded.together u v)

namespace Sites

def linear : Premise → Bool
  | .freshness _ => true
  | .congruence _ answer => decide answer.freeFvarNames.Nodup
  | .scopedStep q => decide q.target.freeFvarNames.Nodup
  | .relationQuery _ xs => xs.all fun p => decide p.freeFvarNames.Nodup
  | .forAll _ _ p => linear p

theorem append (x : String) (d : Nat) (xs ys : List Pattern) :
    captureDepthList x d (xs ++ ys) =
      (captureDepthList x d xs).or (captureDepthList x d ys) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.cons_append,captureDepthList,captureDepthList,ih]
    cases captureDepth x d p <;> rfl

theorem inputs (x : String) (d : Nat) (xs : List String) :
    captureDepthList x d (xs.map Pattern.fvar) = if x ∈ xs then some d else none := by
  induction xs with
  | nil => simp [captureDepthList]
  | cons y ys ih =>
    by_cases h : x = y
    · simp [captureDepthList,captureDepth,h]
    · simp [captureDepthList,captureDepth,h,Ne.symm h,ih]

theorem raise (x : String) (d : Nat) (xs : List Pattern) :
    captureDepthList x 0 (xs.map (Pattern.multiLambda d [])) = captureDepthList x d xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,captureDepthList,captureDepth,Nat.zero_add,ih]

theorem singleton (x : String) (d : Nat) (p : Pattern) :
    captureDepthList x d [p] = captureDepth x d p := by
  rw [captureDepthList]
  cases captureDepth x d p <;> rfl

include named same in
theorem placed (a : Pattern) : inPlaceDepth u a = inPlaceDepth v (term r.action a) := by
  cases a with
  | fvar x => exact congrArg (·.getD 0) (same x)
  | apply op xs => rw [r.acts named];rfl
  | _ => rfl

include named same in
theorem level (d : Nat) (p : Premise) :
    Inputs.schematic.level (implicitFrame u d) p =
      Inputs.schematic.level (implicitFrame v d) (r.premise p) := by
  cases p <;> simp only [Inputs.level,Image.premise,stepDepth,placed r named same]

include named in
theorem sent (x : String) (d : Nat) (p : Premise) :
    captureDepthList x d (Inputs.inputSites p) =
      captureDepthList x d (Inputs.inputSites (r.premise p)) := by
  cases p <;> simp only [Image.premise,Inputs.inputSites,stepEndpoints,inputs,free_inputs r named]

include named in
theorem fields (x : String) (d : Nat) (xs : List Pattern)
    (ok : xs.all fun p => decide p.freeFvarNames.Nodup) :
    captureDepthList x d xs = captureDepthList x d (xs.map (term r.action)) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.map_cons,captureDepthList,captureDepthList,pattern r named _ ok.1,ih ok.2]

include named in
theorem replies {xs ys : List Pattern} (shared : Guarded.together (.apply "" xs) (.apply "" ys))
    (x : String) (p : Premise) (ok : linear p) :
    captureDepthList x 0 (premiseSites xs p) =
      captureDepthList x 0 (premiseSites ys (r.premise p)) := by
  cases p with
  | relationQuery => exact fields r named x 0 _ ok
  | congruence | scopedStep =>
    simp only [linear,decide_eq_true_eq] at ok
    simp only [Image.premise,premiseSites,stepDepth,singleton,captureDepth,placed r named shared]
    exact pattern r named _ ok _ _
  | _ => rfl

include named in
theorem history (a : Pattern) (ps : List Premise) (first : a.freeFvarNames.Nodup) (ok : ps.all linear) :
    Guarded.together (Inputs.schematic.sitesOf a ps)
      (Inputs.schematic.sitesOf (term r.action a) (ps.map r.premise)) := by
  have earlier : Guarded.together (.apply "" [a]) (.apply "" [term r.action a]) := by
    intro x
    exact (singleton x 0 a).trans ((pattern r named a first x 0).trans (singleton ..).symm)
  change Guarded.together (.apply "" (ps.foldl
    (fun seen p => seen ++ Inputs.inputSites p ++ premiseSites seen p) [a]))
    (.apply "" ((ps.map r.premise).foldl
      (fun seen p => seen ++ Inputs.inputSites p ++ premiseSites seen p) [term r.action a]))
  generalize [a] = xs, [term r.action a] = ys at earlier ⊢
  induction ps generalizing xs ys with
  | nil => exact earlier
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    apply ih ok.2
    intro x
    change captureDepthList x 0 (xs ++ Inputs.inputSites p ++ premiseSites xs p) =
      captureDepthList x 0 (ys ++ Inputs.inputSites (r.premise p) ++ premiseSites ys (r.premise p))
    have same : captureDepthList x 0 xs = captureDepthList x 0 ys := earlier x
    simp only [append,same,sent r named x 0 p,replies r named earlier x p ok.1]

private def raisedAnswers (d : Nat) (here : Pattern) : Premise → List Pattern
  | .congruence s t => [.multiLambda (max d (inPlaceDepth here s)) [] t]
  | .scopedStep q =>
    [.multiLambda (max (d + q.binders.length) (inPlaceDepth here q.source)) [] q.target]
  | .relationQuery _ args => args.map (Pattern.multiLambda d [])
  | _ => []

include named same in
private theorem raised (d : Nat) (p : Premise) (ok : linear p) (x : String) :
    captureDepthList x 0 (raisedAnswers d u p) =
      captureDepthList x 0 (raisedAnswers d v (r.premise p)) := by
  cases p with
  | relationQuery =>
    rw [Image.premise,raisedAnswers,raisedAnswers,raise,raise]
    exact fields r named x d _ ok
  | congruence | scopedStep =>
    simp only [linear,decide_eq_true_eq] at ok
    simp only [Image.premise,raisedAnswers,singleton,captureDepth,placed r named same]
    exact pattern r named _ ok _ _
  | _ => rfl

include named same in
theorem nested (c z : String) (p : Premise) (ok : linear p) (n : Nat) :
    ∃ a b d, Guarded.together a b ∧
      Inputs.schematic.localSites (implicitFrame u n) c z p = implicitFrame a d ∧
      Inputs.schematic.localSites (implicitFrame v n) c z (r.premise p) = implicitFrame b d := by
  have enclosed := Guarded.under c z same
  have body : Guarded.together (bodySites u c z) (bodySites v c z) := by
    intro x
    exact (singleton x 0 _).symm.trans ((enclosed x).trans (singleton ..))
  let d := max n ((captureDepth c 0 v).getD 0)
  let inputs (p : Premise) := if d = 0 then Inputs.inputSites p else
    (Inputs.inputSites p).map (Pattern.multiLambda d [])
  let answers (a : Pattern) (p : Premise) := if d = 0 then premiseSites [a] p else raisedAnswers d a p
  let site (a : Pattern) (p : Premise) :=
    Pattern.apply "" (bodySites a c z :: (inputs p ++ answers (bodySites a c z) p))
  refine ⟨site u p,site v (r.premise p),d,?_,?_,?_⟩
  · intro x
    have request : captureDepthList x 0 (inputs p) = captureDepthList x 0 (inputs (r.premise p)) := by
      unfold inputs
      split
      · exact sent r named x 0 p
      · rw [raise,raise,sent r named]
    have answer : captureDepthList x 0 (answers (bodySites u c z) p) =
        captureDepthList x 0 (answers (bodySites v c z) (r.premise p)) := by
      unfold answers
      split
      · exact replies r named enclosed x p ok
      · exact raised r named body d p ok x
    simp only [site,captureDepth,captureDepthList,append,request,answer,body x]
  · simp only [Inputs.localSites,implicitFrame,same c,Option.map_none]
    cases p <;> rfl
  · cases p <;> rfl

#print axioms nested

#print axioms history

end Sites

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
