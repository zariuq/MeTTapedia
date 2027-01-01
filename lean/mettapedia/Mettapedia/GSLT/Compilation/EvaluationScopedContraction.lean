module

public import Mettapedia.GSLT.Compilation.EvaluationContractionSelection
public import Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances

/-! # Continuation transport for capture-readable scoped rewrites

The wrapper contributes one fresh binding and leaves every guest capture
depth unchanged. This works beneath binders, under explicit substitution,
and at collection rests. Both left readings are checked against the actual
reference matcher. No substitution law of the guest rule is assumed.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace ScopedContraction
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Administration (Fires)
open Uniform.StepPremises (captureCompatible captureCompatible_match)

private def oldSites (p : Pattern) := captureSitesOf p []
private def newSites (head : String) (p : Pattern) (k : String) :=
  captureSitesOf (.apply head [p,.fvar k]) []

private theorem same_capture (head : String) (p : Pattern) (k x : String) (different : k ≠ x) :
    captureDepth x 0 (newSites head p k) = captureDepth x 0 (oldSites p) := by
  unfold newSites oldSites
  simp only [captureSitesOf,List.foldl_nil,captureDepth,captureDepthList]
  cases captureDepth x 0 p <;> simp [different]

private theorem rest_agrees (head : String) (p : Pattern) (k : String) (outer : Pattern) (bs : Bindings)
    (d : Nat) (ct : CollType) (rest : Option String) (fresh : k ∉ rest.toList) :
    restSplice (newSites head p k) ((k,outer)::bs) d ct rest = restSplice (oldSites p) bs d ct rest := by
  cases rest with
  | none => rfl
  | some x =>
    have diff : k ≠ x := by simpa using fresh
    simp [restSplice,diff,same_capture head p k x diff]

mutual
  private theorem scoped_agrees (head : String) (left : Pattern) (k : String) (outer : Pattern) (bs : Bindings) :
      ∀ (d : Nat) (p : Pattern), k ∉ p.freeFvarNames →
        applyBindingsScoped (newSites head left k) ((k,outer)::bs) d p =
        applyBindingsScoped (oldSites left) bs d p
    | _, .bvar _, _ => rfl
    | d, .fvar x, fresh => by
      have neq : k ≠ x := by simpa [Pattern.freeFvarNames] using fresh
      simp [applyBindingsScoped,neq,same_capture head left k x neq]
    | d, .apply tag args, fresh => by
      exact congrArg (Pattern.apply tag) (scoped_list_agrees head left k outer bs d args fresh)
    | d, .lambda nm p, fresh => by
      exact congrArg (Pattern.lambda nm) (scoped_agrees head left k outer bs (d+1) p fresh)
    | d, .multiLambda n nms p, fresh => by
      exact congrArg (Pattern.multiLambda n nms) (scoped_agrees head left k outer bs (d+n) p fresh)
    | d, .subst p t, fresh => by
      have parts : k ∉ p.freeFvarNames ∧ k ∉ t.freeFvarNames := by
        simpa [Pattern.freeFvarNames] using fresh
      exact congrArg₂ Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar
        (scoped_agrees head left k outer bs d t parts.2) (scoped_agrees head left k outer bs (d+1) p parts.1)
    | d, .collection ct xs rest, fresh => by
      have parts : k ∉ Pattern.freeFvarNamesList xs ∧ k ∉ rest.toList := by
        simpa only [Pattern.freeFvarNames,List.mem_append,not_or] using fresh
      simp only [applyBindingsScoped,scoped_list_agrees head left k outer bs d xs parts.1,
        rest_agrees head left k outer bs d ct rest parts.2]
  private theorem scoped_list_agrees (head : String) (left : Pattern) (k : String) (outer : Pattern) (bs : Bindings) :
      ∀ (d : Nat) (xs : List Pattern), k ∉ Pattern.freeFvarNamesList xs →
        applyBindingsScopedList (newSites head left k) ((k,outer)::bs) d xs =
        applyBindingsScopedList (oldSites left) bs d xs
    | _, [], _ => rfl
    | d, x :: xs, fresh => by
      have parts : k ∉ x.freeFvarNames ∧ k ∉ Pattern.freeFvarNamesList xs := by
        simpa only [Pattern.freeFvarNamesList,List.mem_append,not_or] using fresh
      exact congrArg₂ List.cons (scoped_agrees head left k outer bs d x parts.1)
        (scoped_list_agrees head left k outer bs d xs parts.2)
end

private theorem names_fresh (n : Layout) (r : RewriteRule) :
    n.wrapperName r ∉ r.left.freeFvarNames ∧ n.wrapperName r ∉ r.right.freeFvarNames := by
  have fresh := n.wrapperName_fresh r
  simp only [ruleNames,List.mem_append,not_or] at fresh
  tauto

private theorem merge_kont {lhs s : Pattern} {b : Bindings} {k : String} (outer : Pattern)
    (fresh : k ∉ lhs.freeFvarNames) (matched : b ∈ matchPattern lhs s) :
    mergeBindings b [(k,outer)] = some ((k,outer)::b) := by
  have domain := (Uniform.MatchesAndInstances.match_functional lhs (matchPattern_sound matched)).2
  have absent : b.find? (·.1 == k) = none := List.find?_eq_none.mpr fun entry inside => by
    rcases entry with ⟨x,v⟩
    have old := domain x v inside
    rw [←Uniform.DeclaredTripleInstances.freeFvarNames_eq_names] at old
    have diff : x ≠ k := fun eq => fresh (eq ▸ old)
    simp [diff]
  simp [mergeBindings,absent]

theorem match_outer (head : String) (lhs s outer : Pattern) (k : String) (fresh : k ∉ lhs.freeFvarNames) :
    matchPattern (.apply head [lhs,.fvar k]) (.apply head [s,outer]) =
      (matchPattern lhs s).map (fun b => (k,outer)::b) := by
  have table : matchPattern (.apply head [lhs,.fvar k]) (.apply head [s,outer]) =
      (matchPattern lhs s).flatMap (fun b => [[(k,outer)]].filterMap (fun tail => mergeBindings b tail)) := by
    simp [matchPattern,matchArgs,mergeBindings]
  rw [table]
  calc
    _ = (matchPattern lhs s).flatMap (fun b => [(k,outer)::b]) := by
      apply List.flatMap_congr
      intro b member
      simp [merge_kont outer fresh member]
    _ = _ := List.map_eq_flatMap.symm

/-- Both readable ends may use binders and explicit substitution, each value
at least as deep as its capture (`readsByCapture`), so the scope-correct
applier reads both. The readability test also checks consistency of repeated
left occurrences at different depths. -/
def reads (n : Layout) (rule : RewriteRule) (index : Nat) (sort : String) : Bool :=
  rule.premises.isEmpty && (captureCompatible rule && readsByCapture rule) &&
    (captureCompatible (contractionRule n rule index sort (n.wrapperName rule)) &&
      readsByCapture (contractionRule n rule index sort (n.wrapperName rule)))

theorem match_list (n : Layout) (r : RewriteRule) (index : Nat) (sort : String)
    (ok : reads n r index sort = true) (s outer : Pattern) :
    matchRule (contractionRule n r index sort (n.wrapperName r)) (.apply (n.reduce sort) [s,outer]) =
      (matchRule r s).map (fun b => (n.wrapperName r,outer)::b) := by
  obtain ⟨⟨_,guest,-⟩,lifted,-⟩ := (by simpa only [reads,Bool.and_eq_true] using ok :
    (r.premises.isEmpty = true ∧ captureCompatible r = true ∧ readsByCapture r = true) ∧
      captureCompatible (contractionRule n r index sort (n.wrapperName r)) = true ∧ _)
  rw [captureCompatible_match lifted,captureCompatible_match guest]
  exact match_outer _ r.left s outer (n.wrapperName r) (names_fresh n r).1

theorem reduct (n : Layout) (r : RewriteRule) (index : Nat) (sort : String)
    (ok : reads n r index sort = true) (bs : Bindings) (outer : Pattern) :
    ruleReduct? (contractionRule n r index sort (n.wrapperName r)) ((n.wrapperName r,outer)::bs) =
      (ruleReduct? r bs).map (fun u => Pattern.apply (n.eval sort) [u,outer]) := by
  obtain ⟨⟨emp,-,guest⟩,-,lifted⟩ := (by simpa only [reads,Bool.and_eq_true,List.isEmpty_iff] using ok :
    (r.premises = [] ∧ captureCompatible r = true ∧ readsByCapture r = true) ∧
      captureCompatible (contractionRule n r index sort (n.wrapperName r)) = true ∧ _)
  rw [ruleReduct?_of_readsByCapture lifted, ruleReduct?_of_readsByCapture guest]
  change some (applyBindingsScoped (captureSites (contractionRule n r index sort (n.wrapperName r)))
      ((n.wrapperName r,outer)::bs) 0 (.apply (n.eval sort) [r.right,.fvar (n.wrapperName r)])) = _
  have site : captureSites (contractionRule n r index sort (n.wrapperName r)) =
      newSites (n.reduce sort) r.left (n.wrapperName r) := by
    simp [captureSites,contractionRule,wrapRule,emp,newSites]
  have old : captureSites r = oldSites r.left := by simp [captureSites,oldSites,emp]
  rw [site,old]
  let k := n.wrapperName r
  let nb := (k,outer)::bs
  let new := newSites (n.reduce sort) r.left k
  have keep : applyBindingsScoped new nb 0 (.fvar k) = outer :=
    (applyBindingsScoped_fvar_zero new nb k).trans (by simp [nb,applyBindings])
  change some (Pattern.apply (n.eval sort) [applyBindingsScoped new nb 0 r.right,
    applyBindingsScoped new nb 0 (.fvar k)]) = some (Pattern.apply (n.eval sort)
      [applyBindingsScoped (oldSites r.left) bs 0 r.right,outer])
  rw [keep,scoped_agrees (n.reduce sort) r.left k outer bs 0 r.right (names_fresh n r).2]

theorem fires_iff (n : Layout) (r : RewriteRule) (index : Nat) (sort : String)
    (ok : reads n r index sort = true) (s outer out : Pattern) :
    Fires (contractionRule n r index sort (n.wrapperName r)) (.apply (n.reduce sort) [s,outer]) out ↔
      ∃ u, Fires r s u ∧ out = .apply (n.eval sort) [u,outer] := by
  have noPrem := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  constructor
  · rintro ⟨_,b,hit,done_⟩
    rw [match_list n r index sort ok] at hit
    obtain ⟨b,source,rfl⟩ := List.mem_map.mp hit
    rw [reduct n r index sort ok] at done_
    obtain ⟨u,produced,equal⟩ := Option.map_eq_some_iff.mp done_
    exact ⟨u,⟨noPrem,b,source,produced⟩,equal.symm⟩
  · rintro ⟨u,⟨_,b,source,produced⟩,rfl⟩
    exact ⟨noPrem,_,by rw [match_list n r index sort ok]; exact List.mem_map_of_mem source,
      by rw [reduct n r index sort ok,produced]; rfl⟩

/-- The actual ordered target candidates all carry the direct source
match and the same scope-correct output, including explicit substitution. -/
def table (n : Layout) (guest target : LanguageDef.Source) (sort head : String) :=
  Administration.checkedTable n guest target sort head (fun r i => reads n r i sort)

theorem step_iff {n : Layout} {guest target : LanguageDef.Source} {sort head : String}
    (checked : table n guest target sort head = true) (targetEnv guestEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv)
    (fields : List Pattern) (k out : Pattern) :
    Fixed.Step targetEnv target (.apply (n.reduce sort) [.apply head fields,k]) out ↔
      ∃ t, Fixed.Step guestEnv guest (.apply head fields) t ∧ out = .apply (n.eval sort) [t,k] :=
  Administration.checkedTable_step_iff checked (fun r i ok => ⟨List.isEmpty_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1,fires_iff n r i sort ok⟩)
    targetEnv guestEnv fields k out

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.ScopedContraction
