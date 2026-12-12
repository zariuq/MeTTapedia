module

public import Mettapedia.GSLT.Compilation.EvaluationLocalControlDirections
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceCapture

public meta import Mettapedia.GSLT.Compilation.EvaluationLocalControlDirections
import all Mettapedia.GSLT.Compilation.EvaluationLocalControlDirections
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingSourceCapture
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceCapture
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Forward Transform clauses for source contractions

A continuation adds one use at the outer scope. Every guest use keeps
its source binding and renaming below operand zero of the wrapper.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction ReferenceStep Match DeclaredInstantiation RuleBinding
open Mettapedia.GSLT.Compilation.Uniform
open DeclaredTriples
open OrderedMatching (names namesList)
open MatchesAndInstances (vectorRests bagRests vectorRestsList bagRestsList)
open LanguageDef.SortedRewriting (restNames restNamesList)
open Substitution (noExplicitSubst allNoExplicitSubst)
open StepPremises (captureCompatible kindedRests)
open private binding_args from Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
open private same_capture names_fresh from Mettapedia.GSLT.Compilation.EvaluationScopedContraction

private def address (pre : List Nat) (e : RenamedOccurrence) := (e.name,pre ++ e.path,e.depth)

mutual
  private theorem projected (work bound other keep : List String) (pre : List Nat) :
      ∀ (path : List Nat) (d next j : Nat) (t : Pattern),
        (∀ x ∈ names t, x ∈ keep ↔ x ∈ bound) →
        ((rewriteOccurrences other keep (pre ++ path) d j t).2.1.map (address [])) =
          (rewriteOccurrences work bound path d next t).2.1.map (address pre)
    | _,_,_,_,.bvar _,_ => rfl
    | path,d,next,j,.fvar x,h => by
        have eq := h x (List.mem_singleton_self _)
        by_cases present : x ∈ bound
        · simp [rewriteOccurrences,present,eq.mpr present,address]
        · simp [rewriteOccurrences,present,mt eq.mp present]
    | path,d,next,j,.apply _ ts,h => projected_list work bound other keep pre path d next j 0 ts h
    | path,d,next,j,.lambda _ t,h => by
        simpa only [rewriteOccurrences,List.append_assoc] using projected work bound other keep pre (path ++ [0]) (d+1) next j t h
    | path,d,next,j,.multiLambda a _ t,h => by
        simpa only [rewriteOccurrences,List.append_assoc] using projected work bound other keep pre (path ++ [0]) (d+a) next j t h
    | path,d,next,j,.subst t u,h => by
        simp only [rewriteOccurrences,List.map_append,List.append_assoc]
        apply congrArg₂ List.append
        · exact projected work bound other keep pre (path ++ [0]) (d+1) next j t (fun x mem => h x (List.mem_append_left _ mem))
        · exact projected work bound other keep pre (path ++ [1]) d _ _ u (fun x mem => h x (List.mem_append_right _ mem))
    | path,d,next,j,.collection _ ts _,h => projected_list work bound other keep pre path d next j 0 ts
        (fun x mem => h x (List.mem_append_left _ mem))
  private theorem projected_list (work bound other keep : List String) (pre : List Nat) :
      ∀ (path : List Nat) (d next j idx : Nat) (ts : List Pattern),
        (∀ x ∈ namesList ts, x ∈ keep ↔ x ∈ bound) →
        ((rewriteOccurrencesList other keep (pre ++ path) d j idx ts).2.1.map (address [])) =
          (rewriteOccurrencesList work bound path d next idx ts).2.1.map (address pre)
    | _,_,_,_,_,[],_ => rfl
    | path,d,next,j,idx,t::ts,h => by
        simp only [rewriteOccurrencesList,List.map_append,List.append_assoc]
        apply congrArg₂ List.append
        · exact projected work bound other keep pre (path ++ [idx]) d next j t (fun x mem => h x (List.mem_append_left _ mem))
        · exact projected_list work bound other keep pre path d _ _ (idx+1) ts (fun x mem => h x (List.mem_append_right _ mem))
end

variable (n : Layout) (r : RewriteRule) (d : RuleBindingSpec) (i : Nat) (sort : String)
local notation "K" => n.wrapperName r
local notation "W" => contractionRule n r i sort K
local notation "D" => completedBindings K d

private theorem wrapper_addresses :
    (producedOccurrences W).2.1.map (address []) =
      (producedOccurrences r).2.1.map (address [0]) ++ [(K,[1],0)] := by
  let work := sideNames W
  let keep := names (W).left
  have membership : keep = names r.left ++ [K] := by simp [keep,contractionRule,wrapRule,names,namesList]
  have present : K ∈ keep := membership ▸ List.mem_append_right _ (List.mem_singleton_self _)
  have old := projected (sideNames r) (names r.left) work keep [0] [] 0 0 0 r.right (by
    intro x inside
    rw [membership,List.mem_append,List.mem_singleton]
    have apart : x ≠ K := by
      intro eq; apply (names_fresh n r).2
      exact DeclaredTripleInstances.freeFvarNames_eq_names _ ▸ eq ▸ inside
    simp [apart])
  change (rewriteOccurrences work keep [] 0 0 (.apply (n.eval sort) [r.right,.fvar K])).2.1.map _ = _
  simp only [rewriteOccurrences,rewriteOccurrencesList,List.nil_append,List.append_nil,present,ite_true,List.map_append,List.map_cons,List.map_nil]
  change ((rewriteOccurrences work keep [0] 0 0 r.right).2.1.map (address [])) ++ [(K,[1],0)] = _
  exact congrArg (· ++ [(K,[1],0)]) old

theorem contraction_spines (declared : r.bindings = some d)
    (source : ∀ use ∈ (producedOccurrences r).2.1, UseSpines r d use) :
    ∀ use ∈ (producedOccurrences W).2.1, UseSpines W D use := by
  intro use mem
  have atUse := List.mem_map_of_mem (f := address []) mem
  rw [wrapper_addresses] at atUse
  rcases List.mem_append.mp atUse with guest | kont
  · obtain ⟨entry,member,equal⟩ := List.mem_map.mp guest
    obtain ⟨oldName,oldPath,oldDepth⟩ := (by simpa only [address,List.nil_append,List.cons_append,Prod.mk.injEq] using equal :
      entry.name = use.name ∧ 0 :: entry.path = use.path ∧ entry.depth = use.depth)
    have fresh : K ≠ entry.name := by
      intro eq
      apply (names_fresh n r).1
      rw [DeclaredTripleInstances.freeFvarNames_eq_names,eq]
      exact (rewriteOccurrences_occurrences _ _ [] 0 0 r.right entry member).1
    have cap : captureDepth entry.name 0 (captureSitesOf (W).left []) = captureDepth entry.name 0 (captureSitesOf r.left []) := same_capture (n.reduce sort) r.left K entry.name fresh
    obtain ⟨bs,as_,atBind,right,perm,len,within⟩ := source entry member
    change UseSpines W D use
    unfold UseSpines
    rw [←oldName,←oldPath,←oldDepth]
    rw [cap]
    exact ⟨bs,as_,(binding_args n r d i sort K entry.name fresh _).trans atBind,
      (contraction_arguments n r i sort K d entry.name .right entry.path fresh).trans right,perm,len,within⟩
  · obtain ⟨name,path,depth⟩ := (by simpa only [List.mem_singleton,address,List.nil_append,Prod.mk.injEq] using kont :
      use.name = K ∧ use.path = [1] ∧ use.depth = 0)
    unfold UseSpines
    rw [name,path,depth,LanguageDef.CaptureScope.captureSitesOf_nil_alike (W).left K,continuation_depth]
    exact ⟨[],[],continuation_binding n r d i sort declared 0,continuation_arguments n r d i sort declared .right (.inr rfl),
      List.Perm.refl _,rfl,by simp⟩

/-- Source readability for forward compilation survives the entire
contraction wrapper. This applies to capturing and genuinely permuting
declarations, with no premise or check on the generated rule. -/
theorem contraction_direction (reading : DirectionalRow r) : DirectionalRow W := by
  have canonical (right : r.right.hasCanonicalBinderMetadata = true) : (W).right.hasCanonicalBinderMetadata = true := by
    simp [contractionRule,wrapRule,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,right]
  cases reading with
  | capture cap quiet canon closed apart =>
    obtain ⟨direct,read⟩ := Bool.and_eq_true_iff.mp cap
    have capW : captureCompatible W = true := by
      cases given : r.bindings with
      | none =>
        have plainW : (W).bindings = none := by simp [contractionRule,given]
        exact Bool.and_eq_true_iff.mpr ⟨wrapped_undeclared_direct n r i sort given direct, by simp [plainW]⟩
      | some spec =>
        have readR : readsByCapture r = true := by simpa [given] using read
        exact Bool.and_eq_true_iff.mpr ⟨wrapped_direct n r spec i sort given direct,
          by simp [wrapped_capture n r i sort given quiet readR]⟩
    refine .capture capW quiet (canonical canon) ?_ ?_
    · simpa only [contractionRule,wrapRule,kindedRests,vectorRests,vectorRestsList,bagRests,bagRestsList,
        List.append_nil] using closed
    · simpa only [contractionRule,wrapRule,vectorRests,vectorRestsList,bagRests,bagRestsList,List.append_nil] using apart
  | declaredUse spec given direct different quiet lr rr ls rs canon same spines =>
    have newDecl : (W).bindings = some (completedBindings K spec) := by simp [contractionRule,given]
    refine .declaredUse _ newDecl (wrapped_direct n r spec i sort given direct)
      (wrapped_noncapture n r spec i sort given quiet different) quiet ?_ ?_ ?_ ?_ (canonical canon) ?_
      (contraction_spines n r spec i sort given spines)
    · simp [contractionRule,wrapRule,restNames,restNamesList,lr]
    · simp [contractionRule,wrapRule,restNames,restNamesList,rr]
    · simp [contractionRule,wrapRule,noExplicitSubst,allNoExplicitSubst,ls]
    · simp [contractionRule,wrapRule,noExplicitSubst,allNoExplicitSubst,rs]
    · intro x; simp [contractionRule,wrapRule,names,namesList,same]

#print axioms contraction_direction
#print axioms contraction_spines
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
