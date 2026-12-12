module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
import all Mettapedia.GSLT.Compilation.EvaluationRuleBindings
import all Mettapedia.GSLT.Compilation.EvaluationScopedContraction

/-! # The fresh continuation in a declared contraction

The additional occurrences both address operand one and have no dependency
arguments. Every guest occurrence keeps its original depth and gains a
leading zero in its address. These facts apply to rests and substitutions.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec DeclaredInstantiation RuleBinding Match
open ReferenceStep (captureOf captureSites captureSitesOf readsByCapture leftCapture)
open Uniform.DirectLeftMatching (directAt)
open private binding_args from Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
open private completion_rows atKont freshParts from Mettapedia.GSLT.Compilation.EvaluationRuleBindings
open ScopedContraction (match_outer)
open private names_fresh same_capture from Mettapedia.GSLT.Compilation.EvaluationScopedContraction

private def prefixEntry (prefixPath : List Nat) (e : SpineOccurrence) : SpineOccurrence :=
  {e with occurrence := {e.occurrence with path := prefixPath ++ e.occurrence.path}}

mutual
  private theorem prefix_spines (cap : String → Nat) (site : RulePatternSite) (pre : List Nat) :
      ∀ (path : List Nat) (depth : Nat) (p : Pattern), spineOccurrences cap site (pre ++ path) depth p =
        (spineOccurrences cap site path depth p).map (prefixEntry pre)
    | _,_,.bvar _ => rfl
    | _,_,.fvar _ => rfl
    | path,d,.apply _ xs => prefix_args cap site pre path d 0 xs
    | path,d,.lambda _ t => by simpa only [spineOccurrences,List.append_assoc] using prefix_spines cap site pre (path ++ [0]) (d+1) t
    | path,d,.multiLambda a _ t => by simpa only [spineOccurrences,List.append_assoc] using prefix_spines cap site pre (path ++ [0]) (d+a) t
    | path,d,.subst t u => by simp only [spineOccurrences,List.append_assoc,List.map_append,prefix_spines]
    | path,d,.collection _ xs rest => by
      simp only [spineOccurrences,List.map_append,prefix_args]
      cases rest <;> simp [prefixEntry,List.append_assoc]
  private theorem prefix_args (cap : String → Nat) (site : RulePatternSite) (pre : List Nat) :
      ∀ (path : List Nat) (depth index : Nat) (xs : List Pattern), spineOccurrencesList cap site (pre ++ path) depth index xs =
        (spineOccurrencesList cap site path depth index xs).map (prefixEntry pre)
    | _,_,_,[] => rfl
    | path,d,j,p::ps => by
      simp only [spineOccurrencesList,List.append_assoc,List.map_append,prefix_spines cap site pre (path ++ [j]) d p,
        prefix_args cap site pre path d (j+1) ps]
end

variable (n : Layout) (r : RewriteRule) (d : RuleBindingSpec) (i : Nat) (sort : String)
local notation "K" => n.wrapperName r
local notation "W" => contractionRule n r i sort K
local notation "D" => completedBindings K d

theorem continuation_dependencies (declared : r.bindings = some d) : dependencies? D K = some [] := by
  have fresh := (freshParts n r d declared).2.1
  have none : d.dependencies.filter (fun pair => pair.1 == K) = [] :=
    List.filter_eq_nil_iff.mpr (fun x mem h => fresh (List.mem_map.mpr ⟨x,mem,eq_of_beq h⟩))
  simp [dependencies?,completedBindings,liftBindings,List.filter_append,none]

theorem continuation_arguments (declared : r.bindings = some d) (side : RulePatternSite)
    (endpoint : side = .left ∨ side = .right) : arguments? W D K side [1] = some [] := by
  let keep := fun e : MetavariableOccurrence => e.name == K && e.site == side && e.path == [1]
  have noOld : (liftBindings K d).occurrences.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem hit
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
    have name : e.name = K := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
    exact (freshParts n r d declared).2.2 (List.mem_map.mpr ⟨e,inside,name⟩)
  have reduced := (completion_rows K d).filter keep
  have unique : (D).occurrences.filter keep = [atKont K side] := by
    rcases endpoint with rfl | rfl <;>
      simp only [List.filter_cons,noOld] at reduced <;>
      simpa [keep,atKont] using reduced
  apply arguments?_explicit_contract W D K side [1] (atKont K side) [] (continuation_dependencies n r d declared) rfl unique
  rcases endpoint with rfl | rfl <;> change (some K == some K) = true <;> simp

private theorem first_fresh : firstOccurrence? K r.left = none := by
  cases h : firstOccurrence? K r.left with
  | none => rfl
  | some path =>
    exact ((names_fresh n r).1 (LanguageDef.DeclaredSchemaTypingCheck.mem_freeFvarNames_of_firstOccurrence? _ _ h)).elim

theorem continuation_binding (declared : r.bindings = some d) (ambient : Nat) :
    bindingArguments? W D ambient K = some [] := by
  have first : firstOccurrence? K (W).left = some [1] := by
    change firstOccurrence? K (.apply _ [r.left,.fvar K]) = _
    simp [firstOccurrence?,firstOccurrenceList?,first_fresh n r]
  simp [bindingArguments?,first,continuation_arguments n r d i sort declared .left (.inl rfl)]

theorem wrapped_depth {x : String} (apart : K ≠ x) :
    captureDepth x 0 (W).left = captureDepth x 0 r.left := by
  change captureDepth x 0 (.apply _ [r.left,.fvar K]) = _
  cases h : captureDepth x 0 r.left <;> simp [captureDepth,captureDepthList,h,apart]

theorem continuation_depth : captureDepth K 0 (W).left = some 0 := by
  change captureDepth K 0 (.apply _ [r.left,.fvar K]) = _
  simp [captureDepth,captureDepthList,captureDepth_of_firstOccurrence?_none _ _ _ (first_fresh n r)]

private theorem endpoint_spines (cap : String → Nat) (site : RulePatternSite) (head : String) (p : Pattern) :
    spineOccurrences cap site [] 0 (.apply head [p,.fvar K]) =
      (spineOccurrences cap site [] 0 p).map (prefixEntry [0]) ++ [⟨⟨K,site,[1],captureSpine (cap K) 0⟩,0,none⟩] := by
  change spineOccurrences cap site [0] 0 p ++ [_] = _
  rw [←prefix_spines]
  rfl

/-- A direct declared guest left side stays direct under the actual wrapper;
in particular a binding permutation need not be the identity. -/
theorem wrapped_direct (declared : r.bindings = some d) (direct : Uniform.DirectLeftMatching.admits r = true) :
    Uniform.DirectLeftMatching.admits W = true := by
  have declW : (W).bindings = some D := by simp [contractionRule,declared]
  simp only [Uniform.DirectLeftMatching.admits,declared,List.all_eq_true] at direct
  simp only [Uniform.DirectLeftMatching.admits,declW,List.all_eq_true]
  have stable : spineOccurrences (leftCapture W) .left [] 0 r.left = spineOccurrences (leftCapture r) .left [] 0 r.left := by
    apply spineOccurrences_congr
    intro e mem
    have present := mem_freeFvarNames_of_mem_spineOccurrences _ .left [] 0 r.left e mem
    exact congrArg (·.getD 0) (wrapped_depth n r i sort (fun eq => (names_fresh n r).1 (eq ▸ present)))
  intro e mem
  rw [show (W).left = .apply (n.reduce sort) [r.left,.fvar K] from rfl,endpoint_spines n r,stable] at mem
  rcases List.mem_append.mp mem with old | last
  · obtain ⟨e,inside,rfl⟩ := List.mem_map.mp old
    have apart : K ≠ e.occurrence.name := fun eq => (names_fresh n r).1
      (eq ▸ mem_freeFvarNames_of_mem_spineOccurrences _ .left [] 0 r.left e inside)
    have args := contraction_arguments n r i sort K d e.occurrence.name .left e.occurrence.path apart
    change arguments? W D e.occurrence.name .left ([0] ++ e.occurrence.path) = _ at args
    simpa only [directAt,prefixEntry,args,wrapped_depth n r i sort apart,binding_args n r d i sort K _ apart] using direct e inside
  · obtain rfl := List.mem_singleton.mp last
    simp [directAt,continuation_arguments n r d i sort declared .left (.inl rfl),continuation_binding n r d i sort declared,
      LanguageDef.DeclaredSchemaTypingCheck.boundSpine?,continuation_depth n r i sort]

theorem guest_depth (quiet : r.premises = []) {x : String} (apart : K ≠ x) :
    captureDepth x 0 (captureSites W) = captureDepth x 0 (captureSites r) := by
  have q : (W).premises = [] := quiet
  simp only [captureSites,q,quiet]
  exact same_capture (n.reduce sort) r.left K x apart

/-- A non-capture guest use remains non-capture after adding the
continuation. The witness is the same occurrence below child zero. -/
theorem wrapped_noncapture (declared : r.bindings = some d) (quiet : r.premises = [])
    (different : readsByCapture r = false) : readsByCapture W = false := by
  cases h : readsByCapture W with
  | false => rfl
  | true =>
    have declW : (W).bindings = some D := by simp [contractionRule,declared]
    have stable : spineOccurrences (captureOf W) .right [] 0 r.right =
        spineOccurrences (captureOf r) .right [] 0 r.right := by
      apply spineOccurrences_congr
      intro e mem
      have present := mem_freeFvarNames_of_mem_spineOccurrences _ .right [] 0 r.right e mem
      exact congrArg (·.getD 0) (guest_depth n r i sort quiet (fun eq => (names_fresh n r).2 (eq ▸ present)))
    have old : readsByCapture r = true := by
      simp only [readsByCapture,declared,List.all_eq_true]
      simp only [readsByCapture,declW,List.all_eq_true] at h
      intro e mem
      have appear : prefixEntry [0] e ∈ spineOccurrences (captureOf W) .right [] 0 (W).right := by
        rw [show (W).right = .apply (n.eval sort) [r.right,.fvar K] from rfl,endpoint_spines n r,stable]
        exact List.mem_append_left _ (List.mem_map_of_mem mem)
      have apart : K ≠ e.occurrence.name := fun eq => (names_fresh n r).2
        (eq ▸ mem_freeFvarNames_of_mem_spineOccurrences _ .right [] 0 r.right e mem)
      have use := contraction_arguments n r i sort K d e.occurrence.name .right e.occurrence.path apart
      change arguments? W D e.occurrence.name .right ([0] ++ e.occurrence.path) = _ at use
      have lifted := h _ appear
      simp only [prefixEntry,captureOf,use,guest_depth n r i sort quiet apart,
        binding_args n r d i sort K _ apart,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at lifted ⊢
      exact ⟨lifted.1,decide_eq_true lifted.2⟩
    rw [different] at old
    contradiction

/-- Every input match of the wrapped declared rule contains precisely the
guest match and the fresh continuation, in the same list order. -/
theorem directional_matches (declared : r.bindings = some d) (direct : Uniform.DirectLeftMatching.admits r = true)
    (x outer : Pattern) : ReferenceStep.matchRule W (.apply (n.reduce sort) [x,outer]) =
      (ReferenceStep.matchRule r x).map (fun bs => (K,outer)::bs) := by
  rw [Uniform.DirectLeftMatching.matchRule_eq_matchPattern (wrapped_direct n r d i sort declared direct),
      Uniform.DirectLeftMatching.matchRule_eq_matchPattern direct]
  exact match_outer _ _ _ _ _ (names_fresh n r).1

#print axioms directional_matches
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
