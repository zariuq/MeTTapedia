module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractum
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceWrapper
import all Mettapedia.GSLT.Compilation.EvaluationScopedContraction

/-! # Capture-readable source clauses on a mixed contraction table

The generated continuation is an ordinary capture. It preserves the direct
reading of undeclared left patterns and of the produced side of an explicitly
declared capture rule, including occurrences beneath arbitrary binders.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec DeclaredInstantiation RuleBinding Match
open ReferenceStep (captureOf captureSites readsByCapture leftCapture leftByCapture)
open private prefixEntry endpoint_spines from Mettapedia.GSLT.Compilation.EvaluationBindingSourceWrapper
open private binding_args from Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
open private names_fresh from Mettapedia.GSLT.Compilation.EvaluationScopedContraction

variable (n : Layout) (r : RewriteRule) (i : Nat) (sort : String)
local notation "K" => n.wrapperName r
local notation "W" => contractionRule n r i sort K

theorem wrapped_undeclared_direct (plain : r.bindings = none) (direct : Uniform.DirectLeftMatching.admits r = true) :
    Uniform.DirectLeftMatching.admits W = true := by
  have dw : (W).bindings = none := by simp [contractionRule,plain]
  simp only [Uniform.DirectLeftMatching.admits,leftByCapture,plain,Bool.and_true,List.all_eq_true] at direct
  simp only [Uniform.DirectLeftMatching.admits,leftByCapture,dw,Bool.and_true,List.all_eq_true]
  have same : spineOccurrences (leftCapture W) .left [] 0 r.left = spineOccurrences (leftCapture r) .left [] 0 r.left := by
    apply spineOccurrences_congr
    intro e mem
    have present := mem_freeFvarNames_of_mem_spineOccurrences _ .left [] 0 r.left e mem
    exact congrArg (·.getD 0) (wrapped_depth n r i sort (fun eq => (names_fresh n r).1 (eq ▸ present)))
  intro e mem
  rw [show (W).left = .apply (n.reduce sort) [r.left,.fvar K] from rfl,endpoint_spines n r,same] at mem
  rcases List.mem_append.mp mem with old | last
  · obtain ⟨e,inside,rfl⟩ := List.mem_map.mp old
    have apart : K ≠ e.occurrence.name := fun eq => (names_fresh n r).1
      (eq ▸ mem_freeFvarNames_of_mem_spineOccurrences _ .left [] 0 r.left e inside)
    simpa only [prefixEntry,wrapped_depth n r i sort apart] using direct e inside
  · obtain rfl := List.mem_singleton.mp last
    simp [continuation_depth]

theorem wrapped_capture {d : RuleBindingSpec} (declared : r.bindings = some d) (quiet : r.premises = [])
    (capture : readsByCapture r = true) : readsByCapture W = true := by
  have dw : (W).bindings = some (completedBindings K d) := by simp [contractionRule,declared]
  have same : spineOccurrences (captureOf W) .right [] 0 r.right = spineOccurrences (captureOf r) .right [] 0 r.right := by
    apply spineOccurrences_congr
    intro e mem
    have present := mem_freeFvarNames_of_mem_spineOccurrences _ .right [] 0 r.right e mem
    exact congrArg (·.getD 0) (guest_depth n r i sort quiet (fun eq => (names_fresh n r).2 (eq ▸ present)))
  simp only [readsByCapture,declared,List.all_eq_true] at capture
  simp only [readsByCapture,dw,List.all_eq_true]
  intro e mem
  rw [show (W).right = .apply (n.eval sort) [r.right,.fvar K] from rfl,endpoint_spines n r,same] at mem
  rcases List.mem_append.mp mem with old | last
  · obtain ⟨e,inside,rfl⟩ := List.mem_map.mp old
    have apart : K ≠ e.occurrence.name := fun eq => (names_fresh n r).2
      (eq ▸ mem_freeFvarNames_of_mem_spineOccurrences _ .right [] 0 r.right e inside)
    have use := contraction_arguments n r i sort K d e.occurrence.name .right e.occurrence.path apart
    change arguments? W _ e.occurrence.name .right ([0] ++ e.occurrence.path) = _ at use
    have original := capture e inside
    simp only [prefixEntry,captureOf,use,guest_depth n r i sort quiet apart,
      binding_args n r d i sort K _ apart,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at original ⊢
    exact ⟨original.1,of_decide_eq_true original.2⟩
  · obtain rfl := List.mem_singleton.mp last
    have q : (W).premises = [] := quiet
    have cap : captureDepth K 0 (captureSites W) = some 0 := by
      rw [captureSites,q,LanguageDef.CaptureScope.captureSitesOf_nil_alike (W).left K,continuation_depth]
    simp [captureOf,cap,continuation_arguments n r d i sort declared .right (.inr rfl),
      continuation_binding n r d i sort declared,captureSpine]

/-- The continuation of the wrapper is captured outside every binder. -/
private theorem continuation_captured (quiet : r.premises = []) : captureDepth K 0 (captureSites W) = some 0 := by
  have q : (W).premises = [] := quiet
  rw [captureSites,q,LanguageDef.CaptureScope.captureSitesOf_nil_alike (W).left K,continuation_depth]

/-- The wrapper of an undeclared row uses each value where the row does, and the continuation where it is
captured: it reads by capture when the row does. -/
theorem wrapped_undeclared_capture (plain : r.bindings = none) (quiet : r.premises = [])
    (capture : readsByCapture r = true) : readsByCapture W = true := by
  have dw : (W).bindings = none := by simp [contractionRule,plain]
  simp only [readsByCapture,plain,ReferenceStep.keepsCaptures,List.all_eq_true] at capture
  simp only [readsByCapture,dw,ReferenceStep.keepsCaptures,List.all_eq_true]
  intro e mem
  rw [show (W).right = .apply (n.eval sort) [r.right,.fvar K] from rfl,endpoint_spines n r] at mem
  rcases List.mem_append.mp mem with old | last
  · obtain ⟨e,inside,rfl⟩ := List.mem_map.mp old
    have apart : K ≠ e.occurrence.name := fun eq =>
      (names_fresh n r).2 (eq ▸ mem_freeFvarNames_of_mem_spineOccurrences _ .right [] 0 r.right e inside)
    show (captureDepth e.occurrence.name 0 (captureSites W)).all (fun captured => decide (captured ≤ e.depth)) = true
    rw [guest_depth n r i sort quiet apart]
    exact capture e inside
  · obtain rfl := List.mem_singleton.mp last
    simp [continuation_captured n r i sort quiet]

/-- The wrapper of an undeclared row matches where the row does, binding the continuation. -/
theorem undeclared_matches (plain : r.bindings = none) (direct : Uniform.DirectLeftMatching.admits r = true)
    (x outer : Pattern) : ReferenceStep.matchRule W (.apply (n.reduce sort) [x,outer]) =
      (ReferenceStep.matchRule r x).map (fun bs => (K,outer)::bs) := by
  rw [Uniform.DirectLeftMatching.matchRule_eq_matchPattern (wrapped_undeclared_direct n r i sort plain direct),
    Uniform.DirectLeftMatching.matchRule_eq_matchPattern direct]
  exact ScopedContraction.match_outer _ _ _ _ _ (names_fresh n r).1

/-- **The wrapper of an undeclared row commutes with its reduct**: each value of the row is moved exactly as the row
moves it, lowered past a binder it leaves or refused when it uses that binder, and the continuation is returned
once. -/
theorem undeclared_reduct (plain : r.bindings = none) (quiet : r.premises = []) (bs : Bindings) (outer : Pattern) :
    ReferenceStep.ruleReduct? W ((K,outer)::bs) =
      (ReferenceStep.ruleReduct? r bs).map (fun t => .apply (n.eval sort) [t,outer]) := by
  have dw : (W).bindings = none := by simp [contractionRule,plain]
  rw [ReferenceStep.ruleReduct?_of_undeclared_moved dw,ReferenceStep.ruleReduct?_of_undeclared_moved plain]
  have same : ReferenceStep.applyBindingsMoved? (captureSites W) ((K,outer)::bs) 0 r.right =
      ReferenceStep.applyBindingsMoved? (captureSites r) bs 0 r.right := by
    apply ReferenceStep.applyBindingsMoved?_congr [] 0 r.right
    intro entry inside
    have apart : K ≠ entry.occurrence.name := fun eq =>
      (names_fresh n r).2 (eq ▸ mem_freeFvarNames_of_mem_spineOccurrences _ .right [] 0 r.right entry inside)
    exact ⟨guest_depth n r i sort quiet apart,by simp [beq_eq_false_iff_ne.mpr apart]⟩
  have kont : ReferenceStep.applyBindingsMoved? (captureSites W) ((K,outer)::bs) 0 (.fvar K) = some outer := by
    simp [ReferenceStep.applyBindingsMoved?,continuation_captured n r i sort quiet,ReferenceStep.moveBVars,
      Substitution.liftBVars_zero]
  show Option.map (Pattern.apply (n.eval sort))
      (ReferenceStep.applyBindingsMovedList? (captureSites W) ((K,outer)::bs) 0 [r.right,.fvar K]) = _
  simp only [ReferenceStep.applyBindingsMovedList?,same,kont]
  cases ReferenceStep.applyBindingsMoved? (captureSites r) bs 0 r.right <;> rfl

/-- **Every firing of the wrapper of an undeclared row is exactly a firing of the row**, with the continuation
returned once. A row whose value would leave a binder it uses fires in neither. -/
theorem undeclared_fires_iff (plain : r.bindings = none) (quiet : r.premises = [])
    (direct : Uniform.DirectLeftMatching.admits r = true) (s outer out : Pattern) :
    Administration.Fires W (.apply (n.reduce sort) [s,outer]) out ↔
      ∃ u, Administration.Fires r s u ∧ out = .apply (n.eval sort) [u,outer] := by
  constructor
  · rintro ⟨_,b,hit,done_⟩
    rw [undeclared_matches n r i sort plain direct] at hit
    obtain ⟨b,source,rfl⟩ := List.mem_map.mp hit
    rw [undeclared_reduct n r i sort plain quiet] at done_
    obtain ⟨u,produced,equal⟩ := Option.map_eq_some_iff.mp done_
    exact ⟨u,⟨quiet,b,source,produced⟩,equal.symm⟩
  · rintro ⟨u,⟨_,b,source,produced⟩,rfl⟩
    exact ⟨quiet,_,by rw [undeclared_matches n r i sort plain direct]; exact List.mem_map_of_mem source,
      by rw [undeclared_reduct n r i sort plain quiet,produced]; rfl⟩

#print axioms wrapped_capture
#print axioms wrapped_undeclared_direct
#print axioms wrapped_undeclared_capture
#print axioms undeclared_reduct
#print axioms undeclared_fires_iff
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
