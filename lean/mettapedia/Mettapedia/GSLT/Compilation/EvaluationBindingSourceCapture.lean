import Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractum

/-! # Capture-readable source clauses on a mixed contraction table

The generated continuation is an ordinary capture. It preserves the direct
reading of undeclared left patterns and of the produced side of an explicitly
declared capture rule, including occurrences beneath arbitrary binders.
-/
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

#print axioms wrapped_capture
#print axioms wrapped_undeclared_direct
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
