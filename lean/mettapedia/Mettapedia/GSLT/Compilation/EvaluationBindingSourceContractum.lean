module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceWrapper
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourcePreservation
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
import all Mettapedia.GSLT.Compilation.EvaluationScopedContraction

/-! # Exact declared contraction under a continuation

The guest substitution is performed structurally at every right-hand
occurrence in the generated rule. A continuation with loose indices can
enlarge the ambient context. Admitted guest declarations give the same
reduct throughout that enlargement.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

open Mettapedia.OSLF.MeTTaIL
open Syntax DeclaredInstantiation RuleBinding ScopedRuleMatching Match
open ReferenceStep (captureSites captureSitesOf ruleReduct? readsByCapture)
open private binding_args from Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
open private names_fresh from Mettapedia.GSLT.Compilation.EvaluationScopedContraction

variable (n : Layout) (r : RewriteRule) (d : RuleBindingSpec) (i : Nat) (sort : String)
local notation "K" => n.wrapperName r
local notation "W" => contractionRule n r i sort K
local notation "D" => completedBindings K d

private theorem contextual_guest (quiet : r.premises = []) (ambient : Nat) {x : String} (apart : K ≠ x) (t : Pattern) :
    contextualValue? W D (captureSites W) ambient x t = contextualValue? r d (captureSites r) ambient x t := by
  have dep : dependencies? D x = dependencies? d x := lifted_dependencies K d x apart
  simp only [contextualValue?,guest_depth n r i sort quiet apart,dep,binding_args n r d i sort K x apart]

private theorem guest_lookup (quiet : r.premises = []) (ambient : Nat) (bs : Bindings) (outer : Pattern)
    {x : String} (apart : K ≠ x) :
    lookup (assignment W D (captureSites W) ambient ((K,outer)::bs)) x =
      lookup (assignment r d (captureSites r) ambient bs) x := by
  simp only [lookup_assignment,List.find?_cons,beq_eq_false_iff_ne.mpr apart]
  cases h : bs.find? (·.1 == x) with
  | none => rfl
  | some e => exact contextual_guest n r d i sort quiet ambient apart e.2

private theorem kont_site (quiet : r.premises = []) : captureDepth K 0 (captureSites W) = some 0 := by
  have q : (W).premises = [] := quiet
  rw [captureSites,q,LanguageDef.CaptureScope.captureSitesOf_nil_alike (W).left K,continuation_depth]

private theorem support_old (quiet : r.premises = []) (bs : Bindings) :
    support (captureSites W) bs = support (captureSites r) bs := by
  have depth (x : String) : (captureDepth x 0 (captureSites W)).getD 0 = (captureDepth x 0 (captureSites r)).getD 0 := by
    by_cases apart : K = x
    · subst x
      rw [kont_site n r i sort quiet,captureSites,quiet,LanguageDef.CaptureScope.captureSitesOf_nil_alike r.left K]
      have absent : firstOccurrence? K r.left = none := by
        cases h : firstOccurrence? K r.left with
        | none => rfl
        | some path =>
          exact ((names_fresh n r).1 (LanguageDef.DeclaredSchemaTypingCheck.mem_freeFvarNames_of_firstOccurrence? _ _ h)).elim
      rw [captureDepth_of_firstOccurrence?_none _ _ _ absent]
      rfl
    · exact congrArg (·.getD 0) (guest_depth n r i sort quiet apart)
  induction bs with
  | nil => rfl
  | cons e bs ih => change max _ (support _ bs) = max _ (support _ bs); rw [depth,ih]

private theorem kont_instance (declared : r.bindings = some d) (quiet : r.premises = [])
    (ambient : Nat) (bs : Bindings) (outer : Pattern) (fits : outer.looseBVarRange ≤ ambient) :
    instantiateWith? Substitution.instantiateBVar W D ambient .right [1] 0
      (assignment W D (captureSites W) ambient ((K,outer)::bs)) (.fvar K) = some outer := by
  have cap := kont_site n r i sort quiet
  have read : contextualValue? W D (captureSites W) ambient K outer = some ⟨[],ambient,outer⟩ := by
    apply contextualValue?_captureSpine (continuation_dependencies n r d declared)
    · rw [cap]; exact continuation_binding n r d i sort declared 0
    · rw [cap]; rfl
    · simpa only [cap,Option.getD_some,Nat.sub_zero] using fits
  have use := continuation_arguments n r d i sort declared .right (.inr rfl)
  have built := CaptureBindingSpec.instantiateValue?_captureSpine (⟨[],ambient,outer⟩ : ContextualValue)
    ambient 0 rfl (Nat.le_refl _) ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by simpa using fits))
  simp only [instantiateWith?,lookup_assignment,List.find?_cons,beq_self_eq_true,Option.bind_some,read,use]
  exact built.trans (congrArg some (Substitution.liftBVars_zero ..))

private theorem rhs_args (path : List Nat) (x : String) (apart : K ≠ x) :
    arguments? W D x .right (0::path) = arguments? r d x .right path :=
  contraction_arguments n r i sort K d x .right path apart

section Traversal
variable (ambient : Nat) (bs : Bindings) (outer : Pattern)
local notation "newValues" => assignment W D (captureSites W) ambient ((K,outer)::bs)
local notation "oldValues" => assignment r d (captureSites r) ambient bs

mutual
  private theorem instantiate_guest (quiet : r.premises = []) : ∀ (path : List Nat) (depth : Nat) (p : Pattern), K ∉ p.freeFvarNames →
      instantiateWith? Substitution.instantiateBVar W D ambient .right (0::path) depth newValues p =
      instantiateWith? Substitution.instantiateBVar r d ambient .right path depth oldValues p
    | _,_,.bvar _,_ => rfl
    | path,_,.fvar x,fresh => by
      have apart : K ≠ x := by simpa [Pattern.freeFvarNames] using fresh
      simp only [instantiateWith?,guest_lookup n r d i sort quiet ambient bs outer apart,
        rhs_args n r d i sort path x apart]
    | path,depth,.apply h xs,fresh => by
      simp only [instantiateWith?,instantiate_args quiet path depth 0 xs fresh]
    | path,depth,.lambda b p,fresh => by
      simp only [instantiateWith?,List.cons_append,instantiate_guest quiet (path ++ [0]) (depth+1) p fresh]
    | path,depth,.multiLambda a ns p,fresh => by
      simp only [instantiateWith?,List.cons_append,instantiate_guest quiet (path ++ [0]) (depth+a) p fresh]
    | path,depth,.subst p v,fresh => by
      obtain ⟨a,b⟩ := (by simpa only [Pattern.freeFvarNames,List.mem_append,not_or] using fresh :
        K ∉ p.freeFvarNames ∧ K ∉ v.freeFvarNames)
      simp only [instantiateWith?,List.cons_append,instantiate_guest quiet (path ++ [0]) (depth+1) p a,
        instantiate_guest quiet (path ++ [1]) depth v b]
    | path,depth,.collection kind xs rest,fresh => by
      obtain ⟨elements,tail⟩ := (by simpa only [Pattern.freeFvarNames,List.mem_append,not_or] using fresh :
        K ∉ Pattern.freeFvarNamesList xs ∧ K ∉ rest.toList)
      simp only [instantiateWith?,instantiate_args quiet path depth 0 xs elements]
      cases rest with
      | none => rfl
      | some x =>
        have apart : K ≠ x := by simpa using tail
        simp only [List.cons_append,guest_lookup n r d i sort quiet ambient bs outer apart,
          rhs_args n r d i sort (path ++ [xs.length]) x apart]
  private theorem instantiate_args (quiet : r.premises = []) : ∀ (path : List Nat) (depth index : Nat) (xs : List Pattern), K ∉ Pattern.freeFvarNamesList xs →
      instantiateArgsWith? Substitution.instantiateBVar W D ambient .right (0::path) depth newValues index xs =
      instantiateArgsWith? Substitution.instantiateBVar r d ambient .right path depth oldValues index xs
    | _,_,_,[],_ => rfl
    | path,depth,index,x::xs,fresh => by
      obtain ⟨a,b⟩ := (by simpa only [Pattern.freeFvarNamesList,List.mem_append,not_or] using fresh :
        K ∉ x.freeFvarNames ∧ K ∉ Pattern.freeFvarNamesList xs)
      simp only [instantiateArgsWith?,List.cons_append,instantiate_guest quiet (path ++ [index]) depth x a,
        instantiate_args quiet path depth (index+1) xs b]
end
end Traversal

/-- The entire option-valued reduct commutes with the wrapper, preserving
refusals as well as successful results. The continuation can be any pattern. -/
theorem directional_reduct (declared : r.bindings = some d) (admitted : admittedFor r d = true)
    (quiet : r.premises = []) (different : readsByCapture r = false) (bs : Bindings) (outer : Pattern) :
    ruleReduct? W ((K,outer)::bs) = (ruleReduct? r bs).map (fun t => .apply (n.eval sort) [t,outer]) := by
  have dw : (W).bindings = some D := by simp [contractionRule,declared]
  rw [ReferenceStep.ruleReduct?_of_declared dw (wrapped_noncapture n r d i sort declared quiet different),
      ReferenceStep.ruleReduct?_of_declared declared different]
  let ambient := support (captureSites W) ((K,outer)::bs)
  have level : ambient = max outer.looseBVarRange (support (captureSites r) bs) := by
    change max _ (support (captureSites W) bs) = _
    rw [kont_site n r i sort quiet,support_old n r i sort quiet]
    rfl
  have large := level.symm ▸ (Nat.le_max_right outer.looseBVarRange (support (captureSites r) bs))
  have fits := level.symm ▸ (Nat.le_max_left outer.looseBVarRange (support (captureSites r) bs))
  rw [←declaredReduct?_ambient (sites := captureSites r) (bindings := bs) (ambient := ambient) admitted large]
  let vs := assignment W D (captureSites W) ambient ((K,outer)::bs)
  let old := assignment r d (captureSites r) ambient bs
  change instantiateWith? Substitution.instantiateBVar W D ambient .right [] 0 vs
      (.apply (n.eval sort) [r.right,.fvar K]) =
    (instantiateWith? Substitution.instantiateBVar r d ambient .right [] 0 old r.right).map _
  have sub := instantiate_guest n r d i sort ambient bs outer quiet [] 0 r.right (names_fresh n r).2
  have cont := kont_instance n r d i sort declared quiet ambient bs outer fits
  change instantiateWith? _ W D ambient .right [0] 0 vs r.right = _ at sub
  change instantiateWith? _ W D ambient .right [1] 0 vs (.fvar K) = _ at cont
  simp only [instantiateWith?,instantiateArgsWith?,List.nil_append] at *
  rw [sub]
  cases instantiateWith? Substitution.instantiateBVar r d ambient .right [] 0 old r.right <;> simp_all [bind,Option.bind]

/-- Every firing of an admitted genuine directional contraction is exactly
a guest firing, with the original continuation returned once. -/
theorem directional_fires_iff (declared : r.bindings = some d) (admitted : admittedFor r d = true)
    (quiet : r.premises = []) (direct : Uniform.DirectLeftMatching.admits r = true)
    (different : readsByCapture r = false) (s outer out : Pattern) :
    Administration.Fires W (.apply (n.reduce sort) [s,outer]) out ↔
      ∃ u, Administration.Fires r s u ∧ out = .apply (n.eval sort) [u,outer] := by
  constructor
  · rintro ⟨_,b,hit,done_⟩
    rw [directional_matches n r d i sort declared direct] at hit
    obtain ⟨b,source,rfl⟩ := List.mem_map.mp hit
    rw [directional_reduct n r d i sort declared admitted quiet different] at done_
    obtain ⟨u,produced,equal⟩ := Option.map_eq_some_iff.mp done_
    exact ⟨u,⟨quiet,b,source,produced⟩,equal.symm⟩
  · rintro ⟨u,⟨_,b,source,produced⟩,rfl⟩
    exact ⟨quiet,_,by rw [directional_matches n r d i sort declared direct]; exact List.mem_map_of_mem source,
      by rw [directional_reduct n r d i sort declared admitted quiet different,produced]; rfl⟩

/-- The selected contraction in the actual emitted program realizes all
and only this source row's reducts, at the guest object's original place. -/
theorem emitted_typed_contraction (m : Control.AuthoredEvaluation.Machine) (base : BaseSlots m)
    (located : LocatedRoots m) {idx : Nat} {row : RewriteRule} {decl : RuleBindingSpec}
    (member : m.language.rewrites[idx]? = some row) (specified : row.bindings = some decl)
    (admitted : admittedFor row decl = true) (quiet : row.premises = [])
    (direct : Uniform.DirectLeftMatching.admits row = true) (different : readsByCapture row = false)
    (root : String) (home : TypeExpr.base root ∈ Uniform.WellFormedCheck.ruleSorts m.language row)
    (typed : subjectReductionCheck m.language (.base root) = true) :
    let layout' := layout m.language
    ∃ c w, emit m = .ok c ∧ w ∈ Administration.rawRows c ∧
      w = contractionRule layout' row idx root (layout'.wrapperName row) ∧
      ∀ (free : LanguageDef.WellSorted.FreeTypeContext) (bound : List TypeExpr) (s k out : Pattern),
        LanguageDef.WellSorted.OpenPatternWellSorted m.language free bound (.base root) s →
        (Administration.Fires w (.apply (layout'.reduce root) [s,k]) out ↔
          ∃ t, Administration.Fires row s t ∧
            LanguageDef.WellSorted.OpenPatternWellSorted m.language free bound (.base root) t ∧
            out = .apply (layout'.eval root) [t,k]) := by
  obtain ⟨c,w,em,inside,rfl,_,_⟩ := emitted_directional_contraction m base located specified member home
  refine ⟨c,_,em,inside,rfl,?_⟩
  intro free bound s k out input
  rw [directional_fires_iff _ _ _ _ _ specified admitted quiet direct different]
  exact ⟨fun ⟨t,fire,eq⟩ => ⟨t,fire,reference_preserves typed Engine.RelationEnv.empty input
    ((step_reading typed _ input).mp (fire.step _ (List.mem_of_getElem? member))),eq⟩,fun ⟨t,fire,_,eq⟩ => ⟨t,fire,eq⟩⟩

#print axioms emitted_typed_contraction
#print axioms directional_reduct
#print axioms directional_fires_iff
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
