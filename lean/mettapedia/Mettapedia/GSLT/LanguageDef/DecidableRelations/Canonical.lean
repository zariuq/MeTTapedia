module

public import Mettapedia.GSLT.LanguageDef.DecidableRelations.Counting
public import Mettapedia.GSLT.LanguageDef.DecidableRelations.Controls
public import Mettapedia.OSLF.MeTTaIL.CanonicalRequests

/-!
# Canonical inputs for the generated decisions

For every signature the equality, membership and counting declarations
supply their recursive arguments. On canonical subjects their full
schematic witnesses agree with the fixed ones. Two labelled identity
abstractions show why one cannot drop the restriction from raw equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DecidableRelations

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep CanonicalRequests
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

namespace CanonicalQueries

private theorem index_occurs (family : String) (capture : String → Nat) (path : List Nat)
    (start length position offset : Nat) (inside : position < length) :
    ∃ o ∈ spineOccurrencesList capture .left path 0 offset (variablesFrom family start length),
      o.occurrence.name = variableName family (start + position) := by
  induction length generalizing position start offset with
  | zero => omega
  | succ k ih =>
    cases position with
    | zero =>
      rw [variablesFrom,spineOccurrencesList,spineOccurrences]
      exact ⟨_,List.mem_append_left _ List.mem_cons_self,rfl⟩
    | succ p =>
      obtain ⟨o,h,e⟩ := ih (start+1) p (offset+1) (by omega)
      rw [variablesFrom,spineOccurrencesList]
      exact ⟨o,List.mem_append_right _ h, e.trans (by congr 1; omega)⟩

private theorem selected {c : String × Nat} {n : Nat} (inside : n < c.2)
    (family : String) (tag : family = "x" ∨ family = "y") :
    let r := argumentRule c n
    variableName family n ∈ (BindingSupply.initial r).map Prod.fst ∧
      (captureDepth (variableName family n) 0 r.left).isSome := by
  intro r
  let cap := captureOf r
  have found : ∃ o ∈ spineOccurrences cap .left [] 0 r.left,
      o.occurrence.name = variableName family n := by
    change ∃ o ∈ spineOccurrences cap .left [] 0 (.apply unequalJudgment
      [constructorPattern "x" c,constructorPattern "y" c]), _
    simp only [constructorPattern,spineOccurrences,spineOccurrencesList,List.nil_append,
      List.append_nil]
    rcases tag with rfl | rfl
    · obtain ⟨o,h,e⟩ := index_occurs "x" cap [0] 0 c.2 n 0 inside
      exact ⟨o,List.mem_append_left _ h,by simpa using e⟩
    · obtain ⟨o,h,e⟩ := index_occurs "y" cap [1] 0 c.2 n 0 inside
      exact ⟨o,List.mem_append_right _ h,by simpa using e⟩
  obtain ⟨o,h,e⟩ := found
  rw [← e]
  exact ⟨List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨o,h,rfl⟩,rfl⟩,
    captureDepth_isSome_of_mem_spineOccurrences cap _ _ _ _ _ h⟩

theorem argument {c : String × Nat} {n : Nat} (inside : n < c.2) :
    supported (argumentRule c n) := by
  let r := argumentRule c n
  obtain ⟨mx,hx⟩ := selected inside "x" (.inl rfl)
  obtain ⟨my,hy⟩ := selected inside "y" (.inr rfl)
  have plain : leftByCapture r := leftByCapture_of_binderFree rfl (by
    simp [r,argumentRule,constructorPattern,binderFree,binderFreeList,binderFreeList_variablesFrom])
  have coincide : coincidentDepths (captureSites r) (Inputs.schematic.sites r) := by
    apply List.all_eq_true.mpr
    intro o _
    apply beq_iff_eq.mpr
    let x := o.occurrence.name
    change captureDepth x 0 _ = captureDepth x 0 _
    cases h : captureDepth x 0 r.left with
    | some d =>
      change captureDepth x 0 (.apply "" (r.left :: _)) = captureDepth x 0 (.apply "" (r.left :: _))
      simp only [captureDepth,captureDepthList,h]
    | none =>
      have dx : variableName "x" n ≠ x := fun e => by rw [e,h] at hx; cases hx
      have dy : variableName "y" n ≠ x := fun e => by rw [e,h] at hy; cases hy
      change captureDepth x 0 (.apply "" (r.left :: _)) = captureDepth x 0 (.apply "" (r.left :: _))
      simp [captureDepth,captureDepthList,h,dx,dy,yes,Inputs.inputSites,stepEndpoints,
        Pattern.freeFvarNames,Pattern.freeFvarNamesList,premiseSites,stepDepth,inPlaceDepth]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨plain,rfl⟩,coincide⟩,?_⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,rfl⟩
  change (true && DeterminedRequests.ready (captureSites r) (Inputs.schematic.start r)
    (BindingSupply.initial r) (.congruence
      (.apply unequalJudgment [.fvar (variableName "x" n),.fvar (variableName "y" n)]) yes)) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl,?_⟩
  simp only [DeterminedRequests.ready,stepEndpoints,Pattern.freeFvarNames,Pattern.freeFvarNamesList,
    List.singleton_append,List.all_cons]
  refine Bool.and_eq_true_iff.mpr ⟨?_,coincide⟩
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨⟨⟨mx,my,rfl⟩,rfl⟩,rfl⟩

theorem disequality (signature : List (String × Nat)) :
    (disequalityRules signature).all supported := by
  apply List.all_eq_true.mpr
  intro r h
  have plain := leftByCapture_of_mem_disequalityRules h
  rcases mem_disequalityRules h with rfl | ⟨a,_,b,_,_,rfl⟩ | ⟨c,_,n,inside,rfl⟩
  · decide +kernel
  · have same : coincidentDepths (captureSites (clashRule a b))
        (Inputs.schematic.sites (clashRule a b)) := by
      apply List.all_eq_true.mpr
      exact fun _ _ => beq_iff_eq.mpr rfl
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨plain,rfl⟩,same⟩,rfl⟩
  · exact argument inside

theorem membership (signature : List (String × Nat)) (kind : CollType) :
    (membershipRules signature kind).all supported := by
  rw [membershipRules,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨disequality signature,by cases kind <;> decide +kernel⟩

theorem counting (signature : List (String × Nat)) (kind : CollType) :
    (countingRules signature kind).all supported := by
  rw [countingRules,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨disequality signature,by cases kind <;> decide +kernel⟩

variable {E : RelationEnv} {L : LanguageDef.Source} {sig : List (String × Nat)}
  {k : CollType} {x y : Pattern} {xs : List Pattern}

theorem agrees (profile : L.rewrites.all supported) {j : String} {ps : List Pattern}
    (canonical : Pattern.hasCanonicalBinderMetadataList ps) :
    Derives E L j ps ↔ DerivesFixed E L j ps :=
  (CanonicalRequests.step_iff (s := .apply j ps) (t := yes) profile canonical).symm

theorem canonical {t : Pattern} (h : FirstOrder t) : t.hasCanonicalBinderMetadata := by
  induction h with
  | apply _ ih => exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mpr ih

/-- Literal equality also gives the schematic decision on canonical
patterns, including open abstractions stripped of display labels. -/
theorem equal (decl : L.rewrites = disequalityRules sig)
    (hx : x.hasCanonicalBinderMetadata) (hy : y.hasCanonicalBinderMetadata) :
    Derives E L equalJudgment [x,y] ↔ x = y := by
  rw [agrees (by rw [decl]; exact disequality sig)
    (by simp [Pattern.hasCanonicalBinderMetadataList,hx,hy])]
  exact derives_equal_iff (by rw [decl]; exact fun _ h => h)
    (by intro r h nh; rw [decl] at h; contradiction)

theorem unequal (decl : L.rewrites = disequalityRules sig)
    (names : (sig.map Prod.fst).Nodup) (hx : TermOf sig x) (hy : TermOf sig y) :
    Derives E L unequalJudgment [x,y] ↔ x ≠ y := by
  rw [agrees (by rw [decl]; exact disequality sig)
    (by simp [Pattern.hasCanonicalBinderMetadataList,canonical hx.firstOrder,canonical hy.firstOrder])]
  exact derives_unequal_iff (by rw [decl]; exact fun _ h => h)
    (by intro r h nh; rw [decl] at h; contradiction) names hx hy

theorem collection {kind : CollType} (inside : ∀ t ∈ xs, TermOf sig t) :
    (Pattern.collection kind xs none).hasCanonicalBinderMetadata :=
  (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mpr
    (fun p h => canonical (inside p h).firstOrder)

theorem member (decl : L.rewrites = membershipRules sig k) (bag : k ≠ .vec)
    (hx : TermOf sig x) (inside : ∀ t ∈ xs, TermOf sig t) :
    Derives E L memberJudgment [x,.collection k xs none] ↔ x ∈ xs := by
  rw [agrees (by rw [decl]; exact membership sig k)
    (by simp [Pattern.hasCanonicalBinderMetadataList,canonical hx.firstOrder,collection inside])]
  exact derives_member_iff (signature := sig) (by rw [decl]; exact fun _ h => h)
    (by intro r h nh; rw [decl] at h; contradiction) bag

theorem absent (decl : L.rewrites = membershipRules sig k) (names : (sig.map Prod.fst).Nodup)
    (bag : k ≠ .vec) (hx : TermOf sig x) (inside : ∀ t ∈ xs, TermOf sig t) :
    Derives E L nonMemberJudgment [x,.collection k xs none] ↔ x ∉ xs := by
  rw [agrees (by rw [decl]; exact membership sig k)
    (by simp [Pattern.hasCanonicalBinderMetadataList,canonical hx.firstOrder,collection inside])]
  exact derives_nonMember_iff (by rw [decl]; exact fun _ h => h)
    (by intro r h nh; rw [decl] at h; contradiction) names bag hx inside

theorem count (decl : L.rewrites = countingRules sig k) (names : (sig.map Prod.fst).Nodup)
    (bag : k ≠ .vec) (hx : TermOf sig x) (inside : ∀ t ∈ xs, TermOf sig t) (n : Nat) :
    Derives E L countJudgment [x,.collection k xs none,numeral n] ↔ xs.count x = n := by
  rw [agrees (by rw [decl]; exact counting sig k)
    (by simp [Pattern.hasCanonicalBinderMetadataList,canonical hx.firstOrder,collection inside,
      canonical (numeral_firstOrder n)])]
  exact derives_count_iff (by rw [decl]; exact fun _ h => h)
    (by intro r h nh; rw [decl] at h; contradiction) names bag hx inside n

/-- The two identity terms are equal in the schematic reading. Literal
matching can distinguish their stored labels even in the same language. -/
theorem labels_observable :
    let a := Pattern.lambda (some "x") (.bvar 0)
    let b := Pattern.lambda (some "y") (.bvar 0)
    Derives RelationEnv.empty Controls.language equalJudgment [a,b] ∧
      ¬ DerivesFixed RelationEnv.empty Controls.language equalJudgment [a,b] := by
  intro a b
  constructor
  · refine ⟨.rule 0 [("x",a)] [], ?_⟩
    exact (checkStep_eq_some_iff RelationEnv.empty Controls.language _).mp (by decide +kernel)
  · rw [derives_equal_iff Controls.rules Controls.private_]
    decide +kernel

/-- The repeated occurrence test in a count is a real case of the
canonical comparison, even though its head is nonlinear. -/
theorem two_only :
    let test := fun n => Derives RelationEnv.empty CountingControls.language countJudgment
      [CountingControls.a,.collection .hashBag [CountingControls.a,CountingControls.b,CountingControls.a] none,
        numeral n]
    test 2 ∧ ¬ test 1 := by
  have eq := count (E := RelationEnv.empty) (L := CountingControls.language) (k := .hashBag) rfl
    CountingControls.names (by decide) CountingControls.a_over CountingControls.bag_over
  exact ⟨(eq 2).mpr (by decide +kernel),fun h => (by decide +kernel :
    [CountingControls.a,CountingControls.b,CountingControls.a].count CountingControls.a ≠ 1) ((eq 1).mp h)⟩

end CanonicalQueries

end Mettapedia.GSLT.LanguageDef.DecidableRelations
