module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberFibreReadiness

/-!
# Equal moving atoms can own different descendant annotations

Two equal bag members each contain a lambda and a nested bag. Moving
either member under an extra binder produces the same ordinary
result and shifts the outer reference. The local annotation under
the lambda identifies which occurrence actually moved.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open CollectionMovement CollectionGradeGeometry ContextualMemberTransfer
open WeightedCollectionMoves
open RuleDomains RulePositions RuleDomains.Interchange RuleDomains.ClosedValues Publication
open ScopedCollectionMovement

def A : TypeExpr := .base "A"
def B : TypeExpr := .base "B"
def element : TypeExpr := .arrow B (.collection .hashBag A)
def bagType : TypeExpr := .collection .hashBag element
def seqType : TypeExpr := .collection .vec element
def srcType : TypeExpr := .arrow A bagType
def dstType : TypeExpr := .arrow A (.arrow B seqType)
def lang : LanguageDef.Source := LanguageDef.Source.empty "two scoped collections"
def free : FreeTypeContext := .empty
def permission : OperationalPermissions := .all

def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def seq_ (xs : List Pattern) : Pattern := .collection .vec xs none
def payload : Pattern := .lambda none (bag [.bvar 1,.bvar 1])
def shifted : Pattern := .lambda none (bag [.bvar 2,.bvar 2])
def inner : LocalKey := ⟨[0],.slot 0⟩
def src := bag [payload,payload]
def dst := seq_ [shifted]

def srcRoot := Pattern.lambda none src
def dstRoot := Pattern.lambda none (.lambda none dst)
def entry : Store Nat := ⟨{0,1},fun i => wire (if i=0 then srcRoot else dstRoot)⟩
def leftSite := (SiteData.here [A] bagType src).wrapLambda none A
def rightSite := ((SiteData.here [B,A] seqType dst).wrapLambda none B).wrapLambda none A

theorem left_licensed : Licensed lang free permission [] srcType srcRoot leftSite :=
  (generate_spec ..).mp (by decide_cbv)

theorem right_licensed : Licensed lang free permission [] dstType dstRoot rightSite :=
  (generate_spec ..).mp (by decide_cbv)

def left : Port lang free permission entry :=
  ⟨0,⟨[],srcType,srcRoot⟩,leftSite,left_licensed,(CollectionWire.resolve srcRoot leftSite.address).getD [],
    rfl,by decide,rfl⟩

def right : Port lang free permission entry :=
  ⟨1,⟨[],dstType,dstRoot⟩,rightSite,right_licensed,(CollectionWire.resolve dstRoot rightSite.address).getD [],
    rfl,by decide,rfl⟩

def tr : Transport := ⟨[A],[.bvar 0],[.bvar 1]⟩
def permitsMove (_ _ _ _ : Pattern) : Bool := true
def moved (i : Nat) : Move := ⟨.slot i,payload,shifted,bag [payload],seq_ [shifted,shifted]⟩

private theorem chosen_two :
    proposals lang free tr permitsMove left.point right.point (.member payload) (.gap 0) = [moved 0,moved 1] := by
  decide_cbv

def iOf (which : Bool) : Nat := if which then 1 else 0
theorem chooses (which : Bool) :
    moved (iOf which) ∈ proposals lang free tr permitsMove left.point right.point (.member payload) (.gap 0) := by
  rw [chosen_two]
  cases which <;> simp [iOf]

noncomputable def bundle (w : Nat) : Bundle Nat := (w,Finsupp.single inner (10*w))

theorem bundle_zero : bundle 0 = 0 := by simp [bundle]

noncomputable def decorated {p : Pattern} (s : GradedAt Nat p)
    (allowed : ∀ i v, i ∈ s.grade.support → memberAt p i = some v → inner.live v = true) :
    Located Nat p where
  grades := ⟨s.grade.mapRange bundle bundle_zero,fun _ hit => s.supported _ (Finsupp.support_mapRange hit)⟩
  reached := by
    intro i j inside
    simp only [Finsupp.mapRange_apply,bundle] at inside
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset inside)
    have own : i ∈ s.grade.support := Finsupp.mem_support_iff.mpr (by
      intro zero
      simp [zero] at inside)
    obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp (s.supported i own)
    exact ⟨v,read,allowed i v own read⟩

noncomputable def srcWeight : GradedAt Nat src where
  grade := Finsupp.single (.slot 0) 2 + Finsupp.single (.slot 1) 5
  supported := by
    intro i hit
    rcases Finset.mem_union.mp (Finsupp.support_add hit) with a | b
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset a)
      rfl
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset b)
      rfl

noncomputable def dstWeight : GradedAt Nat dst where
  grade := Finsupp.single (.slot 0) 7
  supported := by
    intro i hit
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hit)
    rfl

noncomputable def sourceAnn : Located Nat src :=
  decorated srcWeight (by
    intro i v hit read
    rcases Finset.mem_union.mp (Finsupp.support_add hit) with a | b
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset a)
      have exactValue : some payload = some v := read
      obtain rfl := Option.some.inj exactValue
      rfl
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset b)
      have exactValue : some payload = some v := read
      obtain rfl := Option.some.inj exactValue
      rfl)

noncomputable def targetAnn : Located Nat dst :=
  decorated dstWeight (by
    intro i v hit read
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hit)
    have exactValue : some shifted = some v := read
    obtain rfl := Option.some.inj exactValue
    rfl)

private theorem owner_zero : sourceAnn.grades.grade (.slot 0) = bundle 2 := by
  simp [sourceAnn,decorated,srcWeight]

private theorem owner_one : sourceAnn.grades.grade (.slot 1) = bundle 5 := by
  simp [sourceAnn,decorated,srcWeight]

private theorem selected_bundle (which : Bool) :
    sourceAnn.grades.grade (moved (iOf which)).origin = bundle (if which then 5 else 2) := by
  cases which
  · exact owner_zero
  · exact owner_one

theorem fit (which : Bool) :
    fits? (incomingValue dst (.gap 0) (moved (iOf which)).delivered)
      (sourceAnn.grades.grade (moved (iOf which)).origin).2 id = true := by
  rw [selected_bundle]
  apply (fits_exact ..).mpr
  intro j hit
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hit)
  rfl

theorem selectedMove (which : Bool) :
    moved (iOf which) ∈ moves (transferAt tr left.point right.point) permitsMove src dst (.member payload) (.gap 0) :=
  ((proposals_exact ..).mp (chooses which)).2.2.1

noncomputable def transported (which : Bool) : After Nat (moved (iOf which)) :=
  transfer sourceAnn targetAnn (transferAt tr left.point right.point) permitsMove (.member payload) (.gap 0) 0
    (selectedMove which) id (fit which)

private theorem surviving_owner (which : Bool) :
    (transported which).source.grades.grade (.slot 0) = bundle (if which then 2 else 5) := by
  let m := moved (iOf which)
  let pick : Pick := ⟨m.origin,m.selected,m.remaining⟩
  let kept := MemberId.slot (if which then 0 else 1)
  have different : kept ≠ pick.origin := by cases which <;> decide +kernel
  have reached : afterTake pick.origin kept = .slot 0 := by cases which <;> rfl
  have take := take_taken ((moves_exact ..).mp (selectedMove which)).1
  have old := spend_retains sourceAnn.grades pick take kept different
  rw [reached] at old
  refine old.trans ?_
  cases which
  · exact owner_one
  · exact owner_zero

private theorem arriving_owner (which : Bool) :
    (transported which).target.grades.grade (.slot 0) = (0,(bundle (if which then 5 else 2)).2) := by
  let credit := delivery 0 (sourceAnn.grades.grade (moved (iOf which)).origin) id
  change (targetAnn.grades.grade.mapDomain (afterPlace (.gap 0)) +
    Finsupp.single (MemberId.slot 0) credit) (.slot 0) = _
  have unoccupied : MemberId.slot 0 ∉ Set.range (afterPlace (.gap 0)) := by
    rintro ⟨i,atZero⟩
    cases i <;> simp [afterPlace] at atZero
  rw [Finsupp.add_apply,Finsupp.mapDomain_of_notMem_range _ _ unoccupied,Finsupp.single_eq_same,zero_add]
  change delivery 0 (sourceAnn.grades.grade (moved (iOf which)).origin) id = _
  rw [selected_bundle]
  exact Prod.ext (zero_mul _) (delivery_identity ..)

private theorem old_destination_owner (which : Bool) :
    (transported which).target.grades.grade (.slot 1) = bundle 7 := by
  have placed := placed_shape ((moves_exact ..).mp (selectedMove which)).2.2.2
  have updated := give_grade targetAnn.grades placed
    (delivery 0 (sourceAnn.grades.grade (moved (iOf which)).origin) id) (.slot 0)
  rw [show afterPlace (.gap 0) (.slot 0) = .slot 1 from rfl] at updated
  have absent : MemberId.slot 1 ≠ incoming dst (.gap 0) (moved (iOf which)).delivered := by
    cases which <;> decide +kernel
  rw [Finsupp.single_eq_of_ne absent,add_zero] at updated
  exact updated.trans (by simp [targetAnn,decorated,dstWeight])

def final (which : Bool) : Store Nat :=
  (stage (fun _ => true) entry (writes left right (moved (iOf which)))).getD entry

private theorem atomic_move (which : Bool) :
    stageFibre left right tr permitsMove (.member payload) (.gap 0) (chooses which) sourceAnn targetAnn
      0 id (fun _ => true) = some (final which,transported which) := by
  apply (stageFibre_exact ..).mpr
  exact ⟨fit which,(batch_exact ..).mp (by cases which <;> rfl),rfl⟩

/-- Both choices run the original scoped physical batch. They produce
the same ordinary atoms but carry the selected descendant annotation. -/
theorem carries_exact_owner (which : Bool) :
    stageFibre left right tr permitsMove (.member payload) (.gap 0) (chooses which) sourceAnn targetAnn
      0 id (fun _ => true) = some (final which,transported which) ∧
    (final which).label 0 = wire (.lambda none (bag [payload])) ∧
    (final which).label 1 = wire (.lambda none (.lambda none (seq_ [shifted,shifted]))) ∧
    ((transported which).source.grades.grade (.slot 0)).2 inner = (if which then 20 else 50) ∧
    ((transported which).target.grades.grade (.slot 0)).1 = 0 ∧
    ((transported which).target.grades.grade (.slot 0)).2 inner = (if which then 50 else 20) ∧
    ((transported which).target.grades.grade (.slot 1)).2 inner = 70 := by
  refine ⟨atomic_move which,?_,?_,?_,?_,?_,?_⟩
  · cases which <;> rfl
  · cases which <;> rfl
  · rw [surviving_owner]
    cases which <;> simp [bundle]
  · rw [arriving_owner]
  · rw [arriving_owner]
    cases which <;> simp [bundle]
  · rw [old_destination_owner]
    simp [bundle]

def onlySource (w : Write Nat) : Bool := w.address.1 == 0

/-- The selected source is writable, but refusing the target cannot
expose either the debit or its carried child annotation. -/
theorem denied_destination (which : Bool) :
    onlySource (.put left.address (wire (moved (iOf which)).remaining)) = true ∧
    stageFibre left right tr permitsMove (.member payload) (.gap 0) (chooses which) sourceAnn targetAnn
      0 id onlySource = none := by
  have refused : stage onlySource entry (writes left right (moved (iOf which))) = none := by
    cases which <;> rfl
  exact ⟨rfl,by simp [stageFibre,stageFitted,refused]⟩

def wrongCoordinate (_ : LocalKey) : LocalKey := ⟨[1],.slot 0⟩

theorem refuses_unreached_descendant (which : Bool) :
    stageFibre left right tr permitsMove (.member payload) (.gap 0) (chooses which) sourceAnn targetAnn
      0 wrongCoordinate (fun _ => true) = none := by
  have bad : ¬ fits? (incomingValue right.point.focus (.gap 0) (moved (iOf which)).delivered)
      (sourceAnn.grades.grade (moved (iOf which)).origin).2 wrongCoordinate = true := by
    intro yes
    have nonzero : inner ∈ (sourceAnn.grades.grade (moved (iOf which)).origin).2.support := by
      rw [selected_bundle]
      cases which <;> simp [bundle]
    have path := (fits_exact ..).mp yes inner nonzero
    change false = true at path
    cases path
  simp [stageFibre,bad]

/-- Wrapping the atom changes its layout. A stale coordinate misses;
adding one port to the relative address is accepted. With no
descendant weight there is no such coordinate to validate. -/
theorem layout_change_can_be_rebased :
    fits? (.lambda none shifted) (bundle 2).2 id = false ∧
    fits? (.lambda none shifted) (bundle 2).2 (fun k => ⟨0::k.port,k.member⟩) = true ∧
    fits? (.apply "leaf" []) (0 : Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra.Space Nat LocalKey) id = true := by
  have test : inner ∈ (bundle 2).2.support := by simp [bundle]
  refine ⟨?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro yes
    have path := (fits_exact ..).mp yes inner test
    change false = true at path
    cases path
  · apply (fits_exact ..).mpr
    intro k hit
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hit)
    rfl
  · simp [fits_exact]

section LiveAnnotations

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open LiveAddressed.Weighted (patch)
open SparseWeightReads (patchSupport)

def extra : LocalKey := ⟨[0],.slot 1⟩
def firstOnly (k : LocalKey) : LocalKey := if k = extra then wrongCoordinate k else k
private theorem innerOk : misses shifted firstOnly inner = false := by decide +kernel
private theorem extraBad : misses shifted firstOnly extra = true := by decide +kernel
noncomputable def beforeWeights : Space Nat LocalKey := (bundle 2).2
noncomputable def withExtra := patch beforeWeights [(extra,17)]
noncomputable def repaired := patch withExtra [(extra,0),(inner,31)]

noncomputable def initialView := FibreReadiness.prepare shifted firstOnly beforeWeights
noncomputable def addedView := initialView.advance [(extra,17)]
noncomputable def repairedView := addedView.advance [(extra,0),(inner,31)]

private theorem initialEmpty : initialView.bad = ∅ := by
  apply of_decide_eq_true
  change initialView.ready? = true
  rw [FibreReadiness.ready_eq,fits_exact]
  intro k hit
  change k ∈ (Finsupp.single inner 20 : Space Nat LocalKey).support at hit
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hit)
  decide +kernel

private theorem refusesNew : addedView.bad = {extra} := by
  change patchSupport (misses shifted firstOnly) initialView.bad [(extra,17)] = _
  rw [initialEmpty]
  simp [patchSupport,extraBad]

private theorem clearsBad : repairedView.bad = ∅ := by
  change patchSupport (misses shifted firstOnly) addedView.bad [(extra,0),(inner,31)] = _
  rw [refusesNew]
  simp [patchSupport,innerOk]

private theorem previousKeysStable (k : LocalKey) (hit : k ∈ beforeWeights.support) :
    withExtra k = beforeWeights k := by
  have inside : k ∈ (Finsupp.single inner 20 : Space Nat LocalKey).support := hit
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset inside)
  have different : inner ≠ extra := by decide +kernel
  simp [withExtra,patch,different]

theorem withExtraLegal (k : LocalKey) (hit : k ∈ withExtra.support) : k.live payload = true := by
  by_cases same : k = extra
  · subst k
    rfl
  · have valued : withExtra k ≠ 0 := Finsupp.mem_support_iff.mp hit
    have old : beforeWeights k ≠ 0 := by
      simpa [withExtra,patch,same] using valued
    have here : k ∈ (Finsupp.single inner 20 : Space Nat LocalKey).support :=
      Finsupp.mem_support_iff.mpr old
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset here)
    rfl

private theorem repaired_exact : repaired = Finsupp.single inner 31 := by
  ext k
  by_cases first : k = inner
  · subst k
    simp [repaired,patch]
  · have newer : extra ≠ inner := by decide +kernel
    by_cases second : k = extra <;>
      simp [repaired,withExtra,patch,first,second,beforeWeights,bundle,newer]

theorem repairedLegal (k : LocalKey) (hit : k ∈ repaired.support) : k.live payload = true := by
  rw [repaired_exact] at hit
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hit)
  rfl

noncomputable def edited (w : Space Nat LocalKey) (legal : ∀ k ∈ w.support, k.live payload = true) :
    Located Nat src :=
  sourceAnn.replaceDescendants (.slot 0) payload rfl w legal

theorem editedWeights (w : Space Nat LocalKey) (legal : ∀ k ∈ w.support, k.live payload = true) :
    ((edited w legal).grades.grade (.slot 0)).2 = w :=
  congrArg Prod.snd (Located.replaced_here sourceAnn (.slot 0) payload rfl w legal)

noncomputable def preparedStage (w : Space Nat LocalKey) (legal : ∀ k ∈ w.support, k.live payload = true)
    (view : FibreReadiness shifted firstOnly w) :=
  stageReadyFibre left right tr permitsMove (.member payload) (.gap 0) (chooses false)
    (edited w legal) targetAnn 0 firstOnly (fun _ => true) (by
      change FibreReadiness shifted firstOnly ((edited w legal).grades.grade (.slot 0)).2
      rwa [editedWeights])

/-- The extra location exists in the source, but the declared map
does not reach a destination for it. No previously recorded value
changes. The maintained check refuses the actual attempted batch. -/
theorem unseen_annotation_refuses :
    initialView.ready? = true ∧
    (∀ k ∈ beforeWeights.support, withExtra k = beforeWeights k) ∧
    ((edited withExtra withExtraLegal).grades.grade (.slot 0)).2 extra = 17 ∧
    preparedStage withExtra withExtraLegal addedView = none := by
  refine ⟨by simp [FibreReadiness.ready?,initialEmpty],previousKeysStable,?_,?_⟩
  · simp [editedWeights,withExtra,patch]
  · unfold preparedStage
    erw [stageReady_exact]
    have notReady : fits? shifted withExtra firstOnly = false := by
      have check : addedView.ready? = fits? shifted withExtra firstOnly := addedView.ready_eq
      rw [← check,FibreReadiness.ready?,refusesNew]
      simp
    have same : fits? (incomingValue right.point.focus (.gap 0) (moved (iOf false)).delivered)
        ((edited withExtra withExtraLegal).grades.grade (moved (iOf false)).origin).2 firstOnly = false := by
      change fits? shifted ((edited withExtra withExtraLegal).grades.grade (.slot 0)).2 firstOnly = false
      rwa [editedWeights]
    simp [stageFibre,same]

/-- Removing the unsupported annotation repairs readiness. Updating
an allowed weight in the same edit must be visible in the publication. -/
theorem repaired_check_publishes_current :
    ∃ r : After Nat (moved (iOf false)),
      preparedStage repaired repairedLegal repairedView = some (final false,r) ∧
      (r.target.grades.grade (.slot 0)).2 inner = 31 := by
  let s := edited repaired repairedLegal
  have ok : fits? (incomingValue dst (.gap 0) (moved (iOf false)).delivered)
      (s.grades.grade (moved (iOf false)).origin).2 firstOnly = true := by
    change fits? shifted (s.grades.grade (.slot 0)).2 firstOnly = true
    have ready : fits? shifted repaired firstOnly = true := by
      have check : repairedView.ready? = fits? shifted repaired firstOnly := repairedView.ready_eq
      rw [← check,FibreReadiness.ready?,clearsBad]
      rfl
    simpa [s,editedWeights] using ready
  let r := transfer s targetAnn (transferAt tr left.point right.point) permitsMove (.member payload) (.gap 0)
    0 (selectedMove false) firstOnly ok
  refine ⟨r,?_,?_⟩
  · unfold preparedStage
    erw [stageReady_exact]
    exact (stageFibre_exact ..).mpr ⟨ok,(batch_exact ..).mp (by rfl),rfl⟩
  · let credit := delivery 0 (s.grades.grade (.slot 0)) firstOnly
    change ((targetAnn.grades.grade.mapDomain (afterPlace (.gap 0)) +
      Finsupp.single (MemberId.slot 0) credit) (.slot 0)).2 inner = _
    have empty : MemberId.slot 0 ∉ Set.range (afterPlace (.gap 0)) := by
      rintro ⟨i,atZero⟩
      cases i <;> simp [afterPlace] at atZero
    rw [Finsupp.add_apply,Finsupp.mapDomain_of_notMem_range _ _ empty,Finsupp.single_eq_same,zero_add]
    change ((s.grades.grade (.slot 0)).2.mapDomain firstOnly) inner = 31
    have current : (s.grades.grade (.slot 0)).2 = Finsupp.single inner 31 := by
      simpa [s,editedWeights] using repaired_exact
    have kept : firstOnly inner = inner := by decide +kernel
    rw [current,Finsupp.mapDomain_single,kept,Finsupp.single_eq_same]

end LiveAnnotations

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres.Controls
