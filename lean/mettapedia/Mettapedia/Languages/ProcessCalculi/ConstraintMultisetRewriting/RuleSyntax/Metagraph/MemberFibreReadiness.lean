module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedFibrePublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SparseWeightReads

/-!
# Repair the set of annotations that cannot travel

A successful old check is not sufficient after an annotation is added
to a previously zero key. Keep the failing supported keys, and update
their membership from the actual ordered assignments. The destination
shape and the transfer map are part of the checked input. Neither the
coefficient nor the replacement weights are cached as part of readiness.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern LanguageDef.Source)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open CollectionRoutes (Selector)
open CollectionMovement ContextualMemberTransfer ScopedCollectionMovement CollectionGradeGeometry
open RuleDomains RulePositions RuleDomains.Interchange RuleDomains.ClosedValues Publication
open LiveAddressed.Weighted (Assignments assign patch)
open SparseWeightReads (slice support_slice patchSupport support_patch)

def misses (carrier : Pattern) (relocate : LocalKey → LocalKey) (k : LocalKey) : Bool :=
  !(relocate k).live carrier

structure FibreReadiness {R : Type} [Zero R] (carrier : Pattern) (relocate : LocalKey → LocalKey)
    (w : Space R LocalKey) where
  bad : Finset LocalKey
  exactBad : bad = (slice (misses carrier relocate) w).support

namespace FibreReadiness

variable {R : Type} [Semiring R] {carrier : Pattern} {relocate : LocalKey → LocalKey}
variable {w : Space R LocalKey}

def prepare (carrier : Pattern) (relocate : LocalKey → LocalKey) (w : Space R LocalKey) :
    FibreReadiness carrier relocate w :=
  ⟨(slice (misses carrier relocate) w).support,rfl⟩

/-- After an exact assignment stream this stores the fresh set of
failed addresses, even if a key was absent from the previous support. -/
def advance [DecidableEq R] (v : FibreReadiness carrier relocate w) (edits : Assignments LocalKey R) :
    FibreReadiness carrier relocate (patch w edits) :=
  ⟨patchSupport (misses carrier relocate) v.bad edits, by rw [v.exactBad,support_patch]⟩

def ready? (v : FibreReadiness carrier relocate w) : Bool := decide (v.bad = ∅)

theorem ready_eq (v : FibreReadiness carrier relocate w) :
    v.ready? = fits? carrier w relocate := by
  apply Bool.eq_iff_iff.mpr
  rw [ready?,decide_eq_true_eq,v.exactBad,support_slice,Finset.eq_empty_iff_forall_notMem,fits_exact]
  constructor
  · intro no k hk
    cases h : (relocate k).live carrier with
    | false => exact (no k (Finset.mem_filter.mpr ⟨hk,by simp [misses,h]⟩)).elim
    | true => rfl
  · intro all k found
    obtain ⟨inside,bad⟩ := Finset.mem_filter.mp found
    simp [misses,all k inside] at bad

end FibreReadiness

section AnnotationEdit
variable {R : Type} [Zero R] [DecidableEq R] {p : Pattern}

/-- Edit a single owner's annotations without editing any of the atoms.
A new annotation must itself address an existing part of the source. -/
def Located.replaceDescendants (s : Located R p) (owner : MemberId) (value : Pattern)
    (addressed : memberAt p owner = some value) (w : Space R LocalKey)
    (legal : ∀ k ∈ w.support, k.live value = true) : Located R p where
  grades :=
    ⟨assign s.grades.grade owner ((s.grades.grade owner).1,w),by
      intro i inside
      by_cases same : i = owner
      · subst i
        simp [addressed]
      · apply s.grades.supported
        rw [Finsupp.mem_support_iff] at inside ⊢
        simpa [same] using inside⟩
  reached := by
    intro i k inside
    by_cases same : i = owner
    · subst i
      exact ⟨value,addressed,legal k (by simpa using inside)⟩
    · exact s.reached i k (by simpa [same] using inside)

@[simp] theorem Located.replaced_here (s : Located R p) (owner : MemberId) (value : Pattern)
    (addressed : memberAt p owner = some value) (w : Space R LocalKey)
    (legal : ∀ k ∈ w.support, k.live value = true) :
    (s.replaceDescendants owner value addressed w legal).grades.grade owner =
      ((s.grades.grade owner).1,w) := by
  simp [Located.replaceDescendants]

@[simp] theorem Located.replaced_elsewhere (s : Located R p) (owner : MemberId) (value : Pattern)
    (addressed : memberAt p owner = some value) (w : Space R LocalKey)
    (legal : ∀ k ∈ w.support, k.live value = true) (other : MemberId) (apart : other ≠ owner) :
    (s.replaceDescendants owner value addressed w legal).grades.grade other = s.grades.grade other := by
  simp [Located.replaceDescendants,apart]

end AnnotationEdit
variable {R : Type} [Semiring R] {O : Type} [DecidableEq O]
variable {lang : LanguageDef.Source} {free : FreeTypeContext} {perm : OperationalPermissions}
variable {s : Store O} {m : Move}

/-- A prepared check is allowed to bypass the scan, not the current
writer or the current source and destination annotations. -/
noncomputable def stageReadyFibre (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement)
    (chosen : m ∈ proposals lang free tr grant left.point right.point choose placement)
    (src : Located R left.point.focus) (dst : Located R right.point.focus) (c : R)
    (relocate : LocalKey → LocalKey) (can : Write O → Bool)
    (obs : FibreReadiness (incomingValue right.point.focus placement m.delivered) relocate
      (src.grades.grade m.origin).2) : Option (Store O × After R m) :=
  if ready : obs.ready? = true then
    stageFitted left right tr grant choose placement chosen src dst c relocate can (obs.ready_eq ▸ ready)
  else none

/-- The scan and the maintained readiness check publish the very same
ordinary firing and current grades, or both refuse. -/
theorem stageReady_exact (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement)
    (chosen : m ∈ proposals lang free tr grant left.point right.point choose placement)
    (src : Located R left.point.focus) (dst : Located R right.point.focus) (c : R)
    (relocate : LocalKey → LocalKey) (can : Write O → Bool)
    (obs : FibreReadiness (incomingValue right.point.focus placement m.delivered) relocate
      (src.grades.grade m.origin).2) :
    stageReadyFibre left right tr grant choose placement chosen src dst c relocate can obs =
      stageFibre left right tr grant choose placement chosen src dst c relocate can := by
  simp only [stageReadyFibre,stageFibre,obs.ready_eq]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres
