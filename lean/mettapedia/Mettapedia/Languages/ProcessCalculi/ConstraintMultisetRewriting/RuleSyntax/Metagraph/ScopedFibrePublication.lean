module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberFibreReadback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement

/-!
# Publish descendant annotations with a scoped pair firing

The physical writer still grants or refuses the original two writes.
The carrier and both annotation results are returned together only
after those writes stage successfully. The supported relative keys
are checked against the actual delivered member representative.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern LanguageDef.Source)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open CollectionRoutes (Selector)
open CollectionMovement ContextualMemberTransfer ScopedCollectionMovement CollectionGradeGeometry
open RuleDomains RulePositions RuleDomains.Interchange RuleDomains.ClosedValues Publication

variable {R : Type} [Semiring R] {O : Type} [DecidableEq O]
variable {lang : LanguageDef.Source} {free : FreeTypeContext} {perm : OperationalPermissions}
variable {s : Store O} {m : Move}

/-- Stage the ordinary batch using the current annotation. Readiness is
only about the reached keys; it never freezes the weights to publish. -/
noncomputable def stageFitted (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement)
    (chosen : m ∈ proposals lang free tr grant left.point right.point choose placement)
    (src : Located R left.point.focus) (dst : Located R right.point.focus) (c : R)
    (relocate : LocalKey → LocalKey) (can : Write O → Bool)
    (ready : fits? (incomingValue right.point.focus placement m.delivered)
        (src.grades.grade m.origin).2 relocate = true) : Option (Store O × After R m) :=
  (stage can s (writes left right m)).map fun t =>
    (t,transfer src dst (transferAt tr left.point right.point) grant choose placement c
      ((proposals_exact ..).mp chosen).2.2.1 relocate ready)

noncomputable def stageFibre (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement)
    (chosen : m ∈ proposals lang free tr grant left.point right.point choose placement)
    (src : Located R left.point.focus) (dst : Located R right.point.focus) (c : R)
    (relocate : LocalKey → LocalKey) (can : Write O → Bool) : Option (Store O × After R m) :=
  if ready : fits? (incomingValue right.point.focus placement m.delivered) (src.grades.grade m.origin).2 relocate = true then
    stageFitted left right tr grant choose placement chosen src dst c relocate can ready
  else none

theorem stageFibre_exact (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement)
    (chosen : m ∈ proposals lang free tr grant left.point right.point choose placement)
    (src : Located R left.point.focus) (dst : Located R right.point.focus) (c : R)
    (relocate : LocalKey → LocalKey) (can : Write O → Bool) (t : Store O) (result : After R m) :
    stageFibre left right tr grant choose placement chosen src dst c relocate can = some (t,result) ↔
      ∃ (ready : fits? (incomingValue right.point.focus placement m.delivered)
          (src.grades.grade m.origin).2 relocate = true),
        Batch can s (writes left right m) t ∧
        result = transfer src dst (transferAt tr left.point right.point) grant choose placement c
          ((proposals_exact ..).mp chosen).2.2.1 relocate ready := by
  constructor
  · intro success
    unfold stageFibre at success
    split at success
    · rename_i ready
      unfold stageFitted at success
      obtain ⟨mid,committed,pair⟩ := Option.map_eq_some_iff.mp success
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      exact ⟨ready,(batch_exact ..).mp committed,rfl⟩
    · cases success
  · rintro ⟨ready,committed,rfl⟩
    simp [stageFibre,stageFitted,ready,(batch_exact ..).mpr committed]

/-- When the annotation check passes, forgetting weights exposes
exactly the existing physical stage, including its refusal. -/
theorem stageFibre_forget (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement)
    (chosen : m ∈ proposals lang free tr grant left.point right.point choose placement)
    (src : Located R left.point.focus) (dst : Located R right.point.focus) (c : R)
    (relocate : LocalKey → LocalKey) (can : Write O → Bool)
    (ready : fits? (incomingValue right.point.focus placement m.delivered)
        (src.grades.grade m.origin).2 relocate = true) :
    (stageFibre left right tr grant choose placement chosen src dst c relocate can).map Prod.fst =
      stage can s (writes left right m) := by
  simp [stageFibre,stageFitted,ready,Option.map_map,Function.comp_def]

/-- A published annotation transport has the ordinary scoped firing
and two sorted targets. Descendant mass is conserved even when the
coefficient scales the moved member's own weight. -/
theorem published (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (placement : CollectionMovement.Placement)
    (chosen : m ∈ proposals lang free tr grant left.point right.point choose placement)
    (apart : separated left.address right.address = true)
    (src : Located R left.point.focus) (dst : Located R right.point.focus) (c : R)
    (relocate : LocalKey → LocalKey) (can : Write O → Bool) (t : Store O) (result : After R m)
    (know : EquationStore Tree) (valid : ground.Models (a:=()) (b:=()) () know)
    (success : stageFibre left right tr grant choose placement chosen src dst c relocate can = some (t,result)) :
    HasType lang free left.host.bound (left.point.context.fill m.remaining) left.host.sort ∧
    HasType lang free right.host.bound (right.point.context.fill m.destination) right.host.sort ∧
    m.delivered.isWellScopedAt right.point.focusBound.length = true ∧
    Fires (E:=PairPublication.E) (.parts anywhere (CollectionMovement.Addressing.program
        (transferAt tr left.point right.point) grant choose placement)) ground
      (state () know s) (state () (know ++ [(wire left.point.focus,wire left.point.focus),
        (wire right.point.focus,wire right.point.focus)]) t) can ∧
    descendantMass src + descendantMass dst = descendantMass result.source + descendantMass result.target := by
  obtain ⟨ready,committed,rfl⟩ := (stageFibre_exact ..).mp success
  obtain ⟨boundL,boundR,delivered,fired⟩ := ScopedCollectionMovement.publish left right tr grant choose placement
    chosen apart know valid committed
  exact ⟨boundL,boundR,delivered,fired,
    transfer_descendant_balance src dst (transferAt tr left.point right.point) grant choose placement c
      ((proposals_exact ..).mp chosen).2.2.1 relocate ready⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres
