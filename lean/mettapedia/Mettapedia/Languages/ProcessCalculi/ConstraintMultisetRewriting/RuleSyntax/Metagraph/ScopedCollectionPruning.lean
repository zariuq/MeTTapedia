module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSitesFocus
public import Mettapedia.OSLF.MeTTaIL.LawNormalAbsorb

/-!
# Reuse of the source typing on a consuming move

The source replacement is a subsequence of the original collection.
Neither its element typings nor the surrounding representation
checks need to be rerun at a licensed port. The destination still
needs its real check: inserting a transported member can change
which types are valid there.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionPruning

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open CollectionMovement ContextualMemberTransfer ScopedCollectionMovement
open CollectionRoutes (Selector)
open Publication

private theorem typed_sublist {lang : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {xs ys : List Pattern} {ty : TypeExpr} (part : List.Sublist ys xs)
    (typed : ElementsHaveType lang free bound xs ty) : ElementsHaveType lang free bound ys ty := by
  induction part with
  | slnil => exact .nil _ _
  | cons _ _ ih => cases typed with | cons _ tail => exact ih tail
  | cons_cons _ _ ih => cases typed with | cons head tail => exact .cons head (ih tail)

theorem take_keeps_type {lang : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {p : Pattern} {ty : TypeExpr} {selector : Selector} {pick : Pick} (hit : pick ∈ take p selector)
    (typed : HasType lang free bound p ty) :
    HasType lang free bound pick.remaining ty := by
  obtain ⟨kind,xs,ys,rfl,residue,part⟩ := take_sublist hit
  rw [residue]
  cases typed with
  | collection elements => exact .collection (typed_sublist part elements)
  | collectionConstructor declared shape elements =>
      exact .collectionConstructor declared shape (typed_sublist part elements)

private theorem objects_sublist {xs ys : List Pattern} (part : List.Sublist ys xs)
    (obj : isObjectPatternList xs = true) : isObjectPatternList ys = true := by
  induction part with
  | slnil => rfl
  | cons _ _ ih =>
    simp only [isObjectPatternList,Bool.and_eq_true] at obj
    exact ih obj.2
  | cons_cons _ _ ih =>
    simp only [isObjectPatternList,Bool.and_eq_true] at obj ⊢
    exact ⟨obj.1,ih obj.2⟩

private theorem param_unchanged (ctx : OneHoleContext) (param : TermParam)
    (kind : CollType) (xs ys : List Pattern) :
    matchesParameterRepresentation? param (ctx.fill (.collection kind xs none)) =
      matchesParameterRepresentation? param (ctx.fill (.collection kind ys none)) := by
  cases ctx with
  | lambda name _ => cases name <;> cases param <;> rfl
  | multiLambda _ names _ => cases names <;> cases param <;> rfl
  | _ => cases param <;> rfl

private theorem representation_unchanged (lang : LanguageDef.Source) (ctx : OneHoleContext) (frames : List TypingFrame)
    (kind : CollType) (xs ys : List Pattern) :
    replacementRepresentations? lang ctx frames (.collection kind xs none) =
      replacementRepresentations? lang ctx frames (.collection kind ys none) := by
  induction ctx generalizing frames with
  | hole | substBody | substReplacement => cases frames <;> rfl
  | apply _ _ c _ ih =>
    cases frames with
    | nil => rfl
    | cons hd tail =>
      cases hd <;> try rfl
      rename_i declaration index
      simp only [replacementRepresentations?]
      split
      · rw [param_unchanged,ih]
      · rfl
  | lambda _ _ ih | multiLambda _ _ _ ih | collection _ _ _ _ _ ih =>
    cases frames with
    | nil => rfl
    | cons hd tail =>
      cases hd <;> first | rfl | exact ih tail

/-- Only use this shortcut with evidence for the original site. A
raw scope depth or a prior result from a no-longer-reached root is
not an admission certificate. -/
theorem source_replacement_admitted {lang : LanguageDef.Source} {free : FreeTypeContext}
    {perm : OperationalPermissions} {bound : List TypeExpr} {sort : TypeExpr} {host : Pattern} {pt : SiteData}
    (entry : Licensed lang free perm bound sort host pt) {select : Selector} {pick : Pick}
    (picked : pick ∈ take pt.focus select) :
    TypedMemberPublication.allowed lang free pt pick.remaining = true := by
  have typ := take_keeps_type picked entry.focus_typed
  obtain ⟨k,xs,ys,value,out,part⟩ := take_sublist picked
  have obj := entry.focus_object
  have repr := Mettapedia.OSLF.MeTTaIL.CanonicalBags.Licensed.accepts_self entry
  rw [value] at obj
  rw [out]
  have objects : isObjectPattern (.collection k ys none) = true :=
    objects_sublist part (show isObjectPatternList xs = true from obj)
  have accepts : pt.acceptsReplacementRepresentation lang (.collection k ys none) = true := by
    unfold SiteData.acceptsReplacementRepresentation at repr ⊢
    rw [value,representation_unchanged lang pt.context pt.typingFrames k xs ys] at repr
    exact repr
  rw [out] at typ
  simp [TypedMemberPublication.allowed,objects,checkHasType_complete_of_object typ objects,accepts]

variable {O : Type} {lang : LanguageDef.Source} {free : FreeTypeContext}
  {perm : OperationalPermissions} {s : Store O}

/-- The retained source evidence avoids rechecking the remaining
collection and its representation. The destination is still checked. -/
def proposalsAt (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) : List Move :=
  (contextualMoves lang free tr grant left.point right.point choose where_).filter
    (fun m => TypedMemberPublication.allowed lang free right.point m.destination)

theorem same_proposals (left right : Port lang free perm s) (tr : Transport)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) :
    proposalsAt left right tr grant choose where_ =
      proposals lang free tr grant left.point right.point choose where_ := by
  unfold proposalsAt proposals
  apply List.filter_congr
  intro m h
  have member : m ∈ moves (transferAt tr left.point right.point) grant
      left.point.focus right.point.focus choose where_ := by
    unfold contextualMoves at h
    split at h
    · exact h
    · contradiction
  have selected := ((moves_exact ..).mp member).1
  have sourceOK := source_replacement_admitted left.licensed selected
  simp only [sourceOK,Bool.true_and]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionPruning
