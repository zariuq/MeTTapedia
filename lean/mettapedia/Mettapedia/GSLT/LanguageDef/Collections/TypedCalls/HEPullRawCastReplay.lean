module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCastCoordinates

@[expose] public section

/-!
# A corresponding type cursor replays a raw cast

Each premise about a type service concerns one reached pull. The
cast's matching, first success, limit, exhausted diagnostics, and
order of its returned binding occurrences are proved by induction on
the actual trace. The paired cursor interface does not require the
cast to validate a comparison beyond its terminal observation.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Bindings.ScopeObservation (renameBindings)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open HEImportedPullApplicability (TypeSource Cursor step)
open HEOrderedApplicability (Inferred)
open HEPullApplicability (Pull)
open TypeReadSupply (Supply)

abbrev CursorAlignment := Supply → Cursor → Supply → Cursor → Prop

def CorrespondingPull (p : Equiv.Perm String) (aligned : CursorAlignment)
    (first second : Pull Inferred Cursor × Supply) : Prop :=
  match first with
  | (.endOfStream, _) => ∃ names, second = (.endOfStream,names)
  | (.unavailable, _) => ∃ names, second = (.unavailable,names)
  | (.item offer later, reached) => ∃ cursor names,
      second = (.item (renameInferred p offer) cursor,names) ∧ aligned reached later names cursor

/-- Local correspondence at the type-provider boundary, with an
explicit relation on cursors and name supplies. Neither field says
anything about the result of a cast. -/
structure PairedTypes {First Second : Type} (p : Equiv.Perm String)
    (firstStore secondStore : Key → Reply) (firstSource : TypeSource First) (secondSource : TypeSource Second) where
  aligned : CursorAlignment
  pull : ∀ {names cursor otherNames otherCursor}, aligned names cursor otherNames otherCursor →
    CorrespondingPull p aligned (run firstStore (step firstSource names cursor)).answer
      (run secondStore (step secondSource otherNames otherCursor)).answer

variable {First Second : Type} {p : Equiv.Perm String} {firstStore secondStore : Key → Reply}
variable {firstSource : TypeSource First} {secondSource : TypeSource Second}

private theorem PairedTypes.pull_at (pair : PairedTypes p firstStore secondStore firstSource secondSource)
    (leftLimits rightLimits : Limits) (leftRequest rightRequest : Request)
    {names cursor otherNames otherCursor} (here : pair.aligned names cursor otherNames otherCursor) :
    CorrespondingPull p pair.aligned
      (run firstStore ((ports firstSource leftLimits leftRequest).pullType names cursor)).answer
      (run secondStore ((ports secondSource rightLimits rightRequest).pullType otherNames otherCursor)).answer :=
  pair.pull here

/-- Whole already-opened families are one concrete instance of the
same pull interface; their stored order and multiplicity are not
recomputed by the cast. -/
def familyPairs (p : Equiv.Perm String) (firstStore secondStore : Key → Reply)
    (firstSource : TypeSource First) (secondSource : TypeSource Second) :
    PairedTypes p firstStore secondStore firstSource secondSource where
  aligned _ left _ right := ∃ family, left = .family family ∧ right = .family (family.map (renameInferred p))
  pull := by
    rintro names cursor otherNames otherCursor ⟨family,rfl,rfl⟩
    cases family with
    | nil => exact ⟨otherNames,rfl⟩
    | cons first later => exact ⟨.family (later.map (renameInferred p)),otherNames,rfl,later,rfl,rfl⟩

theorem walk_replay_at_enough_depth (pair : PairedTypes p firstStore secondStore firstSource secondSource)
    {limits : Limits} {request : Request} {names cursor decision final}
    (trace : HEPullCast.Walk firstStore (ports firstSource limits request) request.before request.expected
      names cursor decision final) :
    ∀ otherNames otherCursor, pair.aligned names cursor otherNames otherCursor →
      ∃ bound otherFinal, ∀ sourceDepth, bound ≤ sourceDepth →
        HEPullCast.Walk secondStore (ports secondSource ⟨limits.orderedDepth,sourceDepth⟩ (request.rename p))
          (request.rename p).before (request.rename p).expected otherNames otherCursor
          (renameDecision p decision) otherFinal := by
  induction trace with
  | @exhausted names cursor reached ended =>
    intro otherNames otherCursor aligned
    have moved := pair.pull_at limits ⟨limits.orderedDepth,0⟩ request (request.rename p) aligned
    rw [ended] at moved
    obtain ⟨otherFinal,finished⟩ := moved
    exact ⟨0,otherFinal,fun _ _ => .exhausted finished⟩
  | @invalid names cursor reached ascribed diagnostic later decision final offered invalid _ ih =>
    intro otherNames otherCursor aligned
    have moved := pair.pull_at limits ⟨limits.orderedDepth,0⟩ request (request.rename p) aligned
    rw [offered] at moved
    obtain ⟨otherLater,otherReached,laterRead,continues⟩ := moved
    obtain ⟨bound,otherFinal,remain⟩ := ih otherReached otherLater continues
    refine ⟨bound,otherFinal,fun depth enough => .invalid laterRead ?_ (remain depth enough)⟩
    rw [search_limit_renamed]
    exact invalid
  | @limit names cursor reached ascribed diagnostic later offered fatal =>
    intro otherNames otherCursor aligned
    have moved := pair.pull_at limits ⟨limits.orderedDepth,0⟩ request (request.rename p) aligned
    rw [offered] at moved
    obtain ⟨_,otherReached,stopped,_⟩ := moved
    refine ⟨0,otherReached,fun _ _ => .limit stopped ?_⟩
    rw [search_limit_renamed]
    exact fatal
  | @rejects names cursor reached actual later compared decision final offered absent _ ih =>
    intro otherNames otherCursor aligned
    have moved := pair.pull_at limits ⟨limits.orderedDepth,0⟩ request (request.rename p) aligned
    rw [offered] at moved
    obtain ⟨otherLater,otherReached,nextType,continues⟩ := moved
    obtain ⟨same,compareBound,replayCompare⟩ := comparison_at_enough_depth (p := p) (secondStore := secondStore)
      secondSource otherReached absent
    subst compared
    obtain ⟨walkBound,otherFinal,replayWalk⟩ := ih otherReached otherLater continues
    refine ⟨max compareBound walkBound,otherFinal,fun depth enough => ?_⟩
    rw [prepend_renamed]
    exact .rejects nextType (replayCompare depth (le_trans (Nat.le_max_left ..) enough))
      (replayWalk depth (le_trans (Nat.le_max_right ..) enough))
  | @selects names cursor reached actual later first remaining final offered checked =>
    intro otherNames otherCursor aligned
    have moved := pair.pull_at limits ⟨limits.orderedDepth,0⟩ request (request.rename p) aligned
    rw [offered] at moved
    obtain ⟨_,otherReached,nextType,_⟩ := moved
    obtain ⟨_,compareBound,replayCompare⟩ := comparison_at_enough_depth (p := p) (secondStore := secondStore)
      secondSource otherReached checked
    exact ⟨compareBound,otherReached,fun depth enough => .selects nextType (replayCompare depth enough)⟩

/-- The opener consumes the actual request fence and supplies related
cursors. Each later observation uses the same permutation. Validation
at a larger bound is a distinct plan, not reuse of a stale certificate. -/
theorem read_replay_at_enough_depth (pair : PairedTypes p firstStore secondStore firstSource secondSource)
    {limits : Limits} {request : Request} {names otherNames final} {word : List Result}
    (opening : ∀ cursor reached,
      (run firstStore ((ports firstSource limits request).beginTypes names request.before request.original.erase request.expected)).answer =
        (some cursor,reached) →
      ∃ otherCursor otherReached,
        (run secondStore ((ports secondSource ⟨limits.orderedDepth,0⟩ (request.rename p)).beginTypes otherNames
          (request.rename p).before (request.rename p).original.erase (request.rename p).expected)).answer =
          (some otherCursor,otherReached) ∧ pair.aligned reached cursor otherReached otherCursor)
    (read : Read firstStore firstSource limits request names final word) :
    ∃ bound otherFinal, ∀ sourceDepth, bound ≤ sourceDepth →
      Read secondStore secondSource ⟨limits.orderedDepth,sourceDepth⟩ (request.rename p)
        otherNames otherFinal (word.map (renameResult p)) := by
  obtain ⟨decision,⟨cursor,reached,opened,trace⟩,rfl⟩ := read
  obtain ⟨otherCursor,otherReached,openedOther,pairing⟩ := opening cursor reached opened
  obtain ⟨bound,otherFinal,replay⟩ := walk_replay_at_enough_depth pair trace otherReached otherCursor pairing
  exact ⟨bound,otherFinal,fun depth enough =>
    ⟨renameDecision p decision,⟨otherCursor,otherReached,openedOther,replay depth enough⟩,(reports_renamed p request decision).symm⟩⟩

#print axioms familyPairs
#print axioms walk_replay_at_enough_depth
#print axioms read_replay_at_enough_depth

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast

end
