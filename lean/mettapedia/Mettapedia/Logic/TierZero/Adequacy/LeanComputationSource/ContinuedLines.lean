module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedEntries

/-!
# Resolving earlier lines after an ordinary extension

An old link carries its statement and its proof visibility.
Fresh declarations preserve them. Every independently generated
family still provides its records at the caller's universe levels,
and only the names in the active signature need separate addresses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open CodedDerivations (Places)
open Articles (Judged)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Files (Names)
open DeclarationOrder (Library)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {old : Library N} {t : Theory} {i : N} {S : Files.Says N}
    {ci : ConstInfo} {n : Name}

open ReadbackOrigins (Restriction)
open IssuedVocabulary (Lines Preserves)
open ValueWords (reading)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)

variable {e : Entry} {g : Subject} {other : Nat} {us : List VLevel} {Ω : List (Ty H Empty)}
    {env : Scope (Names N) Ω} {h : T (Names N) Ω head} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl}

namespace Continued

variable (prior : Continued M D f large xs old t)
include prior

theorem separate (U : Nat) :
    let root := (directory f large xs D).book.scope M U
    ScopeReflection.Separates U (Active t) (Active t) root root := by
  let R := directory f large xs D
  have law := (IssuedDirectory.share R.owners R.route R.route).separates M U
  exact ⟨law.left,law.right,law.slot,law.level,
    fun _ _ _ _ x y => law.name _ _ _ _ (prior.address x) (prior.address y),
    fun _ _ x y => law.record _ _ (prior.address x) (prior.address y),law.data⟩

theorem no_text : Restriction ReadbackOwnerGuards.strings old := by
  have earlier := BranchSchedule.no_text M D f large xs
  refine ⟨earlier.levels,earlier.ordinary,?_⟩
  intro i S hit
  rcases prior.direct hit with original | direct
  · exact earlier.issued i S original
  exact ⟨_,earlier.ordinary,direct⟩

theorem lines (U : Nat) : Lines (snapshot M (directory f large xs D) old t U) := by
  intro a S hit
  rcases prior.issued hit with original | ⟨_,bound,atName⟩
  · have active : ∀ n, Active (finalTheory large xs) n → Active t n := by
      rintro n ⟨_,hit,safe⟩
      exact ⟨_,prior.grows.visible.lookup hit,safe⟩
    cases BranchSchedule.lines M D prior.assigned.distinct prior.order large U _ _ original with
    | header different ends => exact .header different ends
    | direct link names agreement =>
      obtain ⟨ty,v,eq,word,body⟩ := link.printed
      refine .direct (d := _) ⟨link.label,active _ link.active,prior.grows.visible.lookup link.seen,
        link.permitted,link.scope,link.names.mono active,ty,v,eq,word,?_⟩ names agreement
      cases body with
      | sealed absent invisible => exact .sealed absent invisible
      | transparent body levels known value => exact .transparent body levels (known.mono active) value
  · exact bound.issued atName old U

theorem receives (used : e ∈ published xs) (family : subject large e = some g) :
    CallerLevels.Receives M (directory f large xs D).book old t g.request := by
  have declared := posted large used
  rw [(described family f).1] at declared
  have current := growth Theory.init g.issued ((reference large).mpr prior.order).1 declared
  have present := prior.retains (present_line [] f large used)
  rw [(described family f).2] at present
  exact g.caller M (alphabet f) (registered large D prior.assigned.distinct prior.order used family)
    present prior.unique (current.trans prior.grows) prior.history.valid

theorem identify (used : e ∈ published xs)
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large e))
    (valid : HeadDirectory.Good U us) (size : us.length = ci.uvars)
    (key : env.constantAt ci.name us = h) :
    FixedTarget.Named (snapshot M (directory f large xs D) old t U) env h := by
  have entry := certified large prior.order used member valid size
  exact ⟨_,_,ci,{entry with seen := prior.grows.visible.lookup entry.seen},key⟩

omit prior [DecidableEq N] in
theorem layout (path : (reading (snapshot M D old t U) other).path
    (D.book.scope M U) env hs Γ) : FixedTarget.Layout D.book env :=
  .layers (Preserves.layers (D := reading (snapshot M D old t U) other) path)

end Continued

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
