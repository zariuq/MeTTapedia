module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SchedulePaths
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicPositions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedEquations

/-!
# Recovering every public type former, constructor and recursor

A line supplies the bounds for both indices of a constructor. Its
associated records fix the reference name at those indices, and the
target test accounts for the motive parameter of a recursor. The
computation case recovers the equation at its independently numbered
method position.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open CallerLevels (Registered)
open Revision.Layout (Request)
open Revision

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open Files (Names)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open PublicPage (Page)
open ValueWords (reading)
open IssuedVocabulary (Preserves)
open CanonicalSchedule (Item)
open HeadLevels (spine)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {e : Entry} {g : Subject} {i : Item} {ci : ConstInfo} {U other : Nat}
    {us : List VLevel} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {h : T (Names N) Ω head}

open CodedDerivations
open Mettapedia.GSLT.LanguageDef

variable {t : Theory} {r : Request}

open RecursorAdmission (marking)
open RecursorSubstitution (apply)
open LevelTransport (assignment)

variable {l : T (Names N) Ω UnseenValues.level}

open RecursorRanges (Plan)
open PublicSlots (widths)
open MotiveSpecialization (target)

variable [DecidableEq N]

variable {old : DeclarationOrder.Library N} {current : Theory}
    (prior : Continued M D f large xs old current)
include prior

theorem slot_plan (page : Page M t .v438 g.request) (used : e ∈ published xs)
    (family : subject large e = some g)
    (source : page.src = (directory f large xs D).book.scope M g.request.d.uvars)
    (flags : page.flags = g.features) (wf : HeadDirectory.Good U us)
    (size : us.length = g.request.d.uvars)
    (path : (reading (snapshot M (directory f large xs D) old current U) other).path
      ((directory f large xs D).book.scope M U) env hs Γ)
    (ctx : (snapshot M (directory f large xs D) old current U).Context env hs Γ (reading (snapshot M (directory f large xs D) old current U) other)) :
    Plan (snapshot M (directory f large xs D) old current U) env hs Γ (spine env.universeAt (f (key e)) us)
      (EquationPermission.policy .v438 page.flags) (marking g.request.d)
      (apply (assignment env.universeAt us g.request.d.uvars) page.text)
      g.request.d.ntypes (widths g.request.d) (widths g.request.d)
      (FixedTarget.Named (snapshot M (directory f large xs D) old current U) env) := by
  let R := snapshot M (directory f large xs D) old current U
  have known : Registered (directory f large xs D).book (f (key e)) g.request.d page.policy := by
    change Registered _ _ _ (Recursors.declared page.flags)
    rw [flags]
    exact registered large D prior.assigned.distinct prior.order used family
  have layout := Continued.layout path
  have claim {ci : ConstInfo} {ls : List VLevel} {h : T (Names N) Ω head}
      (mem : ci ∈ g.request.records) (valid : HeadDirectory.Good U ls)
      (width : ls.length = ci.uvars) (assigned : env.constantAt ci.name ls = h) :
      FixedTarget.Named R env h := by
    apply prior.identify used _ valid width assigned
    rw [(described family f).1]
    exact mem
  obtain ⟨bounds,slots⟩ := PublicSlots.page page g.direct
    (assignment env.universeAt us g.request.d.uvars) (spine env.universeAt (f (key e)) us)
  refine ⟨slots,bounds,?_,?_,?_,?_⟩
  · intro j inside
    obtain ⟨ci,mem,arity,found⟩ := PublicSlots.former page g.direct.plain inside
    exact claim mem wf (size.trans arity.symm) (PublicSlots.assigned layout known found us .zero)
  · intro j i m atRow inside
    obtain ⟨n,c,hit⟩ := PublicSlots.slot atRow inside
    obtain ⟨ci,mem,arity,found⟩ := PublicSlots.constructorAt page g.direct.plain (List.mem_of_getElem? hit)
    exact claim mem wf (size.trans arity.symm) (PublicSlots.assigned layout known found us .zero)
  · intro j inside u valid asked
    have inRange := inside.trans_eq (PublicSlots.count g.request.d)
    have permitted : page.policy.large = true ∨ u = .zero :=
      PublicLicence.target_under ctx.scale ctx.locals page.granted valid asked
    have actual : target page.policy u = u := by
      unfold target
      split
      · rfl
      · exact (permitted.resolve_left (by assumption)).symm
    have call := PublicSlots.assigned layout known (PublishedNames.recursor_at g.distinct inRange) us u
    rw [actual] at call
    exact claim (PublicSlots.recursor page inRange) (CallerLevels.fits page.policy wf valid)
      (CallerLevels.arity size page.policy u) call
  · intro j i m atRow inside u valid x y A _ seen permission _
    obtain ⟨n,c,hit⟩ := PublicSlots.slot atRow inside
    have supply := prior.receives used family
    have layers := Preserves.layers (D := reading R other) path
    exact ⟨_,_,ScopedDirectory.registered (R := R) known layers size wf g.direct source ctx.locals
      supply rfl (NameCoverage.safe prior.history rfl) hit valid permission ⟨x,y,A⟩ seen⟩

theorem family_directory (U other : Nat) :
    MixedDirectory.Families (snapshot M (directory f large xs D) old current U) (reading (snapshot M (directory f large xs D) old current U) other)
      (FixedTarget.Named (snapshot M (directory f large xs D) old current U)) := by
  intro Ω env hs Γ h l e r B path ctx parent
  cases open_family (other := other) prior ctx.toState parent with
  | issued page used family source _ flags wf size =>
    exact (slot_plan prior page used family source flags wf size path ctx).family ctx

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
