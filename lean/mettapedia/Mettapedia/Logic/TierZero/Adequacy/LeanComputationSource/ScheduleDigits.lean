module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSlots

/-!
# A unique arithmetic owner after the schedule

A visible type is not sufficient to authorize arithmetic. The source
requires a specific block with no parameters. Every other family in
the schedule has at least one parameter, including a graph with one
member. The argument is stable under arbitrary raw level openings.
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
open Revision.Layout (Request)
open Revision.Core (result)
open Revision
open CanonicalFamilies (Group)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open DeclarationOrder (after)
open Files (Names)
open NameCoverage (Active)
open FamilyFormation.WrittenOut (T noSorts)
open UnseenValues (head level expr)
open PublicPage (Page)
open ValueWords (reading)
open CanonicalSchedule (Item)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {a : N} {e : Entry} {g : Subject} {i : Item} {U other : Nat}
    {Ω : List (Ty H Empty)} {Γ : List LocalDecl} {h : T (Names N) Ω head}

open ReadbackOrigins (Ends)
open SelectedSpine (TermAt)
open ConstructorLookup (first)
open CodedDerivations
open Mettapedia.GSLT.LanguageDef
open UnseenValues (levelsOperation)
open Articles (scheme)

variable {S : Files.Says N} {out : T (Names N) Ω scheme} {t : Theory} {r : Request}

open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration)
open DeclaredFeatures (recTy)
open RecursorSubstitution (apply)

variable {l : T (Names N) Ω UnseenValues.level} {mode : T (Names N) Ω elimination}
    {mark : T (Names N) Ω recTy}

open NumeralAuthorization (Terminal Excludes Recognized Absent)
open FamilyFormation
open Elimination (paramAt)

variable {j : Nat} {s : T (Names N) Ω scheme}

theorem remains (seen : NumeralAuthorization.Opens s out) (kind : Ends j s) : Ends j out := by
  induction seen with
  | here => exact kind
  | level _ ih => exact ih (kind.opened _)

theorem excluded (kind : Ends j S) (different : j ≠ familyTag) : Excludes S := by
  intro Ω mode seen
  have terminal := (remains seen (kind.rename _)).now
  rcases terminal with impossible | found
  · exact (by decide +kernel : familyTag ≠ levelsOperation) (Option.some.inj impossible)
  · exact different (Option.some.inj found.symm)

theorem parameterized {w : TermAt N Ω} {tail : T (Names N) (expr :: Ω) block} :
    Terminal (declaration l mode mark (paramAt noSorts w tail)) := by
  intro Δ δ e exposure
  change NumeralAuthorization.Opens
    (declaration (apply δ l) (apply δ mode) (apply δ mark)
      (paramAt noSorts (apply δ w) (apply (RecursorSubstitution.push δ) tail))) _ at exposure
  generalize apply δ l = result at exposure
  generalize apply δ mode = policy at exposure
  generalize apply δ mark = recurrence at exposure
  cases exposure

theorem page_excludes (page : Page M t .v438 r) (parameters : r.d.params ≠ []) : Excludes page.line := by
  have read := page.written
  rw [NestedDeclaration.text] at read
  cases h : r.d.params with
  | nil => exact (parameters h).elim
  | cons p ps =>
    rw [h,NestedOpening.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,_,_,_,text⟩ := read
    rw [PublicPage.Page.line,PublicPage.Page.header,← text]
    exact parameterized.publish

theorem no_numerals (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (other : e ≠ .standard .natural) : Excludes (line f large e) := by
  by_cases kind : terminal e = familyTag
  · obtain ⟨g,family⟩ := family_of_tag large kind
    obtain ⟨_,page,_,printed,_⟩ := g.page M D.book (alphabet f)
    rw [(described family f).2,← printed]
    apply page_excludes
    cases e with
    | family => cases family; nofun
    | standard i =>
      cases i with
      | natural => exact (other rfl).elim
      | equality | equivalence | existence => cases family; nofun
      | quotient | classes | propositions | choice => cases family
  · exact excluded (line_depth M D f large e).ends kind

variable [DecidableEq N]

theorem recognized (M : Places N) (D : Index N) (f : Key → N) (large : Bool) (xs : List Command) :
    Recognized (f (.inl .natural)) (after [] (article f large xs)) := by
  intro a S there
  obtain ⟨e,_,rfl,rfl⟩ := line_at there
  by_cases h : e = .standard .natural
  · subst e
    left
    cases large
    · exact ⟨rfl,EquationPermission.small,rfl⟩
    · exact ⟨rfl,EquationPermission.large,rfl⟩
  · exact .inr (no_numerals M D f large h)

theorem absent (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (no : Entry.standard .natural ∉ published xs) : Absent (after [] (article f large xs)) := by
  intro a S there
  obtain ⟨e,used,rfl,rfl⟩ := line_at there
  exact no_numerals M D f large (fun h => no (h ▸ used))

omit [DecidableEq N] in
theorem installed (large : Bool) (good : ordered [] xs = true)
    (used : Entry.standard .natural ∈ published xs) : NumericImport.Installed (finalTheory large xs) := by
  have issued := (Subject.standard (CanonicalSchedule.numbers large)).issued
  have more := growth Theory.init issued ((reference large).mpr good).1 (posted large used)
  have first : NumericImport.Installed
      (Revision.addFamily .empty (CanonicalSchedule.numbers large).request) := by
    cases large
    · exact NumericOwner.small_installed
    · exact NumericOwner.large_installed
  exact ⟨(library large good).2.1.valid.hidden,more.visible.lookup first.family,
    more.visible.lookup first.zero,more.visible.lookup first.successor⟩

variable {old : DeclarationOrder.Library N} {current : Theory}
    (prior : Continued M D f large xs old current)
include prior

theorem arithmetic_family (U : Nat)
    (used : Entry.standard .natural ∈ published xs) :
    ValueNumbers.Family (snapshot M (directory f large xs D) old current U) (f (.inl .natural)) := by
  have base := installed large prior.order used
  have shared : NumericImport.Installed current :=
    ⟨prior.history.valid.hidden,prior.grows.visible.lookup base.family,prior.grows.visible.lookup base.zero,
      prior.grows.visible.lookup base.successor⟩
  refine ⟨shared,⟨_,shared.family,by decide⟩,⟨_,shared.zero,by decide⟩,
    ⟨_,shared.successor,by decide⟩,?_,?_⟩
  · have known := registered large D prior.assigned.distinct prior.order used
      (g := .standard (CanonicalSchedule.numbers large)) rfl
    have label := numbers f D large used
    cases large
    · exact numeral_layout (p := Recursors.declared Group.small.features) known label M U
    · exact numeral_layout (p := Recursors.declared Group.large.features) known label M U
  · intro a S hit
    rcases prior.direct hit with original | direct
    · exact recognized M D f large xs _ _ original
    exact .inr (excluded direct (by decide +kernel))

theorem digits (U other : Nat)
    (agreement : Entry.standard .natural ∈ published xs →
      CommonCalls.Agreement current U .safe (Active current)) :
    MixedReadback.Numbers (snapshot M (directory f large xs D) old current U) (reading (snapshot M (directory f large xs D) old current U) other) := by
  by_cases used : Entry.standard .natural ∈ published xs
  · have history := prior.history
    have allowed := prior.stable
    exact .coherent (arithmetic_family prior U used)
      ⟨rfl,TypedSpine.projected history allowed,history.valid.hidden,
        TypeFormation.safe_projected history allowed rfl,agreement used⟩
  refine .absent (.inl ?_)
  intro a S hit
  rcases prior.direct hit with original | direct
  · exact absent M D f large used _ _ original
  exact excluded direct (by decide +kernel)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
