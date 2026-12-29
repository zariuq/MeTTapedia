module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedLines

/-!
# Opening a scheduled family or quotient at the caller's levels

A path from the issued statements fixes the publication, the entire
level vector and the body that was opened. The request being tested
may be under a telescope of local declarations.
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
open Revision

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (after)
open Files (Names)
open FieldIndices (Scope)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open PublicPage (Page)
open ValueWords (reading)
open CanonicalSchedule (Item)
open HeadLevels (spine)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {e : Entry} {g : Subject} {i : Item} {U other : Nat} {us : List VLevel}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {h : T (Names N) Ω head}

open UnseenValues (atLevel forLevels)
open NumeralHeader (named)
open ReadbackOrigins (Path)
open QuotientMembers (quotientScheme)
open ConstructorLookup (first)
open CodedDerivations
open Mettapedia.GSLT.LanguageDef
open UnseenValues (saysOperation levelsOperation)

variable {t : Theory}

open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration)
open DeclaredFeatures (recTy)
open RecursorAdmission (marking)
open QuotientMembers (quotientSchemeRaw)
open RecursorSubstitution (apply)
open LevelTransport (assignment)
open QuotientAgreement (edition)

variable {k : T (Names N) Ω head} {l : T (Names N) Ω UnseenValues.level}
    {mode : T (Names N) Ω elimination} {mark : T (Names N) Ω recTy} {b : T (Names N) Ω block}
    {ed : T (Names N) Ω edition}

theorem family_of_tag (large : Bool) (atFamily : terminal e = familyTag) :
    ∃ g, subject large e = some g := by
  cases e with
  | family => exact ⟨_,rfl⟩
  | standard i =>
    cases i with
    | equality | equivalence | existence | natural => exact ⟨_,rfl⟩
    | propositions | choice | classes =>
      exact (by decide +kernel : saysOperation ≠ familyTag) atFamily |>.elim
    | quotient => exact (by decide +kernel : QuotientAdmission.quotientOpId ≠ familyTag) atFamily |>.elim

theorem quotient_of_tag (atQuot : terminal e = QuotientAdmission.quotientOpId) :
    e = .standard .quotient := by
  have families : familyTag ≠ QuotientAdmission.quotientOpId := by decide +kernel
  have ordinary : saysOperation ≠ QuotientAdmission.quotientOpId := by decide +kernel
  cases e with
  | family => exact (families atQuot).elim
  | standard i => cases i <;> first | rfl | exact (families atQuot).elim | exact (ordinary atQuot).elim

variable [DecidableEq N]

inductive OpenFamily (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (xs : List Command) (U : Nat) (env : Scope (Names N) Ω) :
    T (Names N) Ω head → T (Names N) Ω elimination → T (Names N) Ω recTy → T (Names N) Ω block → Prop where
  | issued {e : Entry} {g : Subject} {t : Theory} (page : Page M t .v438 g.request) {us : List VLevel} :
      e ∈ published xs → subject large e = some g →
      page.src = (directory f large xs D).book.scope M g.request.d.uvars →
      page.line = line f large e → page.flags = g.features →
      HeadDirectory.Good U us → us.length = g.request.d.uvars →
      OpenFamily M D f large xs U env (spine env.universeAt (f (key e)) us)
        (EquationPermission.policy .v438 page.flags) (marking g.request.d)
        (apply (assignment env.universeAt us g.request.d.uvars) page.text)

variable {old : DeclarationOrder.Library N} {current : Theory}
    (prior : Continued M D f large xs old current)
    (ctx : ReadbackScope.State M U (Active current) env hs Γ
      (reading (snapshot M (directory f large xs D) old current U) other))
include prior ctx

theorem open_family (seen : Path old hs h (declaration l mode mark b)) :
    OpenFamily M D f large xs U env h mode mark b := by
  obtain ⟨e,used,ls,wf,size,rfl,code,opened⟩ := specialization M D ctx prior.direct seen
    (by change some familyTag ≠ some levelsOperation; decide +kernel)
    (by change some familyTag ≠ some saysOperation; decide +kernel)
  obtain ⟨g,family⟩ := family_of_tag large (e := e) (Option.some.inj code.symm)
  rw [arity,family] at size
  have count : ls.length = g.request.d.uvars := size
  obtain ⟨_,page,source,printed,flags⟩ := g.page M (directory f large xs D).book (alphabet f)
  rw [← (described family f).2] at printed
  rw [← printed] at opened
  have eq := opened.functional (LevelTransport.applied _ ls count page.header)
  let σ := assignment env.universeAt ls g.request.d.uvars
  change declaration _ _ _ _ = declaration (apply σ page.result)
    (apply σ (EquationPermission.policy .v438 page.flags)) (apply σ (marking g.request.d))
    (apply σ page.text) at eq
  rw [CallerLevels.mode,CallerLevels.flag] at eq
  cases eq
  exact .issued page used family source printed flags wf count

theorem open_quotient (seen : Path old hs h (quotientSchemeRaw k l ed)) :
    Entry.standard .quotient ∈ published xs ∧ ∃ u : VLevel, u.WF U ∧
      h = atLevel (named (f (.inl .quotient))) (env.universeAt u) ∧ k = named (f (.inl .equality)) ∧
      l = env.universeAt u ∧ ed = QuotientAgreement.tag .v438 := by
  obtain ⟨e,used,ls,wf,size,rfl,code,opened⟩ := specialization M D ctx prior.direct seen
    (by change some QuotientAdmission.quotientOpId ≠ some levelsOperation; decide +kernel)
    (by change some QuotientAdmission.quotientOpId ≠ some saysOperation; decide +kernel)
  obtain rfl := quotient_of_tag (e := e) (Option.some.inj code.symm)
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from size)
  rw [quotient_line] at opened
  obtain ⟨body,prior,eq⟩ := opened
  change forLevels body = forLevels (quotientScheme (named (f (.inl .equality))) (.var .zero) .v438) at prior
  cases prior
  change quotientSchemeRaw k l ed = quotientScheme (named (f (.inl .equality))) (env.universeAt u) .v438 at eq
  cases eq
  exact ⟨used,u,wf _ List.mem_cons_self,rfl,rfl,rfl,rfl⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
