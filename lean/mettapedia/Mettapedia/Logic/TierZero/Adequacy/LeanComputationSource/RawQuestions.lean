module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RawArticle

/-!
# Term questions left by a raw submission

Definitions, opaque values and theorems contribute term questions.
An unrestricted assumption contributes one formation question.
A theorem statement must inhabit Prop. The other statements must
inhabit some universe. The independent family
and standard role cases are discharged using their own source
rules and the names of the earlier declarations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Single)
open Revision.Core (Event)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open StandardDirectory (Directory)
open DeclarationOrder (Library)
open Articles (Policy)
open Files (Names)
open FieldIndices (Scope)
open Ordinary (params)
open MixedFormation (Printed PolicyFor)
open MixedArticleAgreement (Action Question)
open RawPublications (MayAsk)
open LibraryRenaming (Scoped)

namespace RawArticle

inductive CheckTerm
  | formation (U : Nat) (type : Expr)
  | typing (U : Nat) (term type : Expr)

def CheckTerm.holds (t : Theory) : CheckTerm → Prop
  | .formation U A => ∃ l, Revision.Derives t U .safe [] A A (.sort l)
  | .typing U v A => Revision.Derives t U .safe [] v v A

/-- This list is interpreted on submissions. Names, reservations
and role policies are checked separately. -/
def terms : Event → List CheckTerm
  | .constant (.defnInfo _ U A v .safe) | .constant (.opaqueInfo _ U A v false) =>
    [.formation U A,.typing U v A]
  | .constant (.thmInfo _ U A v) => [.typing U A (.sort .zero),.typing U v A]
  | _ => []

/-- A fixed list of axioms uses the separate standard role check.
An open list requires the submitted type to inhabit a universe. -/
def obligations (α : AxiomPolicy) : Event → List CheckTerm
  | .constant (.axiomInfo _ U A false) =>
    if α.allowedAxioms.isSome then [] else [.formation U A]
  | e => terms e

def pending : Theory → List Action → List (Theory × CheckTerm)
  | _,[] => []
  | t,.publish e :: rest => (terms e).map (t,·) ++ pending (e.commit t) rest
  | t,.ask e :: rest => (terms e).map (t,·) ++ pending t rest

variable {N : Type} {M : Places N} {f : Symbol → N} {α : AxiomPolicy}
    {old : Library N} {t : Theory} {p : Policy} {n : Name} {S : Files.Says N} {e : Event}
    {ci : ConstInfo} {U : Nat} {P : Name → Prop} {root : Scope (Names N) (params U)}

theorem pinned_terms (α : AxiomPolicy) (pinned : α.allowedAxioms.isSome = true) (e : Event) :
    obligations α e = terms e := by
  unfold obligations
  split
  · rw [pinned,ite_eq_left rfl]; rfl
  · rfl

theorem printed_terms (valid : t.Valid) (raw : Printed P root ci S) (policy : PolicyFor α p ci) :
    Single α t ci ↔ ∀ q ∈ obligations α (.constant ci), q.holds t := by
  cases raw with
  | definition ty val =>
    simp only [obligations,terms]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    constructor
    · intro accepted
      cases accepted with
      | definition _ _ _ _ domain body => exact ⟨⟨_,domain⟩,body⟩
    · rintro ⟨⟨_,domain⟩,body⟩
      exact .definition (by decide) (by nofun) ty.levels val.levels domain body
  | opaqueValue ty val =>
    simp only [obligations,terms]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    constructor
    · intro accepted
      cases accepted with
      | opaqueValue _ _ _ domain body => exact ⟨⟨_,domain⟩,body⟩
    · rintro ⟨⟨_,domain⟩,body⟩
      exact .opaqueValue (by nofun) ty.levels val.levels domain body
  | proof ty val =>
    simp only [obligations,terms]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    constructor
    · intro accepted
      cases accepted with
      | proof _ _ domain low body =>
        have wf := ((domain.forget (fun _ => valid.hidden)).closedLevels).2.2
        exact ⟨Revision.Derives.defeqDF (.sortDF wf trivial low) domain,body⟩
    · exact fun ⟨domain,body⟩ => .proof ty.levels val.levels domain rfl body
  | assumption ty =>
    have unrestricted := (policy.assumption _ _ _ rfl).2
    rw [obligations,unrestricted,ite_eq_right (by decide),List.forall_mem_singleton]
    constructor
    · intro accepted
      cases accepted with
      | assumption _ _ _ form => exact ⟨_,form⟩
    · rintro ⟨_,form⟩
      refine .assumption ⟨policy.allowed,by nofun,?_⟩ ?_ ty.levels form
      · rw [unrestricted]; trivial
      · rw [unrestricted]; nofun

theorem ordinary_terms (valid : t.Valid) (raw : Printed P root ci S) (policy : PolicyFor α p ci)
    (pinned : α.allowedAxioms.isSome = true) :
    Single α t ci ↔ ∀ q ∈ terms (.constant ci), q.holds t := by
  rw [← pinned_terms α pinned,printed_terms valid raw policy]

theorem Submission.obligations_iff [DecidableEq N] (item : Submission M f α old t p n S e)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (valid : t.Valid) (ordered : (old.map Prod.fst).Nodup)
    (scope : Scoped p (old.map Prod.fst) S) (free : MayAsk t e) :
    Question α t e ↔ ∀ q ∈ obligations α e, q.holds t := by
  cases item with
  | ordinary _ raw policy =>
    exact (and_iff_right policy.allowed).trans (printed_terms valid raw policy)
  | family group =>
    exact ⟨(by intro _ _ bad; cases bad),fun _ =>
      (group.vacant valid edition).mpr (free.other (by nofun))⟩
  | quotient =>
    refine ⟨(fun _ _ bad => nomatch bad),?_⟩
    intro _
    obtain ⟨C⟩ := exists_interpretation (Names N)
    have used := (StandardDirectory.quotient_scope p).mp scope
    have source := (StandardDirectory.installation M C addresses p).mpr (addresses.equality_at used).eqInstalled
    exact (StandardDirectory.install addresses M C valid).mp ⟨source,free.other (by nofun)⟩
  | @standard _ info _ request _ chosen permitted =>
    have none : terms (.constant info) = [] := by cases request <;> rfl
    rw [pinned_terms α chosen,none]
    refine ⟨(fun _ _ bad => nomatch bad),?_⟩
    intro _
    obtain ⟨C⟩ := exists_interpretation (Names N)
    have used := (request.scope p).mp scope
    have source := (request.needs addresses M C ordered).mpr used
    exact ⟨permitted.1,(request.agreement addresses M C valid ordered chosen permitted).mp source⟩

theorem Submission.terms_iff [DecidableEq N] (item : Submission M f α old t p n S e)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (valid : t.Valid) (ordered : (old.map Prod.fst).Nodup) (pinned : α.allowedAxioms.isSome = true)
    (scope : Scoped p (old.map Prod.fst) S) (free : MayAsk t e) :
    Question α t e ↔ ∀ q ∈ terms e, q.holds t := by
  rw [← pinned_terms α pinned,item.obligations_iff addresses edition valid ordered scope free]

end RawArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
