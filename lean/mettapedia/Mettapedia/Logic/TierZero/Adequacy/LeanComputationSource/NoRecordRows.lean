module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberBounds
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrigins
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Families whose rows cannot supply record fields

A block with no marked rows and no singleton rows rules out both
record conventions. It can still have saturated instances and
typed constructors. The test persists through arbitrary parameter
applications and unrelated declarations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Path tag reached)
open UnseenValues (const primitive defined)
open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration typeOfAt recursorAt)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ConstructorMember (ctorName)
open RecursorConclusions (demand)
open QuotientMembers (member quotientSchemeRaw classSortAt quotHead classHead liftHead indHead
  quotType classType liftType indType)

open FieldIndices.Scope (position)
open ConstructorLookup (first following nth after seqTy Row tableOfRows chosen)
open ConstructorLookup.Written (Skip Pick)
open RecordSources (rows)
open Elimination (paramAt whereAt formerAt)

open ContainerInstance (shift)
open ReadbackOrigins (Path)
open ConstructorLookup (ctor stop marker eta)
open ProjectionInputs (record earlier)

namespace NoRecordRows

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h : T (Names N) Ω head} {k : T (Names N) Ω pos}
    {p : T (Names N) (head :: Ω) expr} {b : T (Names N) Ω block}
    {g z : T (Names N) Ω seqTy} {t a v : TermAt N Ω} {c : T (Names N) Ω Articles.name}
    {l : T (Names N) Ω level} {flag : T (Names N) Ω eta}

inductive Plain (h : T (Names N) Ω head) :
    T (Names N) (head :: Ω) expr → T (Names N) Ω block → Prop where
  | parameter {p : T (Names N) (head :: Ω) expr} {A body} :
      (∀ a, Plain h (appAt noSorts p (shift head a)) (substitute body a)) →
      Plain h p (paramAt noSorts A body)
  | opened {p : T (Names N) (head :: Ω) expr} {b : T (Names N) Ω block} {rs : List (Row (Names N) Ω)} :
      RecordOpening.Opens h p first b (tableOfRows rs) →
      (∀ r ∈ rs, r.permission = none ∧ r.fields.length ≠ 1) → Plain h p b

def Available (old : Library N) :=
  ∀ ⦃Ω⦄ ⦃h : T (Names N) Ω head⦄ ⦃facts : Facts Judged (Names N) Ω⦄ ⦃l e r b⦄,
    Path old facts h (declaration l e r b) → Plain h (const (.var .zero)) b

inductive Classified : Introductions.Predicate (Names N) where
  | instanceOf {Δ : List (Ty H Empty)} {facts : Facts Judged (Names N) Δ} {s h k p b} :
      Plain h p b → Classified ⟨Δ,facts,ContainerInstance.ask s h k p b⟩

theorem Available.instanceOf (ok : Available old) (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,ContainerInstance.ask t h k p b⟩) : Plain h p b := by
  have found := ContainerInstance.introductions.induct
    (by rintro _ ⟨_,_,rfl⟩; nofun) (fun q => Locals q.hypotheses → Classified q) (by
      intro q step quiet _ localFacts
      cases step with
      | start _ line =>
        exact .instanceOf (ok (DeclarationOrigins.parent localFacts line.1 (by nofun)))
      | next x prior =>
        cases prior.2 quiet rfl localFacts with
        | instanceOf layout =>
          cases layout with
          | parameter next => exact .instanceOf (next x)
          | opened shape _ => cases shape)
    seen (by intro j mem; cases locals _ mem <;> nofun) rfl locals
  cases found with
  | instanceOf layout => exact layout

def Unmarked (g : T (Names N) Ω seqTy) :=
  (∀ w t rest, g ≠ marker w (ctor t rest)) ∧ (∀ t rest, g ≠ ctor t (stop rest))

theorem unmarked {rs : List (Row (Names N) Ω)}
    (safe : ∀ r ∈ rs, r.permission = none ∧ r.fields.length ≠ 1) : Unmarked (tableOfRows rs) := by
  cases rs with
  | nil => exact ⟨by nofun,by nofun⟩
  | cons r rs =>
    have here := safe r List.mem_cons_self
    obtain ⟨flag,ts⟩ := r
    obtain ⟨rfl,ne⟩ := here
    cases ts with
    | nil => exact ⟨by nofun,by nofun⟩
    | cons t ts =>
      cases ts with
      | nil => exact (ne rfl).elim
      | cons u us => exact ⟨by nofun,by nofun⟩

variable (M : Places N)
include M

theorem Plain.after (plain : Plain h p b) (locals : Locals hs)
    (table : From (Issued old) ⟨Ω,hs,rows h first p b g⟩)
    (skip : From (Issued old) ⟨Ω,hs,after k g z⟩) : Unmarked z := by
  have opened := (MemberBounds.table locals).mp table
  cases plain with
  | parameter => cases opened
  | @opened _ _ rs layout safe =>
    obtain rfl := opened.unique layout
    obtain ⟨j,rfl⟩ := MemberBounds.after_position M locals skip
    obtain ⟨_,rfl⟩ := (RecordOpening.after_iff noParameters M MemberBounds.isolated
      (MemberBounds.clear locals) rs j _).mp skip
    exact unmarked (fun r mem => safe r (List.mem_of_mem_drop mem))

theorem Available.no_earlier (ok : Available old) (locals : Locals hs) :
    ¬ From (Issued old) ⟨Ω,hs,earlier t c k a v l⟩ := by
  intro seen
  exact RecordSteps.inferred_steps.induct (by rintro _ ⟨_,_,rfl⟩; nofun)
    (fun q => Locals q.hypotheses → False) (by
      intro q step quiet _ localFacts
      cases step with
      | fromBlock _ _ _ _ _ _ _ _ _ _ _ _ _ inst _ _ _ rows afterAt =>
        exact ((ok.instanceOf localFacts inst.1).after M localFacts rows.1 afterAt.1).2 _ _ rfl
      | index _ _ _ _ _ _ _ prior => exact prior.2 quiet rfl localFacts)
    seen (by intro j mem; cases locals _ mem <;> nofun) rfl locals

theorem Available.no_record (ok : Available old) (locals : Locals hs) :
    ¬ From (Issued old) ⟨Ω,hs,record t c k flag a v⟩ := by
  intro seen
  cases (RecordSteps.view_steps.recover (by rintro _ ⟨_,_,rfl⟩; nofun)
    (by intro j mem; cases locals _ mem <;> nofun) rfl).mp seen with
  | explicit _ _ _ _ _ _ _ _ _ _ inst _ rows afterAt =>
    exact ((ok.instanceOf locals inst).after M locals rows afterAt).1 _ _ _ rfl
  | bounded _ _ _ _ _ _ prior _ => exact ok.no_earlier M locals prior

omit M in
theorem Available.directory {U : Nat} {R : Book N U} {D : ReadbackScope.Reader N U R.names}
    (ok : Available R.old) : ReadbackRecords.Directory R D where
  selection := by
    intro Δ env facts Γ w c k e b v g x S path ctx kind
    cases kind with
    | declared hit => exact (ok.no_record R.places ctx.locals hit).elim
    | inferred hit => exact (ok.no_earlier R.places ctx.locals hit).elim
  eta := by
    intro Δ env facts Γ w c k e b v x S path ctx hit
    exact (ok.no_record R.places ctx.locals hit).elim

end
end NoRecordRows
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
