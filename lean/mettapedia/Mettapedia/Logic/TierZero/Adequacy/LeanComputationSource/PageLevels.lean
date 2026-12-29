module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicPage
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedProjection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Universe application of the published inductive block

Opening a published declaration substitutes the supplied levels in
its header and its block. The evaluation context can contain any
number of local entries above its universe parameters.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace PageLevels

open Lean4Lean (VLevel)
open HeadLevels (origin instanceAt localContext)
open LevelAgreement (context encode)
open Ordinary (From params)
open LevelTransport (assignment index)
open Files (Names Issued)
open RecursorSubstitution (Map)
open PublicPage (Page)
open EquationPermission (elimination)
open Elimination (block)
open DeclaredFeatures (recTy)
open Spec (Revision)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations

variable {N : Type} {Γ Δ : List (Ty H Empty)} {n U : Nat}
    (M : Places N) {ls : List VLevel} {r : Spec.Revision.Layout.Request}
    {t : Spec.Revision.Theory} {v : Revision}

theorem encode_at (e : context (V := Empty) [] n = Γ) (u : VLevel) :
    LevelFacts.atScope M n e u =
      encode (fun i => LevelFacts.atScope M n e (.param i)) u := by
  subst Γ
  rfl

theorem over_levels (σ : Map (Names N) Γ Δ) (f : Nat → T (Names N) Γ level) (u : VLevel) :
    RecursorSubstitution.apply σ (encode f u) =
      encode (fun i => RecursorSubstitution.apply σ (f i)) u := by
  induction u with
  | zero | param => rfl
  | succ a ih => exact congrArg (FieldSorting.riseAt noSorts) ih
  | max a b ih jh => exact congrArg₂ FieldLevels.sup ih jh
  | imax a b ih jh => exact congrArg₂ (ProjectionInputs.productAt noSorts) ih jh

theorem parameter (Δ : List (Ty H Empty)) (U : Nat) (size : ls.length = n) (i : Nat) :
    RecursorSubstitution.apply (assignment (origin M Δ U) ls n)
      (LevelFacts.read M n (.param i)) =
    origin M Δ U ((VLevel.param i).inst ls) := by
  by_cases inside : i < n
  · have eq := LevelTransport.recover M (LevelTransport.variableAt n i inside)
    rw [LevelTransport.at_variable] at eq
    rw [eq]
    change assignment (origin M Δ U) ls n level (LevelTransport.variableAt n i inside) = _
    rw [LevelTransport.at_level,LevelTransport.at_variable,VLevel.inst,List.getD_eq_getElem?_getD]
  · have away {Ω : List (Ty H Empty)} (e : context [] n = Ω) :
        LevelFacts.atScope M n e (.param i) = UnseenValues.zeroAt noSorts := by
      subst Ω
      change LevelAgreement.parameters (B := Names N) noParameters M [] n i = _
      rw [LevelAgreement.parameters,dite_eq_right inside]
      rfl
    have none : ls[i]? = none := List.getElem?_eq_none (by omega)
    rw [LevelFacts.read,away,VLevel.inst,List.getD_eq_getElem?_getD,none]
    rfl


theorem specialized (Δ : List (Ty H Empty)) (U : Nat) (size : ls.length = n)
    (u : VLevel) :
    RecursorSubstitution.apply (assignment (origin M Δ U) ls n) (LevelFacts.read M n u) =
      origin M Δ U (u.inst ls) := by
  rw [LevelFacts.read,encode_at,over_levels]
  induction u with
  | zero => rfl
  | param i => exact parameter M Δ U size i
  | succ a ih => exact congrArg (FieldSorting.riseAt noSorts) ih
  | max a b ih jh => exact congrArg₂ FieldLevels.sup ih jh
  | imax a b ih jh => exact congrArg₂ (ProjectionInputs.productAt noSorts) ih jh

theorem mode (σ : Map (Names N) Γ Δ) (v : Revision) (imp : Bool) (q : Spec.Recursors.Policy) :
    RecursorSubstitution.apply σ (RecursorTarget.describe v imp q) =
      RecursorTarget.describe v imp q := by
  unfold RecursorTarget.describe RecursorTarget.mode
  cases v <;> cases imp <;> cases h : q.k <;> cases l : q.large <;> rfl

theorem recursion (σ : Map (Names N) Γ Δ) (d : Spec.InductDecl) :
    RecursorSubstitution.apply σ (RecursorAdmission.marking d) = RecursorAdmission.marking d := by
  unfold RecursorAdmission.marking
  split <;> rfl


variable (page : Page M t v r) (Δ : List (Ty H Empty))

noncomputable def body (U : Nat) (ls : List VLevel) : T (Names N) (context Δ U) block :=
  RecursorSubstitution.apply (assignment (origin M Δ U) ls r.d.uvars) page.text

theorem header (size : ls.length = r.d.uvars) :
    LevelTransport.image (origin M Δ U) ls page.header =
      InductiveAdmission.declaration (origin M Δ U (r.d.resultLevel.inst ls))
        (RecursorTarget.describe v page.flags.impredicative page.policy)
        (RecursorAdmission.marking r.d) (body M page Δ U ls) := by
  let σ := assignment (origin M Δ U) ls r.d.uvars
  change InductiveAdmission.declaration (RecursorSubstitution.apply σ page.result)
    (RecursorSubstitution.apply σ page.mode)
    (RecursorSubstitution.apply σ (RecursorAdmission.marking r.d)) _ = _
  rw [PublicPage.Page.result,page.levels,specialized M Δ U size,
    PublicPage.Page.mode,PublicLicence.tag page.granted,mode,recursion]
  rfl

theorem opens (size : ls.length = r.d.uvars) :
    HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (context Δ U) page.line) ls.reverse
      (InductiveAdmission.declaration (origin M Δ U (r.d.resultLevel.inst ls))
        (RecursorTarget.describe v page.flags.impredicative page.policy)
        (RecursorAdmission.marking r.d) (body M page Δ U ls)) := by
  rw [← header M page Δ size]
  exact LevelTransport.applied _ _ size page.header

include page in
theorem levelScope : r.d.resultLevel.WF r.d.uvars := by
  obtain ⟨_,checked⟩ := page.input.header.formed
  have well := (checked.2.2.2.1 page.first (List.mem_of_getElem? page.atFirst)).1
  have found := page.atFirst
  unfold Spec.InductDecl.resultLevel
  cases eq : r.d.types with
  | nil => trivial
  | cons h ts =>
    rw [eq,List.getElem?_cons_zero] at found
    exact (Option.some.inj found).symm ▸ well


open NamedContainer (TermAt)
open ConstructorLookup (Row seqTy)
open ContainerInstance (Consumes underHead)
open FieldIndices.Scope (position)
open IssuedRecord (Local)
open UnseenValues (headSays)

variable {hs : Facts LogicRange.Judged (Names N) (context Δ U)}
    {lib : List (N × Files.Says N)} {group : N}
    (ordered : (lib.map (·.1)).Nodup) (ambient : ∀ a ∈ hs, Local a)
    (wf : ∀ l ∈ ls, l.WF U) (present : (group,page.line) ∈ lib) (size : ls.length = r.d.uvars)

include ordered ambient wf present size in
theorem lookup (other : TermAt N Δ U Articles.scheme) :
    From (Issued lib) ⟨_,localContext M Δ hs,
      headSays (instanceAt M Δ U group ls) other⟩ ↔
      other = InductiveAdmission.declaration (origin M Δ U (r.d.resultLevel.inst ls))
        (RecursorTarget.describe v page.flags.impredicative page.policy)
        (RecursorAdmission.marking r.d) (body M page Δ U ls) := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  exact NamedContainer.named M I Δ ordered (fun a h => (ambient a h).ordinary)
    wf present (opens M page Δ size) other

/-- Only the observations below the level telescope are required
from the reader. The revision tag, scope and level order follow
from the checked page. -/
noncomputable def entry
    (ordered : (lib.map (·.1)).Nodup) (ambient : ∀ a ∈ hs, Local a)
    (wf : ∀ l ∈ ls, l.WF U) (present : (group,page.line) ∈ lib) (size : ls.length = r.d.uvars)
    {src : Scope (Names N) (context Δ U)} {owner : Lean.Name} {j : Nat}
    {xs : List (TermAt N Δ U expr)} {rest : TermAt N Δ U block}
    {rows : List (Row (Names N) (context Δ U))}
    {tail : TermAt N Δ U seqTy}
    {mark : Option Bool} {z : TermAt N Δ U expr}
    (applied : Consumes (body M page Δ U ls) xs rest)
    (opened : RecordOpening.Opens (instanceAt M Δ U group ls) (underHead xs) first rest
      (RecordOpening.rowsBefore rows tail))
    (constructor : rows[j]? = some ⟨mark,[z]⟩)
    (directory : src.recordAt owner = (constant group,position j)) :
    IssuedProjection.Entry M Δ lib group ls hs src owner j xs v
      (r.d.resultLevel.inst ls) mark z where
  scheme := page.line
  impredicative := page.flags.impredicative
  policy := page.policy
  recursion := RecursorAdmission.marking r.d
  initial := body M page Δ U ls
  afterParams := rest
  data := rows
  tail := tail
  ordered := ordered
  localFacts := ambient
  levels := wf
  listed := present
  opened := opens M page Δ size
  levelScope := VLevel.WF.inst wf
  supplied := applied
  table := opened
  constructor := constructor
  directory := directory

end PageLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
