module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceTables
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicTests
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinarySupport

/-!
# An arbitrary public group at the end of a library

The group can be a question or a publication. The local comparisons
recover the scope of its entire spelling. No field levels, index
typing or generated recursor derivations are requested in order
to compare selection with these reference questions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory History)
open Revision.Layout (Request)
open _root_.Lean (Name)
open FamilyControls (Directory)
open OrdinaryPrefix (active Prefix book)
open OrdinaryAgreement (Distinct)
open Articles (Policy)
open DeclarationOrder (Library after)
open OriginalArticle (Steps)
open OrdinaryArticleAgreement (Action Encoding publications questions)
open Execution (Checks)
open SelectedSpine (Host)
open FamilyReading (Questions Display Format line)
open Ordinary (params)
open CoreReadback (Book)
open Files (Names)
open InductiveFiles (Family)
open FormationSpine (Header)
open RowPermissions (marker)
open MixedReadback (Correspondence)
open PublicationOrder (Vacant)

namespace FinalGroup

noncomputable section

def last {N : Type} [DecidableEq N] (p : Policy) (i : Option N) (S : Files.Says N) : Steps N p :=
  match i with
  | none => [.require S]
  | some j => [.publish j S]

def Earlier (α : AxiomPolicy) (xs : List Action) :=
  OrdinaryHistory.Sequence α .empty (publications xs) ∧
  ∀ q ∈ questions .empty xs, Revision.Single α q.1 q.2

abbrev theory (xs : List Action) := Theory.empty.append (publications xs)

variable {N : Type} {d : Directory N} {r : Request} {a : Features} {flags : List Features}
    {R : Book N r.d.uvars} {D : ReadbackScope.Reader N r.d.uvars R.names}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)} {p : Policy} {α : AxiomPolicy} {i : Option N}
    {refer : N → Name} {M : Places N} {xs : List Action} {old : Library N} {t : Theory}

theorem first_free (fmt : Format r a flags) (plain : r.d.norig = r.d.ntypes)
    (vacant : Vacant t (.family r)) : t.env.lookup (r.d.typeName 0) = none := by
  obtain ⟨ty,atType,_⟩ := fmt.first
  have publicType : ty ∈ r.d.types.take r.d.norig := by
    rw [plain,InductDecl.ntypes,List.take_length]; exact List.mem_of_getElem? atType
  rw [InductDecl.typeName,atType]
  exact (fmt.in_theory vacant).public_fresh (Block.typeInfo r.d false ty)
    (List.mem_map_of_mem publicType)

theorem fresh (before : Prefix M d refer old t) (fmt : Format r a flags)
    (plain : r.d.norig = r.d.ntypes) (vacant : Vacant t (.family r))
    (name : ∀ j, i = some j → refer j = r.d.typeName 0) :
    ∀ j, i = some j → j ∉ old.map Prod.fst := by
  intro j eq seen
  obtain ⟨⟨k,S⟩,atSlot,same⟩ := List.mem_map.mp seen
  obtain ⟨ci,hit,display⟩ := before.issued _ _ atSlot
  have resolved := display.name.symm.trans ((congrArg refer same).trans (name j eq))
  rw [resolved,first_free fmt plain vacant] at hit
  cases hit

theorem protected_signature (xs : List Action) : TypeFormation.Protected (theory xs) := by
  intro installed
  have wrong := installed.1
  change ((publications xs).foldl Env.extend Env.empty).quotInit = true at wrong
  rw [Env.quotInit_foldl_extend] at wrong
  cases wrong

theorem stable (xs : List Action) : ProjectionUniverses.Stable (theory xs) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ active
  cases active

theorem Earlier.prior (yes : Earlier α xs) : FamilyReading.Prefix (theory xs) := by
  have run := OrdinaryHistory.revised .empty yes.1
  exact ⟨run.valid,NameCoverage.history run (protected_signature xs),
    (TypeFormation.projected run (stable xs) (protected_signature xs)).products,
    TypedSpine.projected run (stable xs)⟩

variable [DecidableEq N] {ss : Steps N p}

theorem last_checked {S : Files.Says N} (F : Host N) :
    Checks F p old (last p i S) ↔
      (∀ j, i = some j → j ∉ old.map Prod.fst) ∧
        LibraryRenaming.Scoped p (old.map Prod.fst) S ∧ Execution.Uses F p old S := by
  constructor
  · intro run
    cases i with
    | none => cases run with | require visible used _ => exact ⟨by nofun,visible,used⟩
    | some j =>
      cases run with
      | publish clear visible used _ _ => exact ⟨by rintro _ h; cases h; exact clear,visible,used⟩
  · rintro ⟨clear,visible,used⟩
    cases i with
    | none => exact .require visible used .empty
    | some j => exact .publish (clear j rfl) visible used (.same _) .empty

theorem last_iff (display : Display R r.d (marker r) h ms) (oldBook : Correspondence R D)
    (safe : R.safety = .safe) (valid : R.theory.Valid) (names : NameCoverage.Bound R.theory)
    (fmt : Format r a flags) (vacant : Vacant R.theory (.family r))
    (scope : PrintedNames.SupportedContext (R.old.map Prod.fst) R.theory r.d.uvars R.safety R.root [])
    (F : Host N) :
    Checks F p R.old (last p i (line r R a h ms)) ↔
      (∀ j, i = some j → j ∉ R.old.map Prod.fst) ∧ ∀ q ∈ PublicArticle.family r a, q.holds R.theory := by
  have selection := FamilyReading.selection (p := p) display oldBook safe valid names fmt vacant F
  rw [last_checked,selection,PublicArticle.at_family (R := R) safe]
  exact and_congr_right fun _ => ⟨And.right,fun q => ⟨PrintedNames.group_scope display scope q p,q⟩⟩

abbrev current (M : Places N) (d : Directory N) (refer : N → Name)
    (ss : Steps N p) (xs : List Action) (U : Nat) :=
  book M d refer (after [] ss) (theory xs) U

variable (input : Encoding M d refer α p ss xs)
include input

theorem prefix_data (yes : Earlier α xs) :
    Prefix M d refer (after [] ss) (theory xs) ∧ History α (theory xs) ∧
    PrintedNames.Signature d ((after [] ss).map Prod.fst) (theory xs) .safe := by
  obtain ⟨bound,sig⟩ := PrintedNames.ordered input OrdinaryPrefix.initial Theory.init (.initial _) yes.1 yes.2
  exact ⟨input.extend OrdinaryPrefix.initial bound,OrdinaryHistory.revised .empty yes.1,sig⟩

theorem comparison (labels : Distinct d (active d refer))
    (display : Display (current M d refer ss xs r.d.uvars) r.d (marker r) h ms)
    (fmt : Format r a flags) (vacant : Vacant (theory xs) (.family r))
    (name : ∀ j, i = some j → refer j = r.d.typeName 0) (F : Host N) :
    Checks F p [] (ss ++ last p i (line r (current M d refer ss xs r.d.uvars) a h ms)) ↔
      Earlier α xs ∧ ∀ q ∈ PublicArticle.family r a, q.holds (theory xs) := by
  have prefixCheck := PrintedNames.agreement input labels F
  have tail (yes : Earlier α xs) :
      Checks F p (after [] ss) (last p i (line r (current M d refer ss xs r.d.uvars) a h ms)) ↔
        ∀ q ∈ PublicArticle.family r a, q.holds (theory xs) := by
    obtain ⟨before,history,sig⟩ := prefix_data input yes
    refine (last_iff (i := i) display (.ordinary (before.exactBook labels _)) rfl history.valid
      (NameCoverage.history history (protected_signature xs)) fmt vacant (.printed (PrintedNames.initial M d _) sig trivial)
      F).trans (and_iff_right (fresh before fmt display.plain vacant name))
  constructor
  · intro run
    obtain ⟨head,final⟩ := RelativeSelection.split M (old := []) List.nodup_nil run
    exact ⟨prefixCheck.mp head,(tail (prefixCheck.mp head)).mp final⟩
  · rintro ⟨yes,tests⟩
    exact RelativeSelection.splice M (old := []) List.nodup_nil
      (prefixCheck.mpr yes) ((tail yes).mpr tests)

end
end FinalGroup
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
