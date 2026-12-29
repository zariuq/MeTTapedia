module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopePublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedMajor
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From the public block to an issued scheme

Obtain the block from the ordinary reader. Closing and reopening
its universe telescope uses the file's order. The definition of
acceptance still checks formation and elimination, and the laws of
lookup allow the surrounding library to grow.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace PublicPage

open Elimination (block)
open FieldIndices (Scope)
open Ordinary (context params)
open Files (Names Issued)
open Articles (scheme Policy)
open UnseenValues (head headSays)
open DeclarationOrder (Library Allows)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open InductiveAdmission (declaration)
open RecursorAdmission (marking)

variable {v : Revision} {r : Request} {t : Revision.Theory} {N : Type} {M : Places N}

/-- The reader retains the external environment, first feature
record and the public rows. In particular no query to the
recursor, formation test or computation is part of this data. -/
structure Page (M : Places N) (t : Revision.Theory) (v : Revision) (r : Request) where
  input : NestedOwners.Input t v r
  external : DisplayBlock.External (PublishedNames.names r.d) r.d
  src : Scope (Names N) (params r.d.uvars)
  levels : src.universeAt = LevelFacts.read M r.d.uvars
  text : T (Names N) (params r.d.uvars) block
  written : NestedDeclaration.text src r = some text
  first : InductiveType
  atFirst : r.d.types[0]? = some first
  flags : Features
  read : RowPermissions.choices r 0 = some flags

theorem exists_iff (input : NestedOwners.Input t v r)
    (env : Scope (Names N) (params r.d.uvars))
    (levels : env.universeAt = LevelFacts.read M r.d.uvars) :
    (∃ page : Page M t v r, page.src = env) ↔
      DisplayBlock.External (PublishedNames.names r.d) r.d ∧
        (NestedDeclaration.text env r).isSome = true := by
  constructor
  · rintro ⟨page,rfl⟩
    exact ⟨page.external,Option.isSome_iff_exists.mpr ⟨_,page.written⟩⟩
  · rintro ⟨external,ok⟩
    obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp ok
    have used := MotivePolicy.nonempty input.shape
    have nonempty : r.d.types ≠ [] := by
      intro empty
      apply used
      rw [display,empty,List.map_nil]
    have first : 0 < r.d.types.length := List.length_pos_iff.mpr nonempty
    have here := List.getElem?_eq_getElem first
    obtain ⟨f,found,_⟩ := RowPermissions.granted input.shape here
    exact ⟨⟨input,external,env,levels,w,ok,_,here,f,found⟩,rfl⟩

theorem uniform (input : NestedOwners.Input t v r)
    (free : DisplayBlock.External (PublishedNames.names r.d) r.d)
    (args : ContainerParameters.Available r.d)
    (env : Scope (Names N) (params r.d.uvars))
    (levels : env.universeAt = LevelFacts.read M r.d.uvars) :
    ∃ page : Page M t v r, page.src = env :=
  (exists_iff input env levels).mpr ⟨free,Option.isSome_iff_exists.mpr
    (NestedDomain.text env input.header.scope args)⟩

theorem ordinary (input : PublicRecursion.Public t v r)
    (plain : r.d.norig = r.d.ntypes)
    (env : Scope (Names N) (params r.d.uvars))
    (levels : env.universeAt = LevelFacts.read M r.d.uvars) :
    ∃ page : Page M t v r, page.src = env := by
  have earlier : ContainerAuthority.External r.d := by
    constructor
    intro ty mem C origin
    have publicPart : ty ∈ r.d.types.take r.d.norig := by
      rw [plain,InductDecl.ntypes,List.take_length]
      exact mem
    rw [r.d.container_of_take publicPart] at origin
    contradiction
  refine uniform ⟨input.header,input.shape,input.distinct,earlier⟩ ?_
    (ContainerParameters.ordinary plain) env levels
  rw [PublishedNames.names,PublishedNames.ordinary plain]
  exact input.external

namespace Page

variable (page : Page M t v r)

theorem granted : RowPermissions.Granted v r.d page.first page.flags := by
  obtain ⟨f,found,ok⟩ := RowPermissions.granted page.input.shape page.atFirst
  rw [page.read] at found
  exact Option.some.inj found ▸ ok

noncomputable section

def result : T (Names N) (params r.d.uvars) level :=
  page.src.universeAt r.d.resultLevel

def mode : T (Names N) (params r.d.uvars) elimination :=
  EquationPermission.policy v page.flags

def header : T (Names N) (params r.d.uvars) scheme :=
  declaration page.result page.mode (marking r.d) page.text

def line : Files.Says N := LevelTransport.publish page.header

def policy := PublicLicence.select r.d v page.flags

def owner (M : Places N) (r : Request) (name : N) : T (Names N) (params r.d.uvars) head :=
  HeadLevels.spine (LevelFacts.read M r.d.uvars) name (VLevel.params r.d.uvars)

end

variable (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} {p : Policy} {a : N}

theorem admission : Allows C p old page.line ↔
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      BlockFormation.formed page.result page.mode page.text⟩ ∧
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      Elimination.ask page.result page.text page.mode⟩ := by
  have zero : page.src.universeAt .zero = zeroAt noSorts := by
    rw [page.levels,LevelFacts.zero]
  exact (TelescopePublication.allows C page.header).trans
    (NestedAdmission.allows page.input page.external zero page.written C)

include C

theorem declared (present : (a,page.line) ∈ old) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,headSays (owner M r a) page.header⟩ :=
  TelescopePublication.original C M page.header present

theorem unique (present : (a,page.line) ∈ old) (distinct : (old.map Prod.fst).Nodup)
    (other : T (Names N) (params r.d.uvars) scheme) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,headSays (owner M r a) other⟩ ↔
      other = page.header :=
  TelescopePublication.unique C M page.header present distinct other

theorem target_iff (old : Library N) {m : VLevel} (wf : m.WF r.d.uvars) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      RecursorTarget.ask page.mode (page.src.universeAt m)⟩ ↔
      page.policy.large = true ∨ m = .zero := by
  rw [page.levels,policy,PublicLicence.power page.granted]
  exact PublicLicence.target M C old page.granted wf

theorem equation_iff (old : Library N) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,EquationPermission.ask page.mode⟩ ↔
      page.policy.computes = true :=
  PublicLicence.equation M C old _ page.granted

theorem permitted (old : Library N) (m : VLevel) (wf : m.WF r.d.uvars) :
    From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,RecursorTarget.ask page.mode
      (page.src.universeAt (MotiveSpecialization.target page.policy m))⟩ := by
  have good : (MotiveSpecialization.target page.policy m).WF r.d.uvars := by
    unfold MotiveSpecialization.target
    split
    · exact wf
    · trivial
  apply (page.target_iff C old good).mpr
  unfold MotiveSpecialization.target
  split
  · exact .inl ‹_›
  · exact .inr rfl

theorem wrong_target (old : Library N) (small : page.policy.large = false)
    (m : VLevel) (wf : m.WF r.d.uvars) (nonzero : m ≠ .zero) :
    ¬ From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
      RecursorTarget.ask page.mode (page.src.universeAt m)⟩ := by
  intro got
  exact nonzero (((page.target_iff C old wf).mp got).resolve_left (by simp [small]))

end Page

end PublicPage
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
