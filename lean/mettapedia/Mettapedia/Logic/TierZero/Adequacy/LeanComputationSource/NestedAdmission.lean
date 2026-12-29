module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedDeclaration
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a recursive declaration before its public name exists

At admission the family head is a new variable. The earlier container
and its constructors keep their original interpretation under this
binder. A successful recursive premise still requires independent
formation and elimination judgments for the same text.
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

namespace NestedAdmission

open Elimination (block)
open ContainerInstance (shift)
open UnseenValues (head)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.CanonicalRecursion (display)
open FieldIndices (Scope)
open RecursorViews (opening across initial_left initial_right)
open RecursorAdmission (marking)
open MotiveInstance (prepared choose)
open BlockEnvironment (source)
open Files (Names Issued)
open Ordinary (context params)
open InductiveAdmission (declaration)
open DeclarationOrder (Allows Library)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}
    {N : Type}

noncomputable def localScope (src : Scope B Γ) (d : InductDecl) : Scope B (head :: Γ) :=
  prepared (across src) (.var .zero) .zero d

theorem transfer (src : Scope B Γ) (d : InductDecl) :
    RecursorSubstitution.Transfer d (PublishedNames.names d) opening.right
      (source d src) (localScope src d) where
  localAt := fun _ => rfl
  levelAt := by
    intro u
    change opening.read _ = shift head (src.universeAt _)
    rw [initial_right,BlockNames.reindex]
    rfl
  constant := by
    intro c us legal
    change opening.read _ = choose (across src) (.var .zero) .zero d c _
    rw [initial_right,choose,PublishedNames.reserved _ _ legal]
    simp only [BlockNames.external_levels]
    rfl
  record := by
    intro c
    change (opening.read (src.recordAt c).1,opening.read (src.recordAt c).2) = _
    rw [initial_right,initial_right]
    rfl
  literal := fun l => initial_right (src.literalAt l)

theorem signature (src : Scope B Γ) (zero : src.universeAt .zero = zeroAt noSorts)
    (valid : d.Scoped) (distinct : (PublishedNames.names d).Nodup) :
    RecursorOpening.Signature (localScope src d) d (.var .zero) (zeroAt noSorts) := by
  have ok := MotiveInstance.signature (across src) (.var .zero) .zero valid distinct
  have atZero : (across src).universeAt (BlockNames.target d .zero) = zeroAt noSorts := by
    change shift head (src.universeAt _) = _
    rw [BlockNames.target,ite_self,zero]
    rfl
  rw [atZero] at ok
  exact ok

variable {src : Scope (Names N) (params r.d.uvars)}
    {b : T (Names N) (params r.d.uvars) block}
    (input : NestedOwners.Input t v r)
    (free : DisplayBlock.External (PublishedNames.names r.d) r.d)
    (zero : src.universeAt .zero = zeroAt noSorts)
    (written : NestedDeclaration.text src r = some b)
include input free zero written

theorem inputs : RecursorAdmission.Inputs (display r.d) (marking (display r.d))
    (localScope src (display r.d)) b := by
  let d := display r.d
  have distinct : (PublishedNames.names d).Nodup := by
    rw [PublishedNames.displayed_records input.shape]
    exact input.distinct
  have sig := signature src zero (CanonicalRecursion.scope input.header.scope) distinct
  have nonempty : 0 < d.ntypes := List.length_pos_iff.mpr (MotivePolicy.nonempty input.shape)
  refine ⟨sig,nonempty,?_⟩
  have splitAt : PublishedNames.Partition d := by
    unfold PublishedNames.Partition d
    rw [CanonicalRecursion.container,CanonicalRecursion.ntypes,CanonicalRecursion.norig]
    exact PublishedNames.partition input.header
  have pre : PublicOpening.Prefix (FamilyFormation.below head (context N r.d.uvars))
      (RecursorOpening.initialState (marking d)) opening (source d src) (localScope src d)
      [] d (PublishedNames.names d) 0 (zeroAt noSorts) := by
    refine ⟨RecursorOpening.initial sig (RecursorAdmission.fresh N _),
      PublicOpening.related (transfer src d),
      MotiveInstance.names (across src) (.var .zero) .zero splitAt distinct,
      rfl,MotiveTable.Positions.start,?_⟩
    change InductiveAdmission.shift (marking d) = _
    unfold marking
    split <;> rfl
  have aligned := NestedOpening.telescope (NestedDeclaration.data input free)
    (types := r.d.types) (by simp only [display,List.map_map]; rfl)
    (by rw [PublishedNames.names,PublishedNames.displayed_entries]; exact free.indices)
    (j := 0) rfl (Nat.zero_le _) pre (b := b) written
  rw [initial_left,initial_right] at aligned
  exact aligned

theorem allows (C : GuardedPremises.Interpretation (Names N))
    {l : T (Names N) (params r.d.uvars) level} {e : T (Names N) (params r.d.uvars) elimination}
    {old : Library N} {p : Articles.Policy} :
    Allows C p old (UnseenValues.forAll r.d.uvars (declaration l e (marking r.d) b)) ↔
      From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,BlockFormation.formed l e b⟩ ∧
      From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,Elimination.ask l b e⟩ := by
  have test := RecursorAdmission.standard (old := old) (p := p) (l := l) (e := e) C
    (inputs input free zero written)
  have same : marking (B := Names N) (Γ := params r.d.uvars) (display r.d) = marking r.d := by
    rw [marking,CanonicalRecursion.recursion,marking]
  rwa [same] at test

end NestedAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
