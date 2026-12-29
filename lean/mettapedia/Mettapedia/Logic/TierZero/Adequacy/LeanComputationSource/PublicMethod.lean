module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicVisibility

/-!
# The fresh-head test follows from the displayed comparisons

The scope of the declaration comes from the printed header and
rows. Every term printed outside the group is independent of its
public names. Opening the group therefore supplies the methods
directly, before field levels or index types are reconstructed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open Revision.Layout (Request)
open FamilyFormation.WrittenOut (noSorts)
open CoreReadback (Book)
open Files (Names Issued)
open Ordinary (From params context)
open MixedReadback (Correspondence)
open InductiveFiles (Family body)
open FormationSpine (Header)
open RowPermissions (marker)

namespace FamilyReading

noncomputable section

variable {N : Type} {r : Request} {a : Features} {flags : List Features}
    {R : Book N r.d.uvars} {D : ReadbackScope.Reader N r.d.uvars R.names}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)}

theorem Display.source (display : Display R r.d (RowPermissions.marker r) h ms)
    (openRoot : ∀ i, R.root.localAt i = none) :
    PublicHeader.render (BlockEnvironment.source r.d R.root) r.d = some ⟨Δ,h⟩ ∧
    MemberRendering.rows (HeaderScope.push h (BlockEnvironment.source r.d R.root)) (HeaderScope.owners h)
      (marker r) r.d = some ms := by
  let src := BlockEnvironment.source r.d R.root
  have align : Agrees r.d.uvars src R.root := Agrees.block r.d R.root openRoot
  have first : PublicHeader.render src r.d = some ⟨Δ,h⟩ := by
    rw [PublicHeader.render,align.parameters display.parameters
      (fun ty m => display.formers ty (List.mem_of_mem_take m))]
    exact display.header
  have width : ScopedConstructors.Width R.root 0 := by intro i; simp [openRoot]
  have table := (align.members h).rows (HeaderScope.width h width) display.constructors display.members
  exact ⟨first,table⟩

variable (display : Display R r.d (RowPermissions.marker r) h ms)
    (fmt : Format r a flags) 
include display fmt

theorem open_forward (book : MixedReadback.Forward R)
    (outside : DisplayBlock.External (Revision.BlockNames.names r.d) r.d) :
    RecursorAdmission.Inputs r.d (RecursorAdmission.marking r.d)
      (BlockEnvironment.opened r.d R.root .zero) (body h ms) := by
  obtain ⟨first,table⟩ := display.source book.root
  have width : ScopedConstructors.Width R.root 0 := by intro i; simp [book.root]
  have distinct : (Revision.BlockNames.names r.d).Nodup := by
    rw [fmt.names display.plain]; exact fmt.records.distinct
  have zero := (Context.initial book).forward_levels book |>.scale.zero
  have entered := BlockEnvironment.initial zero distinct
  have sig : RecursorOpening.Signature (BlockEnvironment.opened r.d R.root .zero) r.d
      (.var .zero) (UnseenValues.zeroAt noSorts) :=
    ⟨display.scoped fmt width,entered.closed,entered.atZero,entered.recursor⟩
  have data : PublicOpening.Data (Revision.BlockNames.names r.d) (marker r) r.d := by
    refine ⟨display.plain,outside.parameters,outside.indices,
      ⟨fun p mem => (fmt.direct p mem).direct.1,outside.field,outside.returns⟩,?_⟩
    intro i ty atType b flagged
    obtain ⟨one,none,_,ok⟩ := fmt.marked atType flagged
    exact ⟨one,none,ok⟩
  refine ⟨sig,Nat.lt_of_lt_of_le (fmt.positive display.plain) r.d.norig_le_ntypes,?_⟩
  exact PublicOpening.aligned data sig entered.names entered.transfer
    (RecursorAdmission.fresh _ _) first table

theorem write_method (book : MixedReadback.Forward R)
    (outside : DisplayBlock.External (Revision.BlockNames.names r.d) r.d) :
    InductiveAdmission.Method (From (Issued R.old)) (context N r.d.uvars) (RecursorAdmission.marking r.d)
      (body h ms) :=
  (RecursorAdmission.method (open_forward display fmt book outside)).mpr
    ((RecursorAdmission.permissions _ _).mp (RecursorAdmission.marked _))

variable (book : Correspondence R D)
include book

theorem opening (outside : DisplayBlock.External (Revision.BlockNames.names r.d) r.d) :
    RecursorAdmission.Inputs r.d (RecursorAdmission.marking r.d)
      (BlockEnvironment.opened r.d R.root .zero) (body h ms) :=
  open_forward display fmt book.forward outside

theorem method (outside : DisplayBlock.External (Revision.BlockNames.names r.d) r.d) :
    InductiveAdmission.Method (From (Issued R.old)) (context N r.d.uvars) (RecursorAdmission.marking r.d)
      (body h ms) :=
  write_method display fmt book.forward outside

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
