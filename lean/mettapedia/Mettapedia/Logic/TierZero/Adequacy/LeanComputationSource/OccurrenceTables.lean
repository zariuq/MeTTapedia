module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceGroups
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicReconstruction

/-!
# A group's local checks recover its public scope

Opening the parameter and type-former telescope preserves public
dependencies. Constructor and record markers add none. The source
scope of the declaration follows at its actual position in the file.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open Files (Names)
open FamilyControls (Directory)
open Mettapedia.Languages.Lean.Spec
open Revision.Layout (Request)
open FormationSpine (Header)
open ConstructorLookup (ExprT SeqT emitRow tableOfRows)
open InductiveFiles (Family body)
open FamilyReading (Questions Display binders line)
open Ordinary (params)
open CoreReadback (Book)
open RowPermissions (marker)
open Articles (Policy)

namespace PrintedNames

noncomputable section

variable {N : Type} {past : List N} {Ω : List (Ty H Empty)} {d : Directory N}
    {xs : List (ExprT (Names N) Ω)} {endRow : SeqT (Names N) Ω}
    {members : List (Family (Names N) Ω)}

theorem emitted (first : ∀ x ∈ xs, used x ⊆ past) (later : used endRow ⊆ past) :
    used (emitRow xs endRow) ⊆ past := by
  induction xs with
  | nil => exact List.append_subset.mpr ⟨later,List.nil_subset _⟩
  | cons x xs ih =>
    have more := ih (fun y m => first y (.tail _ m))
    exact List.append_subset.mpr ⟨first x List.mem_cons_self,List.append_subset.mpr ⟨more,List.nil_subset _⟩⟩

theorem table (fields : ∀ m ∈ members, ∀ ts ∈ m.constructors, used (ts.expression m.head) ⊆ past) :
    used (tableOfRows (members.map Family.row)) ⊆ past := by
  induction members with
  | nil => exact List.nil_subset _
  | cons m ms ih =>
    have later := ih (fun f mem => fields f (.tail _ mem))
    have top : ∀ x ∈ m.row.fields, used x ⊆ past := by
      intro x mem
      obtain ⟨ts,atCtor,rfl⟩ := List.mem_map.mp mem
      exact fields m List.mem_cons_self ts atCtor
    have block := emitted top later
    change used (m.row.write (tableOfRows (ms.map Family.row))) ⊆ past
    unfold ConstructorLookup.Row.write
    cases m.row.permission with
    | none => exact block
    | some b =>
      cases b <;> exact List.append_subset.mpr ⟨List.nil_subset _,
        List.append_subset.mpr ⟨block,List.nil_subset _⟩⟩

variable {r : Request} {R : Book N r.d.uvars}
    {h : Header (Names N) (params r.d.uvars) Ω} {a : Features}

theorem body_names (display : Display R r.d (marker r) h members)
    (scope : SupportedContext past R.theory r.d.uvars R.safety R.root [])
    (q : Questions R r.d (marker r) a) : used (body h members) ⊆ past := by
  obtain ⟨shape,sites⟩ := display.layout
  obtain ⟨ctx,close⟩ := header (Γ := []) shape scope q.telescope
  rw [List.append_nil] at ctx
  refine close _ (List.append_subset.mpr ⟨table ?_,List.nil_subset _⟩)
  intro m present ts found
  obtain ⟨i,slot⟩ := List.getElem?_of_mem present
  obtain ⟨j,atSlot⟩ := List.getElem?_of_mem found
  obtain ⟨ty,c,atType,atCtor⟩ := MemberRendering.reflect_position display.members slot atSlot
  obtain ⟨atOwner,_,encoded⟩ := MemberRendering.aligned display.members atType slot atCtor atSlot
  have member : (i,c) ∈ r.d.ctors :=
    InductDecl.mem_ctors.mpr ⟨ty,atType,List.mem_of_getElem? atCtor⟩
  obtain ⟨_,given⟩ := q.constructors _ member
  exact row given ctx sites atOwner
    (display.constructors.fields _ member) (display.constructors.indices _ member) encoded

theorem permission (a : Features) :
    used (EquationPermission.policy (B := Names N) (Γ := Ω) .v438 a) = [] := by
  unfold EquationPermission.policy EquationPermission.annotate EquationPermission.kind
  cases a.k <;> cases a.impredicative <;> cases a.large <;> rfl

theorem marking (d : InductDecl) :
    used (RecursorAdmission.marking (B := Names N) (Γ := Ω) d) = [] := by
  unfold RecursorAdmission.marking
  split <;> rfl

theorem group (display : Display R r.d (marker r) h members)
    (scope : SupportedContext past R.theory r.d.uvars R.safety R.root [])
    (q : Questions R r.d (marker r) a) : used (line r R a h members) ⊆ past := by
  rw [line,published]
  change used (R.root.universeAt r.d.resultLevel) ++
    (used (EquationPermission.policy (B := Names N) (Γ := params r.d.uvars) .v438 a) ++
      (used (RecursorAdmission.marking (B := Names N) (Γ := params r.d.uvars) r.d) ++
        (used (body h members) ++ []))) ⊆ past
  rw [scope.level,permission,marking,List.append_nil]
  exact body_names display scope q

theorem group_scope [DecidableEq N] (display : Display R r.d (marker r) h members)
    (scope : SupportedContext past R.theory r.d.uvars R.safety R.root [])
    (q : Questions R r.d (marker r) a) (p : Policy) :
    LibraryRenaming.Scoped p past (line r R a h members) :=
  in_scope (fun _ m => group display scope q m) p

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
