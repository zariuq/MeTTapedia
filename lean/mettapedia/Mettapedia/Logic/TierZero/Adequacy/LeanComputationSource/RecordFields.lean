module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRecord
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Field permissions from public declarations

For an unindexed record, the historical large elimination test
and the newer explicit permission both supply stable field bounds.
A field determined by a result index is a separate case.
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

namespace RecordFields

open Lean4Lean (VLevel)
open Spec (Revision InductDecl InductiveType Features)
open Spec.FieldGuard (Pointwise)
open Spec.Revision.Layout (Request)
open CodedDerivations
open FieldIndices (Visible)

variable {N : Type} {M : Places N} {t : Spec.Revision.Theory} {rev : Revision}
    {r : Request} {d : InductDecl} {ty : InductiveType} {j : Nat}
    {c : Spec.Constructor} {f : Spec.Field} {us : List VLevel}

/-- A variable field can be recovered from an index. Without any
indices the same test requires every field to be a proof. -/
theorem no_indices {fs : List Spec.Field} (visible : Visible [] fs) (here : f ∈ fs) :
    f.level ≈ VLevel.zero := by
  induction fs with
  | nil => cases here
  | cons g gs ih =>
    rcases List.mem_cons.mp here with rfl | rest
    · exact visible.1.resolve_right (by simp)
    · exact ih visible.2 rest

theorem no_return {J JT : Spec.Block.Judgment} {inEnv : InductDecl → Prop} {marked : Bool}
    (checked : Spec.Block.WF J inEnv JT d marked) (member : d.types[j]? = some ty)
    (none : ty.indices = []) (ctor : c ∈ ty.ctors) : c.ret = [] := by
  have item : (j,c) ∈ d.ctors := InductDecl.mem_ctors.mpr ⟨ty,member,ctor⟩
  have args := (checked.2.2.2.2 _ item).2.1
  simp only [InductDecl.indicesOf,member,none] at args
  cases ret : c.ret with
  | nil => rfl
  | cons a xs =>
    rw [ret] at args
    cases args

/-- At result level zero, a large recursor with one constructor
must recover each of its non-proof fields from an index. -/
theorem recoverable (prop : d.resultLevel ≈ VLevel.zero)
    (large : d.largeElim = true) (member : d.types[j]? = some ty)
    (sole : ty.ctors = [c]) :
    Visible c.ret c.fields := by
  have low : ¬ (VLevel.succ .zero ≤ d.resultLevel) := by
    intro bound
    have le := bound []
    rw [VLevel.equiv_def.mp prop] at le
    exact Nat.not_succ_le_zero _ le
  simp only [InductDecl.largeElim,decide_eq_false low,Bool.false_or] at large
  cases entries : d.types with
  | nil => simp [entries] at member
  | cons x xs =>
    cases xs with
    | nil =>
      have lt := (List.getElem?_eq_some_iff.mp member).1
      rw [entries,List.length_singleton] at lt
      obtain rfl : j = 0 := by omega
      rw [entries,List.getElem?_cons_zero] at member
      cases member
      simp only [entries,sole] at large
      exact (FieldIndices.fields_iff c).mp large
    | cons => simp [entries] at large

theorem earlier {J JT : Spec.Block.Judgment} {inEnv : InductDecl → Prop} {marked : Bool}
    (checked : Spec.Block.WF J inEnv JT d marked)
    (member : d.types[j]? = some ty) (sole : ty.ctors = [c])
    (yes : (EarlierFeatures.marking d ty).projections = true) (slot : f ∈ c.fields) :
    Pointwise ty.level f.level := by
  have old := (EarlierFeatures.record_iff d ty).mp yes
  have item : c ∈ ty.ctors := by simp [sole]
  have present : (j,c) ∈ d.ctors := InductDecl.mem_ctors.mpr ⟨ty,member,item⟩
  have own := List.mem_of_getElem? member
  rcases checked.field_bound own present slot with prop | bound
  · have eq := (checked.2.2.2.1 _ own).2.1
    have bottom : d.resultLevel ≈ VLevel.zero := (VLevel.equiv_congr_left eq).mp prop
    have seen := recoverable bottom (old.2.2.resolve_right (fun h => h bottom)) member sole
    rw [no_return checked member old.2.1 item] at seen
    exact fun ρ _ => VLevel.equiv_def.mp (no_indices seen slot) ρ
  · exact .of_le bound

variable (page : PublicPage.Page M t rev r) (member : r.d.types[j]? = some ty)
    (sole : ty.ctors = [c])

include page member in
theorem level : ty.level.inst us ≈ r.d.resultLevel.inst us := by
  obtain ⟨_,checked⟩ := page.input.header.formed
  exact VLevel.inst_congr_l (checked.2.2.2.1 ty (List.mem_of_getElem? member)).2.1

include page member sole in
theorem permitted (flag : (RowPermissions.marker r j).isSome = true) (slot : f ∈ c.fields) :
    Pointwise (ty.level.inst us) (f.level.inst us) := by
  obtain ⟨a,found,granted⟩ := RowPermissions.granted page.input.shape member
  have yes : a.projections = true := by
    simpa [RowPermissions.marker,found] using flag
  cases rev with
  | v436 =>
    obtain ⟨_,checked⟩ := page.input.header.formed
    change a = EarlierFeatures.marking _ _ at granted
    rw [granted] at yes
    exact (earlier checked member sole yes slot).inst us
  | v438 =>
    change Features.Permitted _ _ _ at granted
    exact granted.field_stable yes (by simp [sole]) slot us


def levels (c : Spec.Constructor) := c.fields.map Spec.Field.level

variable {l : VLevel}

include page member sole in
theorem current_bound (matchLevel : l ≈ ty.level)
    (flag : (RowPermissions.marker r j).isSome = true) :
    ∀ u ∈ (levels c).map (VLevel.inst us), Pointwise (l.inst us) u := by
  intro u mem
  rw [levels,List.map_map] at mem
  obtain ⟨f,slot,rfl⟩ := List.mem_map.mp mem
  exact (permitted page member sole flag slot).congr (VLevel.inst_congr_l matchLevel) rfl

include page member sole in
theorem data_bound (matchLevel : l ≈ ty.level)
    (data : ¬ ty.level ≈ VLevel.zero) :
    ∀ u ∈ (levels c).map (VLevel.inst us), Pointwise (l.inst us) u := by
  obtain ⟨_,checked⟩ := page.input.header.formed
  have item : (j,c) ∈ r.d.ctors :=
    InductDecl.mem_ctors.mpr ⟨ty,member,by simp [sole]⟩
  intro u mem
  rw [levels,List.map_map] at mem
  obtain ⟨f,slot,rfl⟩ := List.mem_map.mp mem
  have bound := (checked.field_bound (List.mem_of_getElem? member) item slot).resolve_left data
  exact ((Pointwise.of_le bound).congr matchLevel (by rfl)).inst us

/-- The extra guard is needed even with a large recursor when a data
field determines a result index. -/
theorem index_matters :
    let f : Spec.Field := ⟨.sort .zero,.sort .zero,.succ .zero,.nonrecursive⟩
    let c : Spec.Constructor := ⟨`Example.mk,[],[f],[.bvar 0]⟩
    InductDecl.fieldsInRet c = true ∧ ¬ Pointwise VLevel.zero f.level := by
  refine ⟨by decide,?_⟩
  intro ok
  exact Nat.succ_ne_zero 0 (ok [] rfl)

end RecordFields
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
