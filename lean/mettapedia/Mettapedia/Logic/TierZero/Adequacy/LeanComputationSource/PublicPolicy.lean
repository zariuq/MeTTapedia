module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicExceptions

/-!
# Elimination follows from the feature header

The common request controls the whole table. The usual data and
proposition cases depend on the result universe. The only other
cases use the shape of the actual one-member table. No constructor
or recursor from the group is available as an earlier declaration.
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
open CoreReadback (Book)
open FamilyFormation
open Files (Names Issued)
open Ordinary (From params context)
open MixedReadback (Correspondence)
open EquationPermission (policy)
open InductiveFiles (Family body)
open FormationSpine (Header)
open RowPermissions (marker)
open Lean4Lean (VLevel)

namespace FamilyReading

noncomputable section

variable {N : Type} {r : Request} {a : Features} {flags : List Features}
    {R : Book N r.d.uvars} {D : ReadbackScope.Reader N r.d.uvars R.names}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)}

theorem Format.marker (fmt : Format r a flags) :
    RowPermissions.marker r 0 = (if a.projections then some a.eta else none) := by
  simp [RowPermissions.marker,RowPermissions.choices,fmt.records.marked]

theorem Format.marked (fmt : Format r a flags) {i : Nat} {b : Bool} {ty : InductiveType}
    (atType : r.d.types[i]? = some ty) (visible : RowPermissions.marker r i = some b) :
    ty.ctors.length = 1 ∧ ty.indices = [] ∧ a.impredicative = false ∧
      (b = true → Block.isRecB r.d = false) := by
  have paired : List.Forall₂ (fun t b => Features.uniform a b = true ∧ FeatureShape.Shape r.d t b)
      r.d.types (a::flags) := fmt.flagsAt
  obtain ⟨pos,rfl⟩ := List.getElem?_eq_some_iff.mp atType
  have inside : i < (a::flags).length := by rw [← paired.length_eq]; exact pos
  obtain ⟨same,shape⟩ := paired.get pos inside
  have shown : (a::flags)[i].projections = true ∧ (a::flags)[i].eta = b := by
    simpa [RowPermissions.marker,RowPermissions.choices,fmt.records.marked,List.getElem?_eq_getElem inside]
      using visible
  obtain ⟨one,empty,prop⟩ := shape.project shown.1
  exact ⟨one,List.length_eq_zero_iff.mp empty,(FeatureShape.shared same).trans prop,
    fun yes => (shape.expand (shown.2.trans yes)).2⟩

theorem Format.markers (fmt : Format r a flags) : Markers a (RowPermissions.marker r) r.d := by
  intro i position found
  obtain ⟨_,atMarker⟩ := Option.isSome_iff_exists.mp found
  exact (fmt.marked (List.getElem?_eq_getElem position) atMarker).2.2.1

theorem single_index {d : InductDecl} (key : Block.kTarget d = true) :
    d.resultLevel ≈ VLevel.zero ∧ ∃ ty c, d.types = [ty] ∧ ty.ctors = [c] ∧ c.fields = [] := by
  let : DecidableRel ((· ≈ ·) : VLevel → VLevel → Prop) := VLevel.instDecidableRelEquiv
  unfold Block.kTarget at key
  obtain ⟨eq,one⟩ := Bool.and_eq_true_iff.mp key
  refine ⟨of_decide_eq_true eq,?_⟩
  split at one
  · next ty atType =>
    split at one
    · next c atCtor => exact ⟨ty,c,atType,atCtor,List.isEmpty_iff.mp one⟩
    · cases one
  · cases one

theorem Format.exceptional (fmt : Format r a flags) (k : a.k = false)
    (large : a.large = true) (ordinary : ¬ r.d.resultLevel.IsNeverZero) :
    ∃ ty, r.d.types = [ty] ∧ Exception ty (RowPermissions.marker r 0) a := by
  obtain ⟨ty,atType,shape⟩ := fmt.first
  obtain ⟨pred,more⟩ := shape.eliminate large
  obtain ⟨one,arity⟩ := more.resolve_left ordinary
  obtain ⟨first,only⟩ := List.length_eq_one_iff.mp one
  rw [only] at atType
  cases Option.some.inj atType
  refine ⟨_,only,?_⟩
  rw [fmt.marker]
  rcases arity with none | ⟨single,expand | index⟩
  · have off : a.projections = false := Bool.eq_false_iff.mpr fun on =>
      Nat.zero_ne_one (none.symm.trans (shape.project on).1)
    exact .empty k pred large (List.length_eq_zero_iff.mp none) (by simp [off])
  · exact .record k pred large single (by simp [(shape.expand expand).1,expand])
  · exact (Bool.false_ne_true (k.symm.trans index)).elim

theorem write_elimination (display : Display R r.d (RowPermissions.marker r) h ms)
    (fmt : Format r a flags) (book : MixedReadback.Forward R) :
    From (Issued R.old) ⟨params r.d.uvars,context N r.d.uvars,Elimination.ask
      (R.root.universeAt r.d.resultLevel) (body h ms) (policy .v438 a)⟩ := by
  have closed : (pageOf logicText).Closed (Names N) (From (Issued R.old)) :=
    (pageOf logicText).derivesBy_closed
  have levels := (Context.initial book).forward_levels book
  have zero (prop : r.d.resultLevel ≈ VLevel.zero) :
      From (Issued R.old) ⟨params r.d.uvars,context N r.d.uvars,
        UnseenValues.sameLevel (R.root.universeAt r.d.resultLevel) LevelAgreement.zero⟩ := by
    have result := levels.equal display.level (v := .zero) trivial prop
    rw [levels.scale.zero] at result
    exact result
  have header := display.header
  rw [PublicHeader.render,display.plain,InductDecl.ntypes,List.take_length] at header
  obtain ⟨_,_,shape⟩ := fmt.first
  cases key : a.k with
  | true =>
    obtain ⟨prop,ty,c,only,unique,empty⟩ := single_index (shape.singleton key)
    have reason : Exception ty (RowPermissions.marker r 0) a := .index key unique empty
    rw [only] at header
    exact reason.applies only header display.members (fun _ => zero prop)
  | false =>
    cases imp : a.impredicative with
    | true =>
      simp only [policy,EquationPermission.kind,EquationPermission.annotate,
        key,imp,Bool.false_eq_true,↓reduceIte]
      exact Elimination.introduces closed (.prop false (zero (shape.prop imp)))
    | false =>
      cases large : a.large with
      | false =>
        simp only [policy,EquationPermission.kind,EquationPermission.annotate,
          key,imp,large,Bool.false_eq_true,↓reduceIte]
        exact Elimination.introduces closed (.low false)
      | true =>
        by_cases ordinary : r.d.resultLevel.IsNeverZero
        · have data := levels.equal (u := .max (.succ .zero) r.d.resultLevel)
            ⟨trivial,display.level⟩ display.level ((Revision.quotSort_agreement _).mpr ordinary)
          rw [levels.maximum,levels.scale.succ,levels.scale.zero] at data
          simp only [policy,EquationPermission.kind,EquationPermission.annotate,
            key,imp,large,Bool.false_eq_true,↓reduceIte]
          exact Elimination.introduces closed (.high false data)
        obtain ⟨ty,only,reason⟩ := fmt.exceptional key large ordinary
        rw [only] at header
        exact reason.applies only header display.members (fun yes =>
          (Bool.false_ne_true (key.symm.trans yes)).elim)

theorem elimination (display : Display R r.d (RowPermissions.marker r) h ms)
    (fmt : Format r a flags) (book : Correspondence R D) :
    From (Issued R.old) ⟨params r.d.uvars,context N r.d.uvars,Elimination.ask
      (R.root.universeAt r.d.resultLevel) (body h ms) (policy .v438 a)⟩ :=
  write_elimination display fmt book.forward

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
