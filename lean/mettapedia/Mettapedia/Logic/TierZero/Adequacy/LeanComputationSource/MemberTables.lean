module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberArguments

/-!
# Public constructor types from complete rows

An opened table retains the ordinal and the displayed type of every
constructor. The proof uses all rows, including empty ones, and the
unrestricted telescope of each constructor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.ConstructorTelescopes (displayed)
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open RecursorSubstitution (Map apply)
open ArgumentSupply (Supplies specialize)
open ArgumentOwners (Assigned)
open UnseenValues (expr head level)
open ScopedConstructors (Owners Width)
open MotiveTable (member Positions ArgsIn)
open RecursorNames (parameters)
open Elimination (under block)
open GuardedPremises (unit)
open CodedDerivations (Places)

namespace MemberReferences

noncomputable section

open ConstructorLookup (Row tableOfRows seqTy)
open InductiveFiles (Family)

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope (Names N) Γ} {dst : Scope (Names N) Δ}
    {σ : Map (Names N) Γ Δ} {us : List VLevel} {h : T (Names N) Δ head}
    {ps : ArgsIn (Names N) Δ} {ns : Owners Γ} {j : Nat}
    {mark : Nat → Option Bool} {rs : List (Row (Names N) Δ)}

theorem rows_image (σ : Map (Names N) Γ Δ) (rs : List (Row (Names N) Γ)) :
    apply σ (tableOfRows rs) = tableOfRows (rs.map (RecordTable.image σ)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change apply σ (r.write (tableOfRows rs)) =
      (RecordTable.image σ r).write (tableOfRows (rs.map (RecordTable.image σ)))
    rw [RecordTable.write,ih]

theorem external (f : Spec.Field) : FieldViews.External [] f := by
  unfold FieldViews.External
  cases f.kind with
  | nonrecursive => exact clear _
  | recursive => exact ⟨fun _ _ => clear _,fun _ _ => clear _⟩

def Shown (d : InductDecl) (dst : Scope (Names N) Δ) (us : List VLevel) (rs : List (Row (Names N) Δ)) :=
  ∀ {i j : Nat} {ty : InductiveType} {c : Spec.Constructor},
    d.types[i]? = some ty → ty.ctors[j]? = some c →
    ∃ r w, rs[i]? = some r ∧ r.fields[j]? = some w ∧
      dst.write ((displayed d i c).instL us) = some w

theorem shown {members : List (Family (Names N) Γ)}
    (ok : Supplies σ src dst [] us [] 0) (own : Assigned d dst σ ns us [] 0)
    (read : MemberRendering.rows src ns mark d = some members) :
    Shown d dst us ((members.map Family.row).map (RecordTable.image σ)) := by
  intro i j ty c atType atCtor
  obtain ⟨f,ts,found,here⟩ := MemberRendering.at_constructor read atType atCtor
  obtain ⟨x,_,fields⟩ := MemberRendering.aligned read atType found atCtor here
  have written := ArgumentOwners.fields ok own x (fun y _ => external y) (fun _ _ => clear _) fields
  rw [empty,Nat.zero_add] at written
  refine ⟨RecordTable.image σ f.row,_,?_,?_,written⟩
  · rw [List.getElem?_map,List.getElem?_map,found]
    rfl
  · rw [RecordTable.image,Family.row,List.getElem?_map,List.getElem?_map,here]
    rfl

theorem rows {s : T (Names N) Γ seqTy} (plain : d.norig = d.ntypes) (bound : d.Scoped)
    (width : Width src d.nparams) (enough : ns.length = d.ntypes)
    (ok : Supplies σ src dst [] us [] 0) (own : Assigned d dst σ ns us [] 0)
    (read : NestedMethods.rows src ns mark d d.types.zipIdx = some s) :
    ∃ rs, apply σ s = tableOfRows rs ∧ Shown d dst us rs := by
  obtain ⟨members,printed⟩ := MemberRendering.total bound width enough mark
  obtain rfl := Option.some.inj (read.symm.trans (FamilyReading.Rendering.table plain printed))
  exact ⟨_,rows_image _ _,shown ok own printed⟩

end
end MemberReferences
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
