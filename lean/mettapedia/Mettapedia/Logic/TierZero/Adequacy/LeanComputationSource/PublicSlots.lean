module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SlotDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberEntries

/-!
# Constructor counts and method positions in public families

The number of fields along a dependent constructor telescope does
not change the number of constructor positions. Each member owns
one row, including members without constructors. The calculation
persists under arbitrary substitutions and through the arguments
supplied to the displayed family binders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation.WrittenOut (T noSorts)
open UnseenValues (head)
open RecursorSubstitution (Map apply)
open Files (Names)
open FieldIndices (Scope)
open Spec

open Spec.Revision
open Spec.Revision.Layout (Request)
open ScopedConstructors (Owners Width)
open FieldIndices.Scope (position)
open Elimination (under block whereAt)
open UnseenValues (expr const)
open MemberBounds (Formers Slots)
open ConstructorLookup (Row tableOfRows)
open InductiveFiles (Family)
open ContainerInstance (substitute)
open InductiveAdmission (memberAt)
open RecursorRanges (Block Rows)
open CodedDerivations (Places)
open PublicPage (Page)

namespace PublicSlots

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl} {src : Scope (Names N) Γ}
    {ns : Owners Γ} {j n : Nat} {mark : Nat → Option Bool} {ts : List InductiveType}
    {ps : List Expr} {b : T (Names N) Γ block} {rs : List (Row (Names N) Γ)} {t : Theory}
    {r : Request} {M : Places N}

def widths (d : InductDecl) := d.types.map (fun ty => ty.ctors.length)

theorem count (d : InductDecl) : (widths d).length = d.ntypes := List.length_map _

theorem lengths {fs : List (Family (Names N) Γ)}
    (printed : MemberRendering.rows src ns mark d = some fs) :
    (fs.map Family.row).map (fun r => r.fields.length) = widths d := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_map,MemberRendering.length printed,count]
  intro i left right
  have atType : i < d.types.length := right.trans_eq (count d)
  obtain ⟨f,found,_,_,aligned⟩ := MemberRendering.at_position printed (List.getElem?_eq_getElem atType)
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp found
  simp only [widths,List.getElem_map,Family.row,List.length_map]
  exact aligned.length_eq.symm

theorem moved (σ : Map (Names N) Γ Δ) (rs : List (Row (Names N) Γ)) :
    (rs.map (RecordTable.image σ)).map (fun r => r.fields.length) = rs.map (fun r => r.fields.length) := by
  simp only [List.map_map,Function.comp_def,RecordTable.image,List.length_map]

def Labels (mark : Nat → Option Bool) (rs : List (Row (Names N) Γ)) :=
  ∀ ⦃j r⦄, rs[j]? = some r → r.permission = mark j

theorem labels {fs : List (Family (Names N) Γ)}
    (printed : MemberRendering.rows src ns mark d = some fs) (σ : Map (Names N) Γ Δ) :
    Labels mark ((fs.map Family.row).map (RecordTable.image σ)) := by
  intro i r atRow
  rw [List.getElem?_map,List.getElem?_map] at atRow
  obtain ⟨_,image,rfl⟩ := Option.map_eq_some_iff.mp atRow
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp image
  have inside : i < d.types.length :=
    (List.getElem?_eq_some_iff.mp found).1.trans_eq (MemberRendering.length printed)
  obtain ⟨g,read,_,label,_⟩ := MemberRendering.at_position printed (List.getElem?_eq_getElem inside)
  obtain rfl := Option.some.inj (read.symm.trans found)
  exact label

def OpenAt (d : InductDecl) (mark : Nat → Option Bool) (b : T (Names N) Γ block) (j n : Nat) :=
  ∀ ⦃Δ⦄ (σ : Map (Names N) Γ Δ) (h : T (Names N) Δ head) (p : T (Names N) (head :: Δ) expr),
    ∃ types rows, Formers h p j (apply σ b) types ∧
      RecordOpening.Opens h p (position j) (apply σ b) (tableOfRows rows) ∧
      types.length = n ∧ rows.map (fun r => r.fields.length) = widths d ∧ Labels mark rows

variable (plain : d.norig = d.ntypes) (bound : d.Scoped)
include plain bound

theorem formers (width : Width src d.nparams) (enough : ns.length = j)
    (remaining : j + ts.length = d.ntypes)
    (read : NestedOpening.formers d mark src ns j ts = some b) :
    Block (widths d) j b ∧ OpenAt d mark b j ts.length := by
  induction ts generalizing Γ j with
  | nil =>
    rw [NestedOpening.formers] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨tbl,printed,rfl⟩ := read
    obtain ⟨members,done⟩ := MemberRendering.total bound width (enough.trans remaining) mark
    obtain rfl := Option.some.inj (printed.symm.trans (FamilyReading.Rendering.table plain done))
    have same := lengths done
    constructor
    · have layout := Rows.table (members.map Family.row)
      rw [same] at layout
      rw [show j = (widths d).length from remaining.trans (count d).symm]
      exact .finish layout
    · intro Δ σ h p
      change ∃ types rows, Formers h p j (whereAt noSorts (apply σ (tableOfRows (members.map Family.row)))) types ∧ _
      rw [MemberReferences.rows_image]
      refine ⟨[],_,.finish,?_,rfl,(moved σ _).trans same,labels done σ⟩
      change RecordOpening.Opens h p _ (whereAt noSorts (apply σ (tableOfRows (members.map Family.row)))) _
      rw [MemberReferences.rows_image]
      exact .finish
  | cons ty ts ih =>
    rw [List.length_cons] at remaining
    have inside : j < d.ntypes := by omega
    have bare := d.containerOf_of_lt_norig (inside.trans_eq plain.symm)
    rw [NestedOpening.formers] at read
    simp only [NestedOpening.bind,bare,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq] at read
    obtain ⟨a,_,rest,tail,rfl⟩ := read
    obtain ⟨layout,opened⟩ := ih width.outside
      ((PublicMotives.length ns).trans (congrArg Nat.succ enough)) (by omega) tail
    refine ⟨.family (inside.trans_eq (count d).symm) layout,?_⟩
    intro Δ σ h p
    let x := substitute p (memberAt noSorts h (position j))
    obtain ⟨types,rows,view,constructors,size,same,markers⟩ := opened (RecursorSubstitution.insert σ x) h p
    rw [← RecursorSubstitution.instantiate] at view constructors
    exact ⟨apply σ a :: types,rows,.next view,.family constructors,congrArg Nat.succ size,same,markers⟩

theorem parameters (width : Width src n) (enough : n + ps.length = d.nparams)
    (read : NestedOpening.write d mark d.types src ps = some b) :
    Block (widths d) 0 b ∧
      ∀ ⦃Δ⦄ (σ : Map (Names N) Γ Δ) (h : T (Names N) Δ head) (p : T (Names N) (head :: Δ) expr),
        Slots N h p (apply σ b) d.ntypes (widths d) := by
  induction ps generalizing Γ n with
  | nil =>
    have size : n = d.nparams := enough
    rw [size] at width
    obtain ⟨layout,opened⟩ := formers plain bound width (ns := []) rfl (Nat.zero_add _) read
    refine ⟨layout,?_⟩
    intro Δ σ h p
    obtain ⟨types,rows,view,constructors,lengths,same,_⟩ := opened σ h p
    have result := Slots.opened view constructors
    rw [lengths,same] at result
    exact result
  | cons p ps ih =>
    rw [NestedOpening.write] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨a,_,rest,tail,rfl⟩ := read
    rw [List.length_cons] at enough
    obtain ⟨layout,opened⟩ := ih width.push (by omega) tail
    refine ⟨.param layout,?_⟩
    intro Δ σ h t
    exact .param (opened (RecursorSubstitution.push σ) (under h) (MethodInstances.supplied t))

omit plain bound in
theorem page (page : Page M t .v438 r) (direct : MemberReferences.Direct r.d)
    (σ : Map (Names N) (Ordinary.params r.d.uvars) Δ) (h : T (Names N) Δ head) :
    Block (widths r.d) 0 (apply σ page.text) ∧
      Slots N h (const (.var .zero)) (apply σ page.text) r.d.ntypes (widths r.d) := by
  have written := page.written
  rw [NestedDeclaration.text,DisplayedRecursor.fixed direct.canonical] at written
  obtain ⟨layout,opened⟩ := parameters direct.plain page.input.header.scope
    (PublicRecursion.width r page.src) (Nat.zero_add _) written
  exact ⟨layout.subst σ,opened σ h _⟩

end
end PublicSlots
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
