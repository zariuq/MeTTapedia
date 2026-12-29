module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicMethod
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicExtension

/-!
# The public and nested renderers agree on public groups

The general renderer admits auxiliary container rows. When every
type former is public, it writes precisely the parameter telescope,
family variables and constructor table of the direct presentation.
In particular its recursor answers use the same source declaration.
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
open Revision.Layout (Request)
open Revision.CanonicalRecursion (display)
open FieldIndices (Scope)
open ScopedConstructors (Owners)
open FormationSpine (Header)
open InductiveFiles (Family)
open PublicOpening (total body)
open ConstructorLookup (tableOfRows)
open CoreReadback (Book)
open Files (Names)
open Ordinary (params)
open RowPermissions (marker)

namespace FamilyReading

noncomputable section

namespace Rendering

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope (Names N) Γ} {ns : Owners Γ} {mark : Nat → Option Bool}
    {h : Header (Names N) Γ Δ} {ms : List (Family (Names N) Δ)}
    {ts : List InductiveType} {ps : List Expr} {j : Nat}

variable (plain : d.norig = d.ntypes)
include plain

theorem table {members : List (Family (Names N) Γ)}
    (render : MemberRendering.rows src ns mark d = some members) :
    NestedMethods.rows src ns mark d d.types.zipIdx = some (tableOfRows (members.map Family.row)) := by
  have within : ∀ p ∈ d.types.zipIdx, p.2 < d.norig := by
    rintro ⟨ty,i⟩ atRow
    rw [plain]
    exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp atRow)).1
  unfold MemberRendering.rows at render
  rw [List.mapM_eq_some_iff_forall₂] at render
  generalize d.types.zipIdx = rows at within render ⊢
  induction render with
  | nil => rfl
  | @cons p m ps ms entry _ ih =>
    have here := d.containerOf_of_lt_norig (within p List.mem_cons_self)
    have rest := ih (fun q mem => within q (.tail _ mem))
    rw [NestedMethods.rows,rest]
    simp only [Option.bind_eq_bind,Option.bind_some,NestedMethods.write,entry,here]
    rfl

theorem formers (arity : j + ts.length = d.ntypes)
    (header : PublicHeader.formers src ts = some ⟨Δ,h⟩)
    (rows : MemberRendering.rows (HeaderScope.push h src) (total ns h) mark d = some ms) :
    NestedOpening.formers d mark src ns j ts = some (body h ms) := by
  induction ts generalizing Γ j with
  | nil =>
    rw [PublicHeader.formers] at header
    cases header
    rw [PublicOpening.done,HeaderScope.push] at rows
    rw [NestedOpening.formers,table plain rows]
    rfl
  | cons ty ts ih =>
    rw [PublicHeader.formers] at header
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at header
    obtain ⟨a,dom,⟨_,tail⟩,next,eq⟩ := header
    cases eq
    rw [PublicOpening.next] at rows
    rw [List.length_cons] at arity
    have shorter := ih (j := j+1) (by omega) next rows
    have original := d.containerOf_of_lt_norig (d := j) (by omega)
    rw [NestedOpening.formers,dom,shorter]
    simp only [Option.bind_eq_bind,Option.bind_some,NestedOpening.bind,original]
    rfl

theorem parameters (arity : ts.length = d.ntypes)
    (header : PublicHeader.write src ps ts = some ⟨Δ,h⟩)
    (rows : MemberRendering.rows (HeaderScope.push h src) (HeaderScope.owners h) mark d = some ms) :
    NestedOpening.write d mark ts src ps = some (body h ms) := by
  induction ps generalizing Γ with
  | nil => exact formers plain ((Nat.zero_add _).trans arity) header rows
  | cons p ps ih =>
    rw [PublicHeader.write] at header
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at header
    obtain ⟨a,dom,⟨_,tail⟩,next,eq⟩ := header
    cases eq
    rw [NestedOpening.write,dom,ih next rows]
    rfl

end Rendering

variable {N : Type} {r : Request} {R : Book N r.d.uvars}
    {Δ : List (Ty H Empty)} {h : Header (Names N) (params r.d.uvars) Δ}
    {ms : List (Family (Names N) Δ)}

theorem Display.general (given : Display R r.d (marker r) h ms)
    (empty : ∀ i, R.root.localAt i = none) (scope : r.d.Scoped) :
    NestedDeclaration.text R.root r = some (InductiveFiles.body h ms) := by
  obtain ⟨header,rows⟩ := given.source empty
  have plain : (display r.d).norig = (display r.d).ntypes := by
    rw [Revision.CanonicalRecursion.norig,Revision.CanonicalRecursion.ntypes,given.plain]
  have width := HeaderScope.width h (PublicRecursion.width r R.root)
  rw [Nat.zero_add,(PublicHeader.size header).1] at width
  rw [PublicHeader.render,given.plain,InductDecl.ntypes,List.take_length] at header
  exact Rendering.parameters plain (Revision.CanonicalRecursion.ntypes r.d).symm header
    ((DisplayBlock.constructors scope width _ _).trans rows)

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
