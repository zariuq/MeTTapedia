module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RenderedProjection
public import Mettapedia.Languages.Lean.Spec.FieldDeclarations
public import Mettapedia.Languages.Lean.Spec.FieldVisibility
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From displayed fields to declared fields

The selection depends on the published block and supplied terms.
The constructor is recovered from the original declaration, even
when its spelling and the displayed spelling differ.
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

namespace AlignedProjection

open Lean4Lean (VLevel)
open HeadLevels (instanceAt)
open LevelAgreement (context)
open Files (Names)
open PublicPage (Page)
open Spec (Revision InductiveType)
open Spec.Revision
open Spec.Revision.ConstructorTelescopes (displayed)
open NamedContainer (TermAt)
open FieldIndices.Scope (position)
open IssuedRecord (Local)
open RecordParameters (builder)
open IssuedProjection (Right Compare)
open Spec.FieldGuard (Instances Pointwise)
open Spec.FieldAlignment (Aligned)
open Spec.ProjectionWalk (Parameters Select Through)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations
open ScopedConstructors (arguments)
open ArgumentSupply (specialize)
open RenderedProjection (Vocabulary)

variable {N : Type} (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    {r : Revision.Layout.Request} {t : Revision.Theory} {rev : Revision}
    (page : Page M t rev r)
    {hs : Facts LogicRange.Judged (Names N) (context Δ U)}
    {lib : List (N × Files.Says N)} {group : N} {ls : List VLevel}
    {ty : InductiveType} {j n : Nat} {c : Spec.Constructor}
    {src : Scope (Names N) (context Δ U)}
    {xs us : List (TermAt N Δ U expr)} {w ans v : TermAt N Δ U expr}
    {ps : List Spec.Expr} {x : Spec.Expr}

abbrev opened (d : Spec.InductDecl) (j : Nat) (c : Spec.Constructor)
    (ls : List VLevel) (ps : List Spec.Expr) :=
  specialize ls ps.reverse 0 (displayed d j c)

theorem spelled (width : ps.length = r.d.nparams) (j : Nat) (c : Spec.Constructor)
    (ls : List VLevel) :
    Parameters ((Spec.FieldDeclarations.display r.d j c).instL ls) ps (opened r.d j c ls ps) :=
  RenderedProjection.parameters width _

variable (ordered : (lib.map (·.1)).Nodup) (ambient : ∀ a ∈ hs, Local a)
    (wf : ∀ l ∈ ls, l.WF U) (present : (group,page.line) ∈ lib) (size : ls.length = r.d.uvars)
    (width : ps.length = r.d.nparams) (read : arguments src ps = some xs)
    (visible : j < r.d.norig) (member : r.d.types[j]? = some ty) (sole : ty.ctors = [c])
    (directory : src.recordAt ty.name = (constant group,position j))
    (common : Vocabulary M Δ page src ls)
    (names : RecordAssignment.Named r.d src (instanceAt M Δ U group ls) ls)
    (object : src.write x = some w)

include ordered ambient wf present size width read visible member sole directory common names object

/-- This describes the exact set of displayed answers before
transferring any of them to the constructor read by the kernel. -/
theorem selection (inside : n < c.fields.length) :
    Compare M Δ lib group ls hs src ty.name j xs us w n v ans ↔
      v = builder (instanceAt M Δ U group ls) (position j) xs ∧
        ∃ guarded, Right rev (RowPermissions.marker r j) us (r.d.resultLevel.inst ls) guarded ∧
        ∃ a, src.write a = some ans ∧
          Select (IssuedProjection.test M Δ lib src hs (r.d.resultLevel.inst ls) guarded)
            ty.name x 0 n (opened r.d j c ls ps) a := by
  obtain ⟨_,written,⟨entry⟩⟩ := RenderedProjection.row M Δ page ordered ambient wf present
    size width read visible member sole directory common names
  have shape := spelled (r := r) width j c ls
  unfold Spec.FieldDeclarations.display displayed at shape
  rw [← Spec.Expr.forallTel_append, Spec.Expr.instL_forallTel] at shape
  have room : ps.length + n <
      ((r.d.params ++ ConstructorTelescopes.domains r.d 0 c.fields).map (Spec.Expr.instL ls)).length := by
    rw [List.length_map,List.length_append,ConstructorTelescopes.length,width]
    exact Nat.add_lt_add_left inside _
  rw [IssuedProjection.opened_iff M Δ entry object shape written room]
  exact and_congr_right (fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => ProjectionAgreement.on_body shape)


variable {info : Spec.Check.StructRec} {E : Spec.Env} {s y : Spec.Expr}
    {indices : List Spec.Expr} {eqs : Spec.Equation → Prop}
    {Γ : List Spec.LocalDecl} {values : List Spec.Expr} {value : Spec.Expr}

/-- The premises concerning the receiver make no reference to a
field type, its formation, the result of a projection or a guard. -/
structure Subject (r : Layout.Request) (ty : Spec.InductiveType) (j : Nat)
    (c : Spec.Constructor) (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (Γ : List Spec.LocalDecl) (info : Spec.Check.StructRec) (ls : List VLevel)
    (ps indices : List Spec.Expr) (x y s : Spec.Expr) : Prop where
  closed : Spec.EnvClosed E eqs
  record : Spec.Check.structRec? E ty.name = some info
  ctor : info.ctorTy = r.d.ctorType j c
  level : info.lT ≈ ty.level
  np : ps.length = info.nP
  ni : indices.length = info.nI
  ti : ls.length = info.indU
  ci : ls.length = info.ctorU
  nf : c.fields.length = info.nF
  levelScope : info.ctorTy.LevelWF info.ctorU
  typed : Instances E eqs r.safety Γ
    ((Spec.Expr.const ty.name ls).appN (ps ++ indices))
    ((Spec.Expr.const ty.name ls).appN (ps ++ indices)) (.sort (info.lT.inst ls))
  same : Instances E eqs r.safety Γ x y ((Spec.Expr.const ty.name ls).appN (ps ++ indices))
  args : Through (Spec.ProjectionBeta.arguments E eqs r.safety Γ) 0 (info.ctorTy.instL ls) ps s

variable (subject : Subject r ty j c E eqs Γ info ls ps indices x y s)
    (answer : Compare M Δ lib group ls hs src ty.name j xs us w n v ans)
    (permitted : ∀ ci, E.lookup info.ctorNm = some ci → Spec.constAllowed r.safety ci)
    (count : values.length = info.nF)
    (app : x = (Spec.Expr.const info.ctorNm ls).appN (ps ++ values))
    (steps : Through (Spec.ProjectionBeta.arguments E eqs r.safety Γ) 0
      (info.ctorTy.instL ls) (ps ++ values)
      ((Spec.Expr.const ty.name ls).appN (ps ++ indices)))
    (hit : values[n]? = some value)

/-- The extra guard is relevant only on unmarked, historically
propositional records. Conversion can remove an occurrence, so keep
the finite sets of used positions on both sides. -/
def VisibleAt (ty : Spec.InductiveType) (info : Spec.Check.StructRec) (c : Spec.Constructor)
    (ls : List VLevel) (x : Spec.Expr) (n : Nat) (s t : Spec.Expr) :=
  let check := Spec.FieldVisibility.Covers ty.name x 0 n (info.lT.inst ls)
    ((RecordFields.levels c).map (VLevel.inst ls))
  check s ∧ check t

include subject answer permitted count app steps hit

/-- The permission is recovered from the selection proof. No
condition on the signs of universes is needed for revised records. -/
theorem compute
    (earlier : rev = .v436 → RowPermissions.marker r j = none → ty.level ≈ VLevel.zero →
      VisibleAt ty info c ls x n s (opened r.d j c ls ps))
    (formation : ∃ us, us.length = r.d.nparams ∧
      Aligned E eqs r.safety [] (r.d.ctorType j c) (Spec.FieldDeclarations.display r.d j c)
        (us ++ c.fields.map Spec.Field.level)) :
    ∃ a, src.write a = some ans ∧
      (∃ guarded, Right rev (RowPermissions.marker r j) us (r.d.resultLevel.inst ls) guarded ∧
        Select (IssuedProjection.test M Δ lib src hs (r.d.resultLevel.inst ls) guarded)
          ty.name x 0 n (opened r.d j c ls ps) a) ∧
      Instances E eqs r.safety Γ (.proj ty.name n x) (.proj ty.name n y) a ∧
      Instances E eqs r.safety Γ (.proj ty.name n x) value a := by
  have within : n < c.fields.length := by
    rw [subject.nf,← count]
    exact (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨_,_,permission,a,written,selected⟩ :=
    (selection M Δ page ordered ambient wf present size width read visible member sole directory
      common names object within).mp answer
  obtain ⟨params,arity,formed⟩ := formation
  rw [← subject.ctor] at formed
  have after := formed.opened subject.closed subject.args (spelled (r := r) width j c ls)
    (arity.trans width.symm)
  have both : VisibleAt ty info c ls x n s (opened r.d j c ls ps) := by
    have sufficient : (∀ u ∈ (RecordFields.levels c).map (VLevel.inst ls),
        Pointwise (info.lT.inst ls) u) → VisibleAt ty info c ls x n s (opened r.d j c ls ps) :=
      fun ok => ⟨Spec.FieldVisibility.all ok,Spec.FieldVisibility.all ok⟩
    cases permission with
    | declared _ yes => exact sufficient (RecordFields.current_bound page member sole subject.level yes)
    | positive missing old _ | guarded missing old =>
      by_cases low : ty.level ≈ VLevel.zero
      · exact earlier old missing low
      · exact sufficient (RecordFields.data_bound page member sole subject.level low)
  exact ⟨a,written,⟨_,permission,selected⟩,Spec.FieldVisibility.computes subject.closed subject.record
    subject.np subject.ni subject.ti subject.ci subject.levelScope subject.typed subject.same subject.args
    after both.1 both.2 (by rw [List.length_map,List.length_map,subject.nf])
    selected permitted count app steps hit⟩

/-- Both admission paths supply the comparison of the telescopes.
On the historical route the stronger projection test is used during
formation so it remains valid at every universe assignment. -/
theorem checked (admission :
    match rev with
    | .v436 => ∃ (policy : Spec.AxiomPolicy) (old : Spec.Env)
        (laws : Spec.Equation → Prop) (index : Layout.Permissions),
      Layout.Verified .v436 .strictNeverZero policy old laws r index ∧
        (r.after old).LE E ∧ (∀ df, laws df → eqs df)
    | .v438 => ∃ (policy : Spec.AxiomPolicy) (old : Revision.Theory)
        (eqL : List Spec.Equation) (fuel : Nat) (prior : List Layout.Request),
        old.Valid ∧ (∀ df ∈ eqL, old.equations df) ∧
        Core.checkBlock policy old eqL fuel r prior = true ∧
        (addFamily old r).visible.LE E ∧ (∀ df, (addFamily old r).equations df → eqs df))
    (earlier : rev = .v436 → RowPermissions.marker r j = none → ty.level ≈ VLevel.zero →
      VisibleAt ty info c ls x n s (opened r.d j c ls ps)) :
    ∃ a, src.write a = some ans ∧
      (∃ guarded, Right rev (RowPermissions.marker r j) us (r.d.resultLevel.inst ls) guarded ∧
        Select (IssuedProjection.test M Δ lib src hs (r.d.resultLevel.inst ls) guarded)
          ty.name x 0 n (opened r.d j c ls ps) a) ∧
      Instances E eqs r.safety Γ (.proj ty.name n x) (.proj ty.name n y) a ∧
      Instances E eqs r.safety Γ (.proj ty.name n x) value a := by
  refine compute M Δ page ordered ambient wf present size width read visible member sole directory
    common names object subject answer permitted count app steps hit earlier ?_
  have item : (j,c) ∈ r.d.ctors :=
    Spec.InductDecl.mem_ctors.mpr ⟨ty,member,by simp [sole]⟩
  cases rev with
  | v436 =>
    obtain ⟨_,_,_,_,valid,installed,laws⟩ := admission
    exact Spec.FieldDeclarations.earlier valid installed laws subject.closed item visible
  | v438 =>
    obtain ⟨_,_,_,_,_,valid,laws,admitted,installed,active⟩ := admission
    exact Spec.FieldDeclarations.current valid laws admitted installed active subject.closed item visible

end AlignedProjection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
