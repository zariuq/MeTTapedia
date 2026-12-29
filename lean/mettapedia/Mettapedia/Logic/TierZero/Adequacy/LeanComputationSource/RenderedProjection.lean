module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordAssignment
public import Mettapedia.Languages.Lean.Spec.AdmissionIota
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicProjection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The constructor telescope behind a projection

The given atoms and actual arguments determine the displayed
constructor, including recursive domains, empty families earlier in
the block and nested container applications.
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

namespace RenderedProjection

open Lean4Lean (VLevel)
open HeadLevels (origin instanceAt)
open LevelAgreement (context)
open Files (Names Issued)
open Ordinary (From)
open PublicPage (Page)
open Spec (Revision InductiveType)
open Spec.Revision
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.ConstructorTelescopes (displayed)
open NamedContainer (TermAt)
open FieldIndices.Scope (position)
open IssuedRecord (Local)
open ConstructorLookup (Row)
open RecordParameters (builder)
open IssuedProjection (Entry Right Compare Receiver)
open Spec.FieldGuard (Instances Pointwise)
open Spec.ProjectionWalk (Allowed Reads Through)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations
open RecursorSubstitution (apply)
open LevelTransport (assignment)
open ScopedConstructors (arguments)
open ArgumentSupply (Supplies specialize)

variable {N : Type} (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    {r : Revision.Layout.Request} {t : Revision.Theory} {rev : Revision}
    (page : Page M t rev r)
    {hs : Facts LogicRange.Judged (Names N) (context Δ U)}
    {lib : List (N × Files.Says N)} {group : N} {ls : List VLevel}
    {ty : InductiveType} {j n : Nat} {c : Spec.Constructor}
    {src : Scope (Names N) (context Δ U)}
    {xs us : List (TermAt N Δ U expr)} {w z ans v : TermAt N Δ U expr}
    {ps : List Spec.Expr}

/-- What the caller agrees on with the library. Every component
addresses an individual symbol, universe or literal. No expression,
row, typing or conversion judgment is a part of this agreement. -/
structure Vocabulary (src : Scope (Names N) (context Δ U)) (ls : List VLevel) : Prop where
  levels : src.universeAt = origin M Δ U
  symbol : ∀ a us, (PublishedNames.names r.d).any (Spec.nameEqB · a) = false →
    apply (assignment (origin M Δ U) ls r.d.uvars) (page.src.constantAt a us) =
      src.constantAt a (us.map (VLevel.inst ls))
  record : ∀ a,
    (apply (assignment (origin M Δ U) ls r.d.uvars) (page.src.recordAt a).1,
     apply (assignment (origin M Δ U) ls r.d.uvars) (page.src.recordAt a).2) = src.recordAt a
  literal : ∀ a, apply (assignment (origin M Δ U) ls r.d.uvars) (page.src.literalAt a) =
      src.literalAt a

theorem earlier_level (size : ls.length = r.d.uvars) (u : VLevel) :
    (u.inst (VLevel.params r.d.uvars)).inst ls = u.inst ls := by
  rw [VLevel.inst_inst,← size,ArgumentOwners.supplied]

theorem start (size : ls.length = r.d.uvars) (common : Vocabulary M Δ page src ls) :
    Supplies (assignment (origin M Δ U) ls r.d.uvars)
      (BlockEnvironment.source r.d page.src) src (PublishedNames.names (display r.d)) ls [] 0 where
  localAt := by intro i w h; cases h
  universeAt := by
    intro l
    change apply _ (page.src.universeAt _) = _
    rw [page.levels,PageLevels.specialized M Δ U size,earlier_level size,common.levels]
  constantAt := by
    intro a levels free
    rw [PublishedNames.names,PublishedNames.displayed_entries] at free
    change apply _ (page.src.constantAt a _) = _
    rw [common.symbol _ _ free,List.map_map]
    simp only [Function.comp_def,earlier_level size]
  recordAt := common.record
  literalAt := common.literal

variable (ordered : (lib.map (·.1)).Nodup) (ambient : ∀ a ∈ hs, Local a)
    (wf : ∀ l ∈ ls, l.WF U) (present : (group,page.line) ∈ lib) (size : ls.length = r.d.uvars)
    (width : ps.length = r.d.nparams) (read : arguments src ps = some xs)
    (visible : j < r.d.norig) (member : r.d.types[j]? = some ty) (sole : ty.ctors = [c])
    (directory : src.recordAt ty.name = (constant group,position j))
    (common : Vocabulary M Δ page src ls)
    (names : RecordAssignment.Named r.d src (instanceAt M Δ U group ls) ls)

include ordered ambient wf present size width read visible member sole directory common names

theorem row :
    ∃ z, src.write (specialize ls ps.reverse 0 (displayed r.d j c)) = some z ∧
      Nonempty (Entry M Δ lib group ls hs src ty.name j xs rev
        (r.d.resultLevel.inst ls) (RowPermissions.marker r j) z) := by
  have arity := (ScopedConstructors.aligned read).length_eq.symm.trans width
  obtain ⟨rest,rs,tail,last,used,ok,more,opened⟩ := PublicRecord.rows M Δ page group ls arity
  have named : RecordAssignment.Named (display r.d) src (instanceAt M Δ U group ls) ls := by
    intro i hi plain
    rw [CanonicalRecursion.ntypes] at hi
    rw [CanonicalRecursion.container] at plain
    rw [CanonicalRecursion.typeName]
    exact names i hi plain
  rw [← CanonicalRecursion.ntypes r.d] at more
  have ready := RecordAssignment.ready more (start M Δ page size common)
    named (ContainerAuthority.displayed page.input.earlier) size width read
  obtain ⟨z,text,slot⟩ := ready.original ok page.external visible member sole
  exact ⟨z,text,⟨PageLevels.entry M page Δ ordered ambient wf present size
    used opened slot directory⟩⟩


variable {info : Spec.Check.StructRec} {E : Spec.Env} {a s x y : Spec.Expr}
    {indices : List Spec.Expr} {eqs : Spec.Equation → Prop}
    {Γ : List Spec.LocalDecl} {safety : _root_.Lean.DefinitionSafety}

omit ordered ambient wf present size width read visible member sole directory common names in
/-- Peel a telescope while carrying the values already supplied in
the surrounding context. Inserting a new argument at the front of
the simultaneous substitution specializes the next domain. -/
theorem supply {ds : List Spec.Expr} (length : ps.length = ds.length)
    (earlier : List Spec.Expr) (result : Spec.Expr) :
    Spec.ProjectionWalk.Parameters ((Spec.Expr.forallTel ds result).substAll earlier 0) ps
      (result.substAll (ps.reverse ++ earlier) 0) := by
  induction ps generalizing ds earlier with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero length.symm
    exact .start
  | cons p ps ih =>
    cases ds with
    | nil => cases length
    | cons d ds =>
      have next := ih (Nat.succ.inj length) (p :: earlier)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      rw [Spec.Expr.substAll_cons] at next
      exact .apply next

omit ordered ambient wf present size width read visible member sole directory common names in
theorem parameters {ds : List Spec.Expr} (length : ps.length = ds.length) (e : Spec.Expr) :
    Spec.ProjectionWalk.Parameters ((Spec.Expr.forallTel ds e).instL ls) ps
      (specialize ls ps.reverse 0 e) := by
  rw [Spec.Expr.instL_forallTel]
  have supplied := supply (ps := ps) (ds := ds.map (Spec.Expr.instL ls))
    (by rw [List.length_map,length]) [] (e.instL ls)
  rw [Spec.Expr.substAll_nil,Spec.Expr.liftN_zero,List.append_nil] at supplied
  exact supplied

omit ordered ambient wf present size width read visible member sole directory common names in
theorem declared {d : Spec.InductDecl} (ordinary : d.containerOf j = none)
    (length : ps.length = c.params.length)
    (unchanged : c.fields.map Spec.Field.dom = ConstructorTelescopes.domains d 0 c.fields) :
    Spec.ProjectionWalk.Parameters ((d.ctorType j c).instL ls) ps
      (specialize ls ps.reverse 0 (displayed d j c)) := by
  rw [ConstructorTelescopes.declared ordinary,unchanged]
  exact parameters length _

/-- The selected type corresponds to the canonical constructor
after opening all its parameters. -/
theorem fields
    (record : Spec.Check.structRec? E ty.name = some info)
    (inside : n < info.nF) (np : ps.length = info.nP)
    (object : src.write x = some w)
    (exposed : Spec.ProjectionWalk.Parameters (info.ctorTy.instL ls) ps
      (specialize ls ps.reverse 0 (displayed r.d j c))) :
    Compare M Δ lib group ls hs src ty.name j xs us w n v ans ↔
      v = builder (instanceAt M Δ U group ls) (position j) xs ∧
        ∃ guarded, Right rev (RowPermissions.marker r j) us (r.d.resultLevel.inst ls) guarded ∧
        ∃ e, src.write e = some ans ∧
          Reads (IssuedProjection.test M Δ lib src hs (r.d.resultLevel.inst ls) guarded)
            ty.name x ps n (info.ctorTy.instL ls) e := by
  obtain ⟨_,written,⟨entry⟩⟩ :=
    row M Δ page ordered ambient wf present size width read visible member sole directory common names
  exact IssuedProjection.fields_iff M Δ entry record inside np object exposed written


variable (receiver : Receiver E eqs safety Γ ty.name info ls ps indices x y s (RecordFields.levels c))
    (constructorType : info.ctorTy = r.d.ctorType j c)
    (straight : c.fields.map Spec.Field.dom = ConstructorTelescopes.domains r.d 0 c.fields)

include receiver constructorType straight

/-- The immediate result for a literal telescope. The number of
parameters is obtained from the well-formed constructor. The
calculation still works when some other members are auxiliary. -/
theorem literal :
    ∃ z, src.write s = some z ∧ Nonempty (Entry M Δ lib group ls hs src ty.name j xs rev
        (r.d.resultLevel.inst ls) (RowPermissions.marker r j) z) := by
  have item : (j,c) ∈ r.d.ctors := Spec.InductDecl.mem_ctors.mpr
    ⟨ty,member,by simp [sole]⟩
  have plain := r.d.containerOf_of_lt_norig visible
  have allowed := (page.input.header.constructor item).2.2.2
  rw [plain] at allowed
  have arity := width.trans (Spec.Iota.telDefEq_length allowed.1).symm
  have opened := Spec.ProjectionFormation.parameters receiver.args
  rw [constructorType] at opened
  have canonical := declared (ls := ls) plain arity straight
  rw [opened.unique canonical]
  exact row M Δ page ordered ambient wf present size width read visible member sole directory common names

/-- The type returned by the authored selection matches both a
projection of equal receivers and the constructor computation.
The declaration may contain arbitrary other public members, nested
families and recursive fields. Here the fields are already written
in their displayed form. -/
theorem at_constructor (agree : info.lT ≈ ty.level)
    (object : src.write x = some w)
    (old : rev = .v436 → RowPermissions.marker r j = none → ty.level ≈ VLevel.zero →
      ProjectionRealization.Discharges noParameters M Δ (Issued lib) src hs
        E eqs safety Γ ty.name x s n (r.d.resultLevel.inst ls))
    {values : List Spec.Expr} {value : Spec.Expr}
    (decision : Compare M Δ lib group ls hs src ty.name j xs us w n v ans)
    (permitted : ∀ ci, E.lookup info.ctorNm = some ci → Spec.constAllowed safety ci)
    (count : values.length = info.nF)
    (app : x = (Spec.Expr.const info.ctorNm ls).appN (ps ++ values))
    (steps : Through (Spec.ProjectionBeta.arguments E eqs safety Γ) 0
      (info.ctorTy.instL ls) (ps ++ values)
      ((Spec.Expr.const ty.name ls).appN (ps ++ indices)))
    (hit : values[n]? = some value) :
    ∃ a, src.write a = some ans ∧
      Reads (Allowed E eqs safety Γ (info.lT.inst ls)) ty.name x ps n (info.ctorTy.instL ls) a ∧
      Instances E eqs safety Γ (.proj ty.name n x) (.proj ty.name n y) a ∧
      Instances E eqs safety Γ (.proj ty.name n x) value a := by
  have within : n < info.nF := count ▸ (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨_,written,⟨entry⟩⟩ :=
    literal M Δ page ordered ambient wf present size width read visible member sole directory common names
      receiver constructorType straight
  exact PublicProjection.consequences M Δ page member sole entry receiver agree within object written old
    decision permitted count app steps hit

end RenderedProjection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
