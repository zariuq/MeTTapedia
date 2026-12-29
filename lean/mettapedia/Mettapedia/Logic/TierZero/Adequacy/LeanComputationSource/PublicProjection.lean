module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordFields
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Field selection in a published family

The library determines the record header even in a block with
nested auxiliary families. Only a historical unmarked proposition
can still need separate sort evidence for the inspected fields.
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

namespace PublicProjection

open Lean4Lean (VLevel)
open HeadLevels (origin instanceAt localContext)
open LevelAgreement (context)
open Files (Names Issued)
open Ordinary (From)
open PublicPage (Page)
open Spec (Revision InductiveType)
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

variable {N : Type} (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    {r : Revision.Layout.Request} {t : Revision.Theory} {rev : Revision}
    (page : Page M t rev r)
    {hs : Facts LogicRange.Judged (Names N) (context Δ U)}
    {lib : List (N × Files.Says N)} {group : N} {ls : List VLevel}
    {ty : InductiveType} {j n : Nat} {c : Spec.Constructor}
    {src : Scope (Names N) (context Δ U)}
    {xs us : List (TermAt N Δ U expr)} {w z ans v : TermAt N Δ U expr}
    (member : r.d.types[j]? = some ty) (sole : ty.ctors = [c])

section Selection
variable (ordered : (lib.map (·.1)).Nodup) (ambient : ∀ a ∈ hs, Local a)
    (wf : ∀ l ∈ ls, l.WF U) (present : (group,page.line) ∈ lib) (size : ls.length = r.d.uvars)
    (arity : xs.length = r.d.nparams) (visible : j < r.d.norig)
    (directory : src.recordAt ty.name = (constant group,position j))
include ordered ambient wf present size arity visible member sole directory

/-- The selected constructor and all answers at all field positions
are determined by one opening of the actual public declaration. -/
theorem selection :
    ∃ z, Nonempty (Entry M Δ lib group ls hs src ty.name j xs rev
        (r.d.resultLevel.inst ls) (RowPermissions.marker r j) z) ∧
      ∀ us w n v ans, Compare M Δ lib group ls hs src ty.name j xs us w n v ans ↔
        v = builder (instanceAt M Δ U group ls) (position j) xs ∧
        ∃ guarded, Right rev (RowPermissions.marker r j) us (r.d.resultLevel.inst ls) guarded ∧
          ProjectionTrace.Walk (From (Issued lib)) (localContext M Δ hs)
            (if guarded then some (origin M Δ U (r.d.resultLevel.inst ls)) else none)
            (src.recordAt ty.name).1 (src.recordAt ty.name).2 w (position n) first z ans := by
  obtain ⟨z,⟨row⟩⟩ :=
    PublicRecord.entry M Δ page ordered ambient wf present size arity visible member sole directory
  exact ⟨z,⟨row⟩,fun _ _ _ _ _ => IssuedProjection.answer_iff M Δ row⟩

theorem refused (current : rev = .v438) (disabled : RowPermissions.marker r j = none ∨ us ≠ []) :
    ¬ Compare M Δ lib group ls hs src ty.name j xs us w n v ans := by
  obtain ⟨_,_,iff⟩ := selection M Δ page member sole ordered ambient wf present size arity visible directory
  intro answer
  obtain ⟨_,_,ok,_⟩ := (iff _ _ _ _ _).mp answer
  cases ok with
  | declared nil mark =>
    rcases disabled with missing | bad
    · rw [missing] at mark; cases mark
    · exact bad nil
  | positive _ early _ | guarded _ early => cases current.symm.trans early

end Selection

variable {E : Spec.Env} {eqs : Spec.Equation → Prop} {safety : _root_.Lean.DefinitionSafety}
    {Γ : List Spec.LocalDecl} {info : Spec.Check.StructRec}
    {x y s : Spec.Expr} {params indices : List Spec.Expr}
    (row : Entry M Δ lib group ls hs src ty.name j xs rev
      (r.d.resultLevel.inst ls) (RowPermissions.marker r j) z)
    (receiver : Receiver E eqs safety Γ ty.name info ls params indices x y s (RecordFields.levels c))
    (agree : info.lT ≈ ty.level)
    (within : n < info.nF) (object : src.write x = some w) (domain : src.write s = some z)
    (old : rev = .v436 → RowPermissions.marker r j = none → ty.level ≈ VLevel.zero →
      ProjectionRealization.Discharges noParameters M Δ (Issued lib) src hs
        E eqs safety Γ ty.name x s n (r.d.resultLevel.inst ls))

include page member sole row receiver agree within object domain old

theorem licensed (decision : Compare M Δ lib group ls hs src ty.name j xs us w n v ans) :
    v = builder (instanceAt M Δ U group ls) (position j) xs ∧
      ∃ a, src.write a = some ans ∧
        Reads (Allowed E eqs safety Γ (info.lT.inst ls)) ty.name x params n (info.ctorTy.instL ls) a := by
  have sort : info.lT.inst ls ≈ r.d.resultLevel.inst ls := by
    exact (VLevel.equiv_congr_left (VLevel.inst_congr_l agree)).mpr (RecordFields.level page member)
  refine IssuedProjection.licensed M Δ row sort receiver within object domain
    (RecordFields.current_bound page member sole agree) ?_ decision
  intro earlier missing
  by_cases proof : ty.level ≈ VLevel.zero
  · exact .inr (old earlier missing proof)
  · exact .inl (RecordFields.data_bound page member sole agree proof)


/-- For a constructed receiver the same answer gives congruence and
computation at one type. Both conclusions hold after every level
substitution. -/
theorem consequences {values : List Spec.Expr} {value : Spec.Expr}
    (decision : Compare M Δ lib group ls hs src ty.name j xs us w n v ans)
    (permitted : ∀ ci, E.lookup info.ctorNm = some ci → Spec.constAllowed safety ci)
    (count : values.length = info.nF)
    (app : x = (Spec.Expr.const info.ctorNm ls).appN (params ++ values))
    (steps : Through (Spec.ProjectionBeta.arguments E eqs safety Γ) 0
      (info.ctorTy.instL ls) (params ++ values)
      ((Spec.Expr.const ty.name ls).appN (params ++ indices)))
    (hit : values[n]? = some value) :
    ∃ a, src.write a = some ans ∧
      Reads (Allowed E eqs safety Γ (info.lT.inst ls)) ty.name x params n (info.ctorTy.instL ls) a ∧
      Instances E eqs safety Γ (.proj ty.name n x) (.proj ty.name n y) a ∧
      Instances E eqs safety Γ (.proj ty.name n x) value a := by
  obtain ⟨_,a,written,read⟩ :=
    licensed M Δ page member sole row receiver agree within object domain old decision
  refine ⟨a,written,read,Spec.ProjectionWalk.project receiver.record within receiver.np receiver.ni
    receiver.ti receiver.ci receiver.levelScope receiver.typed receiver.same read,?_⟩
  subst x
  have formed := Spec.ProjectionFormation.restore receiver.closed receiver.record
    receiver.formed receiver.args receiver.count
  exact Spec.FieldTransport.compute receiver.closed receiver.record permitted receiver.np count
    receiver.ni receiver.ti receiver.ci receiver.levelScope receiver.typed receiver.args formed
    (by rw [List.length_map,receiver.size]) steps hit read

end PublicProjection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
