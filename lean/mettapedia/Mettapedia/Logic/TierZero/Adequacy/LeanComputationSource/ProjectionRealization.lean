module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionAgreement
public import Mettapedia.Languages.Lean.Spec.ProjectionObligations
import all Init.Data.Repr
import all Lean.Level

/-!
# Projection at a checked record header

The source selects a field using its binder-aware telescope. The
literal reference reader supplies the typed record. The remaining
expression premises have explicit, finite positions in that telescope.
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

namespace ProjectionRealization

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations
open ProjectionAgreement (Separate SortsAt Admissible ambient)
open ProjectionInputs (guarded)
open LevelBoundary (origin)
open LevelAgreement (context)
open Ordinary (From)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open Spec.ProjectionWalk (Select Parameters Reads Allowed)
open Spec.ProjectionObligations (required)
open Spec.FieldGuard (Instances)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    [DecidableEq V] {A : ClosedJudgment Judged B → Prop} (X : Places V) (M : Places B.Names)
    (clean : ∀ j, A j → Separate j)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts LogicRange.Judged B (context Δ U)}
    (quiet : ∀ j ∈ locals, Separate j)
    {src : Scope B (context Δ U)}
    {w z u : T B (context Δ U) expr}
    {owner : Lean.Name} {x y s : Spec.Expr} {params indices : List Spec.Expr}
    {n : Nat} {r : Spec.Check.StructRec} {ls : List VLevel}
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {safety : _root_.Lean.DefinitionSafety}
    {Γ : List Spec.LocalDecl}

/-- Each inspected domain needs a typing derivation. A domain bound
by the receiver sort suffices directly. Otherwise use the level of the
source typing premise, up to level equality. No uniqueness theorem for
arbitrary Lean typings is required. -/
def Discharges (A : ClosedJudgment Judged B → Prop)
    (src : Scope B (context Δ U)) (locals : Facts LogicRange.Judged B (context Δ U))
    (E : Spec.Env) (eqs : Spec.Equation → Prop) (safety : _root_.Lean.DefinitionSafety)
    (Γ : List Spec.LocalDecl) (owner : Lean.Name) (x s : Spec.Expr) (n : Nat) (l : VLevel) :=
  ∀ p ∈ required owner x 0 n s, ∀ f : VLevel, f.WF U →
    SortsAt X M Δ A src locals p.2 f →
      ∃ m : VLevel, Instances E eqs safety Γ p.2 p.2 (.sort m) ∧ (m ≤ l ∨ m ≈ f)

/-- A permission at a scoped level of the original constructor. -/
def Query (A : ClosedJudgment Judged B → Prop)
    (src : Scope B (context Δ U)) (locals : Facts LogicRange.Judged B (context Δ U))
    (owner : Lean.Name) (n : Nat) (w z : T B (context Δ U) expr)
    (l : VLevel) (u : T B (context Δ U) expr) :=
  From A ⟨context Δ U, ambient X M Δ U locals,
    guarded (src.recordAt owner).1 (src.recordAt owner).2 w (position n) first z
      (origin X M Δ U l) u⟩

omit [DecidableEq V] in
theorem discharge {l : VLevel} {a : Spec.Expr} {ctor : Spec.Expr}
    (args : Parameters ctor params s)
    (p : Reads (Admissible X M Δ A src locals l) owner x params n ctor a)
    (checked : Discharges X M Δ A src locals E eqs safety Γ owner x s n l) :
    Reads (Allowed E eqs safety Γ l) owner x params n ctor a := by
  have sel := (ProjectionAgreement.on_body args).mp p
  refine ⟨s, args, (Spec.ProjectionObligations.change_iff sel).mpr ?_⟩
  intro q asked
  obtain ⟨f, good, passes, domain⟩ := Spec.ProjectionObligations.checked sel q asked
  obtain ⟨m, typed, bound⟩ := checked q asked f good domain
  refine Spec.ProjectionWalk.allowed_iff.mpr ⟨m, ?_, typed⟩
  rcases bound with le | same
  · exact Spec.FieldGuard.Pointwise.of_le le
  · exact ((Spec.ProjectionSupport.allowed_iff _ _).mp passes).congr rfl same

include clean quiet

theorem read_iff (record : Spec.Check.structRec? E owner = some r)
    (within : n < r.nF) (np : params.length = r.nP) (wf : (r.lT.inst ls).WF U)
    (obj : src.write x = some w) (args : Parameters (r.ctorTy.instL ls) params s)
    (scope : src.write s = some z) :
    Query X M Δ A src locals owner n w z (r.lT.inst ls) u ↔
      ∃ a, src.write a = some u ∧ Reads (Admissible X M Δ A src locals (r.lT.inst ls))
        owner x params n (r.ctorTy.instL ls) a := by
  obtain ⟨_, _, _, _, _, _, _, _, width⟩ := Spec.Check.structRec?_sound record
  unfold Spec.Check.StructRec.ctorTy at *
  rw [Spec.Expr.instL_forallTel] at args
  simp only [Spec.Expr.instL_forallTel]
  exact ProjectionAgreement.conditional X M clean Δ quiet wf obj args scope
    (by rw [List.length_map]; omega)

/-- Evidence for field sorts is needed only for the domains the
selection actually visited. This is the induction step that interprets
a guarded selection, independent of how those premises were found. -/
theorem supply (record : Spec.Check.structRec? E owner = some r)
    (within : n < r.nF) (np : params.length = r.nP) (wf : (r.lT.inst ls).WF U)
    (obj : src.write x = some w) (args : Parameters (r.ctorTy.instL ls) params s)
    (scope : src.write s = some z)
    (decision : Query X M Δ A src locals owner n w z (r.lT.inst ls) u)
    (checked : Discharges X M Δ A src locals E eqs safety Γ owner x s n (r.lT.inst ls)) :
    ∃ a, src.write a = some u ∧
      Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner x params n (r.ctorTy.instL ls) a := by
  obtain ⟨a, read, p⟩ := (read_iff X M clean Δ quiet record within np wf obj args scope).mp decision
  exact ⟨a,read,discharge X M Δ args p checked⟩

/-- Two equal receivers have equal selected fields at the returned dependent type. -/
theorem congruence (record : Spec.Check.structRec? E owner = some r)
    (within : n < r.nF) (np : params.length = r.nP) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU) (wf : (r.lT.inst ls).WF U)
    (typed : Instances E eqs safety Γ
      ((Spec.Expr.const owner ls).appN (params ++ indices))
      ((Spec.Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (same : Instances E eqs safety Γ x y ((Spec.Expr.const owner ls).appN (params ++ indices)))
    (obj : src.write x = some w) (args : Parameters (r.ctorTy.instL ls) params s)
    (scope : src.write s = some z)
    (decision : Query X M Δ A src locals owner n w z (r.lT.inst ls) u)
    (checked : Discharges X M Δ A src locals E eqs safety Γ owner x s n (r.lT.inst ls)) :
    ∃ a, src.write a = some u ∧ Instances E eqs safety Γ (.proj owner n x) (.proj owner n y) a := by
  obtain ⟨a, read, licensed⟩ :=
    supply X M clean Δ quiet record within np wf obj args scope decision checked
  exact ⟨a, read, Spec.ProjectionWalk.project record within np ni ti ci ctorScope typed same licensed⟩


/-- Computing a selected projection consumes the same source answer.
The constructor arguments are supplied by their own ordered typing
derivations. The comparison at the selected domain may use the value
of an earlier argument. -/
theorem computation {fields : List Spec.Expr} {v : Spec.Expr}
    (record : Spec.Check.structRec? E owner = some r)
    (permitted : ∀ ci, E.lookup r.ctorNm = some ci → Spec.constAllowed safety ci)
    (np : params.length = r.nP) (nf : fields.length = r.nF) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU) (wf : (r.lT.inst ls).WF U)
    (typed : Instances E eqs safety Γ
      ((Spec.Expr.const owner ls).appN (params ++ indices))
      ((Spec.Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (steps : Spec.ProjectionWalk.Through (Spec.ProjectionBeta.arguments E eqs safety Γ) 0
      (r.ctorTy.instL ls) (params ++ fields) ((Spec.Expr.const owner ls).appN (params ++ indices)))
    (hit : fields[n]? = some v)
    (obj : src.write ((Spec.Expr.const r.ctorNm ls).appN (params ++ fields)) = some w)
    (args : Parameters (r.ctorTy.instL ls) params s) (scope : src.write s = some z)
    (decision : Query X M Δ A src locals owner n w z (r.lT.inst ls) u)
    (checked : Discharges X M Δ A src locals E eqs safety Γ owner
      ((Spec.Expr.const r.ctorNm ls).appN (params ++ fields)) s n (r.lT.inst ls))
    (align : ∀ a b t, src.write t = some u →
      Parameters (r.ctorTy.instL ls) (params ++ fields.take n) (.forallE a b) →
      Spec.ProjectionBeta.Agrees E eqs safety Γ a t) :
    ∃ t, src.write t = some u ∧ Instances E eqs safety Γ
      (.proj owner n ((Spec.Expr.const r.ctorNm ls).appN (params ++ fields))) v t := by
  have within : n < r.nF := nf ▸ (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨t, read, choice⟩ :=
    supply X M clean Δ quiet record within np wf obj args scope decision checked
  exact ⟨t, read, Spec.ProjectionBeta.compute record permitted np nf ni ti ci ctorScope typed
    steps hit choice (fun a b => align a b t read)⟩

end ProjectionRealization
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
