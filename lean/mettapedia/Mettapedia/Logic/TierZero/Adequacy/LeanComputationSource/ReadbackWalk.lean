module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StructuralReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedProjection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering a typed field directly from an authored selection

The walk determines the ordinal and the instantiated domain. The
constructor result is an application of the declared family, so no
extra field can be read after its last product. Each domain check
is confined to a position actually reached in this telescope.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open Spec.ProjectionWalk (Parameters Select fields)
open Spec.Check (StructRec)
open ProjectionInputs (project)
open FieldIndices.Scope (position)
open ConstructorLookup (pos)
open RecordEta (typeOf)
open ProjectionTrace (Walk)

namespace ReadbackWalk

noncomputable section

variable {N : Type} {U i j : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {R : Book N U} {owner : Name} {r : StructRec} {ls : List VLevel}
    {x y A B C S : Expr} {ps is ds xs ys : List Expr}
    {a b w v : TermAt N Ω} {target : T (Names N) Ω pos}
    {condition : Option (T (Names N) Ω level)}

theorem join (first : Parameters S xs A) (second : Parameters A ys B) :
    Parameters S (xs ++ ys) B := by
  induction first with
  | start => exact second
  | apply _ ih => exact .apply (ih second)

theorem final_head (owner : Name) (ls : List VLevel) (xs : List Expr) :
    typeOf owner ls xs ≠ .forallE A B := by
  induction xs using List.reverseRecOn with
  | nil => nofun
  | append_singleton ys x _ =>
    rw [typeOf,Expr.appN_append]
    nofun

theorem room (p : Parameters (Expr.forallTel ds (typeOf owner ls xs)) ys (.forallE A B)) :
    ys.length < ds.length := by
  induction ys generalizing ds xs with
  | nil =>
    cases ds with
    | nil =>
      have same := p.unique (Parameters.start (s := typeOf owner ls xs))
      exact (final_head _ _ _ same.symm).elim
    | cons => exact Nat.succ_pos _
  | cons y ys ih =>
    cases ds with
    | nil =>
      have mismatch (s : Expr) (step : Parameters s (y::ys) (.forallE A B))
          (no : ∀ X Y, s ≠ .forallE X Y) : False := by
        cases step with
        | apply => exact no _ _ rfl
      exact (mismatch _ p (fun _ _ => final_head _ _ _)).elim
    | cons d ds =>
      rw [Expr.forallTel_cons] at p
      cases p with
      | apply tail =>
        rw [ProjectionSpelling.specialize,typeOf,Expr.inst_appN] at tail
        have smaller := ih (ds := Expr.instTel y 0 ds) (xs := xs.map (fun x => x.inst y ds.length))
          (by simpa only [typeOf,Expr.inst,Nat.zero_add] using tail)
        rw [Expr.length_instTel] at smaller
        exact Nat.succ_lt_succ smaller

theorem bound (row : TypedProjection.Row R.theory U R.safety Γ owner r ls ps is)
    (result : ∃ us args, r.BC = typeOf owner us args)
    (start : Parameters (r.ctorTy.instL ls) ps S)
    (here : Parameters S (fields owner x 0 j) (.forallE A B)) :
    j < r.nF := by
  obtain ⟨us,args,eq⟩ := result
  have reached := join start here
  rw [StructRec.ctorTy,Expr.instL_forallTel,eq,typeOf,Expr.instL_appN] at reached
  have hl := room (owner := owner) (ls := us.map (VLevel.inst ls)) reached
  rw [List.length_map,row.length,List.length_append,row.params,fields,List.length_map,List.length_range'] at hl
  omega

def Tests (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (Γ : List LocalDecl) (condition : Option (T (Names N) Ω level)) (owner : Name)
    (x S : Expr) (l : VLevel) (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) :=
  ∀ ⦃j A B⦄, Parameters S (fields owner x 0 j) (.forallE A B) →
    (∃ q, D.term env q A ∧ ProjectionTrace.Permits (From (Issued R.old)) hs condition q) →
    TypedProjection.Allowed R.theory U R.safety Γ l A

open ReadbackScope (Structural)

variable {D : ReadbackScope.Reader N U R.names} [Structural D]

/-- The selected ordinal is recovered from the given answer. In
particular there is no assumption that a raw position is canonical. -/
theorem follow {l : VLevel} (slots : Slots env) (active : R.names owner)
    (obj : D.term env a x)
    (test : Tests R env hs Γ condition owner x S l D)
    (prior : Parameters S (fields owner x 0 j) C) (input : D.term env b C)
    (path : Walk (From (Issued R.old)) hs condition (env.recordAt owner).1 (env.recordAt owner).2
      a target (position j) b w) :
    ∃ i A B, target = position i ∧ D.term env w A ∧
      Parameters S (fields owner x 0 i) (.forallE A B) ∧
      Select (TypedProjection.Allowed R.theory U R.safety Γ l) owner x j i C A := by
  generalize eq : position j = start at path
  induction path generalizing j C with
  | here permitted =>
    obtain ⟨A,B,rfl,dom,_⟩ := D.atProduct slots input
    exact ⟨j,A,B,eq.symm,dom,prior,.here (test prior ⟨_,dom,permitted⟩)⟩
  | @later i d z t required _ ih =>
    subst i
    obtain ⟨A,B,rfl,dom,cod⟩ := D.atProduct slots input
    have next : Parameters S (fields owner x 0 (j+1)) (B.inst (.proj owner j x)) := by
      rw [fields,← List.range_eq_range',List.range_succ,List.map_append,List.map_singleton]
      exact join (by rw [List.range_eq_range']; exact prior) (.apply .start)
    obtain ⟨n,T,X,label,printed,located,rest⟩ :=
      ih next (D.plug cod (Structural.projectWord (D := D) active obj j)) rfl
    refine ⟨n,T,X,label,printed,located,.later (fun occurs => test prior ⟨_,dom,required ?_⟩) rest⟩
    intro dropped
    have absent := Structural.skipped (D := D) cod dropped
    exact Bool.noConfusion (absent.symm.trans occurs)

theorem selected (slots : Slots env) (active : R.names owner) (obj : D.term env a x)
    (row : TypedProjection.Row R.theory U R.safety Γ owner r ls ps is)
    (result : ∃ us args, r.BC = typeOf owner us args)
    (test : Tests R env hs Γ condition owner x S (r.lT.inst ls) D)
    (start : Parameters (r.ctorTy.instL ls) ps S) (input : D.term env b S)
    (path : Walk (From (Issued R.old)) hs condition (env.recordAt owner).1 (env.recordAt owner).2
      a target ConstructorLookup.first b w) :
    ∃ i A, target = position i ∧ i < r.nF ∧ D.term env w A ∧
      Spec.ProjectionWalk.Reads (TypedProjection.Allowed R.theory U R.safety Γ (r.lT.inst ls))
        owner x ps i (r.ctorTy.instL ls) A := by
  obtain ⟨i,A,_,eq,word,here,trace⟩ := follow (j := 0) slots active obj test .start input path
  exact ⟨i,A,eq,bound row result start here,word,S,start,trace⟩

end
end ReadbackWalk
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
