module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReferenceConversion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Judgmental projection from a dependent constructor telescope

A record carries the actual two signature lookups. Its arity may
require conversion to the displayed telescope. A field selection
and a list of typed arguments determine the arrays needed by the
reference rules, including the guards on earlier dependent fields.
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
open UnseenValues (expr level head sameLevel sortAt zeroAt)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo Features projStructNeverProp)
open Spec.Revision (Theory Derives)
open Spec.ProjectionWalk (Through Guard Parameters Select Reads)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Compared Imported Observation Spelled Aligned)
open SelectedSpine (TermAt)
open OpenContributions (Extension aligned)
open IndependentWitnesses (Entry Piece)
open _root_.Lean (DefinitionSafety Name)

open Spec.Check (StructRec)
open RecordEta (typeOf expansion)
open Spec.ProjectionWalk (fields)

namespace TypedProjection

noncomputable section

variable {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {t : Theory}
    {owner : Name} {r : StructRec} {ls : List VLevel} {ps is args : List Expr}
    {x y A B C v z : Expr} {i k : Nat} {l : VLevel}

abbrev Typed (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) : Guard :=
  fun _ x a _ => Revision.Derives t U s Γ x x a

theorem apply_all (fn : Revision.Derives t U s Γ x x A)
    (walk : Through (Typed t U s Γ) k A args B) :
    Revision.Derives t U s Γ (x.appN args) (x.appN args) B := by
  induction walk generalizing x with
  | stop => exact fn
  | enter arg _ ih => exact ih (.appDF fn arg)

/-- The domain of the chosen argument is computed at the actual
preceding values, independently of any later arguments. -/
theorem consumed (walk : Through (Typed t U s Γ) k C args z)
    (hit : args[i]? = some v) (slot : Parameters C (args.take i) (.forallE A B)) :
    Revision.Derives t U s Γ v v A := by
  induction walk generalizing i with
  | stop => simp at hit
  | enter typed _ ih =>
    cases i with
    | zero =>
      cases hit
      cases slot
      exact typed
    | succ i =>
      rw [List.take_succ_cons] at slot
      cases slot with
      | apply rest => exact ih hit rest

/-- An earlier domain can be used as a proof exactly where the
projection policy may expose a proposition. -/
def Allowed (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (l : VLevel) (A : Expr) :=
  ∃ v : VLevel, v.WF U ∧ Revision.Derives t U s Γ A A (.sort v) ∧ t.fieldGuard l v

theorem Allowed.proposition (allowed : Allowed t U s Γ l A) (guard : ¬ projStructNeverProp t.guard l) :
    Revision.Derives t U s Γ A A (.sort .zero) := by
  obtain ⟨_,wf,ty,safe⟩ := allowed
  exact .defeqDF (.sortDF wf trivial (Theory.field_sound safe |>.resolve_left guard)) ty

/-- The stored type and its displayed arity need not have identical
syntax. A conversion is required precisely in the nonliteral case. -/
inductive Installed (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (owner : Name) (r : StructRec) (ls : List VLevel) : Prop where
  | entries {T : Expr} {nN : Nat} {allNms : List Name} {isRefl uInd uCtor : Bool} {v : VLevel} :
      t.visible.lookup owner =
        some (.inductInfo owner r.indU T r.nP r.nI nN allNms [r.ctorNm] r.isRec isRefl uInd) →
      t.visible.lookup r.ctorNm =
        some (.ctorInfo r.ctorNm r.ctorU r.ctorTy owner 0 r.nP r.nF uCtor) →
      T.ArityForm r.indU (r.nP + r.nI) r.ΓT r.lT →
      (T.arity? (r.nP + r.nI) = none →
        Revision.Derives t U s Γ (T.instL ls) ((Expr.forallTel r.ΓT (.sort r.lT)).instL ls) (.sort v)) →
      Spec.constAllowed s (.ctorInfo r.ctorNm r.ctorU r.ctorTy owner 0 r.nP r.nF uCtor) →
      Installed t U s Γ owner r ls

structure Row (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (owner : Name) (r : StructRec) (ls : List VLevel) (ps is : List Expr) : Prop where
  installed : Installed t U s Γ owner r ls
  length : r.ΔC.length = r.nP + r.nF
  params : ps.length = r.nP
  indices : is.length = r.nI
  inductiveLevels : ls.length = r.indU
  ctorLevels : ls.length = r.ctorU
  valid : ∀ l ∈ ls, l.WF U
  closed : r.ctorTy.LevelWF r.ctorU
  sort : Revision.Derives t U s Γ (typeOf owner ls (ps ++ is)) (typeOf owner ls (ps ++ is))
    (.sort (r.lT.inst ls))

theorem Row.constructor (row : Row t U s Γ owner r ls ps is) :
    Revision.Derives t U s Γ (.const r.ctorNm ls) (.const r.ctorNm ls) (r.ctorTy.instL ls) := by
  cases row.installed with
  | entries _ ctor _ _ safe =>
    have same : List.Forall₂ (· ≈ ·) ls ls := by
      exact ReferenceConversion.reflexive _
    exact .constDF ctor safe row.closed row.valid row.valid row.ctorLevels same

theorem Row.project (row : Row t U s Γ owner r ls ps is)
    (grant : t.allow Features.projections owner) (field : i < r.nF)
    (obj : Revision.Derives t U s Γ x y (typeOf owner ls (ps ++ is)))
    (selected : Reads (Allowed t U s Γ (r.lT.inst ls)) owner x ps i (r.ctorTy.instL ls) A) :
    Revision.Derives t U s Γ (.proj owner i x) (.proj owner i y) A := by
  obtain ⟨⟨last,walk⟩,v,wf,typed,guard⟩ := Spec.ProjectionWalk.combined.mp selected
  rw [row.params] at walk
  obtain ⟨ts,ds,bs,count,doms,bodies,start,head,next,prior,stop⟩ := walk.entries
  have length : (ps ++ (List.range i).map fun j => Expr.proj owner j x).length = r.nP + i := by
    rw [List.length_append,List.length_map,List.length_range,row.params]
  rw [length] at count doms bodies stop head next prior
  cases row.installed with
  | entries name ctor arity converted _ =>
    refine .projDF grant name ctor arity converted row.length field row.params row.indices
      row.inductiveLevels row.ctorLevels row.valid row.closed row.sort obj count doms bodies start
      (fun j => head j.val j.isLt) (fun j => next j.val j.isLt) ?_ stop typed guard
    intro j valid check dependent
    have allowed := prior j.val j.isLt
    rw [Nat.zero_add] at allowed
    exact Allowed.proposition (allowed valid dependent) check

/-- Conversion between the actual domain and the projected one is
only needed when earlier fields occur in the type of this argument. -/
inductive Equivalent (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (A : Expr) :
    Expr → Prop where
  | same : Equivalent t U s Γ A A
  | atSort {B : Expr} {l : VLevel} :
      Revision.Derives t U s Γ A B (.sort l) → Equivalent t U s Γ A B

theorem Equivalent.change (eq : Equivalent t U s Γ A B) (typed : Revision.Derives t U s Γ v v A) :
    Revision.Derives t U s Γ v v B := by
  cases eq with
  | same => exact typed
  | atSort step => exact .defeqDF step typed

theorem Row.compute (row : Row t U s Γ owner r ls ps is)
    (grant : t.allow Features.projections owner) (field : i < r.nF)
    (obj : Revision.Derives t U s Γ (typeOf r.ctorNm ls args) (typeOf r.ctorNm ls args)
      (typeOf owner ls (ps ++ is)))
    (selected : Reads (Allowed t U s Γ (r.lT.inst ls)) owner (typeOf r.ctorNm ls args) ps i
      (r.ctorTy.instL ls) A) (length : args.length = r.nP + r.nF)
    (walk : Through (Typed t U s Γ) 0 (r.ctorTy.instL ls) args z) (hit : args[r.nP+i]? = some v)
    (slot : Parameters (r.ctorTy.instL ls) (args.take (r.nP+i)) (.forallE B C))
    (change : Equivalent t U s Γ B A) :
    Revision.Derives t U s Γ (.proj owner i (typeOf r.ctorNm ls args)) v A := by
  have project := row.project grant field obj selected
  have value := change.change (consumed walk hit slot)
  obtain ⟨ts,ds,bs,count,doms,bodies,start,head,next,typed,_⟩ := walk.entries
  rw [length] at count doms bodies head next typed
  cases row.installed with
  | entries name ctor _ _ _ =>
    exact .projBeta grant name ctor row.length row.ctorLevels field length hit count doms bodies start
      (fun j => head j.val j.isLt) (fun j => next j.val j.isLt) (fun j => typed j.val j.isLt) project value

theorem Row.eta (row : Row t U s Γ owner r ls ps [])
    (grant : t.allow Features.eta owner) (ordinary : r.isRec = false)
    (obj : Revision.Derives t U s Γ x x (typeOf owner ls ps))
    (walk : Through (Typed t U s Γ) 0 (r.ctorTy.instL ls)
      (ps ++ (List.range r.nF).map (fun i => Expr.proj owner i x)) (typeOf owner ls ps)) :
    Revision.Derives t U s Γ x (expansion owner r.ctorNm ls ps x r.nF) (typeOf owner ls ps) := by
  have rebuilt := apply_all row.constructor walk
  have noIndices : r.nI = 0 := row.indices.symm
  cases row.installed with
  | entries name ctor _ _ _ =>
    rw [noIndices,ordinary] at name
    exact .structEta grant name ctor row.length row.inductiveLevels row.params obj rebuilt

end
end TypedProjection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
