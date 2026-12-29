module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffStatement

/-!
# The public telescope of the equivalence constructor

Supplying the two propositions leaves the two implications followed
by the original record. Neither field occurs in the later domains.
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
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr level head sortAt convert prop const)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation pageOf)
open LogicRange (Judged)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Imported Spelled)
open AppliedFamily (field appAt)
open QuotientMembers (member constructorOf)
open ConstructorLookup (first flag)
open _root_.Lean (Name)

namespace EquivalenceRecord

noncomputable section

open BranchSchedule (Listed Index Found Key)
open NumeralHeader (named)
open ContextualAssumptions (Locals)
open JudgmentsWithProofs (constant)
open ProjectionInputs (record)
open Elimination (expandAt)

variable {N : Type} {Γ Δ : List (Ty H Empty)} {U : Nat}
    {old : Library N} {hs : Facts Judged (Names N) Γ} {env : Scope (Names N) Γ}
    {f : Key → N} {D : Index N} {large : Bool} {a : N} {L : List LocalDecl}
open ProjectionWalk (Parameters)
open RecordEta (typeOf)
open Spec.Expr (inst_lift_self)

abbrev carrier (p q : Expr) := typeOf iffName [] [p,q]

abbrev introduce (p q : Expr) := typeOf iffIntroName [] [p,q]

def implies (p q : Expr) : Expr := .forallE p q.lift

def fields (p q : Expr) : Expr := implies (implies p q) (implies (implies q p) (carrier p q))

def schema : Expr := .forallE (.sort .zero) (.forallE (.sort .zero) (fields (.bvar 1) (.bvar 0)))

theorem implies_subst (p q v : Expr) (k : Nat) :
    (implies p q).inst v k = implies (p.inst v k) (q.inst v k) := by
  rw [implies,Expr.inst,implies,Expr.lift,Expr.lift,Expr.liftN_inst_lo _ _ _ _ _ (Nat.zero_le _)]

theorem fields_subst (p q v : Expr) (k : Nat) :
    (fields p q).inst v k = fields (p.inst v k) (q.inst v k) := by
  simp only [fields,implies_subst]
  rfl

theorem parameters (p q : Expr) : Parameters schema [p,q] (fields p q) := by
  apply Parameters.apply
  rw [Expr.inst,fields_subst]
  apply Parameters.apply
  rw [fields_subst]
  change Parameters (fields (p.lift.inst q) ((Expr.bvar 0).inst q)) [] _
  rw [Expr.lift,inst_lift_self,Expr.inst_bvar_self,Expr.liftN_zero]
  exact .start

theorem finishes (p q x y : Expr) : Parameters (fields p q) [x,y] (carrier p q) := by
  rw [fields,implies]
  apply Parameters.apply
  rw [Expr.lift,inst_lift_self,implies]
  apply Parameters.apply
  rw [Expr.lift,inst_lift_self]
  exact .start

theorem implication {p q : Expr} {P Q : T (Names N) Γ expr}
    (left : env.write p = some P) (right : env.write q = some Q) :
    env.write (implies p q) = some (arrow P Q) := by
  rw [implies,Scope.write,left,ArithmeticContext.lift right]
  rfl

theorem write_pair {p q : Expr} {P Q : T (Names N) Γ expr}
    (known : Located a env) (left : env.write p = some P) (right : env.write q = some Q) :
    let root := member (named (Δ := Γ) a) first
    let s := pair root P Q
    env.write (carrier p q) = some s ∧
    env.write (introduce p q) = some (pair (constructorOf root first) P Q) ∧
    env.write (fields p q) = some (constructor P Q s) := by
  have ty : env.write (carrier p q) = some (pair (member (named a) first) P Q) :=
    ArithmeticContext.app (ArithmeticContext.app (by rw [Scope.write,known.typeOf]) left) right
  exact ⟨ty,ArithmeticContext.app (ArithmeticContext.app (by rw [Scope.write,known.make]) left) right,
    implication (implication left right) (implication (implication right left) ty)⟩

theorem recover {p q : Expr} {s : T (Names N) Γ expr} (written : env.write (carrier p q) = some s) :
    ∃ P Q, env.write p = some P ∧ env.write q = some Q := by
  obtain ⟨_,_,fn,right,_⟩ := ArithmeticContext.recover
    (f := .app (.const iffName []) p) (x := q) written
  obtain ⟨_,_,_,left,_⟩ := ArithmeticContext.recover fn
  exact ⟨_,_,left,right⟩

end
end EquivalenceRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
