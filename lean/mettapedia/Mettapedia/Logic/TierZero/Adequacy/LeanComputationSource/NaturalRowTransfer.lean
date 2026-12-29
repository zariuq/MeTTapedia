module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalShapes
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalTransfer
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Both computation rows in the separated vocabulary

The generated equations use only the natural type, its constructors
and its recursor. The universe vector matters at each recursor call.
All terms of each row retain their original meaning in the public
scope, for every target universe in the declaration context.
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
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Mettapedia.Languages.Lean
open CodedDerivations
open Spec Spec.Revision
open Spec.NatLitArith (natE)
open ThreeFamilies (M)
open NaturalEquations (library theory)
open Lean4Lean (VLevel)


namespace NaturalNames

noncomputable section

structure Present (x : Expr) : Prop where
  agreement : agrees x
  names : x.NamesIn active

variable {x y : Expr} {df : Spec.Equation} {ls : List VLevel}

theorem atom : Present natE := ⟨.constant natural_at,natural⟩
theorem origin : Present NatLitArith.zeroE := ⟨.constant zero_head,zero⟩
theorem successor : Present NatLitArith.succC := ⟨.constant succ_head,succ⟩
theorem recursion {u : VLevel} : Present (.const recName [u]) := ⟨.constant (rec_head u),recursor_name⟩
theorem slot {i : Nat} : Present (.bvar i) := ⟨.slot,trivial⟩
theorem sortAtLevel {u : VLevel} : Present (.sort u) := ⟨.sortAt rfl,trivial⟩
theorem call (l : Present x) (r : Present y) : Present (.app x y) :=
  ⟨.app l.agreement r.agreement,l.names,r.names⟩
theorem lam (l : Present x) (r : Present y) : Present (.lam x y) :=
  ⟨.lam l.agreement r.agreement,l.names,r.names⟩
theorem product (l : Present x) (r : Present y) : Present (.forallE x y) :=
  ⟨.forallE l.agreement r.agreement,l.names,r.names⟩

structure Supported (df : Spec.Equation) (ls : List VLevel) : Prop where
  left : Present (df.lhs.instL ls)
  right : Present (df.rhs.instL ls)
  type : Present (df.type.instL ls)

theorem supported (enabled : theory.equations df) (size : ls.length = df.uvars) : Supported df ls := by
  rcases NaturalConversion.active enabled with rfl | rfl
  all_goals
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from size)
    constructor
    all_goals
      repeat'
        first
        | exact atom
        | exact origin
        | exact successor
        | exact recursion
        | exact slot
        | exact sortAtLevel
        | apply call
        | apply lam
        | apply product

theorem row (enabled : theory.equations df) (valid : ∀ l ∈ ls, l.WF 0) (size : ls.length = df.uvars) :
    PrimitiveEquation.Row library root [] df ls := by
  obtain ⟨l,r,t⟩ := supported enabled size
  obtain ⟨x,y,a,lw,rw,tw,permission⟩ := NaturalConversion.equation enabled valid size
  exact ⟨x,y,a,(l.agreement.write rfl).trans lw,(r.agreement.write rfl).trans rw,
    (t.agreement.write rfl).trans tw,permission⟩

theorem entries : ConversionLibrary.Entries M library theory 0 .safe root where
  levels := rfl
  signatures := fun _ _ _ _ entry => supplied entry
  bodies := by
    intro n ls ci v entry body
    rw [NaturalConversion.no_delta entry.seen] at body
    cases body
  equations := fun _ _ enabled _ _ _ _ valid size => row enabled valid size
  numbers := by
    intro _
    rw [NaturalEquations.same_library]
    exact ⟨_,NaturalSession.selected .large⟩
  earlier := by nofun

theorem projections : ProjectionLibrary.Covers M library theory 0 .safe root :=
  ProjectionLibrary.disabled NaturalConversion.no_fields

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
