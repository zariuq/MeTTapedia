module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalNames
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Transporting a public entry to the separated directory

Each occurrence of a name uses the same address at its actual
level vector. The scopes can differ at other arities or at labels
that do not occur. This transports the four signatures and the two
computation rows without changing the declaration or its proofs.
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
open Files (Names)
open MixedAnswers (Imported)
open _root_.Lean (Name)
open FieldIndices (Scope)
open NaturalEquations (page library theory)
open IndependentWitnesses (Entry)
open Lean4Lean (VLevel)

open NaturalConversion (recInfo)

open Elimination (under)

namespace ScopedAgreement

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {src dst : Scope (Names N) Ω}

inductive Uses (src dst : Scope (Names N) Ω) : Expr → Prop where
  | slot {i} : Uses src dst (.bvar i)
  | sortAt {l} : src.universeAt l = dst.universeAt l → Uses src dst (.sort l)
  | constant {n ls} : src.constantAt n ls = dst.constantAt n ls → Uses src dst (.const n ls)
  | literal {l} : src.literalAt l = dst.literalAt l → Uses src dst (.lit l)
  | app {a b} : Uses src dst a → Uses src dst b → Uses src dst (.app a b)
  | lam {a b} : Uses src dst a → Uses src dst b → Uses src dst (.lam a b)
  | forallE {a b} : Uses src dst a → Uses src dst b → Uses src dst (.forallE a b)
  | letE {a b c} : Uses src dst a → Uses src dst b → Uses src dst c → Uses src dst (.letE a b c)
  | proj {n i a} : src.recordAt n = dst.recordAt n → Uses src dst a → Uses src dst (.proj n i a)

theorem Uses.push {x : Expr} (seen : Uses src dst x) : Uses src.push dst.push x := by
  induction seen with
  | slot => exact .slot
  | sortAt eq => exact .sortAt (congrArg under eq)
  | constant eq => exact .constant (congrArg under eq)
  | literal eq => exact .literal (congrArg under eq)
  | app _ _ l r => exact .app l r
  | lam _ _ l r => exact .lam l r
  | forallE _ _ l r => exact .forallE l r
  | letE _ _ _ l m r => exact .letE l m r
  | proj eq _ ih => exact .proj (congrArg (fun t => (under t.1,under t.2)) eq) ih

theorem pushed (locals : src.localAt = dst.localAt) : src.push.localAt = dst.push.localAt := by
  funext i
  cases i <;> simp only [Scope.push,locals]

theorem Uses.write {x : Expr} (seen : Uses src dst x) (locals : src.localAt = dst.localAt) :
    src.write x = dst.write x := by
  induction x generalizing Ω with
  | bvar => rw [Scope.write,Scope.write,locals]
  | sort => cases seen with | sortAt eq => rw [Scope.write,Scope.write,eq]
  | const => cases seen with | constant eq => rw [Scope.write,Scope.write,eq]
  | lit => cases seen with | literal eq => rw [Scope.write,Scope.write,eq]
  | app _ _ l r =>
    cases seen with
    | app a b => rw [Scope.write,Scope.write,l a locals,r b locals]
  | lam _ _ l r =>
    cases seen with
    | lam a b => rw [Scope.write,Scope.write,l a locals,r b.push (pushed locals)]
  | forallE _ _ l r =>
    cases seen with
    | forallE a b => rw [Scope.write,Scope.write,l a locals,r b.push (pushed locals)]
  | letE _ _ _ l m r =>
    cases seen with
    | letE a b c => rw [Scope.write,Scope.write,l a locals,m b locals,r c.push (pushed locals)]
  | proj _ _ _ ih =>
    cases seen with
    | proj eq obj => rw [Scope.write,Scope.write,eq,ih obj locals]

end
end ScopedAgreement

namespace NaturalNames

noncomputable section

abbrev agrees (x : Expr) := ScopedAgreement.Uses root NaturalEquations.scope x

theorem natural_at : root.constantAt natName [] = NaturalEquations.scope.constantAt natName [] :=
  (layout 0).typeOf.trans NaturalMembers.layout.1.symm

theorem zero_head : root.constantAt natZeroName [] = NaturalEquations.scope.constantAt natZeroName [] :=
  (layout 0).zero.trans NaturalMembers.layout.2.1.symm

theorem succ_head : root.constantAt natSuccName [] = NaturalEquations.scope.constantAt natSuccName [] :=
  (layout 0).succ.trans NaturalMembers.layout.2.2.symm

theorem rec_head (u : VLevel) :
    root.constantAt recName [u] = NaturalEquations.scope.constantAt recName [u] :=
  (recursor_at 0 u).trans (RecursorScope.called page 0 u (i := 0) (by decide +kernel)).symm

theorem rec_type (u : VLevel) : agrees (recInfo.type.instL [u]) := by
  unfold agrees
  repeat'
    first
    | exact .constant natural_at
    | exact .constant zero_head
    | exact .constant succ_head
    | exact .sortAt rfl
    | exact .slot
    | apply ScopedAgreement.Uses.app
    | apply ScopedAgreement.Uses.forallE

theorem same {n : Name} {ls ms : List VLevel} {ci : ConstInfo} (entry : Entry theory 0 .safe n ls ms ci) :
    root.constantAt n ls = NaturalEquations.scope.constantAt n ls ∧
    root.constantAt n ms = NaturalEquations.scope.constantAt n ms ∧
    agrees (ci.type.instL ls) := by
  obtain ⟨hit,rfl⟩ := NaturalConversion.visible entry.seen
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · obtain ⟨rfl,rfl⟩ := NaturalConversion.fixed entry rfl
    exact ⟨natural_at,natural_at,.sortAt rfl⟩
  · obtain ⟨rfl,rfl⟩ := NaturalConversion.fixed entry rfl
    exact ⟨zero_head,zero_head,.constant natural_at⟩
  · obtain ⟨rfl,rfl⟩ := NaturalConversion.fixed entry rfl
    exact ⟨succ_head,succ_head,.forallE (.constant natural_at) (.constant natural_at)⟩
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from entry.arity)
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp entry.same.length_eq.symm
    exact ⟨rec_head u,rec_head v,rec_type u⟩

theorem supplied {n : Name} {ls ms : List VLevel} {ci : ConstInfo}
    (entry : Entry theory 0 .safe n ls ms ci) :
    Imported library root [] n ls ms (ci.type.instL ls) := by
  obtain ⟨left,right,ty⟩ := same entry
  obtain ⟨w,v,read,header,matching⟩ := NaturalConversion.signature entry
  refine ⟨w,v,(ty.write rfl).trans read,?_,?_⟩
  · rw [left]; exact header
  · rw [left,right]; exact matching

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
