module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleDependentQuestion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleChoiceHistory

/-!
# A theorem using a dependent equivalence projection

The index of a field contains no names. Changing that index in the
proof therefore preserves every external reference, including those
under the lambda. An invalid projection still has a spelling even
though it cannot have a type.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open SelectedSpine (TermAt)
open ReadbackScope (Reads)
open PrintedNames (used)
open FieldIndices (Scope)
open Files (Names)
open Ordinary (params)
open NatLitArith (litE natE)
open TypeGeneration (Proposition)

namespace NaturalEntailment

noncomputable section

open FamilyFormation.WrittenOut (noSorts)
open AppliedFamily (appAt)
open EquivalenceRecord (implication_type)

def claim (key : Name) (U n i : Nat) :=
  ConstInfo.thmInfo key U (result (litE n)) (.app (function i) (litE n))

variable {N : Type} {Ω : List (Ty H Empty)} {U i : Nat} {n : Name} {P : Name → Prop}
    {env : Scope (Names N) Ω} {A v x : Expr} {w : TermAt N Ω}

theorem reindex_field (read : Reads U P env w (.proj n i x)) (j : Nat) :
    ∃ b, Reads U P env b (.proj n j x) ∧ used b = used w := by
  obtain ⟨levels,names,write⟩ := read
  rw [Scope.write] at write
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at write
  obtain ⟨obj,atObj,rfl⟩ := write
  let recInfo := env.recordAt n
  refine ⟨Scope.project recInfo j obj,⟨levels,names,?_⟩,?_⟩
  · rw [Scope.write,atObj]; rfl
  · have index := (PrintedNames.position (N := N) (Γ := Ω) j).trans
      (PrintedNames.position (Γ := Ω) i).symm
    exact congrArg (fun ns => used recInfo.1 ++
      (used recInfo.2 ++ (ns ++ (used obj ++ [])))) index

theorem reindex (read : Reads U P env w (.app (.lam A (.proj n i x)) v)) (j : Nat) :
    ∃ b, Reads U P env b (.app (.lam A (.proj n j x)) v) ∧ used b = used w := by
  obtain ⟨levels,names,write⟩ := read
  rw [Scope.write] at write
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at write
  obtain ⟨_,head,arg,atArg,rfl⟩ := write
  rw [Scope.write] at head
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at head
  obtain ⟨dom,atDom,_,select,rfl⟩ := head
  obtain ⟨body,field,same⟩ := reindex_field (U := U) (P := P) (env := env.push)
    (n := n) (i := i) (x := x) ⟨levels.1.2,names.1.2,select⟩ j
  refine ⟨appAt noSorts (Scope.lam dom body) arg,⟨levels,names,?_⟩,?_⟩
  · rw [Scope.write,Scope.write,atDom,field.word,atArg]; rfl
  · exact congrArg (fun ns => (used dom ++ (ns ++ [])) ++ (used arg ++ [])) same

theorem submission {env : Scope (Names N) (params U)} {a b : TermAt N (params U)} {k : Nat}
    (type : Reads U P env a (result (litE k)))
    (body : Reads U P env b (.app (function 1) (litE k))) (key : Name) (j : Nat) :
    ∃ positive negative,
      MixedFormation.Printed P env (claim key U k 1) positive ∧
      MixedFormation.Printed P env (claim key U k j) negative ∧ used negative = used positive := by
  obtain ⟨_,other,same⟩ := reindex body j
  refine ⟨_,_,.proof type body,.proof type other,?_⟩
  rw [PrintedNames.published,PrintedNames.published]
  exact congrArg (fun ns => used a ++ ((ns ++ []) ++ [])) same

theorem formed_result {t : Theory} (numbers : NumericImport.Installed t) (k : Nat) :
    Proposition t U .safe [] (result (litE k)) := by
  have variableAt : Revision.Derives t U .safe [.cdecl natE] (.bvar 0) (.bvar 0) natE := .bvar .zeroC
  obtain ⟨a,b,_⟩ := maps numbers variableAt
  exact (implication_type numbers.closed b a).inst_cdecl numbers.closed (numbers.basis.numeral k)

end
end NaturalEntailment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
