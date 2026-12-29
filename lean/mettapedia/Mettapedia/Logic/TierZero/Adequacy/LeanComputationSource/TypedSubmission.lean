module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FinalGroup
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedFormation

/-!
# Public dependencies of an ordinary submission to a mixed library

The submitted statement and, when present, body are both visible
at the point of checking. Their typing derivations determine scope
even for names whose address depends on the number of levels.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open Files (Names)
open Ordinary (params)
open UnseenValues (expr)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace PrintedNames

noncomputable section

open TypeGeneration (Generation)

variable {N : Type} {past : List N} {U : Nat} {t : Theory} {P : Name → Prop}
    {env : Scope (Names N) (params U)} {α : AxiomPolicy} {ci : ConstInfo} {S : Files.Says N}

theorem Supported.single (root : Supported past t U .safe env) (ok : Generation t .safe)
    (raw : MixedFormation.Printed P env ci S) (step : Revision.Single α t ci) :
    used S ⊆ past := by
  have term {x A : Expr} {w : T (Names N) (params U) expr}
      (typed : Revision.Derives t U .safe [] x x A) (word : env.write x = some w) :=
    root.typed ok (P := P) .initial typed word
  have pair {x A : Expr} {l : VLevel} {u v : T (Names N) (params U) expr}
      (ty : ReadbackScope.Reads U P env u A) (val : ReadbackScope.Reads U P env v x)
      (form : Revision.Derives t U .safe [] A A (.sort l))
      (body : Revision.Derives t U .safe [] x x A) : used u ++ ((used v ++ []) ++ []) ⊆ past :=
    List.append_subset.mpr ⟨term form ty.word,List.append_subset.mpr
      ⟨List.append_subset.mpr ⟨term body val.word,List.nil_subset _⟩,List.nil_subset _⟩⟩
  cases raw with
  | definition ty val =>
    rw [published]
    cases step with | definition _ _ _ _ form body => exact pair ty val form body
  | opaqueValue ty val =>
    rw [published]
    cases step with | opaqueValue _ _ _ form body => exact pair ty val form body
  | proof ty val =>
    rw [published]
    cases step with | proof _ _ form _ body => exact pair ty val form body
  | assumption ty =>
    rw [published]
    cases step with
    | assumption _ _ _ form => exact List.append_subset.mpr ⟨term form ty.word,List.nil_subset _⟩

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
