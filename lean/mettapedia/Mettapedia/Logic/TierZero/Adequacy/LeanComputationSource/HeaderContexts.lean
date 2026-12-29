module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermWeakening
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryLibrary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveFiles
public import Mettapedia.Languages.Lean.Spec.OrdinaryProducts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Conversion in the context of a mutual declaration

Each parameter provides a local type. Each family provides a local
type and a marker identifying its position. The latter is not a
constant and cannot introduce a primitive computation.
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

namespace HeaderContexts

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers)
open LocalSyntax (Reads universeAt)
open LevelAgreement (written)
open Files (Names Issued)
open Ordinary (From)
open OrdinaryLibrary (Supplies)
open UnseenValues (convert sortAt sameLevel)
open LocalJudgments (Typed)
open Lean4Lean (VLevel)

variable {N : Type} (M : Places N) {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : DeclarationOrder.Library N} {D : ConstantTable.Table} {U : Nat}
    {Γ : List Spec.Expr} {a : T (Names N) Ω expr} {A : Spec.Expr}

abbrev atTerm {s : Ty H Empty} (t : T (Names N) Ω s) := (coding numbers noParameters M).tree t
abbrev Supports (D : ConstantTable.Table) (U : Nat) (Γ : List Spec.Expr)
    (hs : Facts Judged (Names N) Ω) :=
  LocalJudgments.Context D U (Γ.map .cdecl) (written noParameters M hs)

theorem shift {s : Ty H Empty} (x : T (Names N) Ω s) :
    atTerm M (under x) = (atTerm M x).lift 0 1 :=
  (coding (A := Names N) numbers noParameters M).tree_weaken_one expr x

theorem raised (hs : Facts Judged (Names N) Ω) :
    written noParameters M (FamilyFormation.below expr hs) =
      (written noParameters M hs).map (·.lift 0 1) := by
  have one (j : J (Names N) Ω) :
      codeJudgment numbers noParameters M (plain (j.weaken [expr])) =
        (codeJudgment numbers noParameters M (plain j)).lift 0 1 :=
    code_weaken [expr] (plain j)
  induction hs with
  | nil => rfl
  | cons j hs ih => exact congrArg₂ List.cons (one j) ih

theorem weaken (ctx : Supports M D U Γ hs) (A : Spec.Expr) :
    Supports M D U (A::Γ) (FamilyFormation.below expr hs) := by
  rw [Supports,List.map_cons]
  erw [raised M hs]
  exact LocalJudgments.Context.weaken ctx _

theorem bind (ctx : Supports M D U Γ hs)
    (domain : Reads D U Γ.length (atTerm M a) A) :
    Supports M D U (A::Γ) (Elimination.inside hs a) := by
  change LocalJudgments.Context D U (.cdecl A :: Γ.map .cdecl)
    (LocalJudgments.known (.idx 0) (atTerm M (under a)) ::
      written noParameters M (FamilyFormation.below expr hs))
  rw [shift,raised]
  apply LocalJudgments.Context.bind ctx
  rwa [List.length_map]

theorem former (ctx : Supports M D U Γ hs) (domain : Reads D U Γ.length (atTerm M a) A) :
    Supports M D U (A::Γ) (BlockFormation.withFormer hs a) := by
  change LocalJudgments.Context D U (.cdecl A :: Γ.map .cdecl)
    (LocalJudgments.familyVar 0 :: written noParameters M (Elimination.inside hs a))
  intro j hit
  rcases List.mem_cons.mp hit with rfl | earlier
  · exact .family (Nat.succ_pos _)
  · exact bind M ctx domain _ earlier

theorem arityFree (ctx : Supports M D U Γ hs) :
    ∀ j ∈ hs, FieldFormation.arityFree j := by
  intro j hit same
  have tag := statedBy_code numbers noParameters M (plain j)
  have old := ctx _ (List.mem_map_of_mem (List.mem_map_of_mem hit))
  change j.head.index = _ at same
  have new : statedBy (codeJudgment numbers noParameters M (plain j)) =
      some (judgmentNames.idxOf "arity") := by
    refine tag.trans (congrArg some ?_)
    change numbers.judgment j.head.index = _
    rw [same]
    kernel_reflexivity
  generalize codeJudgment numbers noParameters M (plain j) = tr at old new
  cases old <;> cases new

theorem levels (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    {l m : T (Names N) Ω level} (seen : From (Issued old) ⟨Ω,hs,sameLevel l m⟩) :
    ∃ u v : VLevel, u.WF U ∧ v.WF U ∧ atTerm M l = universeAt Γ.length u ∧
      atTerm M m = universeAt Γ.length v ∧ u ≈ v := by
  let Δ := Ω.map (codeTy numbers.formers noParameters.number)
  have ok : LocalJudgments.Sound D ⟨Δ,written noParameters M hs,equal (atTerm M l) (atTerm M m)⟩ :=
    (OrdinaryLibrary.sound M lib seen).core
  have result := ok.levels ctx
  rwa [List.length_map] at result

theorem type_of (lib : Supplies M D old) (ctx : Supports M D U Γ hs)
    {l : T (Names N) Ω level} (seen : From (Issued old) ⟨Ω,hs,convert a a (sortAt noSorts l)⟩) :
    ∃ T, ∃ u : VLevel, Reads D U Γ.length (atTerm M a) T ∧ u.WF U ∧
      atTerm M l = universeAt Γ.length u ∧ Typed D U (Γ.map .cdecl) T T (.sort u) := by
  have read := OrdinaryLibrary.comparison M lib seen ctx
  obtain ⟨T,_,u,left,right,good,levelEq,typed⟩ := LocalJudgments.Comparison.at_sort
    (t := atTerm M l) read
  rw [right.unique left] at typed
  rw [List.length_map] at left levelEq
  exact ⟨T,u,left,good,levelEq,typed⟩

end HeaderContexts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
