module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Corpus
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Operational
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-!
# Qualified rewrite instances at dependent result sorts

The four Nat/Vec operation rows are read from the authored module. The
most informative case, AppendCons, types its two sides at different
syntactic lengths and takes an actual conversion step between these lengths.
The branch cases of the two tree folds reuse the independently formed
method applications and their selected typed substitutions.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation FormationSensitive
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open NativeNaturalVectorFamilies

namespace Append
open IndexedInductive.OperationSource
open Programs

def symbols : List (Symbol Tower.Head) := [
  ⟨"Zero", 0, zeroTm⟩, ⟨"Succ", 1, succApp (.var 0)⟩, ⟨"Nil", 1, vnilApp (.var 0)⟩,
  ⟨"Cons", 4, vconsApp (.var 3) (.var 2) (.var 1) (.var 0)⟩,
  ⟨"Add", 2, add (.var 1) (.var 0)⟩,
  ⟨"Append", 5, append (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)⟩]

/-- The variable list is in de Bruijn order, newest first. -/
def readRow (label : String) (names : List String) :
    Option (Tower.Tm names.length × Tower.Tm names.length) := do
  let source ← selectModule Corpus.NatVec.source
  let [raw] := source.rules.filter (fun r => r.name == label) | none
  let rule := resolveRule symbols .declaredNullary raw
  let env : Environment Tower.Head names.length := fun x => (findName names x).map Tm.var
  return (← lower symbols env 16 rule.left, ← lower symbols env 16 rule.right)

theorem source_rows :
    readRow "AddZero" ["m"] = some (add zeroTm (.var 0), .var 0) ∧
    readRow "AddSucc" ["m","k"] =
      some (add (succApp (.var 1)) (.var 0), succApp (add (.var 1) (.var 0))) ∧
    readRow "AppendNil" ["ys","m","A"] = some (Computation.nilSource, .var 0) ∧
    readRow "AppendCons" ["ys","tail","x","k","m","A"] = some (Computation.consSource, Computation.consTarget) := by
  decide +kernel

def consContext : Tower.Ctx 6 :=
  .snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil (sortTm elementLevel)) natTm) natTm)
    (.var 2)) (vecApp (.var 3) (.var 1))) (vecApp (.var 4) (.var 3))

def cons : Schema Tower.Head :=
  ⟨6, consContext, Computation.consSource, Computation.consTarget,
    vecApp (.var 5) (add (succApp (.var 3)) (.var 4)),
    vecApp (.var 5) (succApp (add (.var 3) (.var 4)))⟩

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

private def checks {n : Nat} (Γ : Tower.Ctx n) (term type : Tower.Tm n) :=
  (FormationSensitiveElaboration.elaborate Programs.rules decoder choices 96 Γ term type).isSome

private theorem checked {n : Nat} {Γ : Tower.Ctx n} {term type : Tower.Tm n} (h : checks Γ term type = true) :
    Judgment Programs.rules Γ term type := by
  obtain ⟨code, ok⟩ := Option.isSome_iff_exists.mp h
  exact FormationSensitiveElaboration.elaborate_sound _ _ _ _ _ _ _ code ok

private theorem checked_lhs : checks consContext cons.left cons.leftType = true := by decide +kernel
private theorem checked_rhs : checks consContext cons.right cons.rightType = true := by decide +kernel

private def conversion := StructuralConversionSearch.compare decoder searchRoot (headEq := Programs.rules.headEq) 32
  cons.rightType cons.leftType

theorem result_conversion : Conv Programs.rules.headEq cons.rightType cons.leftType Programs.rules.computation := by
  have h : conversion.isSome = true := by decide +kernel
  obtain ⟨recipe, accepted⟩ := Option.isSome_iff_exists.mp h
  exact StructuralConversionSearch.compare_sound _ _ _ _ _ recipe accepted

theorem cons_qualified : cons.Qualified Programs.rules :=
  ⟨checked checked_lhs, checked checked_rhs, result_conversion⟩

theorem conversion_needed : cons.leftType ≠ cons.rightType := by decide +kernel

/-- The difference between the two indices is exactly the authored AddSucc
row in the length argument. The variables are renamed into the AppendCons
telescope before placing the rule under Vec. -/
theorem authored_index_equation :
    (readRow "AddSucc" ["m","k"]).map (fun sides =>
      let σ : Sub Tower.Head 2 6 := Fin.cases (.var 4) (fun _ => .var 3)
      (vecApp (.var 5) (subst σ sides.1), vecApp (.var 5) (subst σ sides.2))) =
      some (cons.leftType,cons.rightType) := by
  rw [source_rows.2.1]
  rfl

def addZero : Schema Tower.Head :=
  ⟨1, .snoc .nil natTm, add zeroTm (.var 0), .var 0, natTm, natTm⟩
def addSucc : Schema Tower.Head :=
  ⟨2, .snoc (.snoc .nil natTm) natTm, add (succApp (.var 1)) (.var 0),
    succApp (add (.var 1) (.var 0)), natTm, natTm⟩
def nilRow : Schema Tower.Head :=
  ⟨3, .snoc (.snoc (.snoc .nil (sortTm elementLevel)) natTm) (vecApp (.var 1) (.var 0)),
    Computation.nilSource, .var 0, vecApp (.var 2) (add zeroTm (.var 1)), vecApp (.var 2) (.var 1)⟩

theorem addZero_qualified : addZero.Qualified Programs.rules :=
  ⟨checked (by decide +kernel), checked (by decide +kernel), .refl _⟩

theorem addSucc_qualified : addSucc.Qualified Programs.rules :=
  ⟨checked (by decide +kernel), checked (by decide +kernel), .refl _⟩

private def nilConversion := StructuralConversionSearch.compare decoder searchRoot
  (headEq := Programs.rules.headEq) 32 nilRow.rightType nilRow.leftType

theorem nil_qualified : nilRow.Qualified Programs.rules := by
  refine ⟨checked (by decide +kernel), checked (by decide +kernel), ?_⟩
  have accepted : nilConversion.isSome = true := by decide +kernel
  obtain ⟨code,h⟩ := Option.isSome_iff_exists.mp accepted
  exact StructuralConversionSearch.compare_sound _ _ _ _ _ code h

def inventory := [addZero,addSucc,nilRow,cons]

theorem inventory_qualified : ∀ s ∈ inventory, s.Qualified Programs.rules := by
  intro s member
  simp only [inventory,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact addZero_qualified
  · exact addSucc_qualified
  · exact nil_qualified
  · exact cons_qualified

end Append

namespace SearchTree
open PositiveInductiveSearchTreeGuest
open PositiveInductiveSearchTreeElaboration.Branch

def foldBranch : Schema Tower.Head :=
  ⟨5, branchContext, branchLeft, branchRight, branchIotaType, branchIotaType⟩

theorem qualified : foldBranch.Qualified inventoryRules :=
  ⟨branch_rows_formed.1, branch_rows_formed.2, .refl _⟩

/-- Instantiate the general motive with the constant-result fold, retaining
the actual branch telescope and the conversion to its displayed result. -/
theorem branch_instance : InstanceAt inventoryRules {foldBranch} context (.var 3)
    (subst assignment branchLeft) (subst assignment branchRight) :=
  ⟨foldBranch, rfl, assignment, contextMorphism, rfl, rfl, result_conversion⟩

theorem branch_move :
    (fiber inventoryRules ∅ {foldBranch} context (.var 3)).Step
      ⟨subst assignment branchLeft, result_endpoints.1⟩
      ⟨subst assignment branchRight, result_endpoints.2⟩ :=
  ⟨_,_,.refl _,branch_instance,.refl _⟩

end SearchTree

namespace VectorTree
open PositiveInductiveVectorTreeGuest

def foldBranch : Schema Tower.Head :=
  ⟨5, branchContext, branchLeft, PositiveInductiveVectorTreeElaboration.sourceBranchRight,
    branchIotaType, branchIotaType⟩

theorem qualified : foldBranch.Qualified inventoryRules :=
  ⟨branch_rows_formed.1, PositiveInductiveVectorTreeElaboration.branch_endpoints_typed.2, .refl _⟩

open ResultFold in
theorem branch_instance : InstanceAt checkingRules {foldBranch} context (.var 4)
    (subst assignment branchLeft) (subst assignment PositiveInductiveVectorTreeElaboration.sourceBranchRight) :=
  ⟨foldBranch, rfl, assignment, contextMorphism, rfl, rfl, result_conversion⟩

open ResultFold in
theorem branch_move :
    (fiber checkingRules ∅ {foldBranch} context (.var 4)).Step
      ⟨subst assignment branchLeft, result_endpoints.1⟩
      ⟨subst assignment PositiveInductiveVectorTreeElaboration.sourceBranchRight,
        by rw [PositiveInductiveVectorTreeElaboration.branch_read_exact]; exact result_endpoints.2⟩ :=
  ⟨_,_,.refl _,branch_instance,.refl _⟩

end VectorTree
end Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps
