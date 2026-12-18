module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Corpus
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Operational
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeNaturalVectorProgramEvidence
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

open FormationSensitiveElaboration

private abbrev Certificate (n : Nat) := Code Tower.Head decoder.Code n

private def verifies {n : Nat} (Γ : Tower.Ctx n) (term type : Tower.Tm n)
    (code : Certificate n) : Bool :=
  StructuralTypingReplay.check Programs.rules
    (fun c l r => c.check Programs.rules.headEq decoder.decode l r) Γ term type code

private theorem under {n : Nat} {Γ : Tower.Ctx n} {term codomain : Tower.Tm (n+1)}
    {domain : Tower.Tm n} {u : Tower.Head} {formation : Certificate n}
    {body : Certificate (n+1)}
    (ok : verifies Γ (.lam term) (.pi domain codomain) (.lamIntro u formation body) = true) :
    verifies (.snoc Γ domain) term codomain body = true := by
  unfold verifies at ok ⊢
  rw [StructuralTypingReplay.check] at ok
  exact (Bool.and_eq_true_iff.mp ok).2

/-- The append function already has a checked derivation under its five
binders. Specialization to constructor inputs uses substitution. -/
private theorem append_body :
    FormationSensitive.Typing Programs.rules appendContext appendBody appendResult := by
  have observed := Programs.appendChecked_true
  unfold appendChecked FormationSensitiveElaboration.replay StructuralTypingReplay.checkJudgment at observed
  rw [Bool.and_eq_true] at observed
  have closed : verifies .nil appendTerm appendType appendEvidence.term = true := observed.2
  have opened := under (under (under (under (under closed))))
  exact StructuralTypingReplay.check_sound
    (ConversionCode := FormationSensitiveElaboration.ConversionCode Tower.Head decoder.Code) Programs.rules
    (fun c l r => c.check Programs.rules.headEq decoder.decode l r)
    (fun ok => StructuralConversionCode.Code.check_sound decoder ok) _ opened

private theorem apply_append {n : Nat} {Γ : Tower.Ctx n} {a k m xs ys : Tower.Tm n}
    (element : FormationSensitive.Typing Programs.rules Γ a (sortTm elementLevel))
    (first : FormationSensitive.Typing Programs.rules Γ k natTm)
    (second : FormationSensitive.Typing Programs.rules Γ m natTm)
    (left : FormationSensitive.Typing Programs.rules Γ xs (vecApp a k))
    (right : FormationSensitive.Typing Programs.rules Γ ys (vecApp a m)) :
    FormationSensitive.Typing Programs.rules Γ (append a k m xs ys) (vecApp a (add k m)) := by
  let σ : Sub Tower.Head 5 n := fun i =>
    match i.val with | 0 => ys | 1 => xs | 2 => m | 3 => k | _ => a
  have args : FormationSensitive.CtxMor Programs.rules appendContext Γ σ := by
    refine Fin.cases ?_ ?_
    · exact right
    refine Fin.cases ?_ ?_
    · exact left
    refine Fin.cases ?_ ?_
    · exact second
    refine Fin.cases ?_ ?_
    · exact first
    refine Fin.cases ?_ (fun i => Fin.elim0 i)
    exact element
  have result := append_body.substitute args
  rw [appendBody,Computation.append_substitute] at result
  exact result

private def constructorContext : Tower.Ctx 4 :=
  .snoc (.snoc (.snoc (.snoc .nil (sortTm elementLevel)) natTm)
    (.var 1)) (vecApp (.var 2) (.var 1))

private theorem constructor_typed :
    Judgment Programs.rules constructorContext (vconsApp (.var 3) (.var 2) (.var 1) (.var 0))
      (vecApp (.var 3) (succApp (.var 2))) :=
  checked (by decide +kernel)

private theorem apply_cons {n : Nat} {Γ : Tower.Ctx n} {a k x xs : Tower.Tm n}
    (element : FormationSensitive.Typing Programs.rules Γ a (sortTm elementLevel))
    (index : FormationSensitive.Typing Programs.rules Γ k natTm)
    (head : FormationSensitive.Typing Programs.rules Γ x a)
    (tail : FormationSensitive.Typing Programs.rules Γ xs (vecApp a k)) :
    FormationSensitive.Typing Programs.rules Γ (vconsApp a k x xs) (vecApp a (succApp k)) := by
  let σ : Sub Tower.Head 4 n := fun i =>
    match i.val with | 0 => xs | 1 => x | 2 => k | _ => a
  have args : FormationSensitive.CtxMor Programs.rules constructorContext Γ σ := by
    refine Fin.cases ?_ ?_
    · exact tail
    refine Fin.cases ?_ ?_
    · exact head
    refine Fin.cases ?_ ?_
    · exact index
    refine Fin.cases ?_ (fun i => Fin.elim0 i)
    exact element
  exact constructor_typed.typing.substitute args

private theorem checked_lhs : Judgment Programs.rules consContext cons.left cons.leftType := by
  have k : Judgment Programs.rules consContext (succApp (.var 3)) natTm := checked (by decide +kernel)
  exact ⟨k.context,apply_append (.var 5) k.typing (.var 4)
    (apply_cons (.var 5) (.var 3) (.var 2) (.var 1)) (.var 0)⟩

private theorem checked_rhs : Judgment Programs.rules consContext cons.right cons.rightType := by
  have length : Judgment Programs.rules consContext (add (.var 3) (.var 4)) natTm :=
    checked (by decide +kernel)
  exact ⟨length.context,apply_cons (.var 5) length.typing (.var 2)
    (apply_append (.var 5) (.var 3) (.var 4) (.var 1) (.var 0))⟩

private def conversion := StructuralConversionSearch.compare decoder searchRoot (headEq := Programs.rules.headEq) 32
  cons.rightType cons.leftType

theorem result_conversion : Conv Programs.rules.headEq cons.rightType cons.leftType Programs.rules.computation := by
  have h : conversion.isSome = true := by decide +kernel
  obtain ⟨recipe, accepted⟩ := Option.isSome_iff_exists.mp h
  exact StructuralConversionSearch.compare_sound _ _ _ _ _ recipe accepted

theorem cons_qualified : cons.Qualified Programs.rules :=
  ⟨checked_lhs,checked_rhs,result_conversion⟩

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
def nilContext : Tower.Ctx 3 :=
  .snoc (.snoc (.snoc .nil (sortTm elementLevel)) natTm) (vecApp (.var 1) (.var 0))

def nilRow : Schema Tower.Head :=
  ⟨3, nilContext, Computation.nilSource, .var 0, vecApp (.var 2) (add zeroTm (.var 1)), vecApp (.var 2) (.var 1)⟩

theorem addZero_qualified : addZero.Qualified Programs.rules :=
  ⟨checked (by decide +kernel), checked (by decide +kernel), .refl _⟩

theorem addSucc_qualified : addSucc.Qualified Programs.rules :=
  ⟨checked (by decide +kernel), checked (by decide +kernel), .refl _⟩

private def nilConversion := StructuralConversionSearch.compare decoder searchRoot
  (headEq := Programs.rules.headEq) 32 nilRow.rightType nilRow.leftType

theorem nil_qualified : nilRow.Qualified Programs.rules := by
  have zero : Judgment Programs.rules nilContext zeroTm natTm := checked (by decide +kernel)
  have empty : Judgment Programs.rules nilContext (vnilApp (.var 2)) (vecApp (.var 2) zeroTm) :=
    checked (by decide +kernel)
  have start : FormationSensitive.Typing Programs.rules nilContext Computation.nilSource
      (vecApp (.var 2) (add zeroTm (.var 1))) :=
    apply_append (.var 2) zero.typing (.var 1) empty.typing (.var 0)
  have last : FormationSensitive.Typing Programs.rules nilContext (.var 0)
      (vecApp (.var 2) (.var 1)) := .var 0
  refine ⟨⟨zero.context,start⟩,⟨zero.context,last⟩,?_⟩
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

#print axioms cons_qualified
#print axioms inventory_qualified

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
