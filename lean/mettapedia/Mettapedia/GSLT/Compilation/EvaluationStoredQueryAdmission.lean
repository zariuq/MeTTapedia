module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryReflection
public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryOrder
public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryUnconditional
import all Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck

/-! # Checked entry for first-order conditional equation reads

Admission checks the actual premise syntax, binding convention, finite
provider rows, and successful compilation of the indexed schematic clause.
Every accepted input has the ordered labelled addressed semantics.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Control.AuthoredEvaluation (Machine)
open Uniform.OrderedMatching (isDataList)
open GeneralFirstOrderProjection (checkFirstOrder)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleSyntax.ComputedConditions (Relations)
open NamesOnTheStep (Expr)
open ClosedValues (ground)
open private checked_tree from Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck

def admit? (r : RewriteRule) (facts : List Fact) : Option (List Call × IndexedQueryCompiler.Code) := do
  let qs ← calls? r
  if checkFirstOrder r.left && checkFirstOrder r.right && r.bindings.isNone &&
      qs.all (fun q => q.1 != "eq" && q.2.all checkFirstOrder) && facts.all (fun f => isDataList f.2) then
    return (qs,← IndexedQueryCompiler.compile r.left r.right qs)
  else none

private theorem calls_exact {r : RewriteRule} {qs : List Call} (h : calls? r = some qs) :
    r.premises = qs.map (fun q => .relationQuery q.1 q.2) := by
  have data := (Mettapedia.Data.List.option_mapM_iff_forall₂ _ r.premises qs).mp h
  clear h
  generalize r.premises = prems at data ⊢
  induction data with
  | nil => rfl
  | @cons p q _ _ read _ ih =>
    cases p <;> try contradiction
    obtain rfl := Option.some.inj read
    exact congrArg (_ :: ·) ih

theorem admit_iff (r : RewriteRule) (facts : List Fact) (qs : List Call) (prog : IndexedQueryCompiler.Code) :
    admit? r facts = some (qs,prog) ↔ IndexedQueryWitnesses.Supported r qs ∧
      (∀ f ∈ facts, isDataList f.2 = true) ∧ IndexedQueryCompiler.compile r.left r.right qs = some prog := by
  constructor
  · intro admitted
    unfold admit? at admitted
    cases extracted : calls? r with
    | none => simp [extracted] at admitted
    | some found =>
      simp only [extracted] at admitted
      change (if _ then (IndexedQueryCompiler.compile r.left r.right found).bind (fun c => some (found,c)) else none) = some (qs,prog) at admitted
      split at admitted
      · rename_i valid
        cases built : IndexedQueryCompiler.compile r.left r.right found with
        | none => rw [built] at admitted; cases admitted
        | some compiled =>
          rw [built] at admitted; cases admitted
          simp only [Bool.and_eq_true,checked_tree,Option.isNone_iff_eq_none,List.all_eq_true,bne_iff_ne] at valid
          exact ⟨⟨valid.1.1.1.1,valid.1.1.1.2,fun q h => (valid.1.2 q h).2,calls_exact extracted,valid.1.1.2,fun q h => (valid.1.2 q h).1⟩,valid.2,built⟩
      · cases admitted
  · rintro ⟨supported,good,compiled⟩
    have checks : (qs.all (fun q => q.1 != "eq" && q.2.all checkFirstOrder)) = true := by
      refine List.all_eq_true.mpr (fun q h => Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (supported.external_ q h),?_⟩)
      exact List.all_eq_true.mpr (fun p mem => checked_tree.mpr (supported.inputs q h p mem))
    simp [admit?,supported_calls supported,checked_tree.mpr supported.left,checked_tree.mpr supported.right,supported.undeclared,checks,List.all_eq_true.mpr good,compiled]

/-- A failed profile is visible to the caller. An admitted empty answer
list is kept distinct from a failed profile. -/
def run? {O : Type} [DecidableEq O] (m : Machine) (tables : Tables O m.language) (st : Store O) (o : O)
    (s : Pattern) (i : Fin m.language.rewrites.length) : Option (List (Receipt O)) := do
  let _ ← admit? m.language.rewrites[i] tables.facts.facts
  return issueOne m tables st o s i

theorem run_exact {O : Type} [DecidableEq O] {m : Machine} (tables : Tables O m.language) (st : Store O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) {qs program}
    (admitted : admit? m.language.rewrites[i] tables.facts.facts = some (qs,program)) (eligible_ : eligible tables st o s = true)
    (R : Relations) (origin : Expr) (r : Receipt O) (can : Write O → Bool) (allowed : can r.write = true)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k) :
    (run? m tables st o s i).any (fun trace => decide (r ∈ trace)) = true ↔ Physical tables st o s i qs program R origin r can k := by
  obtain ⟨supported,good,compiled⟩ := (admit_iff ..).mp admitted
  unfold run?
  rw [admitted]
  change decide (r ∈ issueOne m tables st o s i) = true ↔ _
  simpa only [decide_eq_true_eq] using issued_iff_physical tables st o s i supported compiled good eligible_ R origin r can allowed k consistent

#print axioms admit_iff
#print axioms run_exact
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
