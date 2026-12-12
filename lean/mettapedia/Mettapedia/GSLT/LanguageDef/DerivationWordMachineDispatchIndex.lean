module

public import Mettapedia.GSLT.LanguageDef.DerivationWordMachineDispatch
public import Mettapedia.GSLT.LanguageDef.FiniteRuleIndexCompilation
public import Mathlib.Data.List.SplitBy

/-! # Compiling word-machine dispatch

The finite rule index consumes the source transition inventory once. A bucket
contains already lifted rules in their authored order. A table containing a
wildcard schema can still dispatch by scanning its source rows.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DerivationWordMachineDispatch

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open DerivationWordMachineLanguageDef DerivationWordMachineRelationEnv
open FiniteRuleIndexCompilation (BucketIndex lookup compile?)

/-- The empty-stream rule is distinct from every instruction constructor. -/
inductive RecordKey where
  | emptyStream
  | instruction (tag : String) (arity : Nat)
  deriving DecidableEq

def sourceKey? (row : RewriteRule) : Option RecordKey :=
  match row.left with
  | .apply "dcm:run" [.apply "dcm:instructions-cons" [.apply op fields, _], _, _, _, _] =>
    some (.instruction op fields.length)
  | .apply "dcm:run" [.apply "dcm:instructions-nil" [], _, _, _, _] => some .emptyStream
  | _ => none

private theorem keep_of_key (row : RewriteRule) (key : RecordKey) (tag : String) (fields : List Pattern)
    (found : sourceKey? row = some key) :
    keepForRecord (.apply tag fields) row = (key == .instruction tag fields.length) := by
  unfold sourceKey? at found
  split at found
  · rename_i h
    cases found
    apply Bool.eq_iff_iff.mpr
    simp [keepForRecord, h, compatibleHeads]
  · rename_i h
    cases found
    simp [keepForRecord, h]
  · contradiction

def liftBuckets (index : BucketIndex RecordKey RewriteRule) : BucketIndex RecordKey RewriteRule :=
  index.map fun (key, rows) => (key, rows.filterMap liftRewrite?)

private theorem lookup_liftBuckets (key : RecordKey) (index : BucketIndex RecordKey RewriteRule) :
    lookup key (liftBuckets index) = (lookup key index).filterMap liftRewrite? := by
  induction index with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨k, items⟩ := pair
    by_cases same : key = k <;> simp [liftBuckets, lookup, same, ← ih]

inductive PreparedRows where
  | scan (rows : List RewriteRule)
  | indexed (buckets : BucketIndex RecordKey RewriteRule) (source : List RewriteRule)

def prepareRows (rows : List RewriteRule) : PreparedRows :=
  match compile? sourceKey? rows with
  | some index => .indexed (liftBuckets index) rows
  | none => .scan rows

def PreparedRows.read : PreparedRows → Pattern → List RewriteRule
  | .indexed buckets _, .apply tag fields => lookup (.instruction tag fields.length) buckets
  | .indexed _ rows, actual | .scan rows, actual => selectRows actual rows

theorem read_prepareRows (rows : List RewriteRule) (actual : Pattern) :
    (prepareRows rows).read actual = selectRows actual rows := by
  unfold prepareRows
  split
  · rename_i index accepted
    have supported : ∀ row ∈ rows, (sourceKey? row).isSome := by
      have all := FiniteRuleIndexCompilation.compile?_isSome_eq_supported? sourceKey? rows
      rw [accepted] at all
      exact List.all_eq_true.mp all.symm
    cases actual <;> try rfl
    rename_i tag fields
    change lookup (.instruction tag fields.length) (liftBuckets index) = _
    rw [lookup_liftBuckets, FiniteRuleIndexCompilation.lookup_compile?_eq_sourceCandidates _ _ _ accepted]
    unfold FiniteRuleIndexCompilation.sourceCandidates selectRows
    congr 1
    apply List.filter_congr
    intro row mem
    obtain ⟨key, found⟩ := Option.isSome_iff_exists.mp (supported row mem)
    rw [found, keep_of_key row key tag fields found]
    simp
  · rfl

/-- Reading independently prepared tables in source order commutes with
joining their source lists, even when some tables use the scan fallback. -/
def readSegments (segments : List PreparedRows) (actual : Pattern) : List RewriteRule :=
  segments.flatMap (fun table => table.read actual)

theorem readSegments_map_prepare (sources : List (List RewriteRule)) (actual : Pattern) :
    readSegments (sources.map prepareRows) actual = selectRows actual sources.flatten := by
  induction sources with
  | nil => rfl
  | cons first rest ih =>
    simpa only [readSegments, List.map_cons, List.flatMap_cons, read_prepareRows, List.flatten_cons,
      selectRows, List.filter_append, List.filterMap_append, List.append_cancel_left_eq] using ih

/-- Compile each consecutive run of keyed or unkeyed rules independently.
A wildcard between two indexable runs keeps its original position. -/
def prepareSegments (rows : List RewriteRule) : List PreparedRows :=
  (rows.splitBy (fun a b => (sourceKey? a).isSome == (sourceKey? b).isSome)).map prepareRows

theorem readSegments_prepareSegments (rows : List RewriteRule) (actual : Pattern) :
    readSegments (prepareSegments rows) actual = selectRows actual rows := by
  rw [prepareSegments, readSegments_map_prepare, List.flatten_splitBy]

/-- Rule selection as a total GSLT realization. Its observer reads the
ordered candidate rows; operand matching still occurs in the evaluator. -/
def segmentedDispatchRealization :
    Mettapedia.GSLT.SimpleRealization (List RewriteRule) (List PreparedRows) (Pattern → List RewriteRule) where
  compile := fun _ rows => prepareSegments rows
  observeSource := fun _ rows actual => selectRows actual rows
  observeArtifact := fun _ segments => readSegments segments
  adequate := fun _ rows => funext (readSegments_prepareSegments rows)

def authoredIndex : PreparedRows := prepareRows DerivationCheckMachineLanguageDef.transitions

theorem authoredIndex_is_indexed : ∃ table, authoredIndex =
    .indexed table DerivationCheckMachineLanguageDef.transitions := ⟨_, rfl⟩

theorem authoredIndex_exact (actual : Pattern) : authoredIndex.read actual = dispatchRows actual :=
  read_prepareRows _ actual

/-- Candidate selection factors through the instruction name and arity. -/
theorem same_candidates_of_same_arity (tag : String) (left right : List Pattern)
    (arity : left.length = right.length) :
    authoredIndex.read (.apply tag left) = authoredIndex.read (.apply tag right) := by
  obtain ⟨table, compiled⟩ := authoredIndex_is_indexed
  simp only [compiled, PreparedRows.read, arity]

section
open Mettapedia.GSLT.LanguageDef.DerivationCheckMachine
variable {Formula Rule Evidence Provenance Obligation ServiceState : Type}
variable [DecidableEq Formula] [DecidableEq Rule] [DecidableEq Evidence]
  [DecidableEq Provenance] [DecidableEq Obligation] [DecidableEq ServiceState]

/-- A decoded head enables the prepared index. All other terms retain the
full authored rule list, including the malformed-record transition. -/
def candidateRows (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (term : Pattern) : List RewriteRule :=
  match term with
  | .apply "dwm:run" [.apply "dwm:records-cons" [record, _], _, _, _, _] =>
    match decodeDecision host record with
    | .apply "dwm:decoded" [actual] => authoredIndex.read actual
    | _ => language.rewrites
  | _ => language.rewrites

private theorem candidateRows_step (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (fuel : Nat) (term : Pattern) :
    let base := engineBasePremises (relationEnv host)
    (candidateRows host term).flatMap (fun rule => applyRuleUsing base language (rewriteAt base language fuel) rule term) =
      rewriteAt base language (fuel + 1) term := by
  dsimp only
  unfold candidateRows
  split
  · split
    · rename_i decodedHead
      rw [authoredIndex_exact]
      exact (dispatchRows_exact host fuel _ _ _ _ _ _ _ decodedHead).symm
    · rfl
  · rfl

/-- Fuel is charged by the original contextual recursion. Each visited term
can use the same prepared table. A row selected twice still runs twice. -/
def indexedRewriteAt (host : Host Formula Rule Evidence Provenance Obligation ServiceState) :
    Nat → Pattern → List Pattern
  | 0, _ => []
  | fuel + 1, term =>
    (candidateRows host term).flatMap fun rule =>
      applyRuleUsing (engineBasePremises (relationEnv host)) language (indexedRewriteAt host fuel) rule term

theorem indexedRewriteAt_eq (host : Host Formula Rule Evidence Provenance Obligation ServiceState) (fuel : Nat) :
    indexedRewriteAt host fuel = rewriteAt (engineBasePremises (relationEnv host)) language fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext term
    simpa only [indexedRewriteAt, ih] using candidateRows_step host fuel term

end

/-- The compiler must keep a variable instruction schema available to every key. -/
private def wildcard : RewriteRule :=
  { DerivationCheckMachineLanguageDef.dropAcceptTransition with
    left := DerivationCheckMachineLanguageDef.run
      (DerivationCheckMachineLanguageDef.instructionsCons (v "instruction") (v "rest")) (v "nodes") (v "nextId")
      (v "root") (v "serviceState") }

example : prepareRows [wildcard] = .scan [wildcard] := rfl
example : ((prepareRows [wildcard, wildcard]).read (.apply "new-op" [])).length = 2 := rfl

/-- The two indexable sides survive a wildcard, including two distinct
occurrences of the same drop rule. -/
example :
    let rule := DerivationCheckMachineLanguageDef.dropAcceptTransition
    ∃ first last, prepareSegments [rule, wildcard, rule] =
      [.indexed first [rule], .scan [wildcard], .indexed last [rule]] := ⟨_, _, rfl⟩

/-- A repeated operand distinguishes two instructions in the same bucket. -/
example :
    let schema := Pattern.apply "pair" [.fvar "x", .fvar "x"]
    let same := Pattern.apply "pair" [.bvar 0, .bvar 0]
    let different := Pattern.apply "pair" [.bvar 0, .bvar 1]
    compatibleHeads schema same = true ∧ compatibleHeads schema different = true ∧
      Mettapedia.OSLF.MeTTaIL.Match.matchPattern schema same = [[("x", .bvar 0)]] ∧
      Mettapedia.OSLF.MeTTaIL.Match.matchPattern schema different = [] := by decide +kernel

#print axioms read_prepareRows
#print axioms readSegments_prepareSegments
#print axioms indexedRewriteAt_eq
end Mettapedia.GSLT.LanguageDef.DerivationWordMachineDispatch
