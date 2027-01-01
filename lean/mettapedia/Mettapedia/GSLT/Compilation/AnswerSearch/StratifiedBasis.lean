module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedJoin
public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedCase

/-!
# Joining the guards on an expression head

The DirectWord, DirectFunction and QuietCall schemata classify the
head. We expose the initial negative premise of ExprApplies as the
question `applies`. Replies to a test are the same fixed token.
The arity returned by MissingLambda is a proper pattern variable.

This projection isolates the guard. The body and arity are carried as
opaque parameters, never evaluated or inspected for their internals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Basis

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Schema

inductive Port where
  | missing | direct | quiet | applies | observe
  deriving DecidableEq

def yes : Atom := .symbol "yes"

def classifier : List (Rule Port) :=
  [⟨.direct,Guard.word (.var "w"),.answer yes⟩,
   ⟨.direct,.var "h",.ask .missing (.var "h") (.var "n") (.answer yes)⟩,
   ⟨.quiet,.var "h",.absent .direct (.var "h") (.answer yes)⟩,
   ⟨.applies,.var "h",.absent .quiet (.var "h") (.answer yes)⟩]

def lambda (arity body : Atom) : Atom := .expression [.symbol "Lambda",arity,body]

def missingLambda : List (Rule Port) :=
  [⟨.missing,lambda (.var "n") (.var "body"),.answer (.var "n")⟩]

def client : List (Rule Port) :=
  [⟨.observe,.var "h",.ask .applies (.var "h") (.var "result") (.answer (.var "result"))⟩]

def level : Port → Nat
  | .missing | .direct => 0
  | .quiet => 1
  | .applies | .observe => 2

def rank (q : Query Port) : Nat := level q.1

theorem classifier_checked : Checked classifier level := by
  refine ⟨by decide,?_⟩
  simp [levels,classifier,Body.dependencies,level]

theorem lambda_checked : Checked missingLambda level := by
  refine ⟨by decide,?_⟩
  simp [levels,missingLambda,Body.dependencies]

theorem client_checked : Checked client level := by
  refine ⟨by decide,?_⟩
  simp [levels,client,Body.dependencies,level]

theorem joined_checked : Checked (classifier ++ missingLambda) level :=
  checked_append.mpr ⟨classifier_checked,lambda_checked⟩

/-- An unrelated head is insufficient to guarantee preservation.
The classifier already depends on the previously undefined predicate. -/
theorem disjoint_but_reads :
    avoids missingLambda (fun h => h ∈ heads classifier) ∧
      ¬closed classifier (fun h => h ∈ heads classifier) := by
  constructor
  · simp [avoids,heads,missingLambda,classifier]
  · intro h
    have read := h ⟨.direct,.var "h",.ask .missing (.var "h") (.var "n") (.answer yes)⟩
      (by simp [classifier]) (by simp [heads,classifier])
    have impossible := read.1
    simp [heads,classifier] at impossible

def headTerm : Atom := lambda (.symbol "One") (.symbol "body")

def runClass (rules : List (Rule Port)) := compile (block rules).definition

theorem before_join :
    (runClass classifier).Returns .written (.quiet,headTerm) {yes} ∧
    (runClass classifier).Returns .written (.applies,headTerm) 0 :=
  ⟨⟨[yes],(Stream.end_iff ..).mpr ⟨3,rfl⟩,rfl⟩,
   ⟨[],(Stream.end_iff ..).mpr ⟨4,rfl⟩,rfl⟩⟩

theorem after_join :
    (runClass (classifier ++ missingLambda)).Returns .written (.quiet,headTerm) 0 ∧
    (runClass (classifier ++ missingLambda)).Returns .written (.applies,headTerm) {yes} :=
  ⟨⟨[],(Stream.end_iff ..).mpr ⟨3,rfl⟩,rfl⟩,
   ⟨[yes],(Stream.end_iff ..).mpr ⟨4,rfl⟩,rfl⟩⟩

/-- One old answer disappears and a different old call acquires an
answer. Both changes agree with the locally stratified source models. -/
theorem changes_both_ways :
    let M := model (block classifier).definition rank
    let N := model (block (classifier ++ missingLambda)).definition rank
    M (.quiet,headTerm) yes ∧ ¬N (.quiet,headTerm) yes ∧
    ¬M (.applies,headTerm) yes ∧ N (.applies,headTerm) yes := by
  have before := ranked classifier_checked.ranks
  have after := ranked joined_checked.ranks
  exact ⟨(before.compiled before_join.1 yes).mp (by simp),
    fun h => (by cases (after.compiled after_join.1 yes).mpr h),
    fun h => (by cases (before.compiled before_join.2 yes).mpr h),
    (after.compiled after_join.2 yes).mp (by simp)⟩

/-- Protecting the *whole* footprint (including `missing`) makes an
extension by the client conservative on every old question. -/
theorem preserves_client (q : Query Port) (old : q.1 ≠ .observe) (o : Order) (b : Multiset Atom) :
    let L := classifier ++ missingLambda
    model (block L).definition rank q = model (block (L ++ client)).definition rank q ∧
      ((runClass L).Returns o q b ↔ (runClass (L ++ client)).Returns o q b) := by
  let region := fun p : Port => p ≠ .observe
  have own : closed (classifier ++ missingLambda) region := by
    simp [closed,classifier,missingLambda,Body.dependencies,region]
  have away : avoids client region := by simp [avoids,client,region]
  exact ⟨((joined_checked.join client_checked own away).2.2.2 q old).1,
    joined_checked.same_counts client_checked own away o q old b⟩

theorem client_receives :
    (runClass (classifier ++ missingLambda ++ client)).Returns .written (.observe,headTerm) {yes} :=
  ⟨[yes],(Stream.end_iff ..).mpr ⟨5,rfl⟩,rfl⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified.Basis
