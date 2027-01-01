module

public import Mettapedia.GSLT.Control.ReferenceEvaluationMachine
public import Mettapedia.GSLT.Control.FairOccurrenceEnumeration

/-! # Ordered answer queries on derived evaluation machines

The machine visits finite layers of its settled decision states. A report is
issued when its occurrence is first visited. Stuck, value and blocked reports
remain distinct. The prefix retains multiplicity and includes a completion
status. First and bounded answer requests are prefixes of the same stream.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Machines.Refocusing
open Mettapedia.GSLT.Distinction
open FairOccurrenceEnumeration

inductive Report where
  | value (term : Pattern)
  | blocked (term : Pattern)
  | unmatched (term : Pattern)
  deriving Repr, DecidableEq

def report (m : Machine) : BranchingStrategy.Outcome m.spec.declaration.signature () → Report
  | .value v => .value v.val
  | .blocked t => .blocked t
  | .unmatched t => .unmatched t

def Machine.listing (m : Machine) (env : RelationEnv) :=
  (m.strategy env).source (m.spec.declaration.decompose ())

def Machine.settled (m : Machine) (env : RelationEnv) :=
  (m.strategy env).saturated (m.spec.declaration.credits m.admitted.strategy.wellFormed) ()

def Machine.load (m : Machine) (env : RelationEnv) (t : Pattern) :=
  (m.strategy env).entry (m.spec.declaration.credits m.admitted.strategy.wellFormed) () t

def Machine.readResult (m : Machine) (env : RelationEnv) (q : Configuration m.spec.declaration.signature Nat ()) :=
  ((m.strategy env).outcome q).map (report m)

def Machine.sourceResult (m : Machine) (env : RelationEnv) (t : Pattern) :=
  ((m.strategy env).sourceOutcome (m.spec.declaration.decompose ()) t).map (report m)

/-- The ordered source semantics looks for a decomposition in the entire
term, then plugs each independently enumerated reference witness's reduct
into the source context. It takes no machine, code, or execution stack. -/
def sourceNext (env : RelationEnv) (lang : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) (spec : Spec) (t : Pattern) :
    List Pattern :=
  match spec.declaration.decompose () t with
  | .redex context r => ((Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt env lang 1 r.val).map Prod.snd).map context.plug
  | _ => []

def sourceReport (env : RelationEnv) (lang : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source) (spec : Spec) (t : Pattern) :
    Option Report :=
  match spec.declaration.decompose () t with
  | .value v => some (.value v.val)
  | .blocked .. => some (.blocked t)
  | .redex _ r =>
    if (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt env lang 1 r.val).isEmpty then some (.unmatched t) else none

private theorem contract_scan (m : Machine) (env : RelationEnv) {k : m.spec.declaration.signature.Kind}
    (r : m.spec.declaration.signature.Redex k) :
    (m.strategy env).contract r = (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt env m.language 1 r.val).map Prod.snd := by
  exact (scan_order env m.language m.spec r.val).trans (ite_eq_right (by simp [r.property.2]))

theorem listing_eq (m : Machine) (env : RelationEnv) (t : Pattern) :
    (m.listing env).step t = sourceNext env m.language m.spec t := by
  cases h : m.spec.declaration.decompose () t <;> simp only [Machine.listing,BranchingStrategy.source,sourceNext,h,contract_scan] <;> rfl

theorem sourceResult_eq (m : Machine) (env : RelationEnv) (t : Pattern) :
    m.sourceResult env t = sourceReport env m.language m.spec t := by
  cases h : m.spec.declaration.decompose () t with
  | value | blocked => simp only [Machine.sourceResult,BranchingStrategy.sourceOutcome,sourceReport,h,Option.map_some,report]
  | redex ctx r =>
    cases hs : Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt env m.language 1 r.val <;>
      simp only [Machine.sourceResult,BranchingStrategy.sourceOutcome,sourceReport,h,contract_scan,hs,
        List.map_nil,List.map_cons,List.isEmpty_nil,List.isEmpty_cons,↓reduceIte,Bool.false_eq_true] <;> rfl

structure QueryResult where
  reports : List Report
  status : Status
  deriving Repr, DecidableEq

def Machine.query (m : Machine) (env : RelationEnv) (rounds : Nat) (t : Pattern) : QueryResult :=
  let step := (m.settled env).step
  let roots := m.load env t
  ⟨prefixAnswers step (m.readResult env) roots rounds,status step roots rounds⟩

private theorem related_options_equal {A : Type*} {x y : Option A} (h : Option.Rel (· = ·) x y) : x = y := by
  cases h with
  | none => rfl
  | some h => exact congrArg some h

/-- Equality of ordered reports and their completion verdict at every budget.
The source enumerates contractions by decomposition of the whole term; the
target searches for its redex using frames. -/
theorem query_exact (m : Machine) (env : RelationEnv) (rounds : Nat) (t : Pattern) :
    m.query env rounds t =
      ⟨prefixAnswers (m.listing env).step (m.sourceResult env) [t] rounds,status (m.listing env).step [t] rounds⟩ := by
  let s := m.strategy env
  let credits := m.spec.declaration.credits m.admitted.strategy.wellFormed
  have unique := m.spec.declaration.unique m.admitted.strategy.wellFormed ()
  have sim := s.orderedSimulation credits unique
  have start := s.frontiers credits unique 0 t
  have reads := prefix_equal sim start (m.sourceResult env) (m.readResult env)
    (fun a b related => by
      exact congrArg (Option.map (report m)) (related_options_equal (s.outcome_agreement related))) rounds
  have layers := layer_related sim start rounds
  have sameEmpty := List.Forall₂.length_eq layers
  change (layer (m.listing env).step rounds [t]).length = (layer (m.settled env).step rounds (m.load env t)).length at sameEmpty
  have statuses : status (m.settled env).step (m.load env t) rounds = status (m.listing env).step [t] rounds := by
    simp only [status,List.isEmpty_iff,List.eq_nil_iff_length_eq_zero,sameEmpty]
  exact congrArg₂ QueryResult.mk reads.symm statuses

theorem independent_query (m : Machine) (env : RelationEnv) (rounds : Nat) (t : Pattern) :
    m.query env rounds t =
      ⟨prefixAnswers (sourceNext env m.language m.spec) (sourceReport env m.language m.spec) [t] rounds,
       status (sourceNext env m.language m.spec) [t] rounds⟩ := by
  simp only [query_exact,funext (listing_eq m env),funext (sourceResult_eq m env)]; rfl

/-- Fair service on the derived machine finds every finitely derived reporting
occurrence in the independently defined contextual rewrite semantics. -/
theorem eventually_reports (m : Machine) (env : RelationEnv) (t : Pattern) (a : Report) :
    (∃ rounds, a ∈ (m.query env rounds t).reports) ↔
      ∃ n u, AtDepth (SourceStep env m.language m.spec) [t] n u ∧ m.sourceResult env u = some a := by
  simp only [query_exact]
  exact eventually_iff _ (machine_source_step m env) _ _ _

end Mettapedia.GSLT.Control.AuthoredEvaluation
