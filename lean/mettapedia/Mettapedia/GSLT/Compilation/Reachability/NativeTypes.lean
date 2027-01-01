module

public import Mettapedia.GSLT.Compilation.Reachability.Steps
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BackwardReach

/-!
# Evaluation and native types

A named result has two properties. It can be reached from the input,
and it has no outgoing step. The first is a least fixed point and the
second is the forward universal modality applied to falsity. Both are
interpreted in the generated logic of the definition.

A reported result always satisfies both tests. When the search finishes,
every state satisfying the tests appears in the results. Finishing the
search for results need not imply termination of the guest.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Relation
open Mettapedia.OSLF.Framework.BackwardSearch (Reaches)

universe u

variable {K : Type u} {env : RelationEnv} {L : LanguageDef.Source} {q : EquationReading}

/-- The reader can uncover further states, has no runnable visit left
but lacks coverage, or has exhausted the reachable graph. -/
inductive Status where
  | paused
  | waiting
  | complete
  deriving DecidableEq

def status (s : Search K) (runnable : Bool) : Status :=
  if s.finished then .complete
  else if runnable && !s.queue.isEmpty then .paused else .waiting

theorem complete_iff (s : Search K) (runnable : Bool) :
    status s runnable = .complete ↔ s.finished = true := by
  unfold status
  split <;> simp_all
  split <;> simp

theorem paused_iff (s : Search K) (runnable : Bool) :
    status s runnable = .paused ↔ runnable = true ∧ s.queue ≠ [] := by
  unfold status
  split
  · next done => simp [(Search.finished_iff.mp done).1]
  · simp

theorem waiting_iff (s : Search K) (runnable : Bool) :
    status s runnable = .waiting ↔
      (runnable = false ∨ s.queue = []) ∧
        (s.queue ≠ [] ∨ ∃ p ∈ s.rows, p.2.complete = false) := by
  have unfinished : s.finished ≠ true ↔ s.queue ≠ [] ∨ ∃ p ∈ s.rows, p.2.complete = false := by
    rw [Ne,Search.finished_iff,not_and_or]
    simp
  rw [← unfinished]
  cases runnable <;> by_cases q : s.queue = [] <;> by_cases d : s.finished = true <;>
    simp [status,q,d]

namespace Catalogue

variable (C : Catalogue env L K q) {s t : Pattern}

/-- The diamond naming one target class reads exactly an outgoing edge. -/
theorem move_iff (label : StepLabel) (source : IsState s) (target : IsState t) :
    C.move label (C.key s) (C.key t) ↔
    (referenceStructure env L {equations := q}).sat Env.closed (.possibly label (.is t)) s := by
  rw [C.at_source label source]
  change _ ↔ ∃ z, (referenceStructure env L {equations := q}).step s label z ∧
    IsObject z ∧ ObjectEquivalent env L {equations := q} z t
  exact ⟨fun ⟨z,h,k⟩ => ⟨z,h,h.2.1.2,(C.same h.2.1 target).mp k⟩,
    fun ⟨z,h,_,e⟩ => ⟨z,h,(C.same h.2.1 target).mpr e⟩⟩

/-- Each discovered possibility is usable immediately. -/
theorem possible {budget : Nat} {label : StepLabel} (source : IsState s) (target : IsState t)
    (seen : C.key t ∈ (C.next budget label (C.key s)).targets) :
    (referenceStructure env L {equations := q}).sat Env.closed (.possibly label (.is t)) s :=
  (C.move_iff label source target).mp ((C.valid budget label _).sound _ seen)

/-- A completed visit also answers negative membership questions. -/
theorem next_iff {budget : Nat} {label : StepLabel} (source : IsState s) (target : IsState t)
    (full : (C.next budget label (C.key s)).complete = true) :
    C.key t ∈ (C.next budget label (C.key s)).targets ↔
    (referenceStructure env L {equations := q}).sat Env.closed (.possibly label (.is t)) s := by
  rw [← C.move_iff label source target]
  exact ⟨(C.valid budget label _).sound _,(C.valid budget label _).covers full _⟩

theorem quiet_iff (state : IsState t) :
    (¬∃ j, C.move .any (C.key t) j) ↔
    (referenceStructure env L {equations := q}).sat Env.closed (.necessarily .any .bot) t := by
  change _ ↔ ∀ z, (referenceStructure env L {equations := q}).step t .any z → False
  constructor
  · exact fun quiet z h => quiet ⟨C.key z,t,z,rfl,rfl,h⟩
  · rintro terminal ⟨j,h⟩
    obtain ⟨z,step,_⟩ := (C.at_source _ state _).mp h
    exact terminal z step

/-- The path relation on class names agrees with the native reachability
formula. The lift chooses a genuine representative at every step. -/
theorem path_iff (source : IsState s) (target : IsState t) :
    ReflTransGen (C.move .any) (C.key s) (C.key t) ↔
    (referenceStructure env L {equations := q}).sat Env.closed (reachFormula [t]) s := by
  rw [sat_reachFormula]
  constructor
  · intro path
    generalize eq : C.key s = i at path
    induction path using ReflTransGen.head_induction_on generalizing s with
    | refl => exact .goal ⟨t,List.mem_singleton_self _,source.2,(C.same source target).mp eq⟩
    | @head a b edge rest ih =>
      rw [← eq] at edge
      obtain ⟨z,step,k⟩ := (C.at_source .any source b).mp edge
      exact Reaches.step (span := HigherOrder.stepSpan (referenceStructure env L {equations := q}))
        ⟨(s,z),step⟩ (ih step.2.1 k)
  · intro reaches
    induction reaches with
    | goal h =>
      obtain ⟨g,hg,_,same⟩ := h
      obtain rfl := List.mem_singleton.mp hg
      rw [(C.same source target).mpr same]
    | step e _ ih =>
      obtain ⟨⟨a,b⟩,h⟩ := e
      exact .head ⟨a,b,rfl,rfl,h⟩ (ih h.2.1)

/-- The native tests for a particular result, independent of the queue. -/
def Result (env : RelationEnv) (L : LanguageDef.Source) (start goal : Pattern)
    (q : EquationReading := .syntax) : Prop :=
  (referenceStructure env L {equations := q}).sat Env.closed (reachFormula [goal]) start ∧
  (referenceStructure env L {equations := q}).sat Env.closed (.necessarily .any .bot) goal

section Run
variable [DecidableEq K]

def evaluate (budget visits : Nat) (s : Pattern) : Search K :=
  Search.run (C.next budget .any) visits (Search.beginAt (C.key s))

theorem resume (budget before after : Nat) (s : Pattern) :
    Search.run (C.next budget .any) after (C.evaluate budget before s) =
      C.evaluate budget (before + after) s :=
  (Search.run_add _ _ _ _).symm

theorem valid_run (budget visits : Nat) (s : Pattern) :
    (C.evaluate budget visits s).Valid (C.move .any) (C.key s) :=
  Search.initial.run (C.valid budget .any) visits

theorem reported {budget visits : Nat} (source : IsState s) (target : IsState t)
    (seen : C.key t ∈ (C.evaluate budget visits s).forms) : Result env L s t q := by
  obtain ⟨path,quiet⟩ := (C.valid_run budget visits s).form seen
  exact ⟨(C.path_iff source target).mp path,(C.quiet_iff target).mp quiet⟩

theorem exact_results {budget visits : Nat} {runnable : Bool} (source : IsState s)
    (done : status (C.evaluate budget visits s) runnable = .complete)
    (target : IsState t) :
    C.key t ∈ (C.evaluate budget visits s).forms ↔ Result env L s t q := by
  rw [(C.valid_run budget visits s).form_iff ((complete_iff _ _).mp done),
      C.path_iff source target,C.quiet_iff target]
  exact Iff.rfl

end Run
end Catalogue
end Mettapedia.GSLT.Compilation.Reachability
