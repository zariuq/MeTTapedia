module

public import Mettapedia.GSLT.Compilation.EvaluationRootSteps
public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach

/-! # Whole-run agreement for a root-only generated evaluator

Every reachable target state decodes to a reachable source term and a
licensed control phase. A source contraction takes two target steps.
A value takes two administrative steps to reach the final state.
The endpoint theorem uses the actual public compiled query.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep)

section Runs
variable {m : Machine} {n : Layout} {target : LanguageDef.Source} {sort : String}
variable (checked : check m n target sort = true) (guestEnv targetEnv : RelationEnv)
variable {start : Pattern} (ground : Ground (alphabet m.language sort) start)

include checked ground

private theorem classify_path {out : Pattern}
    (path : Relation.ReflTransGen (Step targetEnv target) (wire n sort .eval start) out) :
    ∃ p t, Ground (alphabet m.language sort) t ∧
      Relation.ReflTransGen (SourceStep guestEnv m.language m.spec) start t ∧ Licensed m p t ∧ out = wire n sort p t := by
  induction path with
  | refl => exact ⟨.eval,start,ground,.refl,trivial,rfl⟩
  | tail _ move ih =>
    obtain ⟨p,t,tree,reached,valid,rfl⟩ := ih
    obtain ⟨q,u,actual,hop⟩ := (step_iff checked guestEnv targetEnv tree valid _).mp move
    cases hop with
    | ready nonvalue => exact ⟨.reduce,_,tree,reached,nonvalue,actual⟩
    | result value => exact ⟨.returning,_,tree,reached,value,actual⟩
    | contract step => exact ⟨.eval,_,source_preserves checked guestEnv tree step,reached.tail step,trivial,actual⟩
    | halt => exact ⟨.done,_,tree,reached,valid,actual⟩

private theorem load_path {t : Pattern}
    (path : Relation.ReflTransGen (SourceStep guestEnv m.language m.spec) start t) :
    Ground (alphabet m.language sort) t ∧ Relation.ReflTransGen (Step targetEnv target)
      (wire n sort .eval start) (wire n sort .eval t) := by
  induction path with
  | refl => exact ⟨ground,.refl⟩
  | tail prev step ih =>
    rename_i u t
    obtain ⟨tree,sim⟩ := ih
    have nonvalue := ((source_step_iff (check_parts checked).1 guestEnv).mp step).1
    have first := (step_iff checked guestEnv targetEnv tree (p := .eval) trivial _).mpr
      ⟨.reduce,u,rfl,.ready nonvalue⟩
    have second := (step_iff checked guestEnv targetEnv tree (p := .reduce) nonvalue _).mpr
      ⟨.eval,t,rfl,.contract step⟩
    exact ⟨source_preserves checked guestEnv tree step,(sim.tail first).tail second⟩

/-- Classify arbitrary physical endpoints, including intermediate ready
and return controls. Conversely each licensed phase of a reachable source
term can be reached from the loaded source. -/
theorem reaches_iff (out : Pattern) :
    Relation.ReflTransGen (Step targetEnv target) (load n sort start) out ↔
      ∃ p t, Relation.ReflTransGen (SourceStep guestEnv m.language m.spec) start t ∧
        Licensed m p t ∧ out = wire n sort p t := by
  constructor
  · intro run
    obtain ⟨p,t,_,source,phase,equal⟩ := classify_path checked guestEnv targetEnv ground run
    exact ⟨p,t,source,phase,equal⟩
  · rintro ⟨p,t,source,phase,rfl⟩
    obtain ⟨tree,reached⟩ := load_path checked guestEnv targetEnv ground source
    have fromEval := step_iff checked guestEnv targetEnv tree (p := .eval) trivial
    cases p with
    | eval => exact reached
    | reduce => exact reached.tail ((fromEval _).mpr ⟨_,_,rfl,.ready phase⟩)
    | returning => exact reached.tail ((fromEval _).mpr ⟨_,_,rfl,.result phase⟩)
    | done =>
      have ret := (fromEval _).mpr ⟨.returning,t,rfl,.result phase⟩
      have stop := (step_iff checked guestEnv targetEnv tree (p := .returning) phase _).mpr
        ⟨.done,t,rfl,.halt⟩
      exact (reached.tail ret).tail stop

theorem value_iff (v : Pattern) :
    Relation.ReflTransGen (Step targetEnv target) (load n sort start) (value n sort v) ↔
      Relation.ReflTransGen (SourceStep guestEnv m.language m.spec) start v ∧ m.spec.declaration.isValue v = true := by
  rw [reaches_iff checked guestEnv targetEnv ground]
  constructor
  · rintro ⟨p,t,steps,valid,equal⟩
    obtain ⟨rfl,rfl⟩ := (wire_inj n sort (p := .done)).mp equal
    exact ⟨steps,valid⟩
  · rintro ⟨steps,observed⟩
    exact ⟨.done,v,steps,observed,rfl⟩

omit checked ground

/-- Read a root-only physical state. The continuation must be its actual
halt value in every phase which carries a continuation. -/
def decode (n : Layout) (sort : String) : Pattern → Option (Phase × Pattern)
  | .apply c [t] => if c = n.done_ sort then some (.done,t) else none
  | .apply c [t,k] =>
    if k ≠ .apply (n.halt sort) [] then none
    else if c = n.eval sort then some (.eval,t)
    else if c = n.ret sort then some (.returning,t)
    else if c = n.reduce sort then some (.reduce,t) else none
  | _ => none

@[simp] theorem decode_wire (n : Layout) (sort : String) (p : Phase) (t : Pattern) :
    decode n sort (wire n sort p t) = some (p,t) := by
  cases p <;> simp [wire,decode,load,value,Layout.eval,Layout.reduce,Layout.ret,Layout.done_]

def phaseRank : Phase → Nat
  | .eval => 2
  | .returning => 1
  | .reduce | .done => 0

def remainingAdmin (n : Layout) (sort : String) (w : Pattern) :=
  ((decode n sort w).map (fun (p,_) => phaseRank p)).getD 0

include checked ground guestEnv

theorem admin_decreases {w w' : Pattern}
    (reachable : Relation.ReflTransGen (Step targetEnv target) (load n sort start) w)
    (step : Step targetEnv target w w') (administrative : (decode n sort w).map Prod.fst ≠ some .reduce) :
    remainingAdmin n sort w' < remainingAdmin n sort w := by
  obtain ⟨p,t,tree,_,licensed,rfl⟩ := classify_path checked guestEnv targetEnv ground reachable
  obtain ⟨q,u,rfl,hop⟩ := (step_iff checked guestEnv targetEnv tree licensed _).mp step
  cases hop <;> simp_all [remainingAdmin,phaseRank]

/-- Every window of three transitions of an infinite run contains a
source contraction. A finite administrative prefix has length at most two. -/
theorem infinite_run_contracts (run : Nat → Pattern) (init : run 0 = load n sort start)
    (transitions : ∀ i, Step targetEnv target (run i) (run (i+1))) (i : Nat) :
    ∃ j, i ≤ j ∧ j < i+3 ∧ (decode n sort (run j)).map Prod.fst = some .reduce := by
  have reached (k : Nat) : Relation.ReflTransGen (Step targetEnv target) (load n sort start) (run k) := by
    induction k with
    | zero => rw [init]
    | succ k ih => exact ih.tail (transitions k)
  by_cases a : (decode n sort (run i)).map Prod.fst = some .reduce
  · exact ⟨i,by omega,by omega,a⟩
  by_cases b : (decode n sort (run (i+1))).map Prod.fst = some .reduce
  · exact ⟨i+1,by omega,by omega,b⟩
  by_cases c : (decode n sort (run (i+2))).map Prod.fst = some .reduce
  · exact ⟨i+2,by omega,by omega,c⟩
  have x := admin_decreases checked guestEnv targetEnv ground (reached i) (transitions i) a
  have y := admin_decreases checked guestEnv targetEnv ground (reached (i+1)) (transitions (i+1)) b
  have z := admin_decreases checked guestEnv targetEnv ground (reached (i+2)) (transitions (i+2)) c
  have bound : remainingAdmin n sort (run i) ≤ 2 := by
    unfold remainingAdmin
    cases decode n sort (run i) with
    | none => decide
    | some row => rcases row with ⟨p,t⟩; cases p <;> simp [phaseRank]
  change remainingAdmin n sort (run (i+2)) < remainingAdmin n sort (run (i+1)) at y
  omega

end Runs

/-- The actual public compiler answers eventual value reachability exactly
as the original source strategy. A completed no at finite budgets excludes
all source paths to this value. -/
theorem public_value_iff (out : DerivedEvaluator.Output) (m : Machine) (sort : String)
    (h : check m out.code.layout out.entry.language.eraseBinderMetadata sort = true)
    (guestEnv targetEnv : RelationEnv) (provider : out.Provider targetEnv)
    (eqFree : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ LanguageDef.SortedRewriting.collectionFreeContexts
      LanguageDef.WellSorted.FreeTypeContext.empty)
    (start goal : Pattern) (tree : Ground (alphabet m.language sort) start)
    (initial : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty bound (.base out.code.sort) (load out.code.layout sort start))
    (final_ : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty bound (.base out.code.sort) (value out.code.layout sort goal)) :
    let source := Relation.ReflTransGen (SourceStep guestEnv m.language m.spec) start goal ∧
      m.spec.declaration.isValue goal = true
    ((∃ depth fuel, out.target.reach targetEnv bound (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .yes) ↔ source) ∧
    (∀ fuel depth, out.target.reach targetEnv bound (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .no → ¬ source) := by
  have observed := value_iff h guestEnv targetEnv tree goal
  have compiled := DerivedEvaluator.equationFree_reach_exact out targetEnv provider eqFree bound legal
    ⟨_,initial⟩ ⟨_,final_⟩
  exact ⟨compiled.1.trans observed,fun fuel depth no source => compiled.2 fuel depth no (observed.mpr source)⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
