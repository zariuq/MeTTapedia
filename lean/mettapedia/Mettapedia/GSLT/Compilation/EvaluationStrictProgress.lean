module

public import Mettapedia.GSLT.Compilation.EvaluationStrictRuns

/-! # Administrative progress of nested strict evaluation

Frame depth and work per traversal are unbounded across inputs. On a given
licensed configuration the source traversal supplies a finite decreasing
rank. Consequently an infinite physical execution from a loaded term must
visit contraction controls after every prefix.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open RootExecution (alphabet Ground)

def Node.isContract (m : Machine) : Node m → Bool
  | .ready .. => true
  | _ => false

def Node.credit (m : Machine) : Node m → Nat
  | .scanning s => (m.spec.declaration.credits m.admitted.strategy.wellFormed).work s + 1
  | _ => 0

def contracting (n : Layout) (sort : String) : Pattern → Bool
  | .apply op _ => op == n.reduce sort
  | _ => false

@[simp] theorem contracting_wire (m : Machine) (n : Layout) (sort : String) (p : Node m) :
    contracting n sort (Node.wire m n sort p) = Node.isContract m p := by
  cases p with
  | scanning s => cases s <;> simp [contracting,Node.wire,Node.isContract,Layout.eval,Layout.reduce,Layout.ret]
  | ready => simp [contracting,Node.wire,Node.isContract]
  | done => simp [contracting,Node.wire,Node.isContract,value,Layout.done_,Layout.reduce]

theorem admin_credit {m : Machine} {env : RelationEnv} {p q : Node m} (step : Local m env p q)
    (quiet : Node.isContract m p = false) : Node.credit m q < Node.credit m p := by
  cases step with
  | @search state cfg q tick view =>
    have less := (m.strategy env).searchStep_rank (m.spec.declaration.credits m.admitted.strategy.wellFormed) tick
    cases cfg <;> cases view <;> exact less
  | contract => contradiction
  | halt v => exact Nat.zero_lt_succ _

private theorem Realization.contraction_ahead {m : Machine} {n target root env targetEnv view}
    (sys : Realization m n target root env targetEnv view) :
    ∀ rank (p : Node m), Node.credit m p < rank → sys.Invariant p →
      ∀ trace : Nat → Pattern, trace 0 = view.wire p → (∀ j, Step targetEnv target (trace j) (trace (j+1))) →
        ∃ j a b, trace j = view.wire a ∧ trace (j+1) = view.wire b ∧ Node.isContract m a = true ∧ Local m env a b
  | 0, _, lt, _, _, _, _ => by omega
  | rank+1, p, lt, valid, trace, start, moves => by
    have move := moves 0
    rw [start] at move
    obtain ⟨q,transition,next⟩ := (sys.steps p valid _).mp move
    cases phase : Node.isContract m p with
    | true => exact ⟨0,p,q,start,next,phase,transition⟩
    | false =>
      have decreases := admin_credit transition phase
      obtain ⟨j,a,b,here,there,ready,fired⟩ := sys.contraction_ahead rank q (by omega)
        (sys.preserves valid transition) (fun j => trace (j+1)) next (fun j => moves (j+1))
      exact ⟨j+1,a,b,here,there,ready,fired⟩

/-- On an infinite physical execution, after any prefix there is a concrete
firing from a semantic contraction node, with its source and target wires.
This holds for both constant-sort and stack-indexed renderings. -/
theorem Realization.recurring_contractions {m : Machine} {n target root env targetEnv view}
    (sys : Realization m n target root env targetEnv view) {start : Pattern} (well : sys.Invariant (initial m start))
    (trace : Nat → Pattern) (init : trace 0 = load n root start)
    (moves : ∀ i, Step targetEnv target (trace i) (trace (i+1))) (offset : Nat) :
    ∃ j ≥ offset, ∃ a b, trace j = view.wire a ∧ trace (j+1) = view.wire b ∧
      Node.isContract m a = true ∧ Local m env a b := by
  have reached : Relation.ReflTransGen (Step targetEnv target) (load n root start) (trace offset) := by
    induction offset with
    | zero => rw [init]
    | succ i ih => exact ih.tail (moves i)
  obtain ⟨p,_,valid,atStart⟩ := (sys.reaches_iff well _).mp reached
  obtain ⟨j,a,b,here,there,firing,moved⟩ := sys.contraction_ahead (Node.credit m p + 1) p (by omega) valid
    (fun j => trace (offset+j)) (by simpa using atStart) (fun j => by simpa only [Nat.add_assoc] using moves (offset+j))
  exact ⟨offset+j,by omega,a,b,here,by simpa only [Nat.add_assoc] using there,firing,moved⟩

theorem infinite_run_contracts {m : Machine} {n : Layout} {l : LanguageDef.Source} {sort : String}
    (checked : check m n l sort = true) (env targetEnv : RelationEnv) {start : Pattern}
    (tree : Ground (alphabet m.language sort) start) (run : Nat → Pattern) (init : run 0 = load n sort start)
    (moves : ∀ i, Step targetEnv l (run i) (run (i+1))) (after_ : Nat) :
    ∃ j ≥ after_, contracting n sort (run j) = true := by
  let sys := realization checked env targetEnv
  have valid : sys.Invariant (initial m start) := ⟨trivial,tree⟩
  obtain ⟨j,after',a,_,here,_,fire,_⟩ := sys.recurring_contractions valid run init moves after_
  exact ⟨j,after',by rw [here]; exact (contracting_wire m n sort a).trans fire⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
