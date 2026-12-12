module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedHistory

/-! # A repeating visible contraction can accumulate an unbounded actual log

The next state need agree only on the data, symbol table and live space.
Every repetition still commits its two observations. It consequently
precludes exhaustive completion at any finite budget, even in a system
that also produces answers immediately.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.FairOccurrenceEnumeration
open Control.AuthoredEvaluation (AnswerDemand)
variable {p : Compiled}

def Session.withLog (w : Session p) (k : EquationStore Tree) : Session p := {w with knowledge := k}

theorem Session.replay {w z : Session p} {o : Nat} {can : Write Nat → Bool} {h : Occurrence Nat}
    (used : (h,z) ∈ w.advance o can) (ok : consistent? w.knowledge = true) (k : EquationStore Tree)
    (allowed : consistent? k = true) :
    (h.withPrefix w.knowledge k, z.withLog (k ++ z.knowledge.drop w.knowledge.length)) ∈ (w.withLog k).advance o can := by
  obtain ⟨ty,s,at_,offered,rfl⟩ := (Session.advance_iff w o can h z).mp used
  refine (Session.advance_iff ..).mpr ⟨ty,s,at_,?_,rfl⟩
  have previous : h ∈ p.events w.table ty s w.store o w.knowledge can := by simpa [Session.offers,at_] using offered
  change _ ∈ (match w.objects[o]? with | none => [] | some (t,v) => p.events w.table t v w.store o k can)
  rw [at_]
  change _ ∈ p.events w.table ty s w.store o k can
  rw [p.history w.table ty s w.store o w.knowledge k ok allowed can]
  exact List.mem_map_of_mem previous

def Session.Edge (o : Nat) (can : Write Nat → Bool) (a b : Session p) := ∃ h, (h,b) ∈ a.advance o can

theorem Session.long_runs {w : Session p} {o : Nat} {can : Write Nat → Bool} {h : Occurrence Nat}
    {k' : EquationStore Tree} (first : (h,w.withLog k') ∈ w.advance o can) (ok : consistent? w.knowledge = true)
    (n : Nat) :
    ∃ k, AtDepth (Session.Edge o can) [w] n (w.withLog k) ∧ consistent? k = true ∧ k.length = w.knowledge.length + 2*n := by
  obtain ⟨_,_,_,a,b,record⟩ := Session.step_effect first
  change k' = w.knowledge ++ [(a,a),(b,b)] at record
  induction n with
  | zero => exact ⟨w.knowledge,.root List.mem_cons_self,ok,by simp⟩
  | succ n ih =>
    obtain ⟨k,path,valid,size⟩ := ih
    have again := Session.replay first ok k valid
    change (_,w.withLog (k ++ k'.drop w.knowledge.length)) ∈ _ at again
    rw [record] at again
    simp only [List.drop_left] at again
    refine ⟨k ++ [(a,a),(b,b)],.advance path ⟨_,again⟩,?_,?_⟩
    · simpa [consistent?] using valid
    · simp [size]; omega

theorem Session.loop_pending {w : Session p} {o : Nat} {can : Write Nat → Bool} {h : Occurrence Nat}
    {k' : EquationStore Tree} (first : (h,w.withLog k') ∈ w.advance o can) (ok : consistent? w.knowledge = true)
    (n : Nat) : (w.ask o can .all n).status = .pending := by
  obtain ⟨_,path,_,_⟩ := Session.long_runs first ok n
  have one (a b : Session p) : b ∈ Session.next o can a ↔ Session.Edge o can a b := by
    simp [Session.Edge,Session.next,List.mem_map,Prod.exists]
  have member := (mem_layer_iff (Session.next o can) one [w] n _).mpr path
  rw [Session.ask_exact]
  simp only [AnswerDemand.observe,status]
  split <;> first | rfl | rename_i empty; simp_all

#print axioms Session.loop_pending
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
