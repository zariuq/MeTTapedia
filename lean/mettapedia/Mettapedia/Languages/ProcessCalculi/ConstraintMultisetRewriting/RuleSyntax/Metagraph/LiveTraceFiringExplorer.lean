module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFiringExplorer
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveTraceAdmission

/-! # The alarm can swap while a different witness remains
The test reads the occurrence requirements, not two computed endpoints.
It permits two takes of distinct live tokens; it permits an alarm and a
take only when the *other* token will still witness the guard. On this
program these local certificates are exact for distinct, co-executable
pairs. The fixed-independence reducer remains a conservative alternative. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveTraceFiringExplorer
open JointRound JointRound.Model TraceFiringExplorer TraceFrontiers PrefixExchange
open RuleDomains.ClosedValues (ground)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def certify (s : Finset Nat) (a b : Nat) : Bool :=
  decide (a ≠ b ∧ a < 3 ∧ b < 3 ∧ (a < 2 → a ∈ s) ∧ (b < 2 → b ∈ s) ∧
    ((a = 2 ∨ b = 2) → (0 ∈ s ∧ 1 ∈ s ∧ 2 ∉ s)))

theorem symmetric (s : Finset Nat) (a b : Nat) : certify s a b = certify s b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [certify,decide_eq_true_eq]; tauto

private theorem erase_insert {a b : Nat} (diff : a ≠ b) (s : Finset Nat) :
    (insert b s).erase a = insert b (s.erase a) := by
  ext i; simp only [Finset.mem_erase,Finset.mem_insert]; grind

private theorem bounds {a b : Nat} {s : Finset Nat} (ok : certify s a b = true) :
    a < 3 ∧ b < 3 := ⟨(of_decide_eq_true ok).2.1,(of_decide_eq_true ok).2.2.1⟩

theorem two_runs {s : Finset Nat} {a b : Nat} (ok : certify s a b = true) :
    ∃ t, run exampleStep s [a,b] = some t ∧ run exampleStep s [b,a] = some t := by
  obtain ⟨ne,ab,bb,ha,hb,alarm⟩ := of_decide_eq_true ok
  have as : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have bs : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases as with rfl|rfl|rfl <;> rcases bs with rfl|rfl|rfl <;>
    simp_all [run,exampleStep,Finset.erase_right_comm,erase_insert]

theorem check_exact (s : Finset Nat) (a b : Nat) (ha : a < 3) (hb : b < 3) :
    certify s a b = true ↔ a ≠ b ∧ (run exampleStep s [a,b]).isSome ∧ (run exampleStep s [b,a]).isSome := by
  constructor
  · intro ok; obtain ⟨t,l,r⟩ := two_runs ok
    exact ⟨(of_decide_eq_true ok).1,by simp [l],by simp [r]⟩
  · intro enabled
    have ax : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have bx : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ax with rfl|rfl|rfl <;> rcases bx with rfl|rfl|rfl <;>
      by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s <;> by_cases h2 : 2 ∈ s <;>
      simp_all [certify,run,exampleStep]

theorem local_licence : LocalLicence certify exampleStep id safe where
  toObservation := admitted.toObservation
  swap := by
    intro s _ a b ok; obtain ⟨t,l,r⟩ := two_runs ok
    exact ⟨t,t,l,r,rfl⟩

/-- Each admitted pair has ordinary labelled Transform executions, with
knowledge explicitly transported (not compared by its insertion order). -/
theorem actual_pair {s : Finset Nat} {k : EquationStore Tree}
    (known : ground.Models (a := ()) (b := ()) () k) {a b : Nat} (ok : certify s a b = true) :
    ∃ t, Issued (source s k) [a,b] (source t (k++delta a++delta b)) ∧
      Issued (source s k) [b,a] (source t (k++delta b++delta a)) ∧
      (k++delta a++delta b).Perm (k++delta b++delta a) := by
  obtain ⟨ha,hb⟩ := bounds ok
  obtain ⟨t,left,right⟩ := two_runs ok
  refine ⟨t,(run_exact [a,b] s k (by simp [ha,hb]) known _).mpr ⟨t,left,by simp [List.append_assoc]⟩,
    (run_exact [b,a] s k (by simp [ha,hb]) known _).mpr ⟨t,right,by simp [List.append_assoc]⟩,?_⟩
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := delta a) (l₂ := delta b)).append_left k

def checks := atPrefix exampleStep certify start

theorem different_prefixes :
    checks [] 0 2 = true ∧ checks [1] 0 2 = false ∧
    checks [0] 1 2 = false ∧ checks [] 0 1 = true := by decide_cbv

theorem all_successes_one_class :
    let a := [0,2,1]; let b := [1,2,0]; let c := [2,0,1]; let d := [2,1,0]
    Reach checks a c ∧ Reach checks b c ∧ Reach checks d c ∧ ¬Reach checks [0,1,2] c := by
  intro a b c d
  have rootA : Edge checks [] a c := .here [] 0 2 [1] (by decide_cbv)
  have rootB : Edge checks [] b d := .here [] 1 2 [0] (by decide_cbv)
  have last : Edge checks [] d c := .next [] 2 (.here [2] 1 0 [] (by decide_cbv))
  refine ⟨.single rootA,(Relation.ReflTransGen.single rootB).tail last,.single last,?_⟩
  intro bad
  have contradiction_ := class_preserves local_licence (s := start) (by simp [start,safe,Finset.subset_iff]) bad
  have l : run exampleStep start [0,1,2] = none := by decide_cbv
  have r : run exampleStep start c = some {2} := by decide_cbv
  rw [l,r] at contradiction_; contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveTraceFiringExplorer
