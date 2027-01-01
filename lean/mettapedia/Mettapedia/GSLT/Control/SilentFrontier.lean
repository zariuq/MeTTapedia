module

public import Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-!
# Retaining one bit for a silent recurrent branch

An enumerator may stop expanding a node on a cycle when nothing
reachable from that node can report an answer. Removing the work
preserves the ordered list, including multiplicity. One bit of state
recovers whether the original frontier was empty. Losing that bit
can turn an unfinished exhaustive query into an apparent negative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.SilentFrontier

open _root_.Relation FairOccurrenceEnumeration AuthoredEvaluation

variable {X A : Type*}
variable (next : X → List X) (report : X → Option A) (cut : X → Bool)

def step (x y : X) := y ∈ next x

def Silent := ∀ x, cut x → ∀ y, ReflTransGen (step next) x y → report y = none

def Recurrent := ∀ x, cut x → TransGen (step next) x x

def pruned (x : X) := if cut x then [] else next x

/-- Only one bit is passed to the next round. -/
def openBranch : Nat → List X → Bool
  | 0, _ => false
  | k+1, xs => xs.any cut || openBranch k (xs.flatMap (pruned next cut))

def completion (xs : List X) (k : Nat) :=
  if openBranch next cut k xs then Status.pending else status (pruned next cut) xs k

theorem layer_append (k : Nat) (xs ys : List X) :
    layer next k (xs ++ ys) = layer next k xs ++ layer next k ys := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [layer,ih,List.flatMap_append]

theorem silent_batch (quiet : Silent next report cut) {x : X} (hx : cut x) (k : Nat) :
    batch next report (next x) k = [] := by
  have none_here : ∀ y ∈ layer next k (next x), report y = none := by
    intro y hy
    refine quiet x hx y ?_
    have path := (mem_layer_iff (step := step next) next (fun _ _ => Iff.rfl) _ k y).mp hy
    clear hy
    induction path with
    | root e => exact .single e
    | advance _ e ih => exact .tail ih e
  exact List.filterMap_eq_nil_iff.mpr none_here

theorem batches (quiet : Silent next report cut) (k : Nat) (xs : List X) :
    batch (pruned next cut) report xs k = batch next report xs k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    unfold batch at *
    rw [← AnswerDemand.layer_shift,← AnswerDemand.layer_shift,ih]
    induction xs with
    | nil => rfl
    | cons x xs more =>
      rw [List.flatMap_cons,List.flatMap_cons,layer_append,layer_append,
          List.filterMap_append,List.filterMap_append,more]
      by_cases test : cut x
      · have empty := empty_stays_empty (next := next) (roots := []) (n := 0) rfl k
        rw [Nat.zero_add] at empty
        have muted := silent_batch next report cut quiet test k
        unfold batch at muted
        simp [pruned,test,empty,muted]
      · simp [pruned,test]

theorem cycle_keeps_live {x : X} (cycle : TransGen (step next) x x)
    (xs : List X) (inside : x ∈ xs) (n : Nat) : layer next n xs ≠ [] := by
  have keep : ∃ y ∈ layer next n xs, ReflTransGen (step next) y x := by
    induction n with
    | zero => exact ⟨x,inside,.refl⟩
    | succ n ih =>
      obtain ⟨y,mem,path⟩ := ih
      have more : ∃ z, step next y z ∧ ReflTransGen (step next) z x := by
        rcases path.cases_head with rfl | h
        · exact TransGen.head'_iff.mp cycle
        · exact h
      obtain ⟨z,e,tail⟩ := more
      exact ⟨z,List.mem_flatMap.mpr ⟨y,mem,e⟩,tail⟩
  obtain ⟨y,mem,_⟩ := keep
  exact List.ne_nil_of_mem mem

theorem completion_exact (loops : Recurrent next cut) (k : Nat) (xs : List X) :
    completion next cut xs k = status next xs k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    by_cases removed : xs.any cut
    · obtain ⟨x,mem,c⟩ := List.any_eq_true.mp removed
      have live := cycle_keeps_live next (loops x c) xs mem (k+1)
      simp [completion,openBranch,removed,status,List.isEmpty_iff,live]
    · have eq : xs.flatMap (pruned next cut) = xs.flatMap next := by
        apply List.flatMap_congr
        intro x mem
        exact ite_eq_right fun c => removed (List.any_eq_true.mpr ⟨x,mem,c⟩)
      simpa [completion,openBranch,removed,status,← AnswerDemand.layer_shift,eq]
        using ih (xs.flatMap next)

theorem demand_exact (quiet : Silent next report cut) (loops : Recurrent next cut)
    (k : Nat) (xs : List X) (q : AnswerDemand) :
    q.observe (prefixAnswers (pruned next cut) report xs k) (completion next cut xs k) =
      AnswerDemand.run next report k xs q := by
  have same : batch (pruned next cut) report xs = batch next report xs :=
    funext fun n => batches next report cut quiet n xs
  rw [AnswerDemand.run_exact,completion_exact next cut loops]
  simp only [prefixAnswers,same]

/-- A silent cycle and an empty agenda have the same residual work.
Their exhaustive observations require different answers. -/
theorem one_bit_needed (more : Nat) :
    let full := fun x : Bool => [x]
    let emit := fun _ : Bool => (none : Option Bool)
    let stop := fun x : Bool => x
    layer (pruned full stop) (more+1) [true] = layer full (more+1) [] ∧
    (AnswerDemand.run full emit (more+1) [true] .all).status = .pending ∧
    (AnswerDemand.run full emit (more+1) [] .all).status = .exhausted := by
  intro full emit stop
  have live := cycle_keeps_live full (x := true) (.single (by simp [step,full])) [true]
    (by simp) (more+1)
  have empty (r : Bool → List Bool) (n : Nat) : layer r n [] = [] := by
    simpa using empty_stays_empty (next := r) (roots := []) (n := 0) rfl n
  constructor
  · rw [← AnswerDemand.layer_shift,empty full]
    simpa [pruned,full,stop] using empty (pruned full stop) more
  · simp [AnswerDemand.run_exact,AnswerDemand.observe,AnswerDemand.finish,status,
      List.isEmpty_iff,live,empty]

end Mettapedia.GSLT.Control.SilentFrontier
