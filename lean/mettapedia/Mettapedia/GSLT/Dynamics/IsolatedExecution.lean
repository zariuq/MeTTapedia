module

public import Mettapedia.GSLT.Dynamics.BranchLeaves
public import Mettapedia.GSLT.Core.InferenceControl

/-!
# Interruptible execution of the finite isolated-world handler

One expansion inspects one program constructor. Each unfinished branch
has its own state, choice address, and reverse list of deferred intents.
The scheduler can change after any expansion. We compare to the direct
denotation, not to an evaluation of the same scheduler with more fuel.

Intents are records, not performed external effects. Costs count expanded
constructors after elaboration; they exclude the cost of a read callback,
the sizes of payloads and physical storage operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.IsolatedExecution

open Mettapedia.GSLT.Core BranchingTemporal
open ContextualEffectHandlers

variable {S A I M : Type}

structure Job (S A I : Type) where
  program : Program S A I
  state : S
  branch : BranchTrace
  pending : List I

def start (p : Program S A I) (s : S) (b : BranchTrace) : Job S A I :=
  ⟨p,s,b,[]⟩

def emit : Job S A I → Option (WorldResult S A I)
  | ⟨.pure a,s,b,acc⟩ => some ⟨b,a,s,acc.reverse⟩
  | _ => none

def expand : Job S A I → List (Job S A I)
  | ⟨.pure _,_,_,_⟩ => []
  | ⟨.choose l r,s,b,acc⟩ => [⟨l,s,false :: b,acc⟩,⟨r,s,true :: b,acc⟩]
  | ⟨.read k,s,b,acc⟩ => [⟨k s,s,b,acc⟩]
  | ⟨.write s p,_,b,acc⟩ => [⟨p,s,b,acc⟩]
  | ⟨.intent i p,s,b,acc⟩ => [⟨p,s,b,i :: acc⟩]

def machine : BranchingSystem (Job S A I) (WorldResult S A I) :=
  ⟨emit,expand⟩

def rest (j : Job S A I) : List (WorldResult S A I) :=
  (runWorldsAt j.program j.state j.branch).map
    fun w => { w with intents := j.pending.reverse ++ w.intents }

theorem fresh (p : Program S A I) (s : S) (b : BranchTrace) :
    rest (start p s b) = runWorldsAt p s b := by
  simp [rest,start]

theorem decompose (j : Job S A I) :
    rest j = ((eventFor j (machine.emit j)).map (·.value)) ++ (machine.successors j).flatMap rest := by
  obtain ⟨p,s,b,acc⟩ := j
  cases p <;> simp [rest,runWorldsAt,machine,emit,eventFor,expand,List.map_map,Function.comp_def]

/-- Work remaining, indexed by state because a read may choose
    subprograms of different sizes. -/
def cost : Program S A I → S → ℕ
  | .pure _, _ => 1
  | .choose l r, s => 1 + (cost l s + cost r s)
  | .read k,s => 1 + cost (k s) s
  | .write s p,_ => 1 + cost p s
  | .intent _ p,s => 1 + cost p s

def remaining (j : Job S A I) := cost j.program j.state

def descent : DescentCertificate (machine (S := S) (A := A) (I := I)) where
  rank := remaining
  unfold j := by
    obtain ⟨p,s,b,acc⟩ := j
    cases p <;> simp [remaining,cost,foldRanks,machine,expand]

theorem bag_rest (js : List (Job S A I)) :
    foldValues (fun j => (rest j : Multiset (WorldResult S A I))) js = ↑(js.flatMap rest) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [foldValues,ih,List.flatMap_cons,Multiset.coe_add]

def interpretation : AdditiveDenotation (machine (S := S) (A := A) (I := I)) where
  value j := ↑(rest j)
  unfold j := by
    rw [bag_rest,decompose j]
    cases machine.emit j <;> simp [eventFor,optionBag]

abbrev Control (S A I M : Type) :=
  InferenceControl.Controller (Job S A I) (WorldResult S A I) M

abbrev Saved (S A I M : Type) :=
  InferenceControl.Snapshot (Job S A I) (WorldResult S A I) M

def published (s : Saved S A I M) : List (WorldResult S A I) :=
  s.search.events.map (·.value)

def pending (s : Saved S A I M) : List (WorldResult S A I) :=
  s.search.frontier.flatMap rest

def advance (c : Control S A I M) (fuel : ℕ) (s : Saved S A I M) :=
  InferenceControl.Snapshot.run machine c fuel s

def run (c : Control S A I M) (p : Program S A I) (s : S) (b : BranchTrace) (fuel : ℕ) :=
  advance c fuel (InferenceControl.Snapshot.initial c [start p s b])

variable (c : Control S A I M) (p : Program S A I) (s : S) (b : BranchTrace)

theorem split (x : Saved S A I M) (m n : ℕ) :
    advance c (m+n) x = advance c n (advance c m x) :=
  InferenceControl.Snapshot.run_add ..

theorem resume (m n : ℕ) :
    advance c n (run c p s b m) = run c p s b (m+n) := (split ..).symm

theorem cost_remaining (n : ℕ) :
    foldRanks remaining (run c p s b n).search.frontier = cost p s - n := by
  have eq := InferenceControl.Snapshot.foldRanks_run machine c descent n
    (InferenceControl.Snapshot.initial c [start p s b])
  simp only [InferenceControl.Snapshot.initial, BranchingTemporal.initial,foldRanks,Nat.add_zero] at eq
  exact eq

theorem closed_iff (n : ℕ) :
    (run c p s b n).search.frontier = [] ↔ cost p s ≤ n := by
  rw [← descent.foldRanks_eq_zero_iff]
  change foldRanks remaining _ = 0 ↔ _
  rw [cost_remaining,Nat.sub_eq_zero_iff_le]

theorem extends_history (x : Saved S A I M) (n : ℕ) :
    published x <+: published (advance c n x) :=
  (InferenceControl.Snapshot.events_prefix_run machine c n x).map _

/-- Changing the scheduling policy during a run preserves this
    accounting equation. No fairness assumption on infinite runs. -/
theorem conservation (x : Saved S A I M) (n : ℕ) :
    (published (advance c n x) ++ pending (advance c n x)).Perm (published x ++ pending x) := by
  apply Multiset.coe_eq_coe.mp
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  have eq := InferenceControl.Snapshot.account_run machine c interpretation n x
  simp only [account,interpretation,bag_rest] at eq
  exact eq

theorem frontier_exact (n : ℕ) :
    (published (run c p s b n) ++ pending (run c p s b n)).Perm (runWorldsAt p s b) := by
  have eq := conservation c (InferenceControl.Snapshot.initial c [start p s b]) n
  exact eq.trans (by simp [published,pending,InferenceControl.Snapshot.initial,
    BranchingTemporal.initial,fresh])

theorem finished {n : ℕ} (done : cost p s ≤ n) :
    (published (run c p s b n)).Perm (runWorldsAt p s b) := by
  have eq := frontier_exact c p s b n
  simpa only [pending,(closed_iff ..).mpr done,List.flatMap_nil,List.append_nil] using eq

def delivered (x : Saved S A I M) (fuel : ℕ) :=
  (published (advance c fuel x)).drop (published x).length

theorem append_delivery (x : Saved S A I M) (n : ℕ) :
    published x ++ delivered c x n = published (advance c n x) :=
  List.prefix_iff_eq_append.mp (extends_history c x n)

theorem delivery_chunks (x : Saved S A I M) (n k : ℕ) :
    delivered c x (n+k) = delivered c x n ++ delivered c (advance c n x) k := by
  apply List.append_cancel_left (as := published x)
  rw [append_delivery,← List.append_assoc,append_delivery,append_delivery,split]

theorem accounted (n k : ℕ) :
    (published (run c p s b n) ++ delivered c (run c p s b n) k ++
      pending (run c p s b (n+k))).Perm (runWorldsAt p s b) := by
  rw [append_delivery, resume]
  exact frontier_exact ..

/-- With one initial root no successful address is delivered twice,
    even if two occurrences have identical answers and intents. -/
theorem addresses (n k : ℕ) :
    ((published (run c p s b n) ++ delivered c (run c p s b n) k ++
      pending (run c p s b (n+k))).map (·.branch)).Nodup :=
  (BranchLeaves.execution p s b).unique.perm ((accounted c p s b n k).symm.map _)

theorem sound (n : ℕ) {w : WorldResult S A I} (publishedAt : w ∈ published (run c p s b n)) :
    w ∈ runWorldsAt p s b :=
  ((frontier_exact ..).mem_iff).mp (List.mem_append_left _ publishedAt)

/-- Depth-first order is used only for the ordered interface. -/
def dfs : Control S A I Unit := InferenceControl.Controller.fixed Scheduler.depthFirst

def fifo : Control S A I Unit := InferenceControl.Controller.fixed Scheduler.breadthFirst

theorem ordered_tick (x : Saved S A I Unit) :
    let y := InferenceControl.Snapshot.tick machine dfs x
    published y ++ pending y = published x ++ pending x := by
  obtain ⟨⟨events,frontier⟩,mem⟩ := x
  cases frontier with
  | nil => rfl
  | cons j jobs =>
    change ((events ++ eventFor j (machine.emit j)).map (·.value) ++
      (machine.successors j ++ jobs).flatMap rest) =
        events.map (·.value) ++ (j :: jobs).flatMap rest
    rw [List.map_append, List.flatMap_append,List.flatMap_cons,decompose j]
    simp only [List.append_assoc]

theorem ordered (n : ℕ) :
    published (run dfs p s b n) ++ pending (run dfs p s b n) = runWorldsAt p s b := by
  induction n with
  | zero =>
    change [] ++ [start p s b].flatMap rest = _
    simp [fresh]
  | succ n ih => exact (ordered_tick (run dfs p s b n)).trans ih

theorem ordered_prefix (n : ℕ) :
    published (run dfs p s b n) <+: runWorldsAt p s b := ⟨_,ordered p s b n⟩

theorem ordered_finished {n : ℕ} (done : cost p s ≤ n) :
    published (run dfs p s b n) = runWorldsAt p s b := by
  simpa only [pending,(closed_iff ..).mpr done,List.flatMap_nil,List.append_nil] using ordered p s b n

theorem nonempty (p : Program S A I) (s : S) (b : BranchTrace) :
    runWorldsAt p s b ≠ [] := by
  induction p generalizing s b with
  | pure => exact List.cons_ne_nil _ _
  | choose p q ip _ =>
    rw [runWorldsAt]
    intro eq
    exact ip _ _ (List.append_eq_nil_iff.mp eq).1
  | read _ ih => exact ih s s b
  | write _ _ ih => exact ih _ _
  | intent _ _ ih =>
    rw [ne_eq,runWorldsAt,List.map_eq_nil_iff]
    exact ih s b

namespace Controls

/-- Only the left branch writes. The right branch reads the original
    state. Each branch has its own pending intent. -/
def specimen : Program Bool Bool ℕ :=
  .choose (.write true (.intent 10 (.read .pure))) (.intent 20 (.read .pure))

def answers (control : Control Bool Bool ℕ Unit) (n : ℕ) :=
  (published (run control specimen false [] n)).map fun w => (w.answer, w.intents)

theorem scheduling :
    cost specimen false = 8 ∧
    answers dfs 4 = [] ∧ answers dfs 5 = [(true,[10])] ∧
    answers dfs 8 = [(true,[10]),(false,[20])] ∧
    answers fifo 8 = [(false,[20]),(true,[10])] := by decide

theorem repeated :
    (published (run dfs (.choose (.pure false) (.pure false) : Program Bool Bool ℕ)
      true [] 3)).map (fun w => (w.branch,w.answer)) = [([false],false),([true],false)] := by
  decide

end Controls

end Mettapedia.GSLT.Dynamics.IsolatedExecution
