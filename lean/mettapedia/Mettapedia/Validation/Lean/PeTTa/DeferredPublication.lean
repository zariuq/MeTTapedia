module

public import Mettapedia.Validation.Lean.PeTTa.GraphObservations
public import Mettapedia.Validation.Lean.PeTTa.DeferredApplicability

/-!
# Publishing an ordered batch of saved PeTTa images

Replacing an intermediate computation can change the store seen by
the next operation. One plan with no such obligation executes a
prefix in the original order and publishes the remaining saved
references. It skips no write needed to run that prefix.

For each successful serial execution, a linear scan computes the
shortest such prefix for the graph observer. A repeated request
counts as a separate position. The result is conditional on successful
execution and on evidence about the current store and frame changes.
It supplies no license to bypass failure, interruption or a fuel test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.Deferred.Publication

open Mettapedia.Machines SparseOccupancy SupportWord
open Mettapedia.Machines.Delayed.BindingTrees.Abstraction (Frame)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (Invokes)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open GraphObservations (caller imageWrites)
open Abstraction (Slot)
open Admission (Receipt capture accepts)

structure Request where
  target : Slot
  source : Nat
  saved : Nat
  receipt : Receipt
  dirty : Word

def Request.reply (r : Request) := number r.saved
def Request.frame (r : Request) := Frame.empty.enter [key r.target]
def Request.hit (r : Request) := accepts r.receipt r.dirty r.frame

/-- Neither the source tree nor the old full frame is an input to the
guard. Both explain how the recorded observations were obtained. -/
def Ready (lane : Lane Key) (h : Heap) (r : Request) : Prop :=
  Read h.nodes r.target.id r.target.tree ∧
  ∃ x F keys, Read h.nodes r.source x ∧ Entry h.nodes r.source F r.saved ∧
    F.Represents keys ∧ r.receipt = capture lane x F ∧
    Changes lane F.place r.frame.place r.dirty

inductive Run (p : Program) : State → List Request → State → List Atom → Prop
  | nil (s : State) : Run p s [] s []
  | cons {s t u : State} {r : Request} {rs : List Request} {x : Atom} {xs : List Atom} :
    Invokes p s "kernel:image" [closeOp r.target.level r.target.id,number r.source] t [x] →
    Run p t rs u xs → Run p s (r :: rs) u (x :: xs)

variable {lane : Lane Key} {h j : Heap} {r : Request} {rs : List Request}
    {p : Program} {s t u : State} {xs ys : List Atom}

theorem Ready.more (ready : Ready lane h r) (nodes : List.IsPrefix h.nodes j.nodes) :
    Ready lane j r := by
  obtain ⟨target,x,F,ks,input,old,rep,stamp,dirty⟩ := ready
  exact ⟨target.more nodes,x,F,ks,input.more nodes,old.more nodes,rep,stamp,dirty⟩

/-- The actual successor store of each call supplies the next call's
memory invariant, including the case of cache hits. -/
theorem Run.audit (code : Closing.Code p) (memory : Memory p substitution s h)
    (ready : ∀ r ∈ rs, Ready lane h r) (steps : Run p s rs t xs) :
    ∃ j, Growth p substitution s h t j ∧ (rs.map Request.reply = xs ↔ rs.all Request.hit) := by
  induction steps generalizing h with
  | nil => exact ⟨_,.refl memory,by simp⟩
  | @cons s t u r rs x xs call _ ih =>
    obtain ⟨target,source,F,ks,input,old,rep,stamp,dirty⟩ := ready r (by simp)
    obtain ⟨j,move,first⟩ := Admission.invocation lane code memory target input old rep dirty call
    obtain ⟨l,rest,tail⟩ := ih move.memory
      (fun q mem => (ready q (List.mem_cons_of_mem _ mem)).more move.nodes)
    have one : r.reply = x ↔ r.hit = true := by
      rw [Request.hit,stamp,Request.reply,eq_comm]
      exact first.symm
    refine ⟨l,move.trans rest,?_⟩
    rw [List.map_cons,List.cons.injEq,one,tail,List.all_cons,Bool.and_eq_true]

theorem Run.splitAt (steps : Run p s rs t xs) (k : Nat) :
    ∃ u, Run p s (rs.take k) u (xs.take k) ∧ Run p u (rs.drop k) t (xs.drop k) := by
  induction k generalizing s rs xs with
  | zero => exact ⟨s,by simpa using Run.nil (p := p) s,by simpa using steps⟩
  | succ k ih =>
    cases steps with
    | nil => exact ⟨t,.nil _,.nil _⟩
    | cons first later =>
      obtain ⟨u,left,right⟩ := ih later
      exact ⟨u,.cons first left,right⟩

/-- After an ordinary prefix the unexecuted suffix may be replaced
precisely when every guard on that suffix accepts. -/
theorem publication (code : Closing.Code p) (memory : Memory p substitution s h)
    (ready : ∀ r ∈ rs, Ready lane h r) (steps : Run p s rs t xs)
    (prior : List Atom) :
    (caller h imageWrites).Equivalent (s,prior ++ rs.map Request.reply) (t,prior ++ xs)
      ↔ rs.all Request.hit := by
  obtain ⟨_,move,agree⟩ := steps.audit code memory ready
  rw [GraphObservations.growth memory move,List.append_cancel_left_eq,agree]

/-- Only the length of the necessary prefix crosses a recursive step. -/
def needed : List Request → Nat
  | [] => 0
  | r :: rs =>
    match needed rs with
    | 0 => if r.hit then 0 else 1
    | n+1 => n+2

theorem needed_iff (rs : List Request) (k : Nat) :
    needed rs ≤ k ↔ (rs.drop k).all Request.hit := by
  induction rs generalizing k with
  | nil => simp [needed]
  | cons r rs ih =>
    cases k with
    | zero =>
      have tail := ih 0
      simp only [List.drop_zero, Nat.le_zero] at tail
      rw [List.drop_zero,List.all_cons,Bool.and_eq_true,← tail,needed]
      cases needed rs <;> cases r.hit <;> simp
    | succ k =>
      rw [List.drop_succ_cons,← ih,needed]
      cases needed rs <;> cases r.hit <;> simp

theorem bounded (rs : List Request) : needed rs ≤ rs.length := by
  simp [needed_iff]

/-- A witness to the cut is obtained from the given execution. The
resulting state is the real intermediate state. No continuation of a
partially replayed prefix in a hypothetical store is required. -/
theorem shortest (code : Closing.Code p) (memory : Memory p substitution s h)
    (ready : ∀ r ∈ rs, Ready lane h r) (steps : Run p s rs t xs) (k : Nat) :
    ∃ u j, Run p s (rs.take k) u (xs.take k) ∧ Growth p substitution s h u j ∧
      ((caller h imageWrites).Equivalent
        (u,xs.take k ++ (rs.drop k).map Request.reply) (t,xs) ↔ needed rs ≤ k) := by
  obtain ⟨u,left,right⟩ := steps.splitAt k
  obtain ⟨j,grow,_⟩ := left.audit code memory
    (fun q mem => ready q (List.mem_of_mem_take mem))
  have rest := publication code grow.memory
    (fun q mem => (ready q (List.mem_of_mem_drop mem)).more grow.nodes) right (xs.take k)
  rw [List.take_append_drop] at rest
  refine ⟨u,j,left,grow,?_⟩
  rw [needed_iff,← rest]
  constructor
  · intro same
    have eq : xs.take k ++ (rs.drop k).map Request.reply = xs := same (.replies)
    obtain ⟨_,move,_⟩ := right.audit code grow.memory
      (fun q mem => (ready q (List.mem_of_mem_drop mem)).more grow.nodes)
    exact (GraphObservations.growth grow.memory move).mpr eq
  · exact (GraphObservations.weaken grow.pairs grow.nodes Set.Subset.rfl).equivalent

/-- A skipped reply remains usable at its *current* scope after the
executed prefix. This requires a template judgment, even on a hit. -/
theorem Ready.typed (ready : Ready lane h r) (memory : Memory p substitution s h)
    (move : Growth p substitution s h u j) (hit : r.hit)
    {x : Tree} {Γ : Scope.Context} {e : Mettapedia.Languages.Lean.Spec.Expr}
    (source : Read h.nodes r.source x)
    (scope : Abstraction.Template j Γ [r.target] x e) :
    Denotes j Γ 1 r.reply e := by
  obtain ⟨_,y,F,ks,input,old,rep,stamp,dirty⟩ := ready
  cases source.unique input memory.toStore
  rw [Request.hit,stamp] at hit
  exact Admission.typed lane (xs := [r.target]) move source old rep dirty hit scope

namespace Controls

open Admission.Controls (term old oneLane)

def atType (ty : Nat) : Request :=
  ⟨⟨2,8,ty⟩,9,10,capture oneLane term old,bit 0⟩

/-- An unchanged level and a colliding mask cannot hide a type change.
Only the trailing hits can be removed by this particular plan. -/
theorem suffix :
    needed [atType 11,atType 11] = 0 ∧
    needed [atType 12,atType 11] = 1 ∧
    needed [atType 11,atType 12] = 2 ∧
    ([atType 11,atType 11].map Request.reply) = [number 10,number 10] := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,rfl⟩

end Controls

end Mettapedia.Validation.Lean.PeTTa.Terms.Deferred.Publication
