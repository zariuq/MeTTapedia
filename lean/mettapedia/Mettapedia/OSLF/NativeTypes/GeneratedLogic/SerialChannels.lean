module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SerialMultisets
public import Mettapedia.OSLF.Syntax.BindingSignature

/-!
# A family of scoped channel races

A single permission enables all receivers. At one channel two senders
compete for one receiver. The winner's payload is substituted into the
receiver's binding body. The other sender remains. For every finite
family of channels the reachable final bags are exactly the independent
choices of winners, in any prescribed serial order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder.Channels

open Mettapedia.Logic.Relation
open StrategyNeed (results)
open Mettapedia.OSLF.Binding
open Multisets

variable {S : Signature}

/-- Payload and result may have different sorts. Every term is indexed
by the context in which it can occur. -/
inductive Row (Γ : Ctx S) (input output : S.Srt) where
  | permit
  | send (value : Term S Γ input)
  | receive (body : Term S (input :: Γ) output)
  | delivered (answer : Term S Γ output)

open Row

variable {Γ : Ctx S} {input output : S.Srt} {Key : Type*}

def exchange : Rules Key (Row Γ input output) :=
  fun _ shared _ taken made => permit ∈ shared ∧
    ∃ payload body, taken = {send payload} + {receive body} ∧
      made = {delivered (inst body payload)}

def pending (a b : Term S Γ input) (body : Term S (input :: Γ) output) :
    Multiset (Row Γ input output) :=
  ({send a} + {receive body}) + {send b}

def reply (a b : Term S Γ input) (body : Term S (input :: Γ) output) :
    Multiset (Row Γ input output) :=
  {delivered (inst body a)} + {send b}

variable (i : Key) (a b : Term S Γ input) (body : Term S (input :: Γ) output)

theorem swap : pending a b body = pending b a body := by
  unfold pending
  ac_rfl

theorem deliver : reacts exchange {permit} i (pending a b body) (reply a b body) :=
  ⟨_,_,{send b},⟨by simp,a,body,rfl,rfl⟩,rfl,rfl⟩

/-- A receiver consumes exactly one send occurrence, even for equal payloads. -/
theorem competing {t : Multiset (Row Γ input output)} :
    reacts exchange {permit} i (pending a b body) t ↔ t = reply a b body ∨ t = reply b a body := by
  constructor
  · rintro ⟨_,_,kept,⟨_,x,k,rfl,rfl⟩,split,rfl⟩
    have message : send x ∈ pending a b body := by rw [split]; simp
    have listener : receive k ∈ pending a b body := by rw [split]; simp
    simp [pending] at message listener
    subst k
    rcases message with rfl | rfl
    · have eq := add_left_cancel split
      subst kept
      exact .inl rfl
    · rw [swap] at split
      have eq := add_left_cancel split
      subst kept
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact deliver i a b body
    · rw [swap]
      exact deliver i b a body

theorem complete : IsNormal (reacts exchange {permit} i) (reply a b body) := by
  rintro t ⟨_,_,kept,⟨_,x,k,rfl,rfl⟩,split,_⟩
  have listener : receive k ∈ reply a b body := by rw [split]; simp
  simp [reply] at listener

theorem no_permission : IsNormal (reacts exchange 0 i) (pending a b body) := by
  rintro t ⟨_,_,_,⟨seen,_⟩,_⟩
  exact Multiset.notMem_zero _ seen

theorem local_outcomes {t : Multiset (Row Γ input output)} :
    t ∈ results (reacts exchange {permit} i) (pending a b body) ↔
      t = reply a b body ∨ t = reply b a body := by
  constructor
  · rintro ⟨path,halt⟩
    rcases path.cases_head with rfl | ⟨next,action,later⟩
    · exact False.elim (halt _ (deliver i a b body))
    rcases (competing i a b body).mp action with rfl | rfl
    · exact .inl ((complete i a b body).reflTransGen_eq later)
    · exact .inr ((complete i b a body).reflTransGen_eq later)
  · intro win
    refine ⟨.single ((competing i a b body).mpr win),?_⟩
    rcases win with rfl | rfl
    · exact complete i a b body
    · exact complete i b a body

variable [DecidableEq Key] [Fintype Key]
  (left right : Key → Term S Γ input) (handler : Key → Term S (input :: Γ) output)

def start : Store Key (Row Γ input output) :=
  assemble {permit} (fun j => pending (left j) (right j) (handler j))

/-- The permission is shared once. All channels retain the losing
message. The predicate is pointwise, so no relation between the local
choices is imposed. -/
theorem all_choices {keys : List Key} (covers : ∀ i, i ∈ keys) (t : Store Key (Row Γ input output)) :
    t ∈ results (priority (fires exchange) keys) (start left right handler) ↔
      slice none t = {permit} ∧ ∀ j,
        slice (some j) t = reply (left j) (right j) (handler j) ∨
        slice (some j) t = reply (right j) (left j) (handler j) := by
  rw [serial_final_iff exchange covers]
  simp only [start,shared_assemble,slice_assemble,local_outcomes]

/-- Every assignment of winners is realized by a serial run and an
unrestricted run. -/
theorem realize {keys : List Key} (covers : ∀ i, i ∈ keys) (choice : Key → Bool) :
    let last := assemble {permit} (fun j => if choice j then reply (left j) (right j) (handler j)
      else reply (right j) (left j) (handler j))
    last ∈ results (priority (fires exchange) keys) (start left right handler) ∧
    last ∈ results (anyKey (fires exchange)) (start left right handler) := by
  intro last
  rw [← Multisets.results_eq exchange covers,and_self,all_choices left right handler covers]
  refine ⟨shared_assemble ..,fun j => ?_⟩
  simp only [last,slice_assemble]
  split
  · exact .inl rfl
  · exact .inr rfl

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder.Channels
