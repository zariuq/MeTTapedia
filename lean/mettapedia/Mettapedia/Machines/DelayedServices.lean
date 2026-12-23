module

public import Mettapedia.Machines.AdaptiveSlice
public import Mettapedia.Machines.DelayedArguments

/-!
# Delayed arguments with demand-driven head services

The machine follows its ordinary application, binder and lookup
steps first. A service can expose an inert head as a closed definition,
declare it opaque or report that the required symbol is absent. Only
this last case enters the refusal state. Remaining arguments stay on
the stack, in their original environments.

The source semantics is ordinary weak-head substitution followed by
inspection of the explicit head spine. A service key must be independent
of a pending substitution at that head. This condition excludes using
a symbol name alone for a request that also depends on open arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed

variable {α Key : Type} [SizeOf α]

structure Service (L : Language α) (Key : Type) where
  key : α → Option Key
  stable : ∀ {e : α} (σ : List α), L.view e = .other → key (L.fill σ 0 e) = key e

inductive Reply (α : Type) where
  | absent
  | sealed
  | body (term : α)
  deriving DecidableEq

namespace Service

open ReadOnlyQuery

variable {L : Language α} (D : Service L Key)

def head (e : α) (xs : List α) : Option (Key × List α) :=
  match _h : L.view e with
  | .app f x => head f (x :: xs)
  | .other => (D.key e).map (·,xs)
  | _ => none
termination_by sizeOf e
decreasing_by exact L.app_size _h

theorem head_spine (e : α) (xs ys : List α) :
    D.head (L.spine e xs) ys = D.head e (xs ++ ys) := by
  induction xs generalizing e with
  | nil => rfl
  | cons a more ih =>
    change D.head (L.spine (L.apply e a) more) ys = _
    rw [ih,head,L.app_view]
    rfl

def sourceStep (store : Key → Reply α) : Option α → Option (Option α)
  | none => none
  | some e =>
    match L.next e with
    | some a => some (some a)
    | none =>
      match D.head e [] with
      | none => none
      | some (key,spine) =>
        match store key with
        | .absent => some none
        | .sealed => none
        | .body b => some (some (L.spine b spine))

abbrev source (store : Key → Reply α) : MachineCore α where
  State := Option α
  load := some
  step := D.sourceStep store

def probe (s : State α) : Option Key :=
  match s.focus with
  | .save e _ =>
    match L.view e with
    | .other => D.key e
    | _ => none

def reply (s : State α) : Reply α → Option (Option (State α))
  | .absent => some none
  | .sealed => none
  | .body b => some (some ⟨pack b,s.stack⟩)

def advance : Option (State α) → Program Key (Reply α) (Option (Option (State α)))
  | none => .pure none
  | some s =>
    match step L.view s with
    | some t => .pure (some (some t))
    | none =>
      match D.probe s with
      | none => .pure none
      | some key => .read key (fun value => .pure (reply s value))

abbrev machine : AdaptiveSlice.Machine α (Option (State α)) Key (Reply α) :=
  ⟨fun e => some (load e), D.advance⟩

theorem final_head (s : State α) (done : step L.view s = none) :
    D.head (L.readback s) [] = (D.probe s).map (·,L.values s.stack) := by
  rw [Language.readback,head_spine,List.append_nil]
  obtain ⟨⟨e,env⟩,stack⟩ := s
  rw [step] at done
  simp only [Language.read,probe]
  cases h : L.view e with
  | app | letE => rw [h] at done; contradiction
  | var i =>
    have miss : env[i]? = none := by
      rw [h] at done
      cases found : env[i]? <;> first | rfl | simp [found] at done
    have inert := L.miss (ρ := L.values env) h (by simp [Language.get_value,miss])
    rw [head,inert]
    rfl
  | lam => rw [head,L.abstraction _ h]; rfl
  | other => rw [head,L.inert _ h]; simp [D.stable _ h]

abbrev implementation (store : Key → Reply α) := D.machine.core store

noncomputable def rank : Option (State α) → Nat
  | none => 0
  | some s => sizeOf s.focus

variable (store : Key → Reply α)

theorem final_next {s : State α} (done : step L.view s = none) :
    L.next (L.readback s) = none := by
  have move := L.transition s
  rw [done] at move
  cases move with
  | final normal => exact normal

theorem service_step {s : State α} (done : step L.view s = none) :
    ((D.implementation store).step (some s)).map (Option.map L.readback) =
      (D.source store).step (some (L.readback s)) := by
  change (ReadOnlyQuery.run store (D.advance (some s))).answer.map (Option.map L.readback) =
    D.sourceStep store (some (L.readback s))
  rw [advance,done,sourceStep,final_next done,D.final_head _ done]
  cases observed : D.probe s with
  | none => rfl
  | some key =>
    cases replyAt : store key <;>
      simp [ReadOnlyQuery.run,replyAt,reply,Language.readback,pack,Language.read,Language.values,L.empty]

theorem refinement (s t : Option (State α)) (move : (D.implementation store).step s = some t) :
    (t.map L.readback = s.map L.readback ∧ rank t < rank s) ∨
    (D.source store).step (s.map L.readback) = some (t.map L.readback) := by
  cases s with
  | none => contradiction
  | some x =>
    cases plain : step L.view x with
    | none =>
      right
      rw [Option.map_some,← D.service_step store plain,move,Option.map_some]
    | some y =>
      have basic := L.transition x
      rw [plain] at basic
      change (ReadOnlyQuery.run store (D.advance (some x))).answer = some t at move
      rw [advance,plain] at move
      cases move
      cases basic with
      | silent smaller eq => exact .inl ⟨congrArg some eq.symm,smaller⟩
      | contracts red =>
        right
        change D.sourceStep store (some (L.readback x)) = some (some (L.readback y))
        rw [sourceStep,red]

theorem finality (s : Option (State α)) (stopped : (D.implementation store).step s = none) :
    (D.source store).step (s.map L.readback) = none := by
  cases s with
  | none => rfl
  | some x =>
    cases plain : step L.view x with
    | none => rw [Option.map_some,← D.service_step store plain,stopped]; rfl
    | some y =>
      change (ReadOnlyQuery.run store (D.advance (some x))).answer = none at stopped
      rw [advance,plain] at stopped
      contradiction

theorem simulate (s : Option (State α)) (n : Nat) :
    ∃ k, k ≤ (D.machine.observe store n s).answer.2 ∧
      (D.source store).runSlice k (s.map L.readback) =
        ((D.machine.observe store n s).answer.1.map L.readback,k) := by
  rw [D.machine.exact]
  apply MachineCore.runSlice_decode_stuttering (D.source store) (D.implementation store)
    (Option.map L.readback) _ n s
  intro a b step
  exact (D.refinement store a b step).imp_left And.left

theorem realize (s : Option (State α)) (n : Nat) :
    ∃ k, ((D.source store).runSlice n (s.map L.readback)).2 ≤ k ∧
      (D.machine.observe store k s).answer.2 = k ∧
      (D.machine.observe store k s).answer.1.map L.readback =
        ((D.source store).runSlice n (s.map L.readback)).1 := by
  simp only [D.machine.exact]
  exact MachineCore.runSlice_realizes_of_rank (D.source store) (D.implementation store)
    (Option.map L.readback) rank (D.refinement store) (D.finality store) n s

/-- A final source term can still have outstanding administrative
work. The descending focus bound pays for that work and one final
test, even at a missing symbol. -/
theorem finish (s : Option (State α))
    (done : (D.source store).step (s.map L.readback) = none) :
    ∃ k, k ≤ rank s + 1 ∧ ((D.implementation store).runSlice k s).2 < k ∧
      ((D.implementation store).runSlice k s).1.map L.readback = s.map L.readback := by
  generalize size : rank s = remaining
  induction remaining using Nat.strong_induction_on generalizing s with
  | ind remaining ih =>
    cases move : (D.implementation store).step s with
    | none => exact ⟨1,by omega,by rw [MachineCore.runSlice,move]; exact ⟨Nat.zero_lt_one,rfl⟩⟩
    | some t =>
      rcases D.refinement store s t move with ⟨same,less⟩ | sourceMove
      · obtain ⟨k,bound,stopped,result⟩ :=
          ih (rank t) (by omega) t (by rwa [same]) rfl
        refine ⟨k+1,by omega,?_⟩
        rw [MachineCore.runSlice,move]
        exact ⟨Nat.succ_lt_succ stopped,result.trans same⟩
      · rw [done] at sourceMove
        contradiction

/-- Exact agreement on all completed runs. The outcome `none`
represents a missing symbol. Exhaustion is a separate condition on
the debit, so this statement does not assume normalization. -/
theorem terminal_iff (s : Option (State α)) (a : Option α) :
    (∃ fuel, (D.machine.observe store fuel s).answer.2 < fuel ∧
      (D.machine.observe store fuel s).answer.1.map L.readback = a) ↔
    (∃ n, ((D.source store).runSlice n (s.map L.readback)).1 = a) ∧
      (D.source store).step a = none := by
  constructor
  · rintro ⟨n,finished,rfl⟩
    obtain ⟨k,_,endpoint⟩ := D.simulate store s n
    exact ⟨⟨k,congrArg Prod.fst endpoint⟩,D.finality store _ (D.machine.done _ finished)⟩
  · rintro ⟨⟨n,rfl⟩,terminal⟩
    obtain ⟨used,_,paid,reached⟩ := D.realize store s n
    obtain ⟨k,_,done,final⟩ := D.finish store _ (show (D.source store).step
        ((D.machine.observe store used s).answer.1.map L.readback) = none by rwa [reached])
    refine ⟨used+k,?_⟩
    rw [D.machine.resume k (first := store) (n := used) (run_agrees _ _)]
    simp only [D.machine.exact store k]
    exact ⟨by rw [paid]; exact Nat.add_lt_add_left done _,final.trans reached⟩

end Service

end Mettapedia.Machines.Delayed
