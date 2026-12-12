module

public import Mettapedia.GSLT.Dynamics.EpochRollbackMarks

/-!
# Saved suffixes through the holder lifecycle

The executable depth check is justified by a trace invariant. A live mark still names its
original suffix, or it is dead and stays dead through all later transitions. In particular,
rolling back and rebuilding an equal-depth stack cannot revive an overwritten mark.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.RollbackMarks

open Mettapedia.Machines

variable {Address Owner Slot : Type} [DecidableEq Owner] [DecidableEq Slot]

def bottom {F : Type} (depth : Nat) (stack : List F) : List F := stack.drop (stack.length - depth)

theorem bottom_push {F : Type} (d : Nat) (f : F) (stack : List F) (bound : d ≤ stack.length) :
    bottom d (f :: stack) = bottom d stack := by
  have longer : (f :: stack).length - d = stack.length - d + 1 := by simp only [List.length_cons]; omega
  unfold bottom
  rw [longer]
  rfl

theorem bottom_bottom {F : Type} (d h : Nat) (stack : List F) (lower : d ≤ h) (bound : h ≤ stack.length) :
    bottom d (bottom h stack) = bottom d stack := by
  simp only [bottom, List.length_drop, List.drop_drop]
  congr 1
  omega

def changeLoans (guard : Guarded Address Owner Slot) (next : LoanFrames.State Address Owner) : Guarded Address Owner Slot :=
  { guard with loans := next }

def rotate (s : LoanFrames.State Address Owner) (next : Nat) : LoanFrames.State Address Owner :=
  { s with heap := s.heap.close next }

inductive Quiet : LoanFrames.State Address Owner → LoanFrames.State Address Owner → Prop where
  | suspend (s : LoanFrames.State Address Owner) (owner : Owner) : Quiet s (s.suspend owner)
  | resume (s : LoanFrames.State Address Owner) (owner : Owner) : s.heap.live owner → Quiet s (s.resume owner)
  | rotate (s : LoanFrames.State Address Owner) (epoch : Nat) : s.visible.Freeable epoch → Quiet s (rotate s epoch)
  | reap (s : LoanFrames.State Address Owner) (queue : List Nat) :
      (∀ epoch ∈ queue, s.visible.Freeable epoch) → Quiet s (s.reap queue)

omit [DecidableEq Owner] [DecidableEq Slot] in
theorem reap_unchanged (s : LoanFrames.State Address Owner) (epochs : List Nat) :
    (s.reap epochs).frames = s.frames ∧ (s.reap epochs).heap.live = s.heap.live ∧
    (s.reap epochs).heap.holds = s.heap.holds ∧ (s.reap epochs).heap.current = s.heap.current := by
  induction epochs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons epoch rest ih => exact ih (s.free epoch)

omit [DecidableEq Slot] in
theorem Quiet.retained {before after : LoanFrames.State Address Owner} (step : Quiet before after) :
    after.frames = before.frames ∧ after.heap.live = before.heap.live := by
  cases step with
  | suspend | resume | rotate => exact ⟨rfl, rfl⟩
  | reap queue _ => exact ⟨(reap_unchanged before queue).1, (reap_unchanged before queue).2.1⟩

omit [DecidableEq Slot] in
theorem Quiet.sound {before after : LoanFrames.State Address Owner} (step : Quiet before after)
    (ok : before.Sound) : after.Sound := by
  cases step with
  | suspend | resume => exact ⟨ok.base, ok.liveFrame, ok.roots, ok.references⟩
  | rotate epoch _ => exact ⟨Heap.close_wellFormed ok.base epoch, ok.liveFrame, ok.roots, ok.references⟩
  | reap queue allowed => exact (LoanFrames.State.reap_safe before queue ok allowed).1

inductive Step (limit : Nat) : Guarded Address Owner Slot → Guarded Address Owner Slot → Prop where
  | register {before after : Guarded Address Owner Slot} {owner : Owner} {slot : Slot} {handle : Mark Owner Slot} :
      before.loans.heap.live owner → register limit before owner slot = some (handle, after) → Step limit before after
  | borrow (before : Guarded Address Owner Slot) {lender owner : Owner} {frame : Frame Address} :
      before.loans.Loan lender owner frame → Step limit before (borrow before owner frame)
  | rollback {before after : Guarded Address Owner Slot} {owner : Owner} {handle : Mark Owner Slot} :
      rollback before owner handle = some after → Step limit before after
  | detach (before : Guarded Address Owner Slot) (owner : Owner) : Step limit before (detach before owner)
  | attach (before : Guarded Address Owner Slot) (owner : Owner) :
      ¬ before.loans.heap.live owner → Step limit before (attach before owner)
  | quiet (before : Guarded Address Owner Slot) {after : LoanFrames.State Address Owner} :
      Quiet before.loans after → Step limit before (changeLoans before after)

theorem Step.sound {limit : Nat} {before after : Guarded Address Owner Slot} (step : Step limit before after)
    (ok : Sound limit before) : Sound limit after := by
  cases step with
  | register live accepted => exact register_sound ok live accepted
  | borrow legal => exact borrow_sound ok legal
  | rollback accepted => exact rollback_sound ok accepted
  | detach owner => exact detach_sound ok owner
  | attach owner absent => exact attach_sound ok owner
  | quiet step =>
    obtain ⟨frames, live⟩ := step.retained
    refine ⟨step.sound ok.loans, ok.table, ?_⟩
    unfold survives changeLoans
    simp only [frames, live]
    exact ok.marks

theorem Step.keeps_dead {limit : Nat} {before after : Guarded Address Owner Slot} (step : Step limit before after)
    (ok : Sound limit before) {mark : Mark Owner Slot} (revoked : Dead before.table mark) : Dead after.table mark := by
  cases step with
  | register _ accepted => exact register_preserves_dead ok.table revoked (registered_data accepted).2.2.2.1
  | borrow => exact revoked
  | rollback accepted =>
    obtain ⟨_, _, _, _, rfl⟩ := (rollback_iff ..).mp accepted
    exact prune_preserves_dead revoked _
  | detach | attach => exact prune_preserves_dead revoked _
  | quiet => exact revoked

omit [DecidableEq Owner] [DecidableEq Slot] in
private theorem mark_fits {s : Guarded Address Owner Slot} {limit : Nat} (ok : Sound limit s)
    {mark : Mark Owner Slot} {depth : Nat} (alive : lookup s.table mark = some depth) :
    s.loans.heap.live mark.owner ∧ depth ≤ (s.loans.frames mark.owner).length :=
  ok.marks mark.key ⟨mark.stamp, some depth⟩ depth ((lookup_iff ..).mp alive).2 rfl

/-- Each possible update either keeps a mark and *its actual suffix* or irrevocably kills it. -/
theorem Step.retains_or_revokes {limit : Nat} {before after : Guarded Address Owner Slot} (step : Step limit before after)
    (ok : Sound limit before) {mark : Mark Owner Slot} {depth : Nat} (old : lookup before.table mark = some depth) :
    (lookup after.table mark = some depth ∧ bottom depth (after.loans.frames mark.owner) = bottom depth (before.loans.frames mark.owner)) ∨
      Dead after.table mark := by
  cases step with
  | @register after owner slot handle live accepted =>
    obtain ⟨_, _, loans, stored, _⟩ := registered_data accepted
    by_cases replaced : mark.key = (owner, slot)
    · have ⟨positive, present⟩ := (lookup_iff ..).mp old
      have atKey : before.table.slots (owner, slot) = some ⟨mark.stamp, some depth⟩ := replaced ▸ present
      have current : RetainedGeneration.Current before.table (owner, slot) mark.stamp := ⟨positive, _, atKey, rfl⟩
      have next : RetainedGeneration.replace limit before.table (owner, slot) (some (before.loans.frames owner).length) =
          some after.table := by simpa only [RetainedGeneration.register, atKey] using stored
      obtain ⟨new, entry, strictly⟩ := RetainedGeneration.replacement_invalidates limit _ _ ok.table _ _ _ current next
      exact .inr ⟨new, replaced.symm ▸ entry, .inl strictly⟩
    · refine .inl ⟨?_, by rw [loans]⟩
      have same := register_other limit _ _ (owner, slot) mark.key _ replaced stored
      unfold lookup at old ⊢
      rw [same]
      exact old
  | @borrow lender owner frame legal =>
    refine .inl ⟨old, ?_⟩
    by_cases same : mark.owner = owner
    · have fits := (mark_fits ok old).2
      rw [same] at fits ⊢
      simpa only [RollbackMarks.borrow, LoanFrames.State.pushLoan, Function.update_self] using
        bottom_push depth frame _ fits
    · simp [RollbackMarks.borrow, LoanFrames.State.pushLoan, Function.update_of_ne same]
  | @rollback after owner requested accepted =>
    obtain ⟨depth', _, saved, covered, rfl⟩ := (rollback_iff before after owner requested).mp accepted
    by_cases same : mark.owner = owner
    · by_cases retained : depth ≤ depth'
      · refine .inl ⟨?_, ?_⟩
        · change lookup (prune before.table (returnKeep owner depth')) mark = some depth
          rw [lookup_prune, old]
          simp [returnKeep, Mark.key, same, retained]
        · rw [same]
          simpa only [LoanFrames.State.restore, Function.update_self, bottom] using
            bottom_bottom depth depth' (before.loans.frames owner) retained covered
      · exact .inr (rollback_more_marks_dead accepted saved old same (Nat.lt_of_not_ge retained))
    · refine .inl ⟨?_, ?_⟩
      · change lookup (prune before.table (returnKeep owner depth')) mark = some depth
        rw [lookup_prune, old]
        simp [returnKeep, Mark.key, same]
      · simp [LoanFrames.State.restore, Function.update_of_ne same]
  | detach owner =>
    by_cases same : mark.owner = owner
    · rw [← same]
      exact .inr (detach_kills old)
    · refine .inl ⟨?_, ?_⟩
      · simp [RollbackMarks.detach, lookup_prune, old, Mark.key, same]
      · simp [RollbackMarks.detach, LoanFrames.State.detach, Function.update_of_ne same]
  | attach owner absent =>
    by_cases same : mark.owner = owner
    · exact (absent (same ▸ (mark_fits ok old).1)).elim
    · refine .inl ⟨?_, ?_⟩
      · simp [RollbackMarks.attach, lookup_prune, old, Mark.key, same]
      · simp [RollbackMarks.attach, Function.update_of_ne same]
  | quiet stepped =>
    exact .inl ⟨old, congrArg (fun frames : Owner → List (Frame Address) => bottom depth (frames mark.owner)) stepped.retained.1⟩

theorem retains_or_revokes {limit : Nat} {before after : Guarded Address Owner Slot}
    (steps : Relation.ReflTransGen (Step limit) before after) (ok : Sound limit before)
    {mark : Mark Owner Slot} {depth : Nat} (old : lookup before.table mark = some depth) :
    Sound limit after ∧
      ((lookup after.table mark = some depth ∧ bottom depth (after.loans.frames mark.owner) = bottom depth (before.loans.frames mark.owner)) ∨
      Dead after.table mark) := by
  induction steps with
  | refl => exact ⟨ok, .inl ⟨old, rfl⟩⟩
  | tail _ moved ih =>
    obtain ⟨safe, ⟨live, same⟩ | dead⟩ := ih
    · obtain ⟨retained, suffix⟩ | revoked := moved.retains_or_revokes safe live
      · exact ⟨moved.sound safe, .inl ⟨retained, suffix.trans same⟩⟩
      · exact ⟨moved.sound safe, .inr revoked⟩
    · exact ⟨moved.sound safe, .inr (moved.keeps_dead safe dead)⟩

theorem never_reappears {limit : Nat} {before after : Guarded Address Owner Slot}
    (steps : Relation.ReflTransGen (Step limit) before after) (ok : Sound limit before)
    {mark : Mark Owner Slot} (revoked : Dead before.table mark) : lookup after.table mark = none := by
  have maintained : Sound limit after ∧ Dead after.table mark := by
    induction steps with
    | refl => exact ⟨ok, revoked⟩
    | tail _ moved ih => exact ⟨moved.sound ih.1, moved.keeps_dead ih.1 ih.2⟩
  exact dead_refused maintained.2

/-- A completed rollback to a registered handle restores the stack it actually named at
registration, not merely some stack of the same length. -/
theorem restores_registered_stack {limit : Nat} {before issued reached result : Guarded Address Owner Slot}
    (ok : Sound limit before) {owner : Owner} (live : before.loans.heap.live owner) {slot : Slot} {handle : Mark Owner Slot}
    (fresh : register limit before owner slot = some (handle, issued))
    (stepped : Relation.ReflTransGen (Step limit) issued reached)
    (restored : rollback reached owner handle = some result) : result.loans.frames owner = before.loans.frames owner := by
  obtain ⟨sameOwner, _, started, _, marked⟩ := registered_data fresh
  obtain ⟨depth, _, usable, _, rfl⟩ := (rollback_iff ..).mp restored
  rcases (retains_or_revokes stepped (register_sound ok live fresh) marked).2 with ⟨read, suffix⟩ | killed
  · obtain rfl := Option.some.inj (usable.symm.trans read)
    rw [sameOwner, started] at suffix
    simpa only [LoanFrames.State.restore, Function.update_self, bottom, Nat.sub_self, List.drop_zero] using suffix
  · rw [dead_refused killed] at usable
    cases usable

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.RollbackMarks
