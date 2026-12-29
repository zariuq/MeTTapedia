module

public import Mettapedia.Machines.RetiredChoices

/-!
# Observations at a call boundary

The observer has its own state. It can read the program world and choose
how to record a visit. A passive visit cannot add a program alternative,
including after a scoped commit. In contrast, a requested restart
addresses a particular saved entry. The entry is still distinguishable
from a younger one with the same argument list.

On an exception, skip a sibling whose answer was already delivered.
It becomes active again precisely on retry of one of its own choices.
All lists of frames and choices here have the most recent item first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.InstrumentedReturns

open ObservedChoices RetiredChoices ScopedCommit.Returns

variable {M F W R I : Type}

inductive Entry (M F : Type) where
  | program (s : Slot M)
  | observer (name : F)

def erase : List (Entry M F) → List (Slot M)
  | [] => []
  | .program s :: rest => s :: erase rest
  | .observer _ :: rest => erase rest

def nearest : List (Entry M F) → Option Choice
  | [] => none
  | .observer _ :: rest => nearest rest
  | .program s :: rest => match s.pending with
    | none => nearest rest
    | some c => some c

theorem nearest_live (xs : List (Entry M F)) : nearest xs = (visible (erase xs)).head? := by
  rw [← top_exact]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | observer => exact ih
    | program s => cases h : s.pending <;> simp only [erase, nearest, top, h, ih]

def deterministic (issued : Nat) (xs : List (Entry M F)) : Bool :=
  match nearest xs with
  | none => true
  | some c => decide (c.serial ≤ issued)

theorem entry_test (issued : Nat) (xs : List (Entry M F))
    (recent : (visible (erase xs)).Pairwise (fun a b => b.serial < a.serial)) :
    deterministic issued xs = true ↔ ∀ c ∈ visible (erase xs), c.serial ≤ issued := by
  unfold deterministic
  rw [nearest_live]
  generalize visible (erase xs) = ys at *
  cases ys with
  | nil => simp
  | cons c cs =>
    simp only [List.head?_cons, decide_eq_true_eq, List.forall_mem_cons]
    exact ⟨fun h => ⟨h, fun d hd =>
      Nat.le_trans (Nat.le_of_lt ((List.pairwise_cons.mp recent).1 d hd)) h⟩, And.left⟩

/-- A choice can end the search or transfer a changed world to the next choice. -/
def tryChoice (step : Choice → W → R ⊕ W) (c : Choice) (retry : W → R) (w : W) : R :=
  match step c w with
  | .inl r => r
  | .inr next => retry next

def run (step : Choice → W → R ⊕ W) (lastResort : W → R) (visit : F → W → I → I) :
    List (Entry M F) → W → I → R × I
  | [], w, i => (lastResort w, i)
  | .observer f :: more, w, i => run step lastResort visit more w (visit f w i)
  | .program s :: more, w, i => match s.pending with
    | none => run step lastResort visit more w i
    | some c => match step c w with
      | .inl r => (r,i)
      | .inr next => run step lastResort visit more next i

theorem passive (step : Choice → W → R ⊕ W) (lastResort : W → R)
    (visit : F → W → I → I) (xs : List (Entry M F)) (w : W) (i : I) :
    (run step lastResort visit xs w i).1 = replay (tryChoice step) lastResort (erase xs) w := by
  induction xs generalizing w i with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | observer f => exact ih w (visit f w i)
    | program s =>
      cases h : s.pending with
      | none => simp [run,erase,replay,h,ih]
      | some c =>
        cases e : step c w <;> simp [run,erase,replay,h,tryChoice,e,ih]

def cancel (gone : Nat → Bool) : Entry M F → Entry M F
  | .observer f => .observer f
  | .program s => .program (retire gone s)

theorem erase_commit (gone : Nat → Bool) (inner outer : List (Entry M F)) :
    erase (inner.map (cancel gone) ++ outer) = (erase inner).map (retire gone) ++ erase outer := by
  induction inner with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [cancel,erase,ih]

theorem observe_commit (gone : Nat → Bool) (inner outer : List (Entry M F))
    (step : Choice → W → R ⊕ W) (lastResort : W → R) (visit : F → W → I → I)
    (w : W) (i : I) :
    (run step lastResort visit (inner.map (cancel gone) ++ outer) w i).1 =
      ((visible (erase inner)).filter (fun c => !gone c.serial)).foldr (tryChoice step)
        (replay (tryChoice step) lastResort (erase outer)) w := by
  rw [passive,erase_commit,replay_after_commit]

theorem same_depth_new_choice :
    let a : Entry Nat Nat := .program ⟨5,some ⟨3,[1],false⟩⟩
    let b : Entry Nat Nat := .program ⟨5,some ⟨4,[1],false⟩⟩
    deterministic 3 [.observer 7,a] = true ∧ deterministic 3 [.observer 7,b] = false := by
  decide

section Exceptions

variable [DecidableEq F]

def crossed (frames : List F) (pending : List (F × Nat)) : List F :=
  frames.filter fun f => !(pending.any fun r => decide (f = r.1))

theorem crossed_iff (frames : List F) (pending : List (F × Nat)) (f : F) :
    f ∈ crossed frames pending ↔ f ∈ frames ∧ ∀ k, (f,k) ∉ pending := by
  simp [crossed, List.any_eq_false, Prod.forall]
  exact fun _ => ⟨fun h k hk => h _ k hk rfl, fun h a b hab eq => h b (eq.symm ▸ hab)⟩

theorem reenter_iff (frames : List F) (pending : List (F × Nat))
    (recent : Recent pending) (k : Nat) (f : F) :
    f ∈ crossed frames (retry k pending) ↔
      f ∈ frames ∧ ∀ t, (f,t) ∈ pending → k ≤ t := by
  rw [crossed_iff,retry_filter k pending recent]
  simp [not_and]

theorem cleanup_order (inner outer : List F) (pending : List (F × Nat)) :
    crossed (inner ++ outer) pending = crossed inner pending ++ crossed outer pending := by
  simp [crossed]

/-- Search only the active frames. The suffix holds the chosen caller
and the frames below it. A sibling left for later is not a target. -/
def restart (wanted : F) (frames : List F) (pending : List (F × Nat)) : List F :=
  (crossed frames pending).dropWhile (fun x => decide (x ≠ wanted))

theorem restart_parent (wanted : F) (inner outer : List F) (pending : List (F × Nat))
    (earlier : wanted ∉ inner) (live : ∀ t, (wanted,t) ∉ pending) :
    restart wanted (inner ++ wanted :: outer) pending = wanted :: crossed outer pending := by
  have reached : wanted ∈ crossed [wanted] pending :=
    (crossed_iff _ _ _).mpr ⟨by simp,live⟩
  have active : (pending.any fun r => decide (wanted = r.1)) = false := by
    simpa [crossed] using reached
  induction inner with
  | nil => simp [restart,crossed,active]
  | cons f fs ih =>
    have ne : wanted ≠ f := fun eq => earlier (List.mem_cons.mpr (.inl eq))
    have absent : wanted ∉ fs := fun h => earlier (List.mem_cons_of_mem _ h)
    unfold restart crossed at ih ⊢
    cases h : pending.any (fun r => decide (f = r.1)) <;>
      simpa [h,List.dropWhile,Ne.symm ne] using ih absent

theorem sibling_and_parent :
    crossed [1,2,3] [(2,9)] = [1,3] ∧
    crossed [1,2,3] (retry 8 [(2,9)]) = [1,2,3] ∧
    restart 3 [1,2,3] [(2,9)] = [3] ∧
    restart 2 [1,2,3] [(2,9)] = [] := by decide

end Exceptions

end Mettapedia.Machines.InstrumentedReturns
