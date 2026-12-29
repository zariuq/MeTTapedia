module

public import Mettapedia.Machines.ConstraintPropagation.IdempotentFeedback

/-!
# Guarded choices and the first or last least key

An operation may return either of its arguments after a pure comparison.
For a total order on projected keys the tie rule determines which occurrence
is selected. The payload need not itself carry an order. In particular two
paths of equal length can carry different data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.GuardedSelectors

open Classical Mettapedia.Machines.ConstraintPropagation
open OrderedAnswers IdempotentFeedback

noncomputable section

variable {W A K P R : Type*}

def choose (keep : A → A → Prop) (a b : A) := if keep a b then a else b

theorem choose_idem (keep : A → A → Prop) (a : A) : choose keep a a = a := by
  simp [choose]

/-- No order laws are needed to erase exact feedback. In particular the
comparison can use either argument first and either orientation of a tie. -/
theorem stored_choice (keep : A → A → Prop) (w : W)
    (xs : Rows W (Input K P A)) (positions : List (K × P)) :
    resolve w (publish (change (choose keep)) (sources xs) positions) =
      positions.flatMap fun i => atPosition i.1 i.2
        ((resolve w xs).foldl (accept (choose keep)) (fun _ => none) i.1) :=
  publish_without_reads (choose_idem keep) w xs positions

section Order

variable [LinearOrder R]

def preferred (early : Bool) (key : A → R) (a b : A) : Prop :=
  if early then key a ≤ key b else key a < key b

/-- All ties must be on the chosen side of the winning occurrence. -/
def Winner (early : Bool) (key : A → R) (xs : List A) (a : A) : Prop :=
  ∃ before after, xs = before ++ a :: after ∧
    (∀ x ∈ before, preferred (!early) key a x) ∧
    (∀ x ∈ after, preferred early key a x)

theorem no_worse {early : Bool} {key : A → R} {a b : A}
    (h : preferred early key a b) : key a ≤ key b := by
  cases early
  · exact le_of_lt (by simpa [preferred] using h : key a < key b)
  · simpa [preferred] using h

theorem reverse_preference {early : Bool} {key : A → R} {a b : A}
    (h : ¬preferred early key a b) : preferred (!early) key b a := by
  cases early <;> simpa [preferred] using h

theorem trans_le {early : Bool} {key : A → R} {a b c : A}
    (h : preferred early key a b) (h' : key b ≤ key c) : preferred early key a c := by
  cases early
  · simp [preferred] at h ⊢
    exact lt_of_lt_of_le h h'
  · simp [preferred] at h ⊢
    exact le_trans h h'

theorem Winner.minimum {early : Bool} {key : A → R} {xs : List A} {a : A}
    (h : Winner early key xs a) : ∀ b ∈ xs, key a ≤ key b := by
  obtain ⟨left,right,rfl,hl,hr⟩ := h
  intro b hb
  rcases List.mem_append.mp hb with first | rest
  · exact no_worse (hl b first)
  · rcases List.mem_cons.mp rest with rfl | last
    · exact le_rfl
    · exact no_worse (hr b last)

theorem extend {early : Bool} {key : A → R} {xs : List A} {a : A}
    (h : Winner early key xs a) (b : A) :
    Winner early key (xs ++ [b]) (choose (preferred early key) a b) := by
  unfold choose
  split
  next keep =>
    obtain ⟨left,right,rfl,hl,hr⟩ := h
    refine ⟨left,right ++ [b],by simp,hl,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with first | last
    · exact hr x first
    · simpa [List.mem_singleton.mp last] using keep
  next replace =>
    refine ⟨xs,[],rfl,?_,by simp⟩
    intro x hx
    exact trans_le (reverse_preference replace) (h.minimum x hx)

/-- Both policies select an actual input occurrence with minimum key. -/
theorem winner (early : Bool) (key : A → R) (a : A) (xs : List A) :
    Winner early key (a :: xs) (xs.foldl (choose (preferred early key)) a) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | append_singleton xs x ih =>
    simpa [List.foldl_append] using extend ih x

/-- The guarded execution retains the actual winning payload, including
its tie policy, in each resolution. -/
theorem resolved_winner (early : Bool) (key : A → R) (a : A) (w : W) (xs : Rows W A) :
    ∃ b, resolve w (retain (choose (preferred early key)) a xs) = [b] ∧
      Winner early key (a :: resolve w xs) b := by
  rw [resolve_fold]
  exact ⟨_,rfl,winner early key a _⟩

end Order

theorem ties_are_observable :
    choose (preferred true List.length) [4] [2] = [4] ∧
    choose (preferred false List.length) [4] [2] = [2] := by
  simp [choose, preferred]

theorem absent_shorter_path :
    let rows : Rows Bool (List Nat) := [([2],{true})]
    let states := retain (choose (preferred false List.length)) [3,4] rows
    resolve false states = [[3,4]] ∧ resolve true states = [[2]] := by
  simp [resolve_fold, resolve_cons, choose, preferred]

end

end Mettapedia.Machines.ConstraintPropagation.GuardedSelectors
