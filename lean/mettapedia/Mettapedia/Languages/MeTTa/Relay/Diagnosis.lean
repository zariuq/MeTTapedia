module

public import Mettapedia.Languages.MeTTa.Relay.Adaptive

/-!
# Bounded identification under every resolution of a choice

A candidate world predicts a dependent answer or leaves the request
undefined. A certificate covers all choices but only the replies of
that world. Failure, an unavailable measurement and exceeding the
budget are not successful diagnoses. We compare this with the existing
bag of journal paths, including paths that return no verdict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Diagnosis

open Handler Journal

variable {Q A W : Type} {R : Q → Type}

abbrev World (R : Q → Type) := (q : Q) → Option (R q)

def predicted (w : World R) : Server R :=
  fun q => {match w q with | none => .waiting | some x => .ok x}

def cost : Tape R → ℕ
  | [] => 0
  | .left :: es | .right :: es => cost es
  | .saw _ _ :: es => cost es + 1

theorem cost_append (xs ys : Tape R) : cost (xs ++ ys) = cost xs + cost ys := by
  induction xs with
  | nil => simp [cost]
  | cons e xs ih => cases e <;> simp [cost, ih, Nat.add_assoc, Nat.add_comm 1]

variable (w : World R) (target : A)

/-- A tuple of reasons, one for each possible decision sequence in
this world, indexed by the actual client. -/
def Identifies : Program Q R A → ℕ → Type
  | .ret a, _ => PLift (a = target)
  | .fail, _ => Empty
  | .choose p q, n => Identifies p n × Identifies q n
  | .ask _ _, 0 => Empty
  | .ask q k, n+1 =>
      match w q with
      | none => Empty
      | some x => Identifies (k x) n

def Correct (p : Program Q R A) (limit : ℕ) : Prop :=
  ∀ row ∈ paths (predicted w) p, row.2 = some (.ok target) ∧ cost row.1 ≤ limit

theorem answered {q : Q} {x : R q} (k : R q → Program Q R A) (answer : w q = some x) :
    paths (predicted w) (.ask q k) =
      (paths (predicted w) (k x)).map (mark (.saw q (.ok x))) := by
  rw [paths]
  simp [predicted, answer]

theorem missing {q : Q} (k : R q → Program Q R A) (answer : w q = none) :
    paths (predicted w) (.ask q k) = {([.saw q .waiting],some .waiting)} := by
  rw [paths]
  simp [predicted,answer,mark]

theorem terminal (p : Program Q R A) : ∃ row, row ∈ paths (predicted w) p := by
  induction p with
  | ret | fail => simp [paths]
  | choose p q ip _ =>
    obtain ⟨r,h⟩ := ip
    exact ⟨mark .left r, by rw [paths]; exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨r,h,rfl⟩))⟩
  | ask q k ih =>
    cases h : w q with
    | none => simp [missing w k h]
    | some x =>
      obtain ⟨r, hr⟩ := ih x
      exact ⟨_, by rw [answered w k h]; exact Multiset.mem_map.mpr ⟨r,hr,rfl⟩⟩

/-- The budget counts questions, including repeated ones, not branch
choices. Missing predictions count as waiting, not an empty set of paths. -/
theorem identifies_iff (p : Program Q R A) (limit : ℕ) :
    Nonempty (Identifies w target p limit) ↔ Correct w target p limit := by
  induction p generalizing limit with
  | ret a => simp [Identifies, Correct, paths, cost]
  | fail => simp [Identifies, Correct, paths]
  | choose p q ip iq =>
    simp only [Identifies, nonempty_prod, ip, iq]
    simp only [Correct,paths, Multiset.mem_add,or_imp,forall_and,Multiset.forall_mem_map_iff]
    simp [mark,cost, and_and_and_comm]
  | ask q k ih =>
    cases h : w q with
    | none => cases limit <;> simp [Correct, missing w k h, Identifies, h]
    | some x =>
      cases limit with
      | zero =>
        obtain ⟨r, hr⟩ := terminal w (k x)
        simp only [Identifies, Correct, answered w k h, not_nonempty_empty, false_iff]
        intro ok
        have impossible := (ok _ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩)).2
        simp [mark,cost] at impossible
      | succ n =>
        simp only [Identifies, h, ih]
        simp only [Correct, answered w k h, Multiset.forall_mem_map_iff]
        simp [mark,cost]

section Saved

variable [DecidableEq Q] [∀ q, DecidableEq (R q)] {decode : Channel.Decoder W R}
  {p t : Program Q R A} {es : List (Adaptive.Event W R)}
  {xs : List (Adaptive.Choice R A)} {i : ℕ}

/-- Replay compatibility of the prefix with the investigated world
is *additional* to successful review by the receiving program. -/
theorem finish_iff (cut : Adaptive.review decode i p es = some (t,xs))
    (tail : Tape R) (out : Outcome A) :
    (es.map Adaptive.Event.erase ++ tail, out) ∈ paths (predicted w) p ↔
      (∀ e ∈ es.map Adaptive.Event.erase, supported (predicted w) e) ∧
        (tail,out) ∈ paths (predicted w) t := by
  rw [exact_replay, Adaptive.suffix decode cut, exact_replay]
  simp only [List.mem_append, or_imp, forall_and, and_left_comm]

theorem remaining {limit : ℕ} (plan : Identifies w target p limit)
    (cut : Adaptive.review decode i p es = some (t,xs))
    (fits : ∀ e ∈ es.map Adaptive.Event.erase, supported (predicted w) e) :
    cost (es.map Adaptive.Event.erase) ≤ limit ∧
      Nonempty (Identifies w target t (limit - cost (es.map Adaptive.Event.erase))) := by
  have every := (identifies_iff w target p limit).mp ⟨plan⟩
  have extend (tail out) (ok : (tail,out) ∈ paths (predicted w) t) :=
    every _ ((finish_iff w cut tail out).mpr ⟨fits,ok⟩)
  obtain ⟨⟨ys,out⟩, reached⟩ := terminal w t
  have used := (extend ys out reached).2
  simp only [cost_append] at used
  refine ⟨by omega, (identifies_iff ..).mpr ?_⟩
  rintro ⟨zs,ans⟩ ok
  obtain ⟨eq, bound⟩ := extend zs ans ok
  simp only [cost_append] at bound
  exact ⟨eq,by dsimp only; omega⟩

end Saved

namespace Controls

abbrev Station := Fin 4
abbrev Model := Fin 4
abbrev Reading := fun (_ : Station) => Bool

def bit (i : Model) (q : Station) : Bool :=
  if q = 0 then decide (2 ≤ i.val)
  else if q = 1 then decide (i = 1)
  else if q = 2 then decide (i = 3)
  else decide (i = 0)

def scenario (i : Model) : World Reading := fun q => some (bit i q)

theorem no_pair :
    ∀ a b : Station, ∃ i j : Model, i ≠ j ∧ bit i a = bit j a ∧ bit i b = bit j b := by
  decide

def investigate (other : Program Station Reading Model) : Program Station Reading Model :=
  .ask 0 fun high => if high then .ask 2 (fun r => .ret (if r then 3 else 2))
    else .choose (.ask 1 (fun r => .ret (if r then 1 else 0))) other

def complement : Program Station Reading Model :=
  .ask 3 (fun r => .ret (if r then 0 else 1))

theorem all_choices (i : Model) :
    Correct (scenario i) i (investigate complement) 2 := by
  apply (identifies_iff ..).mp
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    exact (by decide : ∀ j : Model, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨⟨⟨rfl⟩,⟨rfl⟩⟩⟩
  · exact ⟨⟨⟨rfl⟩,⟨rfl⟩⟩⟩
  · exact ⟨⟨rfl⟩⟩
  · exact ⟨⟨rfl⟩⟩

theorem shortcut :
    Correct (scenario 1) 1 (investigate (.ret 1)) 2 ∧
    ¬ Correct (scenario 0) 0 (investigate (.ret 1)) 2 := by
  rw [← identifies_iff, ← identifies_iff]
  refine ⟨⟨⟨⟨rfl⟩,⟨rfl⟩⟩⟩, ?_⟩
  rintro ⟨h⟩
  exact (by decide : (1 : Model) ≠ 0) h.2.down

theorem missing_instrument :
    ¬ Correct (fun q => if q = 3 then none else scenario 0 q) 0 (investigate complement) 2 := by
  rw [← identifies_iff]
  rintro ⟨h⟩
  exact Empty.elim h.2

end Controls

end Mettapedia.Languages.MeTTa.Relay.Diagnosis
