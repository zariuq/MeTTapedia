module

public import Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds

/-!
# Reasons for matching indices and for a returned number

An indexed call supplies f(l) and requires f(r). The observer of
admission sees a mismatch too. The observer of the result receives
the computed index plus a fixed offset, or an explicit refusal.
World replies can be varied independently unless retained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds.EqualOutputs

open Handler AllResults Key

abbrev Setting := ∀ q, Answer q

variable {w : Setting} {s : Finset Key} {n : Nat}

def Agrees (s : Finset Key) (w v : Setting) := ∀ i ∈ s, v i = w i

private theorem fixed_iff {A : Type} {p : Program Key Answer A} {a : A}
    (result : Setting → A)
    (read : ∀ v x, Verdict.ok x ∈ observe (fixed v) p ↔ x = result v) :
    Reason Set.univ w p a s ↔ ∀ v, Agrees s w v → result v = a := by
  constructor
  · intro yes v same
    exact (worlds.mp yes _).mp ⟨v, Set.mem_univ _, same, (read v _).mpr rfl⟩
  intro valid
  apply worlds.mpr
  intro x
  constructor
  · rintro ⟨v,_,same,hit⟩
    exact ((read v x).mp hit).trans (valid v same)
  intro h
  exact ⟨w, Set.mem_univ _, fun _ _ => rfl, (read w _).mpr
    (h.trans (valid w (fun _ _ => rfl)).symm)⟩

def Constant (w : Setting) := ∀ i j, w action i = w action j

theorem admissible : Reason Set.univ w test true s ↔
    ∀ v, Agrees s w v → v action (v left) = v action (v right) := by
  rw [fixed_iff (fun v => decide (v action (v left) = v action (v right))) observes]
  simp

/-- An unfixed argument can be changed to any value, even if the
other argument and the function have both been retained. -/
private theorem needsInputs (h : Reason Set.univ w test true s) (varies : ¬ Constant w) :
    left ∈ s ∧ right ∈ s := by
  have law := admissible.mp h
  constructor
  · by_contra miss
    have eq (x : Nat) : w action x = w action (w right) :=
      law (world (w action) x (w right)) (by
        intro q hq
        cases q <;> first | contradiction | rfl)
    exact varies fun x y => (eq x).trans (eq y).symm
  by_contra miss
  have eq (x : Nat) : w action (w left) = w action x :=
    law (world (w action) (w left) x) (by
      intro q hq
      cases q <;> first | contradiction | rfl)
  exact varies fun x y => (eq x).symm.trans (eq y)

theorem match_iff :
    Reason Set.univ w test true s ↔
      (action ∈ s ∧ Constant w) ∨
      (left ∈ s ∧ right ∈ s ∧
        (w left = w right ∨ (action ∈ s ∧ w action (w left) = w action (w right)))) := by
  constructor
  · intro yes
    have law := admissible.mp yes
    by_cases kept : action ∈ s
    · by_cases flat : Constant w
      · exact .inl ⟨kept,flat⟩
      obtain ⟨l,r⟩ := needsInputs yes flat
      exact .inr ⟨l,r,.inr ⟨kept,law w (fun _ _ => rfl)⟩⟩
    have agree : Agrees s w (world id (w left) (w right)) := by
      intro q hq
      cases q <;> first | contradiction | rfl
    have vary : ¬ Constant (world id (w left) (w right)) :=
      fun h => Nat.zero_ne_one (h 0 1)
    obtain ⟨l,r⟩ := needsInputs (yes.after_edit agree) vary
    exact .inr ⟨l,r,.inl (law _ agree)⟩
  intro valid
  apply admissible.mpr
  intro v agree
  rcases valid with ⟨f,flat⟩ | ⟨l,r,same | ⟨f,same⟩⟩
  · rw [agree _ f]
    exact flat _ _
  · rw [agree _ l, agree _ r, same]
  · rw [agree _ l, agree _ r, agree _ f, same]

def amount (offset : Nat) : Program Key Answer (Option Nat) :=
  .ask action fun f => .ask left fun x => .ask right fun y =>
    .ret (if f x = f y then some (f x + offset) else none)

def costAt (offset : Nat) (v : Setting) : Option Nat :=
  if v action (v left) = v action (v right) then some (v action (v left) + offset) else none

theorem reads_amount (offset : Nat) (v : Setting) (a : Option Nat) :
    Verdict.ok a ∈ observe (fixed v) (amount offset) ↔ a = costAt offset v := by
  simp only [amount, observe_fixed_ask]
  simp [costAt, observe]

theorem value_iff (offset : Nat) :
    Reason Set.univ w (amount offset) (some n) s ↔
      Reason Set.univ w test true s ∧ action ∈ s ∧ w action (w left) + offset = n := by
  rw [fixed_iff (costAt offset) (reads_amount offset)]
  constructor
  · intro valid
    have result (v) (same : Agrees s w v) :
        v action (v left) = v action (v right) ∧ v action (v left) + offset = n := by
      have h := valid v same
      unfold costAt at h
      split at h
      · exact ⟨by assumption, Option.some.inj h⟩
      contradiction
    refine ⟨admissible.mpr fun v h => (result v h).1,?_,(result w (fun _ _ => rfl)).2⟩
    by_contra absent
    have impossible := (result (world (fun _ => n+1) (w left) (w right)) (by
      intro q hq
      cases q <;> first | contradiction | rfl)).2
    change n+1+offset = n at impossible
    exact (Nat.not_succ_le_self n) ((Nat.le_add_right (n+1) offset).trans_eq impossible)
  rintro ⟨step,f,value⟩ v same
  have eq := admissible.mp step v same
  rw [costAt,ite_eq_left eq,same _ f]
  by_cases flat : Constant w
  · rw [flat (v left) (w left), value]
  rw [same _ (needsInputs step flat).1, value]

theorem refusal_iff (offset : Nat) :
    Reason Set.univ w (amount offset) none s ↔
      action ∈ s ∧ left ∈ s ∧ right ∈ s ∧ w action (w left) ≠ w action (w right) := by
  rw [fixed_iff (costAt offset) (reads_amount offset)]
  constructor
  · intro valid
    have wrong (v) (same : Agrees s w v) : v action (v left) ≠ v action (v right) := by
      intro eq
      have h := valid v same
      rw [costAt,ite_eq_left eq] at h
      contradiction
    refine ⟨?_,?_,?_,wrong w (fun _ _ => rfl)⟩
    · by_contra absent
      exact wrong (world (fun _ => 0) (w left) (w right)) (by
        intro q hq
        cases q <;> first | contradiction | rfl) rfl
    · by_contra absent
      exact wrong (world (w action) (w right) (w right)) (by
        intro q hq
        cases q <;> first | contradiction | rfl) rfl
    by_contra absent
    exact wrong (world (w action) (w left) (w left)) (by
      intro q hq
      cases q <;> first | contradiction | rfl) rfl
  rintro ⟨f,l,r,ne⟩ v same
  simp [costAt,same _ f,same _ l,same _ r,ne]

theorem constant_example (c d offset : Nat) :
    let v := world (fun _ => c) d d
    (Reason Set.univ v test true s ↔ action ∈ s ∨ left ∈ s ∧ right ∈ s) ∧
    (Reason Set.univ v (amount offset) (some (c + offset)) s ↔ action ∈ s) := by
  intro v
  rw [value_iff, match_iff]
  have flat : Constant v := fun _ _ => rfl
  have eq : v left = v right := rfl
  have value : v action (v left) + offset = c + offset := rfl
  constructor
  · exact ⟨fun h => h.imp And.left (fun h => ⟨h.1,h.2.1⟩),
      fun h => h.imp (fun hf => ⟨hf,flat⟩) (fun h => ⟨h.1,h.2,.inl eq⟩)⟩
  exact ⟨fun h => h.2.1, fun h => ⟨.inl ⟨h,flat⟩,h,value⟩⟩

end Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds.EqualOutputs
