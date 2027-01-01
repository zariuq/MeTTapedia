module

public import Mettapedia.Languages.Lean.Spec.LevelJoins
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionConversion
public import Std.Data.HashSet.Lemmas
import all Lean.Level

/-!
# When a guarded maximum can be used as a maximum

The levels `imax a b` and `max a b` differ precisely when the right
operand is zero and the left one is positive. For this comparison
there is always a small separating assignment if there is any. It is
enough to set all parameters to zero, or just one of them to one.

The search works directly on the two levels. In particular it need not
expand a nested guarded maximum into a list of guarded summands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelImax

open Lean4Lean (VLevel)
open Std (HashSet)

inductive Point where
  | origin
  | single (i : Nat)
  deriving DecidableEq

def Point.assignment : Point → List Nat
  | .origin => []
  | .single i => (List.range (i + 1)).map fun j => if i = j then 1 else 0

theorem single_get (i j : Nat) :
    (Point.single i).assignment.getD j 0 = if i = j then 1 else 0 := by
  by_cases inside : j < i + 1
  · simp [Point.assignment, List.getD_eq_getElem?_getD, inside]
  · have ne : i ≠ j := by omega
    simp [Point.assignment, List.getD_eq_getElem?_getD, inside, ne]

/-- The extra parameters forced to vanish by asking that a level
evaluate to zero. A successor makes this request impossible. -/
def forceZero : VLevel → HashSet Nat → Option (HashSet Nat)
  | .zero, s => some s
  | .succ _, _ => none
  | .param i, s => some (s.insert i)
  | .imax _ b, s => forceZero b s
  | .max a b, s => (forceZero a s).bind (forceZero b)

def Vanish (s : HashSet Nat) (ls : List Nat) : Prop :=
  ∀ i ∈ s, ls.getD i 0 = 0

theorem forceZero_spec (b : VLevel) (s : HashSet Nat) (ls : List Nat) :
    (∃ t, forceZero b s = some t ∧ Vanish t ls) ↔ Vanish s ls ∧ b.eval ls = 0 := by
  induction b generalizing s with
  | zero => simp [forceZero, VLevel.eval]
  | succ => simp [forceZero, VLevel.eval]
  | param i =>
    simp [forceZero, VLevel.eval, Vanish, or_imp, forall_and, and_comm]
  | imax a b _ ih =>
    rw [forceZero, ih]
    cases h : b.eval ls <;> simp [VLevel.eval, h, Lean.Nat.imax]
  | max a b ih jh =>
    simp only [forceZero, Option.bind_eq_some_iff, VLevel.eval, Nat.max_eq_zero_iff]
    constructor
    · rintro ⟨t, ⟨u, h, k⟩, v⟩
      obtain ⟨w, right⟩ := (jh u).mp ⟨t, k, v⟩
      obtain ⟨start, left⟩ := (ih s).mp ⟨u, h, w⟩
      exact ⟨start, left, right⟩
    · rintro ⟨start, left, right⟩
      obtain ⟨u, h, w⟩ := (ih s).mpr ⟨start, left⟩
      obtain ⟨t, k, v⟩ := (jh u).mpr ⟨w, right⟩
      exact ⟨t, ⟨u, h, k⟩, v⟩

/-- Try to make the level positive without touching the forced parameters. -/
def positive (s : HashSet Nat) : VLevel → Option Point
  | .zero => none
  | .succ _ => some .origin
  | .param i => if i ∈ s then none else some (.single i)
  | .imax _ b => positive s b
  | .max a b => (positive s a).or (positive s b)

theorem positive_spec (s : HashSet Nat) (a : VLevel) :
    match positive s a with
    | none => ∀ ls, Vanish s ls → a.eval ls = 0
    | some p => Vanish s p.assignment ∧ a.eval p.assignment ≠ 0 := by
  induction a with
  | zero => simp [positive, VLevel.eval]
  | succ => simp [positive, Point.assignment, Vanish, VLevel.eval]
  | param i =>
    by_cases h : i ∈ s
    · simpa [positive, h, VLevel.eval] using fun ls (v : Vanish s ls) => v i h
    · rw [positive, ite_eq_right h]
      refine ⟨?_, ?_⟩
      · intro j hj
        have ne : i ≠ j := by rintro rfl; exact h hj
        rw [single_get, ite_eq_right ne]
      · rw [VLevel.eval, single_get, ite_eq_left rfl]
        decide
  | imax a b _ ih =>
    rw [positive]
    cases h : positive s b <;> rw [h] at ih
    · exact fun ls v => by simp [VLevel.eval, ih ls v, Lean.Nat.imax]
    · exact ⟨ih.1, by simp [VLevel.eval, Lean.Nat.imax, ih.2]⟩
  | max a b ih jh =>
    rw [positive]
    cases h : positive s a <;> rw [h] at ih
    · cases k : positive s b <;> rw [k] at jh
      · exact fun ls v => by simp [VLevel.eval, ih ls v, jh ls v]
      · exact ⟨jh.1, by simp [VLevel.eval, jh.2]⟩
    · exact ⟨ih.1, by simp [VLevel.eval, ih.2]⟩

def separate (a b : VLevel) : Option Point :=
  (forceZero b {}).bind fun s => positive s a

/-- The sparse assignment mentions only parameters of the left operand. -/
theorem in_scope {a b : VLevel} {U : Nat} {p : Point}
    (wf : a.WF U) (found : separate a b = some p) : p.assignment.length ≤ U := by
  obtain ⟨s, _, yes⟩ := Option.bind_eq_some_iff.mp found
  clear found
  induction a with
  | zero => contradiction
  | succ =>
    simp only [positive, Option.some.injEq] at yes
    subst p
    exact Nat.zero_le _
  | param i =>
    rw [positive] at yes
    split at yes
    · contradiction
    · cases yes
      simpa [Point.assignment] using Nat.succ_le_of_lt (show i < U from wf)
  | imax _ _ _ ih => exact ih wf.2 yes
  | max l _ ih jh =>
    rw [positive] at yes
    cases h : positive s l <;> rw [h] at yes
    · exact jh wf.2 yes
    · exact ih wf.1 (h.trans yes)

theorem separates {a b : VLevel} {p : Point} (found : separate a b = some p) :
    b.eval p.assignment = 0 ∧ a.eval p.assignment ≠ 0 := by
  obtain ⟨s, forced, yes⟩ := Option.bind_eq_some_iff.mp found
  have candidate := positive_spec s a
  rw [yes] at candidate
  exact ⟨((forceZero_spec b {} _).mp ⟨s, forced, candidate.1⟩).2, candidate.2⟩

theorem distinct {a b : VLevel} {p : Point} (found : separate a b = some p) :
    (VLevel.imax a b).eval p.assignment ≠ (VLevel.max a b).eval p.assignment := by
  obtain ⟨z, nz⟩ := separates found
  simp [VLevel.eval, z, Lean.Nat.imax, Ne.symm nz]

theorem none_iff (a b : VLevel) : separate a b = none ↔ VLevel.imax a b ≈ .max a b := by
  constructor
  · intro no
    apply VLevel.equiv_def.mpr
    intro ls
    by_cases zero : b.eval ls = 0
    · obtain ⟨s, forced, v⟩ := (forceZero_spec b {} ls).mpr ⟨by simp [Vanish], zero⟩
      simp only [separate, forced, Option.bind_some] at no
      have left := positive_spec s a
      rw [no] at left
      simp [VLevel.eval, Lean.Nat.imax, zero, left ls v]
    · simp [VLevel.eval, Lean.Nat.imax, zero]
  · intro h
    cases e : separate a b with
    | none => rfl
    | some p => exact (distinct e (VLevel.equiv_def.mp h p.assignment)).elim

theorem agrees (depth U : Nat) {a b : VLevel} (ha : a.WF U) (hb : b.WF U) :
    LevelJoins.check depth U (.imax a b) (.max a b) = true ↔ separate a b = none := by
  rw [LevelJoins.check_iff, LevelInferences.equal_iff, none_iff]
  exact ⟨fun h => h.2.2, fun eq => ⟨⟨ha,hb⟩, ⟨ha,hb⟩, eq⟩⟩

/-- Retyping the sort also moves its universe one level higher. -/
theorem type_of_sort {t : Revision.Theory} {U : Nat}
    {s : Lean.DefinitionSafety} {Γ : List LocalDecl} {a b : VLevel}
    (ha : a.WF U) (hb : b.WF U) (pass : separate a b = none) :
    Revision.Derives t U s Γ (.sort (.imax a b)) (.sort (.imax a b))
      (.sort (.succ (.max a b))) := by
  have h : (VLevel.imax a b).WF U := ⟨ha,hb⟩
  have eq := (none_iff a b).mp pass
  exact .defeqDF (.sortDF (l := .succ (.imax a b)) h ⟨ha,hb⟩ (VLevel.succ_congr eq))
    (.sortDF h h (VLevel.equiv_def.mpr fun _ => rfl))

theorem below_successor {t : Revision.Theory} {U : Nat}
    {s : Lean.DefinitionSafety} {Γ : List LocalDecl} {a b : VLevel}
    (ha : a.WF U) (hb : b.WF U) :
    Revision.Derives t U s Γ (.sort (.imax a (.succ b))) (.sort (.imax a (.succ b)))
      (.sort (.succ (.max a (.succ b)))) :=
  type_of_sort ha hb rfl

theorem controls :
    separate (.param 0) (.param 1) = some (.single 0) ∧
    separate (.succ .zero) (.param 1) = some .origin ∧
    separate (.param 0) (.max (.param 1) (.param 0)) = none ∧
    separate (.imax (.succ .zero) (.param 0)) (.param 0) = none ∧
    separate (.param 7) (.succ (.param 0)) = none := by
  simp [separate, forceZero, positive]

end Mettapedia.Languages.Lean.Spec.LevelImax
