module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantArity

/-!
# Counting the universe arguments of a member

A family, a constructor and a small recursor share a list of universe
parameters. Large elimination consumes one additional level before
that list. Quotient lift takes its extra level after the carrier.

Follow the directory's split, then consume a binder at each remaining
level. A prefix that is too short can be completed. A prefix that
already passed the last binder stays too long at every extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open ReadbackTerms (Entered)
open _root_.Lean (Name)

namespace HeadDirectory.Target

def extra : Target → Nat
  | .fixed => 0
  | .first | .second => 1

/-- A second position requires a carrier binder before it. -/
def placed (m : Target) (n : Nat) := m = .second → 0 < n

def consume : Nat → List VLevel → Ordering
  | 0, [] => .eq
  | _+1, [] => .lt
  | 0, _::_ => .gt
  | n+1, _::ls => consume n ls

def inspect (m : Target) (width : Nat) (args : List VLevel) : Ordering :=
  match m.split args with
  | some (ls,_) => consume width ls
  | none => .lt

variable {m : Target} {n : Nat} {ls : List VLevel}

theorem count (h : placed m n) (us : List VLevel) :
    inspect m n us = consume (n + m.extra) us := by
  cases m with
  | fixed => rfl
  | first => cases us <;> rfl
  | second =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ (h rfl)).elim
    | succ k =>
      match us with
      | [] | [_] | _::_::_ => rfl

theorem signs (n : Nat) (us : List VLevel) :
    (consume n us = .lt ↔ us.length < n) ∧ (consume n us = .eq ↔ us.length = n) ∧
    (consume n us = .gt ↔ n < us.length) := by
  induction n generalizing us with
  | zero => cases us <;> simp [consume]
  | succ n ih =>
    cases us with
    | nil => simp [consume]
    | cons l us => simpa [consume] using ih us

theorem exact_count (h : placed m n) :
    inspect m n ls = .eq ↔ ls.length = n + m.extra := by
  rw [count h]
  exact (signs ..).2.1

theorem extend (h : placed m n) (past : inspect m n ls = .gt) (more : List VLevel) :
    inspect m n (ls ++ more) = .gt := by
  rw [count h] at past ⊢
  have large := (signs _ _).2.2.mp past
  apply (signs ..).2.2.mpr
  rw [List.length_append]
  omega

theorem complete (h : placed m n) (short : inspect m n ls = .lt) :
    ∃ tail, inspect m n (ls ++ tail) = .eq := by
  rw [count h] at short
  have small := (signs _ _).1.mp short
  refine ⟨List.replicate (n + m.extra - ls.length) .zero, (exact_count h).mpr ?_⟩
  rw [List.length_append,List.length_replicate]
  omega

/-- A caller that has checked the name, permission and scope can
settle existence of a constant judgment by this inspection alone. -/
theorem typable {α : AxiomPolicy} {t : Theory} {Γ : List LocalDecl} {U : Nat}
    {P : Name → Prop} {c : Name} {ci : ConstInfo} (run : Revision.History α t)
    (ctx : Entered .introduced U P t .safe Γ)
    (hit : t.visible.lookup c = some ci) (safe : constAllowed .safe ci)
    (wf : ci.type.LevelWF ci.uvars) (legal : ∀ l ∈ ls, l.WF U)
    (h : placed m n) (layout : ci.uvars = n + m.extra) :
    (∃ y T, Revision.Derives t U .safe Γ (.const c ls) y T) ↔ inspect m n ls = .eq := by
  rw [exact_count h,← layout]
  constructor
  · rintro ⟨_,_,typed⟩
    obtain ⟨_,entry⟩ := ConstantArity.entry run ctx typed
    obtain rfl := Option.some.inj (entry.seen.symm.trans hit)
    exact entry.arity
  · intro length
    exact ⟨_,_,.constDF hit safe wf legal legal length (forall₂_equiv_refl _)⟩

def recursor (p : Recursors.Policy) : Target := if p.large then .first else .fixed

theorem of_recursor (p : Recursors.Policy) (d : InductDecl) (unsafeFlag : Bool) (i : Nat)
    (us : List VLevel) :
    inspect (recursor p) d.uvars us = .eq ↔
      us.length = (p.record d unsafeFlag i).uvars := by
  have h : placed (recursor p) d.uvars := by unfold placed recursor; split <;> nofun
  rw [exact_count h]
  change _ ↔ us.length = p.arity d
  simp only [recursor,Recursors.Policy.arity]
  split <;> rfl

theorem quotient_lift (us : List VLevel) :
    inspect .second 1 us = .eq ↔
      us.length = (ConstInfo.quotInfo quotLiftName 2 canonicalQuotLiftType .lift).uvars :=
  exact_count (m := .second) (n := 1) (fun _ => Nat.zero_lt_succ _)

/-- The extra zero cannot be merged with a fixed result level.
Conversely a supplied level of zero really occupies one position. -/
theorem zero_still_counts :
    inspect .fixed 1 [.zero,.zero] = .gt ∧ inspect .first 1 [.zero,.zero] = .eq ∧
    inspect .second 1 [.zero] = .lt ∧ inspect .fixed 1 [.zero] = .eq := by decide

theorem swapped :
    let a := VLevel.succ .zero
    inspect .second 1 [a,.zero] = inspect .second 1 [.zero,a] ∧
      split .second [a,.zero] ≠ split .second [.zero,a] := by decide

end HeadDirectory.Target

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
