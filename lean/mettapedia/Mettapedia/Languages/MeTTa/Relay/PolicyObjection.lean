module

public import Mettapedia.CognitiveArchitecture.GodelClaw.GateChain

/-!
# Explanations of a gate-chain decision

Retain a path to the refusing occurrence. Two identical policy
functions in different positions can supply different explanations
of the very same decision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PolicyObjection

open CognitiveArchitecture.GodelClaw.GateChain

universe u

variable {C : Type u} {x : C} {gs : List (Gate C)}

inductive Objection (x : C) : List (Gate C) → Type u where
  | here {g : Gate C} {gs : List (Gate C)} : g x = false → Objection x (g :: gs)
  | later {g : Gate C} {gs : List (Gate C)} : Objection x gs → Objection x (g :: gs)

def position : {gs : List (Gate C)} → Objection x gs → Nat
  | _, .here _ => 0
  | _, .later o => position o + 1

theorem veto_holds (o : Objection x gs) : chainAllows gs x = false := by
  induction o with
  | here no => simp [chainAllows,no]
  | later _ ih => simp [chainAllows] at *; grind

def Refuses (x : C) (gs : List (Gate C)) (i : Nat) : Prop :=
  ∃ g, gs[i]? = some g ∧ g x = false

theorem at_position (o : Objection x gs) : Refuses x gs (position o) := by
  induction o with
  | here no => exact ⟨_,rfl,no⟩
  | later _ ih => simpa [position,Refuses] using ih

theorem position_injective :
    Function.Injective (position (x := x) (gs := gs)) := by
  intro o p eq
  induction o with
  | here _ => cases p <;> simp_all [position]
  | later _ ih =>
    cases p with
    | here _ => contradiction
    | later _ => exact congrArg Objection.later (ih (Nat.succ.inj eq))

def recover : (gs : List (Gate C)) → (i : Nat) → Refuses x gs i → Objection x gs
  | [], _, denied => by simp [Refuses] at denied
  | g::_, 0, denied => .here (by simpa [Refuses] using denied)
  | _::gs, i+1, denied => .later (recover gs i (by simpa [Refuses] using denied))

theorem recovered (i : Nat) (denied : Refuses x gs i) :
    position (recover gs i denied) = i := by
  induction gs generalizing i with
  | nil => simp [Refuses] at denied
  | cons g gs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [recover,position,ih]

/-- An explanation is exactly a vetoing position, not merely a
vetoing function or a Boolean denoting that one exists. -/
def addresses (x : C) (gs : List (Gate C)) :
    Objection x gs ≃ {i : Nat // Refuses x gs i} where
  toFun o := ⟨_,at_position o⟩
  invFun i := recover gs i.val i.property
  left_inv o := position_injective (recovered _ (at_position o))
  right_inv i := Subtype.ext (recovered _ i.property)

def locate : (gs : List (Gate C)) → chainAllows gs x = false → Objection x gs
  | [], no => by simp [chainAllows] at no
  | g::gs, no =>
    if h : g x = false then .here h
    else .later (locate gs (by simpa [chainAllows,Bool.eq_true_of_not_eq_false h] using no))

theorem veto_iff : chainAllows gs x = false ↔ Nonempty (Objection x gs) :=
  ⟨fun no => ⟨locate gs no⟩,fun ⟨o⟩ => veto_holds o⟩

theorem earliest (o : Objection x gs) (no : chainAllows gs x = false) :
    position (locate gs no) ≤ position o := by
  induction o with
  | here first => simp [locate,first,position]
  | later child ih =>
    rw [locate]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem repeated {g : Gate C} (no : g x = false) :
    ∃ a b : Objection x (g :: g :: gs), a ≠ b ∧ position a = 0 ∧ position b = 1 :=
  ⟨.here no,.later (.here no),(by intro eq; cases eq),rfl,rfl⟩

end Mettapedia.Languages.MeTTa.Relay.PolicyObjection
