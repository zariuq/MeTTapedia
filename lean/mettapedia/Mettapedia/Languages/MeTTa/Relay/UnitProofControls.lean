module

public import Mettapedia.Languages.MeTTa.Relay.UnitProof
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionLiftingControls

/-! # Positive replay and stale, misaddressed and malformed unit certificates -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.UnitProof.Controls

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open LiftingControls (csig Fn)

noncomputable section

abbrev T := GroundTerm csig

def atom : T := .const 1
def redex : T := .app Fn.p fun _ => atom
def pred (t : T) : T := .app Fn.q fun _ => t

def theory (present : Bool) : Evidence csig ℕ where
  equation k l r := present && decide (k = 7 ∧ l = redex ∧ r = atom)
  fact positive k t := if positive then decide (k = 4 ∧ t = pred atom)
                       else decide (k = 2 ∧ t = pred redex)

def left : Root csig ℕ := ⟨4, pred atom⟩
def right : Root csig ℕ := ⟨2, pred redex⟩
def step : Edit csig ℕ := ⟨7, false, [1], redex, atom, pred atom⟩

theorem smaller : atom < redex :=
  GroundSimplification.subterm (sig := csig) Fn.p (fun _ => atom) ⟨0, by decide⟩

def atFirst : Ctx csig := .app Fn.q (fun _ => redex) ⟨0, by decide⟩ .hole

theorem child : atFirst.fill atom = pred atom := by
  unfold atFirst pred
  simp only [Ctx.fill]
  apply congrArg (GroundTerm.app (σ := csig) Fn.q)
  funext i
  have one : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
  rw [one, Function.update_self]

theorem present_edits : replayStep (theory true) (pred redex) step = some (pred atom) := by
  have pick : Address.follow [1] (pred redex) = some (atFirst, redex) := by
    simp [Address.follow, pred, atFirst, csig]
  refine (replayStep_iff ..).mpr ⟨by decide, ?_, smaller, rfl, atFirst, (Address.decoded pick).2,
    (Address.decoded pick).1, child⟩
  simp [supported, step, theory]

theorem accepted : verify (theory true) left right [] [step] = true := by
  apply (verify_iff ..).mpr
  exact ⟨by simp [theory,left], by simp [theory,right], pred atom, rfl,
    by simp [replay,right,present_edits]⟩

theorem unsatisfiable : IsEmpty (Model (theory true)) := refutation _ accepted

theorem removed : verify (theory false) left right [] [step] = false := by
  by_contra! h
  obtain ⟨_,_,u,_,r⟩ := (verify_iff ..).mp (Bool.eq_true_of_not_eq_false h)
  rw [replay] at r
  obtain ⟨v,head,_⟩ := Option.bind_eq_some_iff.mp r
  have required := ((replayStep_iff ..).mp head).2.1
  simp [supported, step, theory] at required

theorem wrong_index : verify (theory true) left right [] [{step with atPath := [0]}] = false := by
  simp [verify, right, replay, replayStep, Address.follow]

end
end Mettapedia.Languages.MeTTa.Relay.UnitProof.Controls
