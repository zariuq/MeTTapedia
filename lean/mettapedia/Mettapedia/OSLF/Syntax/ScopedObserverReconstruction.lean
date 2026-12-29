module

public import Mettapedia.OSLF.Syntax.ScopedObserverQuestions

/-!
# Reconstruction of equation classes at every binding scope

A finite modal formula characterizes the class of any given term.
It inspects every argument of the same constructor opening and uses
variable probes at the leaves. Arbitrarily many representatives can be
available to the observer. No finite branching or readout of class identity
as an atomic observation is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ScopedObservers

open ArgumentSlots ScopedEncoding
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

variable {S : Signature} {K : List (MetaArity S)} {E : List (EqAxiom S K)}
  {Γ Δ : Ctx S} {s : S.Srt} {o : S.Op s} {i j : Scope S}

variable {D : Dynamics E} {allow : Policy S}

namespace Probe

variable (B : Probe S)

def describe (D : Dynamics E) : {Γ : Ctx S} → {s : S.Srt} →
    Term S Γ s → Test D (Γ,s)
  | _, _, .var v => .atom v
  | Γ, _, .op o args => inspect (B.request Γ o) fun f =>
      describe D (Binding.rename (B.rename Γ o f) (get args f.1 f.2))
termination_by _ _ t => termSize t
decreasing_by
  rw [termSize]
  exact (termSize_rename _ _).trans_lt (Nat.lt_succ_of_le (field_bound _ f))

theorem characteristic (permitted : B.Admitted allow) (faithful : B.Reflects E) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) (x : TermQ E Γ s),
      Holds (system D allow) (B.describe D t) x ↔ Quotient.mk _ t = x
  | _, _, .var v, _ => by rw [describe]; rfl
  | Γ, _, .op o args, x => by
    rw [describe, inspect_iff]
    constructor
    · rintro ⟨_, b, head, tests⟩
      refine Eq.trans ?_ head
      apply Quotient.sound
      apply EqClosure.cong
      apply args_of_fields
      intro f
      have got := (characteristic permitted faithful
        (Binding.rename (B.rename Γ o f) (get args f.1 f.2))
        (deliver (B.request Γ o) b f)).mp (tests f)
      have result := got.trans (B.delivered (o := o) (Γ := Γ) b f)
      exact Quotient.sound (faithful Γ o f _ _ (Quotient.exact result))
    · intro h
      refine ⟨permitted Γ o, args, h, ?_⟩
      intro f
      apply (characteristic permitted faithful
        (Binding.rename (B.rename Γ o f) (get args f.1 f.2))
        (deliver (B.request Γ o) args f)).mpr
      exact (B.delivered _ _).symm
termination_by _ _ t _ => termSize t
decreasing_by
  all_goals
    rw [termSize]
    exact (termSize_rename _ _).trans_lt (Nat.lt_succ_of_le (field_bound _ f))

theorem separates (permitted : B.Admitted allow) (faithful : B.Reflects E)
    (x y : Value E i) :
    Equivalent (system D allow) i x y ↔ x = y := by
  constructor
  · intro same
    have self := (B.characteristic permitted faithful (D := D) x.out x).mpr
      (Quotient.out_eq x)
    exact (Quotient.out_eq x).symm.trans
      ((B.characteristic permitted faithful (D := D) x.out y).mp ((same _).mp self))
  · rintro rfl _
    rfl

theorem reconstruction (permitted : B.Admitted allow) (faithful : B.Reflects E)
    (x y : Value E i) :
    (system D allow).Bisimilar i x y ↔ x = y :=
  ⟨fun h => (B.separates permitted faithful (D := D) x y).mp (necessary _ i x y h),
    by rintro rfl; exact (system D allow).bisimilar_refl _ _⟩

end Probe

/-- At the fresh extension of every binding field this needs no hypothesis
on equations, dynamics, arities or the supply of closed inhabitants. -/
theorem reconstruction (D : Dynamics E) (exposed : Exposes allow)
    (t u : Term S Γ s) :
    (system D allow).Bisimilar (Γ,s) (Quotient.mk _ t) (Quotient.mk _ u) ↔
      EqClosure E t u :=
  ((Probe.localNames S).reconstruction exposed (Probe.localNames_reflects E) _ _).trans
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The same criterion using finite formulas in place of coinduction. -/
theorem logical (D : Dynamics E) (exposed : Exposes allow)
    (t u : Term S Γ s) :
    Equivalent (system D allow) (Γ,s) (Quotient.mk _ t) (Quotient.mk _ u) ↔
      EqClosure E t u :=
  ((Probe.localNames S).separates exposed (Probe.localNames_reflects E) _ _).trans
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

end Mettapedia.OSLF.Binding.ScopedObservers

