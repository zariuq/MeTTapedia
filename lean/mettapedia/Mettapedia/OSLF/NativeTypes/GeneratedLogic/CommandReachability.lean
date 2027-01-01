module

public import Mettapedia.GSLT.Dynamics.IndexedPolynomialProtocol
public import Mettapedia.GSLT.Control.UniformDecision
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ReachabilityPolicy

/-!
# Choosing a command while accounting for every response

The protocol's shapes are commands. Its positions are possible responses.
At an environment state a single command exposes all moves. At a mixed
state put each mandatory response beside every command's own responses.
An empty response family cannot establish progress.

The first-entry order of the least fixed point yields one positional
policy on its entire winning region. This order may be transfinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands

open Mettapedia.GSLT.Dynamics.IndexedPolynomialProtocol
open Mettapedia.GSLT.InevitableObservation

universe u v w
variable {X : Type u} (P : ProtocolPolynomial.{u,v,w} X) (goal : X → Prop)

/-- One command with a genuine reply, all of whose replies are in the set. -/
def CPre : Set X →o Set X where
  toFun Z := {x | ∃ a : Command P x, Nonempty (Response P a) ∧ ∀ r, next P a r ∈ Z}
  monotone' := by
    rintro U V sub x ⟨a,ok,h⟩
    exact ⟨a,ok,fun r => sub (h r)⟩

def advance : Set X →o Set X where
  toFun Z := {x | goal x ∨ x ∈ CPre P Z}
  monotone' := by
    intro U V sub x h
    exact h.imp_right fun h => (CPre P).monotone sub h

def winning := (advance P goal).lfp

abbrev Policy := (x : X) → Option (Command P x)

def plays (p : Policy P) (x y : X) : Prop :=
  ∃ a : Command P x, p x = some a ∧ ∃ r : Response P a, next P a r = y

theorem wins_of_policy {p : Policy P} {x : X}
    (h : Inevitable (plays P p) goal x) : x ∈ winning P goal := by
  induction h with
  | hit h => exact (advance P goal).map_lfp.le (.inl h)
  | @progress x enabled _ ih =>
    obtain ⟨_, a, chosen, r, rfl⟩ := enabled
    exact (advance P goal).map_lfp.le (.inr ⟨a,⟨r⟩,fun s => ih _ ⟨a,chosen,s,rfl⟩⟩)

/-- The same stage must cover every response to a command. -/
def improves (x : X) (a : Command P x) : Prop :=
  Nonempty (Response P a) ∧ ∃ b : Ordinal.{u},
    x ∉ OrdinalApprox.lfpApprox (advance P goal) ⊥ b ∧
    ∀ r, next P a r ∈ OrdinalApprox.lfpApprox (advance P goal) ⊥ b

noncomputable def select : Policy P := by
  classical
  exact fun x => if h : ∃ a, improves P goal x a then some h.choose else none

theorem selected_inevitable (a : Ordinal.{u}) {x : X}
    (h : x ∈ OrdinalApprox.lfpApprox (advance P goal) ⊥ a) :
    Inevitable (plays P (select P goal)) goal x := by
  classical
  induction a using WellFoundedLT.induction generalizing x with
  | ind a ih =>
    have first := h
    rw [OrdinalApprox.lfpApprox] at first
    simp only [bot_sup_eq,Set.iSup_eq_iUnion,Set.mem_iUnion] at first
    obtain ⟨b,lt,entry⟩ := first
    by_cases old : x ∈ OrdinalApprox.lfpApprox (advance P goal) ⊥ b
    · exact ih b lt old
    rcases entry with ok | ⟨cmd,enabled,all⟩
    · exact .hit ok
    have e : ∃ a, improves P goal x a := ⟨cmd,enabled,b,old,all⟩
    have choice : select P goal x = some e.choose := by simp [select,e]
    obtain ⟨⟨r⟩,c,outside,inside⟩ := e.choose_spec
    have smaller : c < a := lt_of_not_ge fun le =>
      outside (OrdinalApprox.lfpApprox_mono_right (advance P goal) le h)
    refine .progress ⟨_,e.choose,choice,r,rfl⟩ ?_
    rintro _ ⟨action,eq,reply,rfl⟩
    have same := Option.some.inj (eq.symm.trans choice)
    subst action
    exact ih c smaller (inside reply)

theorem one_policy (x : X) :
    x ∈ winning P goal ↔ Inevitable (plays P (select P goal)) goal x := by
  refine ⟨fun h => ?_,wins_of_policy P goal⟩
  obtain ⟨a,eq⟩ := OrdinalApprox.lfp_mem_range_lfpApprox (advance P goal)
  exact selected_inevitable P goal a (eq.symm ▸ h)

theorem winning_iff (x : X) :
    x ∈ winning P goal ↔ ∃ p, Inevitable (plays P p) goal x :=
  ⟨fun win => ⟨_,(one_policy P goal x).mp win⟩, fun ⟨_,win⟩ => wins_of_policy P goal win⟩

/-- At every losing state, each command is disabled or has a reply that
stays inside the trap. An omitted reply can invalidate this conclusion. -/
theorem losing_iff (x : X) :
    x ∉ winning P goal ↔ ∃ bad : Set X, x ∈ bad ∧ ∀ y ∈ bad, ¬goal y ∧
      ∀ a : Command P y, Nonempty (Response P a) → ∃ r, next P a r ∈ bad := by
  classical
  constructor
  · intro lose
    refine ⟨(winning P goal)ᶜ,lose,fun y hy => ⟨fun hit => hy
      ((advance P goal).map_lfp.le (.inl hit)),fun a active => ?_⟩⟩
    by_contra absent
    exact hy ((advance P goal).map_lfp.le (.inr ⟨a,active,fun r =>
      Classical.byContradiction fun no => absent ⟨r,no⟩⟩))
  · rintro ⟨bad,inBad,trap⟩ won
    suffices winning P goal ⊆ badᶜ from this won inBad
    apply (advance P goal).lfp_le
    intro y h hy
    obtain ⟨no,stay⟩ := trap y hy
    rcases h with hit | ⟨a,active,all⟩
    · exact no hit
    obtain ⟨r,hr⟩ := stay a active
    exact all r hr

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands
