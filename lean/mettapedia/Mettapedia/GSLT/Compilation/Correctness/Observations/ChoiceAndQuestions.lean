module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.LocalModalTransport

/-!
# What can one selected successor tell us?

A scheduler observes one successor at a time. An existential question
ranges over all possible successors and a universal question asks about
each of them. The distinction survives exactly to the extent that the
declared equations distinguish the successors. A stream of proposals
may repeat states, use different representatives or have empty turns.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.Choice

open Mettapedia.GSLT.IndexedOperational (allNext)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticDiamond gsltDiamond_spec)
open ModalReceipts (point)

variable {S : GSLT.{0}} {s a b : S.Term}

/-- The observation of one actual choice suffices for every existential
question precisely when all choices lie in its equation class. -/
theorem one_choice_iff (chosen : S.Step s a) :
    (∀ p : EquationPredicate S, semanticDiamond S p s ↔ p a) ↔
      ∀ b, S.Step s b → S.Equiv b a := by
  constructor
  · intro test b step
    apply S.equations.iseqv.symm
    exact (test (point S b)).mp ((gsltDiamond_spec S _ s).mpr
      ⟨b,step,S.equations.iseqv.refl b⟩)
  · intro same p
    rw [show semanticDiamond S p s ↔ ∃ y, S.Step s y ∧ p y from gsltDiamond_spec S _ s]
    exact ⟨fun ⟨y,h,yes⟩ => (p.property (same y h)).mp yes, fun yes => ⟨a,chosen,yes⟩⟩

/-- At a deadlock universal tests hold vacuously. Agreement on *all*
tests therefore also implies the existence of a successor. -/
theorem may_iff_every :
    (∀ p : EquationPredicate S, semanticDiamond S p s ↔ allNext p s) ↔
      ∃ a, S.Step s a ∧ ∀ b, S.Step s b → S.Equiv b a := by
  constructor
  · intro test
    let any : EquationPredicate S := ⟨fun _ => True, fun {_ _} _ => Iff.rfl⟩
    obtain ⟨a,step,_⟩ := (gsltDiamond_spec S _ s).mp ((test any).mpr (fun _ _ => trivial))
    exact ⟨a,step,(test (point S a)).mp ((gsltDiamond_spec S _ s).mpr
      ⟨a,step,S.equations.iseqv.refl a⟩)⟩
  · rintro ⟨x,h,same⟩ p
    exact ((one_choice_iff h).mpr same p).trans
      ⟨fun yes y hy => (p.property (same y hy)).mpr yes, fun all => all x h⟩

/-- One step and two genuinely distinct observations already separate
the two questions. The distinguishing predicate is a point test. -/
theorem separates (left : S.Step s a) (right : S.Step s b) (apart : ¬ S.Equiv b a) :
    semanticDiamond S (point S a) s ∧ ¬ allNext (point S a) s :=
  ⟨(gsltDiamond_spec S _ s).mpr ⟨a,left,S.equations.iseqv.refl a⟩,
   fun all => apart (all b right)⟩

/-- Success by a finite turn. This also applies to a fair interleaving
of several searches, with a failed test or a pending task at any turn. -/
def found (offer : Nat → Option S.Term) (p : EquationPredicate S) (n : Nat) :=
  ∃ k ≤ n, ∃ t, offer k = some t ∧ p t

/-- Assuming only soundness of individual offers, eventual discovery
for every invariant predicate is equivalent to coverage of the
successor classes. No bound on branching or delay is required. -/
theorem search_iff_coverage (offer : Nat → Option S.Term)
    (sound : ∀ k t, offer k = some t → S.Step s t) :
    (∀ p : EquationPredicate S, (∃ n, found offer p n) ↔ semanticDiamond S p s) ↔
      ∀ y, S.Step s y → ∃ k t, offer k = some t ∧ S.Equiv t y := by
  constructor
  · intro complete y step
    obtain ⟨_,k,_,t,h,eq⟩ := (complete (point S y)).mpr
      ((gsltDiamond_spec S _ s).mpr ⟨y,step,S.equations.iseqv.refl y⟩)
    exact ⟨k,t,h,eq⟩
  · intro cover p
    constructor
    · rintro ⟨_,k,_,t,h,yes⟩
      exact (gsltDiamond_spec S _ s).mpr ⟨t,sound k t h,yes⟩
    · intro yes
      obtain ⟨y,step,py⟩ := (gsltDiamond_spec S _ s).mp yes
      obtain ⟨k,t,hit,eq⟩ := cover y step
      exact ⟨k,k,le_rfl,t,hit,(p.property eq).mpr py⟩

/-- An arbitrary finite wait is compatible with a correct positive reply. -/
theorem delayed (step : S.Step s a) (n : Nat) :
    ∃ offer : Nat → Option S.Term, (∀ k t, offer k = some t → S.Step s t) ∧
      ¬ found offer (point S a) n ∧ found offer (point S a) (n+1) := by
  refine ⟨fun k => if k ≤ n then none else some a, ?_, ?_, ?_⟩
  · intro k t hit
    change (if k ≤ n then none else some a) = some t at hit
    split at hit
    · contradiction
    · exact Option.some.inj hit ▸ step
  · rintro ⟨k,h,t,hit,_⟩
    simp [h] at hit
  · exact ⟨n+1,le_rfl,a,by simp,S.equations.iseqv.refl a⟩

namespace Examples

open LocalModal.Controls (mkKernelGSLT mkDiscreteGSLT)

inductive State where
  | ready | tea | coffee
  deriving DecidableEq

open State

def serves (x y : State) := x = ready ∧ (y = tea ∨ y = coffee)

def menu := mkDiscreteGSLT serves

theorem two_drinks :
    semanticDiamond menu (point menu tea) ready ∧ ¬ allNext (point menu tea) ready :=
  separates (S := menu) (b := coffee) ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
    (by change coffee ≠ tea; decide)

/-- Two printed choices can describe one observable successor. -/
def cups := mkKernelGSLT (fun (x : State × Bool) => x.1) (fun x y => x = ready ∧ y = tea)

theorem two_labels :
    ∀ p : EquationPredicate cups, semanticDiamond cups p (ready,false) ↔ allNext p (ready,false) := by
  apply may_iff_every.mpr
  exact ⟨(tea,true),⟨rfl,rfl⟩,fun _ h => h.2⟩

end Examples

end Mettapedia.GSLT.Compilation.Correctness.Observations.Choice
