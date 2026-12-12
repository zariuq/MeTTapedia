module

public import Mettapedia.GSLT.Core.StoppingMonitorCategory
public import Mettapedia.GSLT.Core.InevitableObservation

/-! # Transport of stopping queries along exact operational translations

The state map must cover each move out of its image. Readings and the
monitor homomorphism must agree on what is observed. These laws suffice
for instrumentation, cutting and unrestricted must-reachability to travel
through the translation.
-/


@[expose] public section

namespace Mettapedia.GSLT.StoppingMonitor

open IndexedOperational Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open InevitableObservation (Inevitable)

universe u v w

variable {S T : GSLT.{u}} {M N : Monitor.{v,w}}

def instrumentCover (f : CoveredTranslation S T) (r : Reading S M.Letter) (s : Reading T N.Letter)
    (h : Monitor.Hom M N) (reads : ∀ x, h.letters (r.read x) = s.read (f.mapTerm x)) :
    CoveredTranslation (product r M.machine) (product s N.machine) where
  mapTerm x := (f.mapTerm x.1, h.states x.2)
  mapEquiv eq := ⟨f.mapEquiv eq.1, congrArg h.states eq.2⟩
  cover := {
    mapStep := fun {x y} edge =>
      ⟨f.cover.mapStep edge.1,
        (congrArg h.states edge.2).trans ((h.step _ _).trans (congrArg _ (reads y.1)))⟩
    liftStep := by
      intro x y move
      obtain ⟨z, edge, reached⟩ := f.cover.liftStep move.1
      refine ⟨(z,M.machine.step x.2 (r.read z)), ⟨edge,rfl⟩, Prod.ext reached ?_⟩
      change h.states (M.machine.step x.2 (r.read z)) = y.2
      rw [h.step, reads, reached]
      exact move.2.symm }

def cutCover (f : CoveredTranslation S T) (g : EquationPredicate S) (k : EquationPredicate T)
    (agreement : ∀ x, g x ↔ k (f.mapTerm x)) :
    CoveredTranslation (StopAtObservation.stopped g) (StopAtObservation.stopped k) where
  mapTerm := f.mapTerm
  mapEquiv eq := f.mapEquiv eq
  cover := {
    mapStep := fun {x _} edge => ⟨fun success => edge.1 ((agreement x).mpr success), f.cover.mapStep edge.2⟩
    liftStep := by
      intro x y move
      obtain ⟨z,edge,same⟩ := f.cover.liftStep move.2
      exact ⟨z, ⟨fun success => move.1 ((agreement x).mp success),edge⟩,same⟩ }

def stoppedInstrumentCover (f : CoveredTranslation S T) (r : Reading S M.Letter) (s : Reading T N.Letter)
    (h : Monitor.Hom M N) (reads : ∀ x, h.letters (r.read x) = s.read (f.mapTerm x)) :
    CoveredTranslation (StopAtObservation.stopped (goal r M.machine)) (StopAtObservation.stopped (goal s N.machine)) :=
  cutCover (instrumentCover f r s h reads) _ _ (fun x => h.verdict x.2)

theorem inevitable_transport (f : CoveredTranslation S T) (g : S.Term → Prop) (k : T.Term → Prop)
    (observed : ∀ x, g x ↔ k (f.mapTerm x)) (x : S.Term) :
    Inevitable S.Step g x ↔ Inevitable T.Step k (f.mapTerm x) := by
  constructor
  · intro must
    induction must with
    | @hit s success => exact .hit ((observed s).mp success)
    | @progress s enabled _ ih =>
      obtain ⟨y,move⟩ := enabled
      refine .progress ⟨_,f.cover.mapStep move⟩ ?_
      intro t edge
      obtain ⟨z,lifted,rfl⟩ := f.cover.liftStep edge
      exact ih z lifted
  · intro must
    suffices ∀ t, Inevitable T.Step k t → ∀ s, f.mapTerm s = t → Inevitable S.Step g s by
      exact this _ must _ rfl
    intro t succeeds
    induction succeeds with
    | hit success => rintro s rfl; exact .hit ((observed s).mpr success)
    | @progress t enabled _ ih =>
      rintro s rfl
      obtain ⟨other,edge⟩ := enabled
      obtain ⟨z,move,_⟩ := f.cover.liftStep edge
      exact .progress ⟨z,move⟩ fun y lifted => ih _ (f.cover.mapStep lifted) _ rfl

end Mettapedia.GSLT.StoppingMonitor
