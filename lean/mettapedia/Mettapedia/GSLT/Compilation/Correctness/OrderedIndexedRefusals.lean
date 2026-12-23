module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedTransport
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveBeta
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Failure modes at the two provider boundaries

Formation at the raw header cannot substitute for formation at
the specialized source telescope. No rigid result adjustment allows
the offered constructor at the requested destination fibre. Finally
the installed movement equation does not automatically acquire a
congruence rule. Both missing capabilities are visible independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

open Identity (asked offered)
open DependentFormation (mismatchAt_refutes)
open _root_.Relation (EqvGen)

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem raw_not_specialized :
    ¬ At (theory false) .nil (.lam (tag zero)) (.pi nat (value (succ zero))) := by
  intro ill
  have wrong : FormationSensitive.Typing (rules entry) .nil
      (.app (.lam (tag zero)) zero) (value (succ zero)) :=
    .appElim ill.typing (link false).typed.2.typing
  have bad : At (theory false) .nil (tag zero) (value (succ zero)) :=
    ⟨.nil,wrong.betaPi (DependentFormation.regular entry.registration)
      (EmptyRootConversion.piConversionBoundary (rules entry) rfl LevelTower.headEq_symmetric) .nil⟩
  exact mismatchAt_refutes (e := entry.registration)
    (x := tag zero) (a := value (succ zero)) (by kernel_reflexivity) .nil bad

theorem no_raw_receipt :
    ¬ ∃ h, DependentJudgments.replay entry (raw.requirements .nil) h := by
  intro ok
  have fields := ((Call.checked entry .nil raw).mp ok).2
  exact raw_not_specialized ⟨.nil,fields ⟨0,Nat.zero_lt_succ _⟩⟩

theorem no_fixed :
    ¬ At (theory true) .nil (tag offered) (value asked) :=
  mismatchAt_refutes (e := entry.registration) (x := tag offered)
    (a := value asked) (by kernel_reflexivity) .nil

theorem no_adjustment :
    ¬ TypeAdjustment (rules entry) (value (offered (n:=0))) (value asked) := by
  intro move
  have eq := DependentFormation.rigid_equality (R := rules entry) rfl
    (EmptyRootConversion.churchRosser _ rfl LevelTower.headEq_symmetric) rfl rfl move
  cases eq

theorem no_crossing :
    ¬ EqvGen (Motion.Law (theory true))
      ⟨0,.nil,[],⟨value offered,tag offered⟩⟩ ⟨0,.nil,[],⟨value asked,tag asked⟩⟩ := by
  intro h
  have different : value (offered (n:=0)) = value asked :=
    eq_of_heq (Motion.same_fiber _ h).2.2.2
  cases different

def double (p : Motion.Point (theory true).judgments) : Prop := p.endpoint.value = offered

theorem law_invariant {x y : Motion.Point (theory true).judgments}
    (used : Motion.Law (theory true) x y) : double x ↔ double y := by
  obtain ⟨q,seen,i,n,Γ,hs,σ,rfl,_⟩ := used
  change Fin 2 at i
  fin_cases i
  · change PathPremises.Shape.equation
      (Motion.Point.mk n Γ hs ⟨nat,succ zero⟩) ⟨n,Γ,hs,⟨nat,zero⟩⟩ = _ at seen
    obtain ⟨rfl,rfl⟩ := PathPremises.Shape.equation.inj seen
    exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  · change PathPremises.Shape.step
      (Motion.Point.mk n Γ hs ⟨nat,zero⟩) ⟨n,Γ,hs,⟨nat,succ zero⟩⟩ = _ at seen
    cases seen

theorem invariant {x y : Motion.Point (theory true).judgments}
    (chain : EqvGen (Motion.Law (theory true)) x y) : double x ↔ double y := by
  induction chain with
  | rel _ _ h => exact law_invariant h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem no_lifted_record :
    ¬ ∃ proofs log, Motion.accept (theory true)
      (eqn (theory true) .nil [] nat offered asked) proofs log := by
  intro accepted
  have proof := ((Motion.accept_iff _ _).mp accepted).2.2
  have chain := Motion.generated _ (x := ⟨0,.nil,[],⟨nat,offered⟩⟩)
    (y := ⟨0,.nil,[],⟨nat,asked⟩⟩) proof rfl
  have different : asked (n:=0) = offered := (invariant chain).mp rfl
  cases different

#print axioms raw_not_specialized
#print axioms no_raw_receipt
#print axioms no_fixed
#print axioms no_adjustment
#print axioms no_crossing
#print axioms no_lifted_record

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
