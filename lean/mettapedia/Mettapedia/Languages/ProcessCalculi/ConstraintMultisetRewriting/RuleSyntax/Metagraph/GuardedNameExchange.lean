module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalFiringRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-! # Guarded interchange under independently chosen fresh openings
First prove that the *same* two selected firings can trade places using
their actual read regions, joint solutions and residual freshness. Then a
single computed permutation transports the opposite order to the allocator's
actual openings. Equating results only up to the observer is a conclusion;
neither admission of the alternative nor a commuting square is assumed. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedNameExchange
open Mettapedia.Logic.LP
open JointFirings
open OneFrame (frames ext Terms)
open FiniteOpeningObservation (FO Event World opening renamed image)
open NominalFiringRuns (Relative EnabledRun finish)
variable {σ : LPSignature} {O : Type} [DecidableEq O] {P : Program (Terms (Term σ))}
local notation "X" => frames (FO σ)
abbrev after_ (s : FiniteOpeningObservation.World σ O) (f : Event σ O P) := f.firing.result X s

structure Independent (s : FiniteOpeningObservation.World σ O) (u v : Event σ O P) : Prop where
  left : u.firing.Admits X s
  right : v.firing.Admits X s
  uv : RegionalReplay.Apart (FO σ) s u.firing v
  vu : RegionalReplay.Apart (FO σ) s v.firing u
  freshV : v.firing.Fresh X (after_ s u)
  freshU : u.firing.Fresh X (after_ s v)
  jointV : (X).Solvable (a := PUnit.unit) (u.firing.information X s ++ v.own X s)
  jointU : (X).Solvable (a := PUnit.unit) (v.firing.information X s ++ u.own X s)

theorem square {s : FiniteOpeningObservation.World σ O} {u v : Event σ O P} (indep : Independent s u v) :
    EnabledRun s [u.firing,v.firing] ∧ EnabledRun s [v.firing,u.firing] ∧
      NominalFiringRuns.Same (after_ (after_ s u) v) (after_ (after_ s v) u) := by
  obtain ⟨av,_⟩ := RegionalReplay.replay _ _ _ _ indep.left indep.right indep.uv indep.freshV indep.jointV
  obtain ⟨au,_⟩ := RegionalReplay.replay _ _ _ _ indep.right indep.left indep.vu indep.freshU indep.jointU
  obtain ⟨present,labels,words⟩ := RegionalReplay.diamond _ _ _ _ indep.left indep.right indep.uv indep.vu
    indep.freshV indep.freshU indep.jointV indep.jointU
  exact ⟨⟨indep.left,av,True.intro⟩,⟨indep.right,au,True.intro⟩,⟨words,present,fun i _ => congrFun labels i⟩⟩

private theorem next {s t : FiniteOpeningObservation.World σ O} (m : Event σ O P) (η : Subst σ) (e : Equiv.Perm σ.vars)
    (between : Relative (Scope.permutation e) s t) (ready : m.firing.Admits X s)
    (fields : image m (renamed e m).opening = image m η) :
    (opening m η).firing.Admits X t ∧ Relative (Scope.permutation e) (after_ s m) (after_ t (opening m η)) := by
  have ⟨legal,result⟩ := FiniteOpeningObservation.replace_opening t m _ _ fields
  have mapped := (NominalFiringRuns.admission _ between m.firing).mp ready
  have moved := NominalFiringRuns.transport _ between _ ready
  change (opening m (renamed e m).opening).firing.Admits X t at mapped
  change Relative (Scope.permutation e) (after_ s m) ((opening m (renamed e m).opening).firing.result X t) at moved
  rw [result] at moved
  exact ⟨legal.mp mapped,moved⟩

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem exchange (s : FiniteOpeningObservation.World σ O) (caller : Finset σ.vars) (u v : Event σ O P) (θ η : Subst σ)
    (indep : Independent s u v) {moves} (aligned : FiniteOpeningObservation.compare s caller u v θ η = some moves) :
    let π := Scope.permutation (sig := σ) (NameAlignment.perm moves)
    let u' := opening u θ
    let v' := opening v η
    EnabledRun s [u.firing,v.firing] ∧ EnabledRun s [v'.firing,u'.firing] ∧
      Relative π (after_ (after_ s u) v) (after_ (after_ s v') u') ∧
      ∀ tail : List (NominalFiringRuns.Event (FO σ) O P),
        (EnabledRun (after_ (after_ s u) v) tail ↔
          EnabledRun (after_ (after_ s v') u') (tail.map (Scope.renameFiring π))) ∧
        (EnabledRun (after_ (after_ s u) v) tail →
          Relative π (finish (after_ (after_ s u) v) tail)
            (finish (after_ (after_ s v') u') (tail.map (Scope.renameFiring π)))) := by
  intro π u' v'
  obtain ⟨us,vs,fix⟩ := FiniteOpeningObservation.observes s caller u v θ η aligned
  obtain ⟨left,right,swapped⟩ := square indep
  have start : Relative π s s := NominalFiringRuns.fixed π (ProtectedTermVariants.entry_fixed s caller _ fix)
  obtain ⟨first,middle⟩ := next v η _ start right.1 vs
  obtain ⟨second,end_⟩ := next u θ _ middle right.2.1 us
  have endRel : Relative π (after_ (after_ s u) v) (after_ (after_ s v') u') :=
    (NominalFiringRuns.renamed π swapped).trans end_
  exact ⟨left,⟨first,second,True.intro⟩,endRel,NominalFiringRuns.run π endRel⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedNameExchange
