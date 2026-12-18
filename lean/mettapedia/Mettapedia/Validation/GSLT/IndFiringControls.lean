module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringHistories
public import Mettapedia.Validation.GSLT.DependentCollectionStages

/-!
# The ordinal of a rule can change during one history

At the first extension of the dependent collection example, EachSet
moves from position two to position three. The two records represent
one event in the growing language. Therefore reading back a numeric
position without its stage cannot define an invariant observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage.Bundle

open _root_.CategoryTheory
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL ReferenceStep
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Rules)
open SharedStage
open ModuleGrammar (Files)

noncomputable section

variable {f₀ f₁ f₂ : Files Atom} (b : Bundle f₀ f₁ f₂)

def ordinal {A : SharedStage 0} (m : Movement A) : Option Nat :=
  match m.firing.proof with
  | .rule i _ _ => some i
  | _ => none

theorem same_event :
    ∃ d : Firing b.stage0,
      d.source = b.singleZero0 ∧ d.target = b.done0 ∧
      ordinal (Movement.direct d) = some 2 ∧
      ordinal (Movement.direct (d.map b.hom01)) = some 3 ∧
      (Movement.span 0).atStage b.diagram (0 : Fin 3) (Movement.direct d) =
        (Movement.span 0).atStage b.diagram (1 : Fin 3) (Movement.direct (d.map b.hom01)) ∧
      0 < d.visits.length ∧ (d.map b.hom01).visits.length = d.visits.length := by
  obtain ⟨vs,ran,_⟩ := b.event0.checked
  rw [b.event0_target] at ran
  let d : Firing b.stage0 :=
    ⟨b.singleZero0,b.done0,b.event0.proof,vs,b.supply0.answers.map (·.use),b.supply0,rfl,ran⟩
  obtain ⟨bs,ps,atTwo⟩ := b.event0_ordinal
  refine ⟨d,rfl,rfl,?_,?_,?_,?_,List.length_map ..⟩
  · simp only [ordinal,Movement.direct,d,atTwo]
  · simp only [ordinal,Movement.direct,Firing.map,Hom.carryWitness,Hom.baseRules,d,atTwo,Rules.carry,
      b.hom01_index]
  · let edge : (0 : Fin 3) ⟶ (1 : Fin 3) := homOfLE (by decide)
    exact ((Movement.span 0).along b.diagram edge (Movement.direct d)).symm
  · change 0 < vs.length
    erw [ModuleReplay.visits_length ran,atTwo,ModuleReplay.count]
    exact Nat.succ_pos _

theorem ordinal_does_not_descend :
    ¬ ∃ measure : (Movement.span 0).Event b.diagram → Option Nat,
      ∀ (i : b.diagram.I) (p : Movement (b.diagram.F.obj i)),
        measure ((Movement.span 0).atStage b.diagram i p) = ordinal p := by
  rintro ⟨measure,agrees⟩
  obtain ⟨d,_,_,two,three,same,_⟩ := b.same_event
  have first := (agrees (0 : Fin 3) (Movement.direct d)).trans two
  have second := (agrees (1 : Fin 3) (Movement.direct (d.map b.hom01))).trans three
  have clash := first.symm.trans ((congrArg measure same).trans second)
  contradiction

theorem counts_descend :
    ∃! measure : (Movement.span 0).Event b.diagram → Nat × Nat,
      ∀ (i : b.diagram.I) (p : Movement (b.diagram.F.obj i)),
        measure ((Movement.span 0).atStage b.diagram i p) =
          (p.firing.visits.length,p.firing.support.length) :=
  ((Movement.span 0).descends_iff b.diagram
    (fun i => (Movement.counts 0).measure (b.diagram.F.obj i))).mpr
      (fun a => (Movement.counts 0).carries (b.diagram.F.map a))

#print axioms same_event
#print axioms ordinal_does_not_descend
#print axioms counts_descend

end

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage.Bundle
