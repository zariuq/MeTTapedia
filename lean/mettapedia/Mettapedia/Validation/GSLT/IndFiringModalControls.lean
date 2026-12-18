module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringModal
public import Mettapedia.Validation.GSLT.IndFiringExitControls

/-!
# Signed questions before and after the dependent set equation

The earlier pair admits an empty coverage tree. At the next declaration
the same input has an actual one-citation witness for leaving its class.
A cofinal presentation carries this new observation from the growing
language, even though a stationary inclusion cannot reflect it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage.Change

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef (mapPattern_id)
open Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
open ModuleGrammar (Files)
open SharedStage

variable {f₀ f₁ f₂ : Files Atom} (c : Change f₀ f₁ f₂)

/-- Reconstruct the particular checked firing rather than selecting
some derivation of the same pair of endpoints. -/
theorem occurrence_edge :
    ∃ e : (localPoints c.stages.S2).Edge (c.next.mapState c.start),
      e.1 = c.finish ∧ e.2.val.firing.proof = c.occurrence.event.proof ∧
      e.2.val.firing.support = c.supply.answers.map (·.use) := by
  let x := c.next.mapState c.start
  have shape : x.sort = c.focus.sort := by
    have left := (c.next.mapState c.start).shape
    rw [c.sameType] at left
    exact Option.some.inj (left.symm.trans c.focus.shape)
  have before : c.stages.S2.Equiv x c.focus := by
    refine ⟨shape,c.sameType ▸ .refl _,c.supply.answers.map (·.use),
      (c.stages.S2.reading.batch c.stages.S2.caller _).mp ⟨_,rfl,c.supply.approved⟩,?_⟩
    have start : x.term = pPair01 := by
      change Mettapedia.GSLT.LanguageDef.mapPattern c.next.symbols c.start.term = pPair01
      rw [c.unchanged,mapPattern_id,c.pair]
    rw [start,c.focusTerm]
    exact c.occurrence.members.converted
  obtain ⟨visits,ran,_⟩ := c.occurrence.event.checked
  rw [c.target] at ran
  let d : Firing c.stages.S2 := ⟨c.focus,c.finish,c.occurrence.event.proof,visits,
    c.supply.answers.map (·.use),c.supply,rfl,by rw [c.focusTerm]; exact ran⟩
  let m : Movement c.stages.S2 := ⟨x,c.finish,d,before,c.stages.S2.equiv_iseqv.refl _⟩
  exact ⟨⟨c.finish,m,rfl⟩,rfl,rfl,rfl⟩

def stopped {α : Type} : Question α := .conj (every (.neg .top)) (.neg (.dia () .top))

/-- Successor universality at the terminal and failure of possibility
use a complete empty list, justified for every prospective endpoint. -/
def terminal : Receipt (localPoints c.stages.S1) stopped c.start true := by
  have covers : Covers (localPoints c.stages.S1) (x := c.start) [] :=
    fun y step => (c.prior.terminal c.pair y step).elim
  exact .both (Receipt.all [] covers (fun _ h => nomatch h))
    (.flip (.coverage [] covers (fun _ h => nomatch h)))

/-- The exit is positive by a typed occurrence and a checked point
comparison. One edge already refutes the former terminal observation. -/
theorem exit_receipts (ok : c.stages.S2.exits (· == "CheckSet")) :
    let R := localPoints c.stages.S2
    let x := c.next.mapState c.start
    Nonempty (Receipt R (.dia () (.conj (.atom c.finish) (.neg (.atom x)))) x true) ∧
    Nonempty (Receipt R stopped x false) ∧
    ¬ Nonempty (Receipt R stopped x true) := by
  intro R x
  obtain ⟨e,endpoint,_⟩ := c.occurrence_edge
  have different : ¬ c.stages.S2.Equiv e.1 x := by
    intro same
    have hit := exit_step ok (c.stages.S2.toGSLT.rewrites_resp_right (R.checked e) same)
    change HeadSeparation.observes (· == "CheckSet")
      (Mettapedia.GSLT.LanguageDef.mapPattern c.next.symbols c.start.term) = false at hit
    rw [c.unchanged,mapPattern_id,c.pair] at hit
    contradiction
  obtain ⟨cert⟩ := (Movement.conversion_iff e.1 c.finish).mpr
    (by rw [endpoint]; exact c.stages.S2.equiv_iseqv.refl _)
  let separated : Receipt R (.atom x) (R.target e) false := .atom (PLift.up different)
  let no : Receipt R stopped x false := .left (Receipt.counterexample e (.flip .top))
  exact ⟨⟨.witness e (.both (.atom cert) (.flip separated))⟩,⟨no⟩,
    fun ⟨yes⟩ => yes.consistent no⟩

noncomputable section

theorem stationary_failure :
    let p : Question (indAmbient c.after).Term := .dia () (.atom c.resultPoint)
    Nonempty (Receipt (ambient c.after) p ((indCarry c.transfer).mapTerm c.origin) true) ∧
      ¬ Nonempty (Receipt (pulled c.transfer) p c.origin true) := by
  intro p
  obtain ⟨e⟩ := (events c.after).witness c.enabled
  obtain ⟨a⟩ := (agreement_iff c.after c.resultPoint c.resultPoint).mpr
    ((indAmbient c.after).equations.iseqv.refl _)
  refine ⟨⟨.witness ⟨_,e⟩ (.atom a)⟩,?_⟩
  rintro ⟨r⟩
  obtain ⟨y,step,_⟩ := r.sound.mpr rfl
  exact c.blocked y step

/-- The left disjunct changes truth. The right branch never inspected
a frontier and remains valid under the very same uncovered map. -/
theorem unexamined_branch :
    let m := indCarry c.transfer
    let x := m.mapTerm c.origin
    let p : Question (indAmbient c.after).Term := either stopped (.atom x)
    ¬ Movement.Outgoing c.transfer ∧
      (∃ r : Receipt (pulled c.transfer) p c.origin true, coverageSites r = []) ∧
        Nonempty (Receipt (ambient c.after) p x true) := by
  intro m x p
  obtain ⟨cert⟩ := (agreement_iff c.after x x).mpr ((indAmbient c.after).equations.iseqv.refl _)
  let r : Receipt (pulled c.transfer) p c.origin true := Receipt.fromRight (.atom cert)
  exact ⟨c.no_coverage,⟨r,rfl⟩,⟨carryDecisive c.transfer r rfl⟩⟩

theorem exhausted_branch :
    (∃ r : Receipt (pulled c.transfer) stopped c.origin true,
      coverageSites r = [c.origin,c.origin]) ∧
    ¬ Nonempty (Receipt (ambient c.after) stopped ((indCarry c.transfer).mapTerm c.origin) true) := by
  have closed : Covers (pulled c.transfer) (x := c.origin) [] :=
    fun y step => (c.blocked y step).elim
  refine ⟨⟨.both (Receipt.all [] closed (fun _ h => nomatch h))
    (.flip (.coverage [] closed (fun _ h => nomatch h))),rfl⟩,?_⟩
  rintro ⟨r⟩
  exact (r.sound.mpr rfl).2 ⟨_,c.enabled,trivial⟩

theorem cofinal_success :
    let f := (c.growth.reindexIso c.last).inv
    let x := Movement.point c.growth (1 : Fin 3) c.start
    let y := Movement.point c.growth (2 : Fin 3) c.finish
    let p : Question (indAmbient (c.growth.reindex c.last)).Term := .dia () (.atom ((indCarry f).mapTerm y))
    Nonempty (Receipt (pulled f) p x true) ∧
    Nonempty (Receipt (ambient (c.growth.reindex c.last)) p ((indCarry f).mapTerm x) true) := by
  intro f x y p
  obtain ⟨e⟩ := (events c.growth).witness c.enabled_in_growth
  obtain ⟨a⟩ := (agreement_iff (c.growth.reindex c.last)
    ((indCarry f).mapTerm y) ((indCarry f).mapTerm y)).mpr
    ((indAmbient (c.growth.reindex c.last)).equations.iseqv.refl _)
  let r : Receipt (pulled f) p x true := .witness ⟨y,e⟩ (.atom a)
  exact ⟨⟨r⟩,⟨carry f c.cofinal.2.1 r⟩⟩

end

#print axioms occurrence_edge
#print axioms terminal
#print axioms exit_receipts
#print axioms unexamined_branch
#print axioms exhausted_branch
#print axioms stationary_failure
#print axioms cofinal_success

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage.Change
