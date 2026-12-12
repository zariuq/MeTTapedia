module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.HeapPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.CountedPorts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SelectionPlans

/-! # Existing kernel licences at a metagraph rule's declared domain
A planner chooses *candidate* selections, not whole authorized commits.
Guard retention checks old and new domains, including formerly absent parts.
In particular the virtual result of firing on a flat set of exposed addresses
must not be mistaken for the re-exposed result of editing the real space. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Machines ConjunctionOrder
open Interface RulePositions Publication SelectionPlans

variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type}
    (X : Frames (@Values Obj) H) {E : Extensions H} {P : Program (@Values Obj)}

theorem counted_check (m : Policy) (s : State (@Values Obj) O) {b : Obj} (σ : H s.frame b)
    (pat : Tree) (k : Nat) :
    let a := expose m s
    checkHolds X σ a.label a.present (.count pat k) ↔
      (by classical exact ∑ t ∈ (a.present.image a.label).filter (fun t => X.E (X.act σ pat) (X.act σ t)),
        (CountedPorts.fibre a.present a.label t).card) = k := by
  intro a
  classical
  have h := CountedPorts.checks_at_solution X σ a.present a.label pat
  rw [← h.2.2.2]; exact h.2.2.1 k

theorem planned_parts (m : Policy) (s : State (@Values Obj) O) (f : Firing (Slot O) E P s.frame)
    (ok : f.Admits X (expose m s)) {b : Obj} (σ : H (E.target f.ext) b)
    (model : X.Models σ (f.information X (expose m s))) :
    let pairs := (f.opened X).take.zip f.selection.taken ++ (f.opened X).read.zip f.selection.read
    ∀ score : Slots (Fin pairs.length) (Slot O) → Leg (Slots (Fin pairs.length) (Slot O)) (Slot O) → Nat,
    let inputs := fun i : Fin pairs.length => matchesAt X σ (f.row X (expose m s)) (visible m s) pairs[i].1
    let candidates := dynamic (ConjunctionPlanning.estimateStrategy score) ((List.finRange pairs.length).map (leg inputs)) (fun _ => none)
    candidates.Nodup ∧ (fun i : Fin pairs.length => some pairs[i].2) ∈ candidates := by
  exact planned_firing X (expose m s) f ok model

omit [DecidableEq O] in
/-- No scan of concrete hits alone can verify absence. This sufficient reuse
test accounts for births, deaths, and value changes of candidate addresses.
It applies separately at each model used by a guarded firing. -/
theorem reuse_matches {a b : Obj} (σ : H a b) (p : Tree)
    (old new_ : Finset (Slot O)) (left right : Slot O → Tree) (touched : Set (Slot O))
    (rest : ∀ i ∉ touched, (i ∈ old ↔ i ∈ new_) ∧ (i ∈ old → left i = right i))
    (loses : ∀ i ∈ touched, i ∈ old → ¬ X.E (X.act σ p) (X.act σ (left i)))
    (gains : ∀ i ∈ touched, i ∈ new_ → ¬ X.E (X.act σ p) (X.act σ (right i))) :
    matchesAt X σ left old p = matchesAt X σ right new_ p := by
  ext i; simp only [mem_matchesAt]
  by_cases hit : i ∈ touched
  · exact ⟨fun ⟨present,eq⟩ => (loses i hit present eq).elim,
      fun ⟨present,eq⟩ => (gains i hit present eq).elim⟩
  · obtain ⟨same,eq⟩ := rest i hit
    exact ⟨fun ⟨live,h⟩ => ⟨same.mp live,eq live ▸ h⟩,
      fun ⟨live,h⟩ => ⟨same.mpr live,(eq (same.mpr live)).symm ▸ h⟩⟩

theorem positioned_heap_step (m : Policy) (rs : Rules Obj) (s t : State (@Values Obj) O)
    (can : Write O → Bool) (w : World O) (rep : Represents w ⟨s.present,s.label⟩)
    (go : Fires (E := Extensions.identity X) (.parts m rs) X s t can) :
    ∃ (es : List (Write O)) (v : World O), Staged can w es v ∧ Represents v ⟨t.present,t.label⟩ := by
  obtain ⟨f,c,cs,es,out,_,_,_,_,_,_,_,_,staged,rfl⟩ := go
  have identity : (fun o => X.act ((Extensions.identity X).weaken f.ext) (s.label o)) = s.label :=
    funext fun o => X.act_id _
  rw [identity] at staged
  obtain ⟨v,physical,real⟩ := realize_batch staged w rep
  exact ⟨es,v,physical,real⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
