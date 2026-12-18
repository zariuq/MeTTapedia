module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementTraces
public import Mettapedia.GSLT.Compilation.Correctness.StructuralVisits

/-!
# Receiving the chosen formations of an authored computation

A declaration may be visited repeatedly with different annotations.
Each visit receives its own corresponding formation. The question
about the ambient context and the input and output types is unchanged.
The proof and its assignments come from the constructive translation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.ReplacementMap

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages (Stage)
open AuthoredStages.SymbolMap (reader Choice Ticket)
open Control.OperatorTemplates (term)
open ModuleReplay (accept record accept_all)
open TypedFirings (visits)
open FormationChoices (authored all_visits)

variable {A B : Stage} (m : ReplacementMap A B)

def matching (i : Choice A) (j : Choice B) :=
  Visits.respects m.checked.rules (reader A).sites (reader B).sites i j

def sends (xs : List (Ticket A)) (ys : List (Ticket B)) : Prop :=
  ∃ a : List (Choice A), ∃ b : List (Choice B),
    a.map (record (reader A)) = xs ∧ b.map (record (reader B)) = ys ∧
    B.entry.source.Respects (reader B) b ∧ List.Forall₂ m.matching a b

def move (p : A.Visit) (ys : List (Ticket B)) : Option B.Visit := do
  let d ← m.replay p.proof
  return ⟨p.question,term m.image.action p.before,d,term m.image.action p.after,ys⟩

theorem submitted (supply : Supplies m.image.action A.provider B.provider)
    (p : A.Visit) (ys : List (Ticket B)) (h : p.observed) (ok : m.sends p.sites ys) :
    ∃ q, m.move p ys = some q ∧ q.observed ∧
      Carries m.image.action m.checked.rules.index p.proof q.proof ∧
      q.question = p.question ∧ q.sites = ys := by
  obtain ⟨tr,_,exactSites⟩ := h
  obtain ⟨a,b,ha,hb,kept,forms⟩ := ok
  have original := (accept_all (reader A) p.sites (visits tr)).mpr exactSites
  have eq := (accept_all (reader A) p.sites a).mpr ha
  obtain rfl := Option.some.inj (original.symm.trans eq)
  obtain ⟨d,how,u,order⟩ :=
    Visits.trace m.checked.rules m.checked.laws.signature supply (T := (reader B).sites) tr forms
  have read : m.replay p.proof = some d := Readback.direct how (u.valid (fun _ => rfl))
  refine ⟨⟨p.question,term m.image.action p.before,d,term m.image.action p.after,ys⟩,
    by rw [move,read];rfl,⟨u,?_,?_⟩,how,rfl,rfl⟩
  · erw [order]
    exact kept
  · erw [order]
    exact hb

theorem transfer (supply : Supplies m.image.action A.provider B.provider)
    (p : A.Visit) (ys : List (Ticket B)) {n : Nat} (checked : p.verify n) (ok : m.sends p.sites ys) :
    ∃ q, m.move p ys = some q ∧ Carries m.image.action m.checked.rules.index p.proof q.proof ∧
      ∃ k, ∀ h ≥ k, B.Offered h B.result ∧ q.verify h := by
  obtain ⟨q,read,valid,how,_⟩ := m.submitted supply p ys
    (ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ checked) ok
  obtain ⟨k,ready⟩ := (B.joint (fun _ : Unit => q)).mp (fun _ => valid)
  exact ⟨q,read,how,k,fun h le => ⟨(ready h le).1,(ready h le).2 ()⟩⟩

#print axioms submitted
#print axioms transfer

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.ReplacementMap
